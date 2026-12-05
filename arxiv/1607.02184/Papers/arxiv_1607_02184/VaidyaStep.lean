module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Maximizing the Sum of
   Radii of Disjoint Balls or Disks", arXiv:1607.02184, https://arxiv.org/abs/1607.02184, DOI:
   https://doi.org/10.20382/jocg.v8i1a12. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1607_02184.VaidyaSplitBoxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vaidya Single Box-Split Step and Potential-Amortized Analysis

Combines `IdxMinHeap.extractMinM`, `vaidyaSplitGeomM`, `processAttractorsAuxM`,
`processNewSingletonM`, and `IdxMinHeap.upsertM` into one complete iteration `vaidyaStepM` of
Vaidya's box-splitting all-nearest-neighbors algorithm (`main.tex:526-527`), and establishes full
`VaidyaInv` preservation together with the single-step amortized potential inequality for
`vaidyaPot`.

## Main definitions

* `vaidyaPot`: combined split-entropy and attractor-list potential.
* `vaidyaStepFixed`: explicit dimension- and metric-constant-dependent amortized overhead per split.
* `vaidyaStepM`: one complete split iteration in `RealM`.

## Main results

* `vaidyaPot_nonneg`.
* `vaidyaStepM_spec_and_cost`: preserves `VaidyaInv`, strictly increments `activeCount` on a split
  (or detects termination when `heap.peekMin = none`), and satisfies the exact potential-amortized
  query inequality.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow Finset

/-! ### Amortized Potential & Step Subroutines -/

section StepDefs

/-- Combined split-entropy and attractor-list real potential for Vaidya's algorithm. -/
@[expose]
noncomputable def vaidyaPot (n d Bc Bd : ℕ) (st : VaidyaState ℝ n d) : ℝ :=
  (((2 * Bc + 3 + d * (Bc + 4 + 2 * Nat.clog 2 n)) : ℕ) : ℝ) / Real.log 2 * boxPot st +
    ((Bd + 4 : ℕ) : ℝ) * (attrSum st : ℝ)

theorem vaidyaPot_eq (n d Bc Bd : ℕ) (st : VaidyaState ℝ n d) :
    vaidyaPot n d Bc Bd st =
      (((2 * Bc + 3 + d * (Bc + 4 + 2 * Nat.clog 2 n)) : ℕ) : ℝ) / Real.log 2 * boxPot st +
        ((Bd + 4 : ℕ) : ℝ) * (attrSum st : ℝ) := by rfl

theorem vaidyaPot_nonneg (n d Bc Bd : ℕ) (st : VaidyaState ℝ n d) :
    0 ≤ vaidyaPot n d Bc Bd st := by
  unfold vaidyaPot
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 ≤ (((2 * Bc + 3 + d * (Bc + 4 + 2 * Nat.clog 2 n)) : ℕ) : ℝ) / Real.log 2 *
      boxPot st :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hlog.le) (boxPot_nonneg st)
  have h2 : 0 ≤ ((Bd + 4 : ℕ) : ℝ) * (attrSum st : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

/-- Explicit dimension- and metric-constant-dependent amortized overhead per box split. -/
@[expose]
def vaidyaStepFixed (d ML MU Bc Bd : ℕ) : ℕ :=
  let nCap := vaidyaNearCap d ML MU
  let sCap := vaidyaSurvCap d ML MU
  nCap * (nCap + 12 * d + 6) +
  2 * ((nCap + 1) * (6 * d + 4)) +
  sCap * (2 * Bd + 8) +
  2 * ((nCap + 1) * (Bd + 5)) +
  (Bd + 4) * (2 * sCap + 2 * (nCap + 1)) +
  2 * (d * (2 * Bc + 3) + (2 * Bc + 2)) +
  d + 2 * Bc + 22

/-- Conditionally run `processNewSingletonM` iff the child box `cntC = 1`. -/
def optNewSingletonM {R Q : Type} {n d : ℕ} (cntC : ℕ)
    (distM : Fin n → Fin n → RealM R Q R) (muR : R) (repC : Fin n)
    (cands : List (Fin (2 * n))) (est : Vector R n) (boxes : Vector (VaidyaBox R n d) (2 * n)) :
    RealM R Q (Vector R n × Vector (VaidyaBox R n d) (2 * n)) :=
  if cntC = 1 then processNewSingletonM distM muR repC cands est boxes else pure (est, boxes)

/-- Conditionally insert child box `idC` into the max-diameter heap with key `z0 - dmaxC` iff
`2 ≤ cntC`. -/
def optUpsertBoxM {R Q : Type} {m : ℕ} (cntC : ℕ) (z0 dmaxC : R) (idC : Fin m)
    (h : IdxMinHeap R m) : RealM R Q (IdxMinHeap R m) :=
  if 2 ≤ cntC then do
    let neg ← rSub z0 dmaxC
    IdxMinHeap.upsertM h idC neg
  else pure h

/-- One complete box-splitting iteration of Vaidya's all-nearest-neighbors algorithm. Returns
`(true, st')` when a non-singleton box was split, or `(false, st')` when the heap is empty. -/
def vaidyaStepM {R Q : Type} {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (threshScale muR z0 : R)
    (coordM : Fin n → Fin d → RealM R Q R)
    (distM : Fin n → Fin n → RealM R Q R)
    (st : VaidyaState R n d) : RealM R Q (Bool × VaidyaState R n d) := do
  let exRes ← IdxMinHeap.extractMinM st.heap
  let mTop := exRes.1
  let heap1 := exRes.2
  match mTop with
  | none => pure (false, { st with heap := heap1 })
  | some (bStar, _) =>
    if hnext : st.nextId + 1 < 2 * n then do
      let bxS := vget st.boxes bStar
      let g ← vaidyaSplitGeomM hn hd threshScale coordM st bStar hnext
      let pa ← processAttractorsAuxM distM muR bxS.rep bxS.dmax
        g.cntL g.repL g.dmaxL g.cntR g.repR g.dmaxR bxS.attractors st.est [] []
      let est1 := pa.1
      let attL := pa.2.1
      let attR := pa.2.2
      let bxL := vget g.boxes g.idL
      let bxR := vget g.boxes g.idR
      let boxes3 := vset (vset g.boxes g.idL { bxL with attractors := attL })
        g.idR { bxR with attractors := attR }
      let sL ← optNewSingletonM g.cntL distM muR g.repL (g.idR :: bxS.near) est1 boxes3
      let est2 := sL.1
      let boxes4 := sL.2
      let sR ← optNewSingletonM g.cntR distM muR g.repR (g.idL :: bxS.near) est2 boxes4
      let est3 := sR.1
      let boxes5 := sR.2
      let heap2 ← optUpsertBoxM g.cntL z0 g.dmaxL g.idL heap1
      let heap3 ← optUpsertBoxM g.cntR z0 g.dmaxR g.idR heap2
      pure (true, ⟨g.dlls, boxes5, est3, heap3, st.nextId + 2⟩)
    else
      pure (false, { st with heap := heap1 })

end StepDefs

/-! ### Single-Step Preservation and Amortized Potential Proof -/

section StepProof

/-- Main single-step theorem for `vaidyaStepM`: preserves `VaidyaInv`, strictly increments
`activeCount` when the heap is nonempty (or detects termination when `heap.peekMin = none`), and
satisfies the exact potential-amortized query inequality. -/
theorem vaidyaStepM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d Bc Bd : ℕ}
    (hn : 2 ≤ n) (hd : 1 ≤ d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {p : Fin n → E} (hinj : Function.Injective p)
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hc_ev : ∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (p v) a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (p u) (p v))
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    {st : VaidyaState ℝ n d} {boxOf : Fin n → Fin (2 * n)}
    (inv : VaidyaInv CS p st boxOf) :
    let tR : ℝ := 2 * (CS.ML : ℝ) * (CS.MU : ℝ)
    let muR : ℝ := (CS.MU : ℝ)
    let res := (vaidyaStepM hn hd tR muR 0 coordM distM st).eval (RealOp.honest inp)
    (res.1 = false → st.heap.peekMin = none ∧ res.2 = st) ∧
    (res.1 = true →
      (∃ boxOf', VaidyaInv CS p res.2 boxOf') ∧
      activeCount res.2 = activeCount st + 1) ∧
    ((vaidyaStepM hn hd tR muR 0 coordM distM st).countQueries (RealOp.honest inp) : ℝ) +
        vaidyaPot n d Bc Bd res.2 ≤
      vaidyaPot n d Bc Bd st +
        ((vaidyaStepFixed d CS.ML CS.MU Bc Bd + 9 * Nat.clog 2 (2 * n + 1) : ℕ) : ℝ) := by
  classical
  let tR : ℝ := 2 * (CS.ML : ℝ) * (CS.MU : ℝ)
  let muR : ℝ := (CS.MU : ℝ)
  obtain ⟨hh1_val, hh1_peek, hh1_none, hh1_some⟩ :=
    IdxMinHeap.extractMinM_spec (Q := Q) inp inv.heap_valid
  have hh1_cost := IdxMinHeap.extractMinM_cost (Q := Q) inp st.heap
  set exOut := (IdxMinHeap.extractMinM (Q := Q) st.heap).eval (RealOp.honest inp)
  have hex_ev : (IdxMinHeap.extractMinM (Q := Q) st.heap).eval (RealOp.honest inp) = exOut := rfl
  cases hmTop : exOut.1 with
  | none =>
    have hpeek_none : st.heap.peekMin = none := hh1_peek.symm.trans hmTop
    have hh1_eq : exOut.2 = st.heap := hh1_none hmTop
    have hev : (vaidyaStepM hn hd tR muR 0 coordM distM st).eval (RealOp.honest inp) =
        (false, st) := by
      unfold vaidyaStepM
      rw [FreeM.eval_bind, hex_ev]; dsimp -zetaDelta only
      rw [hmTop, FreeM.eval_pure, hh1_eq]
    have hcost : (vaidyaStepM hn hd tR muR 0 coordM distM st).countQueries (RealOp.honest inp) ≤
        3 * Nat.clog 2 (2 * n + 1) + 4 := by
      unfold vaidyaStepM
      rw [FreeM.countQueries_bind, hex_ev]; dsimp -zetaDelta only
      rw [hmTop, FreeM.countQueries_pure]; omega
    dsimp only
    rw [hev]
    refine ⟨fun _ ↦ ⟨hpeek_none, rfl⟩, (fun h ↦ False.elim (Bool.false_ne_true h)), ?_⟩
    have hle : (vaidyaStepM hn hd tR muR 0 coordM distM st).countQueries (RealOp.honest inp) ≤
        vaidyaStepFixed d CS.ML CS.MU Bc Bd + 9 * Nat.clog 2 (2 * n + 1) := by
      unfold vaidyaStepFixed; dsimp only; omega
    have hleR : ((vaidyaStepM hn hd tR muR 0 coordM distM st).countQueries
        (RealOp.honest inp) : ℝ) ≤
        ((vaidyaStepFixed d CS.ML CS.MU Bc Bd + 9 * Nat.clog 2 (2 * n + 1) : ℕ) : ℝ) := by
      exact_mod_cast hle
    linarith
  | some pTop =>
    rcases pTop with ⟨bStar, kStar⟩
    have hpeek_some : st.heap.peekMin = some (bStar, kStar) := hh1_peek.symm.trans hmTop
    obtain ⟨hbS_hmem, hkS_eq, hkS_min⟩ := inv.heap_valid.peekMin_spec.2 bStar kStar hpeek_some
    obtain ⟨hbS_act, hbS_2⟩ := (inv.heap_mem bStar).mp hbS_hmem
    obtain ⟨_, hbS_not_h1, hh1_mem_ne, hh1_key_eq⟩ := hh1_some bStar kStar hmTop
    obtain ⟨_, hnext⟩ := inv.nextId_add_one_lt_of_two_le hbS_act hbS_2
    set bxS := vget st.boxes bStar
    have hbS_2' : 2 ≤ (vget st.boxes bStar).cnt := hbS_2
    set heap1 := exOut.2
    have hmax_dmax : ∀ c : Fin (2 * n), (vget st.boxes c).active = true →
        (vget st.boxes c).dmax ≤ bxS.dmax := by
      intro c hc
      by_cases hc2 : 2 ≤ (vget st.boxes c).cnt
      · have hcm : st.heap.mem c := (inv.heap_mem c).mpr ⟨hc, hc2⟩
        have hle := hkS_min c hcm
        rw [← hkS_eq, inv.heap_key bStar hbS_hmem, inv.heap_key c hcm] at hle
        linarith
      · have hc1 : (vget st.boxes c).cnt = 1 := by
          have := (inv.active_cnt c hc).2.1; omega
        rw [inv.dmax_eq_zero_of_cnt_one hc hc1]
        exact inv.dmax_nonneg hbS_act
    have hW_pos : 0 < bxS.dmax := inv.dmax_pos_of_two_le hinj hbS_act hbS_2
    -- 1. Geometric / DLL / Near split via `vaidyaSplitGeomM`
    obtain ⟨⟨boxOf', gs⟩, hg_cost⟩ := vaidyaSplitGeomM_spec_and_cost (Q := Q) inp hn hd CS hinj
      hc_ev hcB inv hbS_act hbS_2 hmax_dmax hnext
    set g := (vaidyaSplitGeomM hn hd tR coordM st bStar hnext).eval (RealOp.honest inp)
    have hg_ev : (vaidyaSplitGeomM hn hd tR coordM st bStar hnext).eval (RealOp.honest inp) = g :=
      rfl
    have hnearS_nd : bxS.near.Nodup := inv.near_nd bStar hbS_act hbS_2
    have hnearS_len : bxS.near.length ≤ vaidyaNearCap d CS.ML CS.MU :=
      inv.near_length_le hinj hbS_act hbS_2
    have hidL_ne_act : ∀ c, (vget st.boxes c).active = true → c ≠ g.idL := fun c hc heq ↦ by
      have hlt := inv.active_lt_nextId c hc
      have hv := congrArg Fin.val heq
      rw [gs.idL_val] at hv; omega
    have hidR_ne_act : ∀ c, (vget st.boxes c).active = true → c ≠ g.idR := fun c hc heq ↦ by
      have hlt := inv.active_lt_nextId c hc
      have hv := congrArg Fin.val heq
      rw [gs.idR_val] at hv; omega
    have hnearS_props : ∀ c ∈ bxS.near, (vget st.boxes c).active = true ∧ c ≠ bStar ∧
        c ≠ g.idL ∧ c ≠ g.idR := fun c hc ↦ by
      have h1 := (inv.near_iff bStar hbS_act hbS_2 c).mp hc
      exact ⟨h1.1, h1.2.1, hidL_ne_act c h1.1, hidR_ne_act c h1.1⟩
    have hLnot_nearS : g.idL ∉ bxS.near := fun h ↦ (hnearS_props g.idL h).2.2.1 rfl
    have hRnot_nearS : g.idR ∉ bxS.near := fun h ↦ (hnearS_props g.idR h).2.2.2 rfl
    -- 2. Process attractors of `bStar`
    obtain ⟨hpa_ot, hpa_le, hpa_val, hpa_spec, hpa_ndL, hpa_ndR, hpa_memL, hpa_memR,
      hpa_lenL, hpa_lenR, hpa_c⟩ :=
      processAttractorsAuxM_spec_and_cost (Q := Q) inp hd_ev hdB muR bxS.rep bxS.dmax
        g.cntL g.repL g.dmaxL g.cntR g.repR g.dmaxR bxS.attractors st.est [] []
        (inv.attr_nd bStar hbS_act hbS_2) List.nodup_nil List.nodup_nil (by simp) (by simp)
    set pa := (processAttractorsAuxM distM muR bxS.rep bxS.dmax g.cntL g.repL g.dmaxL
      g.cntR g.repR g.dmaxR bxS.attractors st.est [] []).eval (RealOp.honest inp)
    have hpa_ev : (processAttractorsAuxM distM muR bxS.rep bxS.dmax g.cntL g.repL g.dmaxL
        g.cntR g.repR g.dmaxR bxS.attractors st.est [] []).eval (RealOp.honest inp) = pa := rfl
    set est1 := pa.1; set attL := pa.2.1; set attR := pa.2.2
    set survList := bxS.attractors.filter fun i ↦
      decide (dist (p i) (p bxS.rep) - muR * bxS.dmax ≤ vget st.est i)
    have hsurv_len : survList.length ≤ vaidyaSurvCap d CS.ML CS.MU :=
      inv.surv_length_le hn hinj hbS_act hbS_2 hmax_dmax
    -- 3. Install `attL`, `attR` into `boxes3`
    let bxL := vget g.boxes g.idL
    let bxR := vget g.boxes g.idR
    let boxes3 := vset (vset g.boxes g.idL { bxL with attractors := attL })
      g.idR { bxR with attractors := attR }
    have hb3_L : vget boxes3 g.idL = { bxL with attractors := attL } := by
      simp [boxes3, vget_vset_ne _ _ gs.idLR_ne.symm, vget_vset_self]
    have hb3_R : vget boxes3 g.idR = { bxR with attractors := attR } := by
      simp [boxes3, vget_vset_self]
    have hb3_ot : ∀ c, c ≠ g.idL → c ≠ g.idR → vget boxes3 c = vget g.boxes c := fun c hL hR ↦ by
      simp [boxes3, vget_vset_ne _ _ hR.symm, vget_vset_ne _ _ hL.symm]
    have hb3_flds : ∀ c,
        (vget boxes3 c).active = (vget g.boxes c).active ∧
        (vget boxes3 c).cnt = (vget g.boxes c).cnt ∧
        (vget boxes3 c).rep = (vget g.boxes c).rep ∧
        (vget boxes3 c).heads = (vget g.boxes c).heads ∧
        (vget boxes3 c).tails = (vget g.boxes c).tails ∧
        (vget boxes3 c).lo = (vget g.boxes c).lo ∧
        (vget boxes3 c).hi = (vget g.boxes c).hi ∧
        (vget boxes3 c).ulo = (vget g.boxes c).ulo ∧
        (vget boxes3 c).uhi = (vget g.boxes c).uhi ∧
        (vget boxes3 c).dmax = (vget g.boxes c).dmax ∧
        (vget boxes3 c).longAxis = (vget g.boxes c).longAxis ∧
        (vget boxes3 c).near = (vget g.boxes c).near := fun c ↦ by
      by_cases hcL : c = g.idL
      · subst hcL; simp [hb3_L, bxL]
      · by_cases hcR : c = g.idR
        · subst hcR; simp [hb3_R, bxR]
        · rw [hb3_ot c hcL hcR]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    -- Neither `repL` nor `repR` appears in any `boxes3` attractor list
    have hrep_not_att3 : ∀ x, boxOf x = bStar → ∀ c, x ∉ (vget boxes3 c).attractors := by
      intro x hx c hmem
      by_cases hcL : c = g.idL
      · rw [hcL, hb3_L] at hmem
        rcases hpa_memL x hmem with hnil | ⟨_, hxs, _⟩
        · cases hnil
        · have h1 := (inv.attr_mem bStar hbS_act hbS_2 x (List.mem_filter.mp hxs).1).1
          rw [hx] at h1; omega
      · by_cases hcR : c = g.idR
        · rw [hcR, hb3_R] at hmem
          rcases hpa_memR x hmem with hnil | ⟨_, hxs, _⟩
          · cases hnil
          · have h1 := (inv.attr_mem bStar hbS_act hbS_2 x (List.mem_filter.mp hxs).1).1
            rw [hx] at h1; omega
        · rw [hb3_ot c hcL hcR] at hmem
          by_cases hcS : c = bStar
          · rw [hcS, gs.bStar_dead.2.2] at hmem; cases hmem
          · rw [(gs.other_fields c hcS hcL hcR).2.2.2.2.2.2.2.2.2.2.2] at hmem
            cases hca : (vget st.boxes c).active
            · rw [(inv.inactive_clean c hca).2] at hmem; cases hmem
            · by_cases hc2 : 2 ≤ (vget st.boxes c).cnt
              · have h1 := (inv.attr_mem c hca hc2 x hmem).1
                rw [hx] at h1; omega
              · have hc1 : (vget st.boxes c).cnt = 1 := by
                  have := (inv.active_cnt c hca).2.1; omega
                rw [inv.singleton_attr_nil c hca hc1] at hmem; cases hmem
    -- 4. New singletons (`optNewSingletonM` for `idL`, then `idR`)
    have hcandsL_nd : (g.idR :: bxS.near).Nodup := List.nodup_cons.mpr ⟨hRnot_nearS, hnearS_nd⟩
    have hcandsR_nd : (g.idL :: bxS.near).Nodup := List.nodup_cons.mpr ⟨hLnot_nearS, hnearS_nd⟩
    obtain ⟨hsL_ot, hsL_le, hsL_val, hsL_cand, hsL_bot, hsL_flds, hsL_nd, hsL_mem, hsL_mono,
      hsL_sum, hsL_c⟩ :=
      processNewSingletonM_spec_and_cost (Q := Q) inp hd_ev hdB muR g.repL (g.idR :: bxS.near)
        est1 boxes3 hcandsL_nd (fun c _ ↦ hrep_not_att3 g.repL gs.repL_old c)
    set sL := (optNewSingletonM g.cntL distM muR g.repL (g.idR :: bxS.near) est1 boxes3).eval
      (RealOp.honest inp)
    have hsL_ev : (optNewSingletonM g.cntL distM muR g.repL (g.idR :: bxS.near) est1 boxes3).eval
        (RealOp.honest inp) = sL := rfl
    have hsL_eq : sL = if g.cntL = 1 then
        (processNewSingletonM distM muR g.repL (g.idR :: bxS.near) est1 boxes3).eval
          (RealOp.honest inp)
        else (est1, boxes3) := by
      dsimp only [sL]; unfold optNewSingletonM; split_ifs <;> simp
    set est2 := sL.1; set boxes4 := sL.2
    have hrepR_not_att4 : ∀ c ∈ g.idL :: bxS.near, g.repR ∉ (vget boxes4 c).attractors := by
      intro c _ hmem
      dsimp only [boxes4] at hmem
      rw [hsL_eq] at hmem
      split_ifs at hmem
      · rcases hsL_mem c g.repR hmem with hm3 | ⟨_, heq, _, _⟩
        · exact hrep_not_att3 g.repR gs.repR_old c hm3
        · exact gs.repLR_ne heq.symm
      · exact hrep_not_att3 g.repR gs.repR_old c hmem
    obtain ⟨hsR_ot, hsR_le, hsR_val, hsR_cand, hsR_bot, hsR_flds, hsR_nd, hsR_mem, hsR_mono,
      hsR_sum, hsR_c⟩ :=
      processNewSingletonM_spec_and_cost (Q := Q) inp hd_ev hdB muR g.repR (g.idL :: bxS.near)
        est2 boxes4 hcandsR_nd hrepR_not_att4
    set sR := (optNewSingletonM g.cntR distM muR g.repR (g.idL :: bxS.near) est2 boxes4).eval
      (RealOp.honest inp)
    have hsR_ev : (optNewSingletonM g.cntR distM muR g.repR (g.idL :: bxS.near) est2 boxes4).eval
        (RealOp.honest inp) = sR := rfl
    have hsR_eq : sR = if g.cntR = 1 then
        (processNewSingletonM distM muR g.repR (g.idL :: bxS.near) est2 boxes4).eval
          (RealOp.honest inp)
        else (est2, boxes4) := by
      dsimp only [sR]; unfold optNewSingletonM; split_ifs <;> simp
    set est3 := sR.1; set boxes5 := sR.2
    -- Field preservation `boxes5` ↔ `boxes4` ↔ `boxes3` ↔ `g.boxes`
    have hb4_flds : ∀ c,
        (vget boxes4 c).active = (vget boxes3 c).active ∧
        (vget boxes4 c).cnt = (vget boxes3 c).cnt ∧
        (vget boxes4 c).rep = (vget boxes3 c).rep ∧
        (vget boxes4 c).heads = (vget boxes3 c).heads ∧
        (vget boxes4 c).tails = (vget boxes3 c).tails ∧
        (vget boxes4 c).lo = (vget boxes3 c).lo ∧
        (vget boxes4 c).hi = (vget boxes3 c).hi ∧
        (vget boxes4 c).ulo = (vget boxes3 c).ulo ∧
        (vget boxes4 c).uhi = (vget boxes3 c).uhi ∧
        (vget boxes4 c).dmax = (vget boxes3 c).dmax ∧
        (vget boxes4 c).longAxis = (vget boxes3 c).longAxis ∧
        (vget boxes4 c).near = (vget boxes3 c).near := fun c ↦ by
      dsimp only [boxes4]
      rw [hsL_eq]; split_ifs
      · exact hsL_flds c
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hb5_flds3 : ∀ c,
        (vget boxes5 c).active = (vget boxes3 c).active ∧
        (vget boxes5 c).cnt = (vget boxes3 c).cnt ∧
        (vget boxes5 c).rep = (vget boxes3 c).rep ∧
        (vget boxes5 c).heads = (vget boxes3 c).heads ∧
        (vget boxes5 c).tails = (vget boxes3 c).tails ∧
        (vget boxes5 c).lo = (vget boxes3 c).lo ∧
        (vget boxes5 c).hi = (vget boxes3 c).hi ∧
        (vget boxes5 c).ulo = (vget boxes3 c).ulo ∧
        (vget boxes5 c).uhi = (vget boxes3 c).uhi ∧
        (vget boxes5 c).dmax = (vget boxes3 c).dmax ∧
        (vget boxes5 c).longAxis = (vget boxes3 c).longAxis ∧
        (vget boxes5 c).near = (vget boxes3 c).near := fun c ↦ by
      have hf4 := hb4_flds c
      dsimp only [boxes5]
      rw [hsR_eq]; split_ifs
      · have hf5 := hsR_flds c
        exact ⟨hf5.1.trans hf4.1, hf5.2.1.trans hf4.2.1, hf5.2.2.1.trans hf4.2.2.1,
          hf5.2.2.2.1.trans hf4.2.2.2.1, hf5.2.2.2.2.1.trans hf4.2.2.2.2.1,
          hf5.2.2.2.2.2.1.trans hf4.2.2.2.2.2.1, hf5.2.2.2.2.2.2.1.trans hf4.2.2.2.2.2.2.1,
          hf5.2.2.2.2.2.2.2.1.trans hf4.2.2.2.2.2.2.2.1,
          hf5.2.2.2.2.2.2.2.2.1.trans hf4.2.2.2.2.2.2.2.2.1,
          hf5.2.2.2.2.2.2.2.2.2.1.trans hf4.2.2.2.2.2.2.2.2.2.1,
          hf5.2.2.2.2.2.2.2.2.2.2.1.trans hf4.2.2.2.2.2.2.2.2.2.2.1,
          hf5.2.2.2.2.2.2.2.2.2.2.2.trans hf4.2.2.2.2.2.2.2.2.2.2.2⟩
      · exact hf4
    have hb5_flds : ∀ c,
        (vget boxes5 c).active = (vget g.boxes c).active ∧
        (vget boxes5 c).cnt = (vget g.boxes c).cnt ∧
        (vget boxes5 c).rep = (vget g.boxes c).rep ∧
        (vget boxes5 c).heads = (vget g.boxes c).heads ∧
        (vget boxes5 c).tails = (vget g.boxes c).tails ∧
        (vget boxes5 c).lo = (vget g.boxes c).lo ∧
        (vget boxes5 c).hi = (vget g.boxes c).hi ∧
        (vget boxes5 c).ulo = (vget g.boxes c).ulo ∧
        (vget boxes5 c).uhi = (vget g.boxes c).uhi ∧
        (vget boxes5 c).dmax = (vget g.boxes c).dmax ∧
        (vget boxes5 c).longAxis = (vget g.boxes c).longAxis ∧
        (vget boxes5 c).near = (vget g.boxes c).near := fun c ↦ by
      have h3 := hb5_flds3 c; have hg3 := hb3_flds c
      exact ⟨h3.1.trans hg3.1, h3.2.1.trans hg3.2.1, h3.2.2.1.trans hg3.2.2.1,
        h3.2.2.2.1.trans hg3.2.2.2.1, h3.2.2.2.2.1.trans hg3.2.2.2.2.1,
        h3.2.2.2.2.2.1.trans hg3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1.trans hg3.2.2.2.2.2.2.1,
        h3.2.2.2.2.2.2.2.1.trans hg3.2.2.2.2.2.2.2.1,
        h3.2.2.2.2.2.2.2.2.1.trans hg3.2.2.2.2.2.2.2.2.1,
        h3.2.2.2.2.2.2.2.2.2.1.trans hg3.2.2.2.2.2.2.2.2.2.1,
        h3.2.2.2.2.2.2.2.2.2.2.1.trans hg3.2.2.2.2.2.2.2.2.2.2.1,
        h3.2.2.2.2.2.2.2.2.2.2.2.trans hg3.2.2.2.2.2.2.2.2.2.2.2⟩
    have hest2_le1 : ∀ j, vget est2 j ≤ vget est1 j := fun j ↦ by
      change vget sL.1 j ≤ _; rw [hsL_eq]; split_ifs
      · by_cases hj : j = g.repL
        · subst hj; exact hsL_le
        · rw [hsL_ot j hj]
      · exact le_rfl
    have hest3_le2 : ∀ j, vget est3 j ≤ vget est2 j := fun j ↦ by
      change vget sR.1 j ≤ _; rw [hsR_eq]; split_ifs
      · by_cases hj : j = g.repR
        · subst hj; exact hsR_le
        · rw [hsR_ot j hj]
      · exact le_rfl
    have hest3_le1 : ∀ j, vget est3 j ≤ vget est1 j := fun j ↦ (hest3_le2 j).trans (hest2_le1 j)
    have hest3_le0 : ∀ j, vget est3 j ≤ vget st.est j := fun j ↦ (hest3_le1 j).trans (hpa_le j)
    have hatt_mono34 : ∀ c x, x ∈ (vget boxes3 c).attractors → x ∈ (vget boxes4 c).attractors := by
      intro c x hx; change x ∈ (vget sL.2 c).attractors; rw [hsL_eq]; split_ifs
      · exact hsL_mono c x hx
      · exact hx
    have hatt_mono45 : ∀ c x, x ∈ (vget boxes4 c).attractors → x ∈ (vget boxes5 c).attractors := by
      intro c x hx; change x ∈ (vget sR.2 c).attractors; rw [hsR_eq]; split_ifs
      · exact hsR_mono c x hx
      · exact hx
    -- 5. Heap updates (`optUpsertBoxM`)
    obtain ⟨hh2_val_i, hh2_memL_i, hh2_mem_ne_i, hh2_keyL_i, hh2_key_ne_i⟩ :=
      IdxMinHeap.upsertM_spec (Q := Q) inp hh1_val g.idL (0 - g.dmaxL)
    have hh2_c_i := IdxMinHeap.upsertM_cost (Q := Q) inp heap1 g.idL (0 - g.dmaxL)
    set heap2 := (optUpsertBoxM (Q :=
      Q) g.cntL (0 : ℝ) g.dmaxL g.idL heap1).eval (RealOp.honest inp)
    have hh2_ev : (optUpsertBoxM (Q := Q) g.cntL (0 : ℝ) g.dmaxL g.idL heap1).eval
        (RealOp.honest inp) = heap2 := rfl
    have hh2_eq : heap2 = if 2 ≤ g.cntL then
        (IdxMinHeap.upsertM (Q := Q) heap1 g.idL (0 - g.dmaxL)).eval (RealOp.honest inp)
        else heap1 := by
      dsimp only [heap2]; unfold optUpsertBoxM; split_ifs <;> simp
    have hh2_val : heap2.Valid := by
      rw [hh2_eq]; split_ifs
      · exact hh2_val_i
      · exact hh1_val
    obtain ⟨hh3_val_i, hh3_memR_i, hh3_mem_ne_i, hh3_keyR_i, hh3_key_ne_i⟩ :=
      IdxMinHeap.upsertM_spec (Q := Q) inp hh2_val g.idR (0 - g.dmaxR)
    have hh3_c_i := IdxMinHeap.upsertM_cost (Q := Q) inp heap2 g.idR (0 - g.dmaxR)
    set heap3 := (optUpsertBoxM (Q :=
      Q) g.cntR (0 : ℝ) g.dmaxR g.idR heap2).eval (RealOp.honest inp)
    have hh3_ev : (optUpsertBoxM (Q := Q) g.cntR (0 : ℝ) g.dmaxR g.idR heap2).eval
        (RealOp.honest inp) = heap3 := rfl
    have hh3_eq : heap3 = if 2 ≤ g.cntR then
        (IdxMinHeap.upsertM (Q := Q) heap2 g.idR (0 - g.dmaxR)).eval (RealOp.honest inp)
        else heap2 := by
      dsimp only [heap3]; unfold optUpsertBoxM; split_ifs <;> simp
    have hh3_val : heap3.Valid := by
      rw [hh3_eq]; split_ifs
      · exact hh3_val_i
      · exact hh2_val
    let st' : VaidyaState ℝ n d := ⟨g.dlls, boxes5, est3, heap3, st.nextId + 2⟩
    have hev : (vaidyaStepM hn hd tR muR 0 coordM distM st).eval (RealOp.honest inp) =
        (true, st') := by
      unfold vaidyaStepM
      rw [FreeM.eval_bind, hex_ev]; dsimp -zetaDelta only
      rw [hmTop]; dsimp -zetaDelta only
      rw [dite_eq_left hnext]
      rw [FreeM.eval_bind, hg_ev, FreeM.eval_bind, hpa_ev, FreeM.eval_bind, hsL_ev,
        FreeM.eval_bind, hsR_ev, FreeM.eval_bind, hh2_ev, FreeM.eval_bind, hh3_ev, FreeM.eval_pure]
    -- 6. Attractor membership characterization in `boxes5`
    have hatt5_mem : ∀ c x, x ∈ (vget boxes5 c).attractors →
        (vget boxes5 (boxOf' x)).cnt = 1 ∧
        2 ≤ (vget boxes5 c).cnt ∧ (vget boxes5 c).active = true ∧
        vget est3 x ≤ dist (p x) (p (vget boxes5 c).rep) := by
      have hcnt_boxOf' : ∀ x, (vget st.boxes (boxOf x)).cnt = 1 →
          (vget boxes5 (boxOf' x)).cnt = 1 := fun x hx1 ↦ by
        have hxne : boxOf x ≠ bStar := fun h ↦ by rw [h] at hx1; omega
        rw [gs.boxOf'_other x hxne, (hb5_flds (boxOf x)).2.1,
          (gs.other_fields (boxOf x) hxne (hidL_ne_act _ (inv.boxOf_active x))
            (hidR_ne_act _ (inv.boxOf_active x))).2.1]
        exact hx1
      have hatt3_ok : ∀ c x, x ∈ (vget boxes3 c).attractors →
          (vget boxes5 (boxOf' x)).cnt = 1 ∧
          2 ≤ (vget boxes5 c).cnt ∧ (vget boxes5 c).active = true ∧
          vget est3 x ≤ dist (p x) (p (vget boxes5 c).rep) := by
        intro c x hx
        by_cases hcL : c = g.idL
        · subst hcL; rw [hb3_L] at hx
          rcases hpa_memL x hx with hnil | ⟨h2L, hxs, hle⟩
          · cases hnil
          · have h1 := (inv.attr_mem bStar hbS_act hbS_2 x (List.mem_filter.mp hxs).1).1
            refine ⟨hcnt_boxOf' x h1, ?_, ?_, ?_⟩
            · rw [(hb5_flds g.idL).2.1, gs.idL_fields.2.1]; exact h2L
            · rw [(hb5_flds g.idL).1, gs.idL_fields.1]
            · rw [(hb5_flds g.idL).2.2.1, gs.idL_fields.2.2.1]; exact (hest3_le1 x).trans hle
        · by_cases hcR : c = g.idR
          · subst hcR; rw [hb3_R] at hx
            rcases hpa_memR x hx with hnil | ⟨h2R, hxs, hle⟩
            · cases hnil
            · have h1 := (inv.attr_mem bStar hbS_act hbS_2 x (List.mem_filter.mp hxs).1).1
              refine ⟨hcnt_boxOf' x h1, ?_, ?_, ?_⟩
              · rw [(hb5_flds g.idR).2.1, gs.idR_fields.2.1]; exact h2R
              · rw [(hb5_flds g.idR).1, gs.idR_fields.1]
              · rw [(hb5_flds g.idR).2.2.1, gs.idR_fields.2.2.1]; exact (hest3_le1 x).trans hle
          · rw [hb3_ot c hcL hcR] at hx
            by_cases hcS : c = bStar
            · rw [hcS, gs.bStar_dead.2.2] at hx; cases hx
            · have hot := gs.other_fields c hcS hcL hcR
              rw [hot.2.2.2.2.2.2.2.2.2.2.2] at hx
              cases hca : (vget st.boxes c).active
              · rw [(inv.inactive_clean c hca).2] at hx; cases hx
              · by_cases hc2 : 2 ≤ (vget st.boxes c).cnt
                · obtain ⟨h1, hle⟩ := inv.attr_mem c hca hc2 x hx
                  refine ⟨hcnt_boxOf' x h1, by rw [(hb5_flds c).2.1, hot.2.1]; exact hc2,
                    by rw [(hb5_flds c).1, hot.1]; exact hca,
                    by rw [(hb5_flds c).2.2.1, hot.2.2.1]; exact (hest3_le0 x).trans hle⟩
                · have hc1 : (vget st.boxes c).cnt = 1 := by
                    have := (inv.active_cnt c hca).2.1; omega
                  rw [inv.singleton_attr_nil c hca hc1] at hx; cases hx
      have hatt4_ok : ∀ c x, x ∈ (vget boxes4 c).attractors →
          (vget boxes5 (boxOf' x)).cnt = 1 ∧
          2 ≤ (vget boxes5 c).cnt ∧ (vget boxes5 c).active = true ∧
          vget est3 x ≤ dist (p x) (p (vget boxes5 c).rep) := by
        intro c x hx
        change x ∈ (vget sL.2 c).attractors at hx; rw [hsL_eq] at hx
        split_ifs at hx with h1L
        · rcases hsL_mem c x hx with hm3 | ⟨hcand, rfl, h2c, hle⟩
          · exact hatt3_ok c x hm3
          · have hc_act : (vget boxes5 c).active = true := by
              rw [(hb5_flds c).1, gs.act_iff c]
              rcases List.mem_cons.mp hcand with rfl | hcn
              · exact Or.inr (Or.inl rfl)
              · obtain ⟨hca, hcS, _, _⟩ := hnearS_props c hcn
                exact Or.inr (Or.inr ⟨hca, hcS⟩)
            refine ⟨by rw [gs.repL_new, (hb5_flds g.idL).2.1, gs.idL_fields.2.1]; exact h1L,
              by rw [(hb5_flds3 c).2.1]; exact h2c, hc_act, ?_⟩
            rw [(hb5_flds3 c).2.2.1]
            have h1 := hest3_le2 g.repL
            change vget est3 g.repL ≤ vget sL.1 g.repL at h1
            rw [hsL_eq, ite_eq_left h1L] at h1
            exact h1.trans hle
        · exact hatt3_ok c x hx
      intro c x hx
      change x ∈ (vget sR.2 c).attractors at hx; rw [hsR_eq] at hx
      split_ifs at hx with h1R
      · rcases hsR_mem c x hx with hm4 | ⟨hcand, rfl, h2c, hle⟩
        · exact hatt4_ok c x hm4
        · have hc_act : (vget boxes5 c).active = true := by
            rw [(hb5_flds c).1, gs.act_iff c]
            rcases List.mem_cons.mp hcand with rfl | hcn
            · exact Or.inl rfl
            · obtain ⟨hca, hcS, _, _⟩ := hnearS_props c hcn
              exact Or.inr (Or.inr ⟨hca, hcS⟩)
          refine ⟨by rw [gs.repR_new, (hb5_flds g.idR).2.1, gs.idR_fields.2.1]; exact h1R,
            by rw [(hb5_flds3 c).2.1, ← (hb4_flds c).2.1]; exact h2c, hc_act, ?_⟩
          rw [(hb5_flds3 c).2.2.1, ← (hb4_flds c).2.2.1]
          change vget sR.1 g.repR ≤ _; rw [hsR_eq, ite_eq_left h1R]; exact hle
      · exact hatt4_ok c x hx
    -- 7. Active-count preservation
    have hac_eq : activeCount st' = activeCount st + 1 := by
      change (Finset.univ.filter fun b : Fin (2 * n) ↦ (vget st'.boxes b).active = true).card =
        activeCount st + 1
      have hcongr : (Finset.univ.filter fun b : Fin (2 * n) ↦ (vget st'.boxes b).active = true) =
          (Finset.univ.filter fun b : Fin (2 * n) ↦ (vget g.boxes b).active = true) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, st', (hb5_flds b).1]
      rw [hcongr, gs.active_count_eq]
    -- 8. Full `VaidyaInv CS p st' boxOf'`
    have hinv' : VaidyaInv CS p st' boxOf' :=
      { active_pos := by omega
        nextId_eq := by
          dsimp only [st']; rw [hac_eq]; have := inv.nextId_eq; have := inv.active_pos; omega
        active_lt_nextId := fun b hb ↦ by
          dsimp only [st'] at hb ⊢
          rw [(hb5_flds b).1, gs.act_iff b] at hb
          rcases hb with rfl | rfl | ⟨hb_old, _⟩
          · rw [gs.idL_val]; omega
          · rw [gs.idR_val]; omega
          · have := inv.active_lt_nextId b hb_old; omega
        inactive_clean := fun b hb ↦ by
          dsimp only [st'] at hb ⊢
          have hnot_act : ¬ (vget boxes5 b).active = true := by simp [hb]
          have hb_neL : b ≠ g.idL := fun h ↦
            hnot_act (by rw [(hb5_flds b).1, gs.act_iff b]; exact Or.inl h)
          have hb_neR : b ≠ g.idR := fun h ↦
            hnot_act (by rw [(hb5_flds b).1, gs.act_iff b]; exact Or.inr (Or.inl h))
          refine ⟨?_, ?_⟩
          · rw [(hb5_flds b).2.1]
            by_cases hbS : b = bStar
            · rw [hbS, gs.bStar_dead.2.1]
            · rw [(gs.other_fields b hbS hb_neL hb_neR).2.1]
              have hbold : (vget st.boxes b).active = false := by
                cases hba : (vget st.boxes b).active
                · rfl
                · exact absurd (by rw [(hb5_flds b).1, gs.act_iff b]; exact Or.inr (Or.inr ⟨hba,
                  hbS⟩))
                    hnot_act
              exact (inv.inactive_clean b hbold).1
          · cases ha : (vget boxes5 b).attractors with
            | nil => rfl
            | cons x _ => exact absurd (hatt5_mem b x (ha ▸ List.mem_cons_self)).2.2.1 hnot_act
        boxOf_active := fun i ↦ by
          dsimp only [st']
          rw [(hb5_flds _).1, gs.act_iff]
          by_cases hbi : boxOf i = bStar
          · rcases gs.boxOf'_split i hbi with hL | hR
            · exact Or.inl hL
            · exact Or.inr (Or.inl hR)
          · rw [gs.boxOf'_other i hbi]
            exact Or.inr (Or.inr ⟨inv.boxOf_active i, hbi⟩)
        active_cnt := fun b hb ↦ by
          dsimp only [st'] at hb ⊢
          rw [(hb5_flds b).1] at hb
          rw [(hb5_flds b).2.1, (hb5_flds b).2.2.1]
          exact gs.active_cnt b hb
        singleton_near_nil := fun b hb h1 ↦ by
          dsimp only [st'] at hb h1 ⊢
          rw [(hb5_flds b).1] at hb; rw [(hb5_flds b).2.1] at h1
          rw [(hb5_flds b).2.2.2.2.2.2.2.2.2.2.2]
          exact gs.singleton_near_nil b hb h1
        singleton_attr_nil := fun b _ h1 ↦ by
          dsimp only [st'] at h1 ⊢
          cases ha : (vget boxes5 b).attractors with
          | nil => rfl
          | cons x _ => have h2 := (hatt5_mem b x (ha ▸ List.mem_cons_self)).2.1; omega
        dll_spec := fun b hb a ↦ by
          dsimp only [st'] at hb ⊢
          rw [(hb5_flds b).1] at hb
          rw [(hb5_flds b).2.2.2.1, (hb5_flds b).2.2.2.2.1]
          exact gs.dll_spec b hb a
        bbox_mem := fun b hb a ↦ by
          dsimp only [st'] at hb ⊢
          rw [(hb5_flds b).1] at hb
          rw [(hb5_flds b).2.2.2.2.2.1, (hb5_flds b).2.2.2.2.2.2.1,
            (hb5_flds b).2.2.2.2.2.2.2.2.2.1]
          exact gs.bbox_mem b hb a
        bbox_longAxis := fun b hb ↦ by
          dsimp only [st'] at hb ⊢
          rw [(hb5_flds b).1] at hb
          rw [(hb5_flds b).2.2.2.2.2.1, (hb5_flds b).2.2.2.2.2.2.1,
            (hb5_flds b).2.2.2.2.2.2.2.2.2.1, (hb5_flds b).2.2.2.2.2.2.2.2.2.2.1]
          exact gs.bbox_longAxis b hb
        ubox_sub := fun b hb a ↦ by
          dsimp only [st'] at hb ⊢
          rw [(hb5_flds b).1] at hb
          rw [(hb5_flds b).2.2.2.2.2.1, (hb5_flds b).2.2.2.2.2.2.1,
            (hb5_flds b).2.2.2.2.2.2.2.1, (hb5_flds b).2.2.2.2.2.2.2.2.1]
          exact gs.ubox_sub b hb a
        ubox_disj := fun b₁ b₂ h1 h2 hne ↦ by
          dsimp only [st'] at h1 h2 ⊢
          rw [(hb5_flds b₁).1] at h1; rw [(hb5_flds b₂).1] at h2
          rw [(hb5_flds b₁).2.2.2.2.2.2.2.1, (hb5_flds b₁).2.2.2.2.2.2.2.2.1,
            (hb5_flds b₂).2.2.2.2.2.2.2.1, (hb5_flds b₂).2.2.2.2.2.2.2.2.1]
          exact gs.ubox_disj b₁ b₂ h1 h2 hne
        ubox_side := fun b b' hb hb' a ↦ by
          dsimp only [st'] at hb hb' ⊢
          rw [(hb5_flds b).1] at hb; rw [(hb5_flds b').1] at hb'
          rw [(hb5_flds b').2.2.2.2.2.2.2.2.2.1,
            (hb5_flds b).2.2.2.2.2.2.2.1, (hb5_flds b).2.2.2.2.2.2.2.2.1]
          exact gs.ubox_side b b' hb hb' a
        heap_valid := hh3_val
        heap_mem := fun b ↦ by
          dsimp only [st']
          have hmem2 : ∀ c, heap2.mem c ↔
              (c = g.idL ∧ 2 ≤ g.cntL) ∨ (c ≠ g.idL ∧ heap1.mem c) := fun c ↦ by
            rw [hh2_eq]
            by_cases h2L : 2 ≤ g.cntL
            · rw [ite_eq_left h2L]
              by_cases hcL : c = g.idL
              · subst hcL; exact ⟨fun _ ↦ Or.inl ⟨rfl, h2L⟩, fun _ ↦ hh2_memL_i⟩
              · exact ⟨fun hm ↦ Or.inr ⟨hcL, (hh2_mem_ne_i c hcL).mp hm⟩,
                  fun h ↦ (hh2_mem_ne_i c hcL).mpr (h.elim (fun h1 ↦ absurd h1.1 hcL) And.right)⟩
            · rw [ite_eq_right h2L]
              by_cases hcL : c = g.idL
              · subst hcL
                have hnot : ¬ heap1.mem g.idL := by
                  rw [hh1_mem_ne g.idL gs.bStar_ne_L.symm, inv.heap_mem g.idL]
                  simp [gs.idL_inact]
                simp [h2L, hnot]
              · simp [hcL]
          have hmem3 : heap3.mem b ↔
              (b = g.idR ∧ 2 ≤ g.cntR) ∨ (b ≠ g.idR ∧ heap2.mem b) := by
            rw [hh3_eq]
            by_cases h2R : 2 ≤ g.cntR
            · rw [ite_eq_left h2R]
              by_cases hbR : b = g.idR
              · subst hbR; exact ⟨fun _ ↦ Or.inl ⟨rfl, h2R⟩, fun _ ↦ hh3_memR_i⟩
              · exact ⟨fun hm ↦ Or.inr ⟨hbR, (hh3_mem_ne_i b hbR).mp hm⟩,
                  fun h ↦ (hh3_mem_ne_i b hbR).mpr (h.elim (fun h1 ↦ absurd h1.1 hbR) And.right)⟩
            · rw [ite_eq_right h2R]
              by_cases hbR : b = g.idR
              · subst hbR
                have hnot : ¬ heap2.mem g.idR := by
                  rw [hmem2 g.idR]
                  have hnot1 : ¬ heap1.mem g.idR := by
                    rw [hh1_mem_ne g.idR gs.bStar_ne_R.symm, inv.heap_mem g.idR]
                    simp [gs.idR_inact]
                  simp [gs.idLR_ne.symm, hnot1]
                simp [h2R, hnot]
              · simp [hbR]
          rw [hmem3, hmem2 b, (hb5_flds b).1, (hb5_flds b).2.1]
          by_cases hbR : b = g.idR
          · subst hbR; simp [gs.idR_fields.1, gs.idR_fields.2.1]
          · by_cases hbL : b = g.idL
            · subst hbL; simp [hbR, gs.idL_fields.1, gs.idL_fields.2.1]
            · by_cases hbS : b = bStar
              · subst hbS; simp [hbR, hbL, hbS_not_h1, gs.bStar_dead.1]
              · have hot := gs.other_fields b hbS hbL hbR
                rw [hot.1, hot.2.1]
                constructor
                · rintro (⟨h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, hm1⟩⟩)
                  · exact absurd h hbR
                  · exact absurd h hbL
                  · exact (inv.heap_mem b).mp ((hh1_mem_ne b hbS).mp hm1)
                · intro h
                  exact Or.inr ⟨hbR, Or.inr ⟨hbL, (hh1_mem_ne b hbS).mpr ((inv.heap_mem b).mpr h)⟩⟩
        heap_key := fun b hm ↦ by
          dsimp only [st'] at hm ⊢
          by_cases hbR : b = g.idR
          · subst hbR
            have h2R : 2 ≤ g.cntR := by
              by_contra hnot
              rw [hh3_eq, ite_eq_right hnot, hh2_eq] at hm
              have hnot1 : ¬ heap1.mem g.idR := by
                rw [hh1_mem_ne g.idR gs.bStar_ne_R.symm, inv.heap_mem g.idR]; simp [gs.idR_inact]
              split_ifs at hm
              · exact hnot1 ((hh2_mem_ne_i g.idR gs.idLR_ne.symm).mp hm)
              · exact hnot1 hm
            rw [(hb5_flds g.idR).2.2.2.2.2.2.2.2.2.1, gs.idR_fields.2.2.2.1, hh3_eq,
              ite_eq_left h2R, hh3_keyR_i]; ring
          · have hk3 : vget heap3.key b = vget heap2.key b := by
              rw [hh3_eq]; split_ifs
              · exact hh3_key_ne_i b hbR
              · rfl
            have hm2 : heap2.mem b := by
              rw [hh3_eq] at hm; split_ifs at hm
              · exact (hh3_mem_ne_i b hbR).mp hm
              · exact hm
            rw [hk3]
            by_cases hbL : b = g.idL
            · subst hbL
              have h2L : 2 ≤ g.cntL := by
                by_contra hnot
                rw [hh2_eq, ite_eq_right hnot, hh1_mem_ne g.idL gs.bStar_ne_L.symm,
                  inv.heap_mem g.idL] at hm2
                simp [gs.idL_inact] at hm2
              rw [(hb5_flds g.idL).2.2.2.2.2.2.2.2.2.1, gs.idL_fields.2.2.2.1, hh2_eq,
                ite_eq_left h2L, hh2_keyL_i]; ring
            · have hk2 : vget heap2.key b = vget heap1.key b := by
                rw [hh2_eq]; split_ifs
                · exact hh2_key_ne_i b hbL
                · rfl
              have hm1 : heap1.mem b := by
                rw [hh2_eq] at hm2; split_ifs at hm2
                · exact (hh2_mem_ne_i b hbL).mp hm2
                · exact hm2
              have hbS : b ≠ bStar := fun h ↦ hbS_not_h1 (h ▸ hm1)
              have hm0 : st.heap.mem b := (hh1_mem_ne b hbS).mp hm1
              rw [hk2, hh1_key_eq, inv.heap_key b hm0, (hb5_flds b).2.2.2.2.2.2.2.2.2.1,
                (gs.other_fields b hbS hbL hbR).2.2.2.2.2.2.2.2.2.1]
        near_nd := fun b hb h2 ↦ by
          dsimp only [st'] at hb h2 ⊢
          rw [(hb5_flds b).1] at hb; rw [(hb5_flds b).2.1] at h2
          rw [(hb5_flds b).2.2.2.2.2.2.2.2.2.2.2]
          exact gs.near_nd b hb h2
        near_iff := fun b hb h2 c ↦ by
          dsimp only [st'] at hb h2 ⊢
          rw [(hb5_flds b).1] at hb; rw [(hb5_flds b).2.1] at h2
          rw [(hb5_flds b).2.2.2.2.2.2.2.2.2.2.2, (hb5_flds c).1,
            (hb5_flds b).2.2.2.2.2.1, (hb5_flds b).2.2.2.2.2.2.1,
            (hb5_flds c).2.2.2.2.2.1, (hb5_flds c).2.2.2.2.2.2.1,
            (hb5_flds b).2.2.2.2.2.2.2.2.2.1]
          exact gs.near_iff b hb h2 c
        est_ex := fun i ↦ by
          dsimp only [st']
          have hex1 : ∀ x, ∃ k : Fin n, k ≠ x ∧ dist (p x) (p k) = vget est1 x := fun x ↦ by
            by_cases hxm : x ∈ bxS.attractors
            · have hx_neL : g.repL ≠ x := fun h ↦ by
                have h1 := (inv.attr_mem bStar hbS_act hbS_2 x hxm).1
                rw [← h, gs.repL_old] at h1; omega
              have hx_neR : g.repR ≠ x := fun h ↦ by
                have h1 := (inv.attr_mem bStar hbS_act hbS_2 x hxm).1
                rw [← h, gs.repR_old] at h1; omega
              rcases hpa_val x hxm with h0 | hL | hR
              · rw [h0]; exact inv.est_ex x
              · exact ⟨g.repL, hx_neL, hL.symm⟩
              · exact ⟨g.repR, hx_neR, hR.symm⟩
            · rw [hpa_ot x hxm]; exact inv.est_ex x
          have hex2 : ∀ x, ∃ k : Fin n, k ≠ x ∧ dist (p x) (p k) = vget est2 x := fun x ↦ by
            change ∃ k, k ≠ x ∧ dist (p x) (p k) = vget sL.1 x
            rw [hsL_eq]; split_ifs
            · by_cases hx : x = g.repL
              · subst hx
                rcases hsL_val with h1 | ⟨c, hc, heq⟩
                · rw [h1]; exact hex1 g.repL
                · refine ⟨(vget boxes3 c).rep, ?_, heq.symm⟩
                  intro hrep_eq
                  rw [(hb3_flds c).2.2.1] at hrep_eq
                  rcases List.mem_cons.mp hc with rfl | hcn
                  · rw [gs.idR_fields.2.2.1] at hrep_eq; exact gs.repLR_ne hrep_eq.symm
                  · obtain ⟨hca, hcS, hcL, hcR⟩ := hnearS_props c hcn
                    rw [(gs.other_fields c hcS hcL hcR).2.2.1] at hrep_eq
                    have hbc := (inv.active_cnt c hca).2.2
                    rw [hrep_eq, gs.repL_old] at hbc
                    exact hcS hbc.symm
              · rw [hsL_ot x hx]; exact hex1 x
            · exact hex1 x
          change ∃ k, k ≠ i ∧ dist (p i) (p k) = vget sR.1 i
          rw [hsR_eq]; split_ifs
          · by_cases hx : i = g.repR
            · subst hx
              rcases hsR_val with h2 | ⟨c, hc, heq⟩
              · rw [h2]; exact hex2 g.repR
              · refine ⟨(vget boxes4 c).rep, ?_, heq.symm⟩
                intro hrep_eq
                rw [(hb4_flds c).2.2.1, (hb3_flds c).2.2.1] at hrep_eq
                rcases List.mem_cons.mp hc with rfl | hcn
                · rw [gs.idL_fields.2.2.1] at hrep_eq; exact gs.repLR_ne hrep_eq
                · obtain ⟨hca, hcS, hcL, hcR⟩ := hnearS_props c hcn
                  rw [(gs.other_fields c hcS hcL hcR).2.2.1] at hrep_eq
                  have hbc := (inv.active_cnt c hca).2.2
                  rw [hrep_eq, gs.repR_old] at hbc
                  exact hcS hbc.symm
            · rw [hsR_ot i hx]; exact hex2 i
          · exact hex2 i
        est_sing := fun i j hi1 hji ↦ by
          dsimp only [st'] at hi1 ⊢
          have hj_gact : (vget g.boxes (boxOf' j)).active = true := by
            rw [gs.act_iff]
            by_cases hbj : boxOf j = bStar
            · rcases gs.boxOf'_split j hbj with hL | hR
              · exact Or.inl hL
              · exact Or.inr (Or.inl hR)
            · rw [gs.boxOf'_other j hbj]; exact Or.inr (Or.inr ⟨inv.boxOf_active j, hbj⟩)
          have htri_box : ∀ (c : Fin (2 * n)) (e : ℝ),
              boxOf' j = c → (vget g.boxes c).active = true →
              e < dist (p i) (p (vget g.boxes c).rep) - muR * (vget g.boxes c).dmax →
              e ≤ dist (p i) (p j) := by
            intro c e hjc hc_act hlt
            have hdm_nn : 0 ≤ (vget g.boxes c).dmax := by
              have hax := gs.bbox_longAxis c hc_act
              have hm := (gs.bbox_mem c hc_act (vget g.boxes c).longAxis).1 _
                (gs.active_cnt c hc_act).2.2
              linarith
            have hdist_rep : dist (p j) (p (vget g.boxes c).rep) ≤ muR * (vget g.boxes c).dmax :=
              dist_le_MU_mul_dmax CS hdm_nn
                (fun a ↦ (gs.bbox_mem c hc_act a).2.2.2)
                (fun a ↦ (gs.bbox_mem c hc_act a).1 j hjc)
                (fun a ↦ (gs.bbox_mem c hc_act a).1 _ (gs.active_cnt c hc_act).2.2)
            have htri : dist (p i) (p (vget g.boxes c).rep) ≤
                dist (p i) (p j) + dist (p j) (p (vget g.boxes c).rep) := dist_triangle _ _ _
            linarith
          have hrep_of_one : ∀ c, (vget g.boxes c).active = true → (vget g.boxes c).cnt = 1 →
              ∀ x, boxOf' x = c → x = (vget g.boxes c).rep := by
            intro c hc hc1 x hxc
            have hcard : (boxPts boxOf' c).card = 1 := by
              have := (gs.active_cnt c hc).1; omega
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
            have hm1 : x ∈ boxPts boxOf' c := mem_boxPts.mpr hxc
            have hm2 : (vget g.boxes c).rep ∈ boxPts boxOf' c :=
              mem_boxPts.mpr (gs.active_cnt c hc).2.2
            rw [hy, Finset.mem_singleton] at hm1 hm2
            exact hm1.trans hm2.symm
          -- Case split: new singleton `idL`, new singleton `idR`, or old singleton
          by_cases hiL : boxOf' i = g.idL
          · rw [hiL, (hb5_flds g.idL).2.1, gs.idL_fields.2.1] at hi1
            have hi_eq : i = g.repL := by
              have h := hrep_of_one g.idL gs.idL_fields.1
                (by rw [gs.idL_fields.2.1]; exact hi1) i hiL
              rwa [gs.idL_fields.2.2.1] at h
            subst hi_eq
            have hj_neL : boxOf' j ≠ g.idL := fun h ↦
              hji ((hrep_of_one g.idL gs.idL_fields.1
                (by rw [gs.idL_fields.2.1]; exact hi1) j h).trans gs.idL_fields.2.2.1)
            by_cases hcand : boxOf' j ∈ g.idR :: bxS.near
            · obtain ⟨hle_rep, hbranch⟩ := hsL_cand (boxOf' j) hcand
              have he3_le : vget est3 g.repL ≤
                  vget ((processNewSingletonM distM muR g.repL (g.idR :: bxS.near) est1 boxes3).eval
                    (RealOp.honest inp)).1 g.repL := by
                have h1 := hest3_le2 g.repL
                change vget est3 g.repL ≤ vget sL.1 g.repL at h1
                rwa [hsL_eq, ite_eq_left hi1] at h1
              by_cases hj2 : 2 ≤ (vget boxes5 (boxOf' j)).cnt
              · have hj2_3 : 2 ≤ (vget boxes3 (boxOf' j)).cnt := by
                  rw [← (hb5_flds3 (boxOf' j)).2.1]; exact hj2
                rcases hbranch hj2_3 with hlt | hmem
                · left
                  refine htri_box (boxOf' j) (vget est3 g.repL) rfl hj_gact ?_
                  rw [(hb3_flds (boxOf' j)).2.2.1, (hb3_flds (boxOf' j)).2.2.2.2.2.2.2.2.2.1] at hlt
                  linarith
                · right
                  refine ⟨hj2, hatt_mono45 (boxOf' j) g.repL ?_⟩
                  change g.repL ∈ (vget sL.2 (boxOf' j)).attractors
                  rw [hsL_eq, ite_eq_left hi1]; exact hmem
              · left
                have hj1 : (vget g.boxes (boxOf' j)).cnt = 1 := by
                  rw [(hb5_flds (boxOf' j)).2.1] at hj2
                  have := (gs.active_cnt (boxOf' j) hj_gact).2.1; omega
                have hj_rep := hrep_of_one (boxOf' j) hj_gact hj1 j rfl
                rw [hj_rep, ← (hb3_flds (boxOf' j)).2.2.1]
                exact he3_le.trans hle_rep
            · left
              have hj_old_act : (vget st.boxes (boxOf' j)).active = true ∧ boxOf' j ≠ bStar := by
                rcases (gs.act_iff (boxOf' j)).mp hj_gact with hL | hR | h
                · exact absurd hL hj_neL
                · exact absurd (hR ▸ List.mem_cons_self) hcand
                · exact h
              have hj_not_near : boxOf' j ∉ bxS.near := fun h ↦ hcand (List.mem_cons_of_mem _ h)
              have hj_box_eq : boxOf j = boxOf' j :=
                (gs.boxOf'_eq_other j (boxOf' j) hj_old_act.2 (hidL_ne_act _ hj_old_act.1)
                  (hidR_ne_act _ hj_old_act.1)).mp rfl
              have hfar : tR * bxS.dmax < boxesDistInf (vget bxS.lo) (vget bxS.hi)
                  (vget (vget st.boxes (boxOf' j)).lo) (vget (vget st.boxes (boxOf' j)).hi) := by
                by_contra hle; push Not at hle
                exact hj_not_near ((inv.near_iff bStar hbS_act hbS_2 (boxOf' j)).mpr
                  ⟨hj_old_act.1, hj_old_act.2, hle⟩)
              have hdist_far : boxesDistInf (vget bxS.lo) (vget bxS.hi)
                  (vget (vget st.boxes (boxOf' j)).lo) (vget (vget st.boxes (boxOf' j)).hi) ≤
                  (CS.ML : ℝ) * dist (p g.repL) (p j) :=
                boxesDistInf_le_ML_mul_dist CS
                  (fun a ↦ (inv.bbox_mem bStar hbS_act a).1 g.repL gs.repL_old)
                  (fun a ↦ (inv.bbox_mem (boxOf' j) hj_old_act.1 a).1 j hj_box_eq)
              have hdist_sib : dist (p g.repL) (p g.repR) ≤ muR * bxS.dmax :=
                dist_le_MU_mul_dmax CS hW_pos.le
                  (fun a ↦ (inv.bbox_mem bStar hbS_act a).2.2.2)
                  (fun a ↦ (inv.bbox_mem bStar hbS_act a).1 g.repL gs.repL_old)
                  (fun a ↦ (inv.bbox_mem bStar hbS_act a).1 g.repR gs.repR_old)
              have he3_sib : vget est3 g.repL ≤ dist (p g.repL) (p g.repR) := by
                have h1 := (hsL_cand g.idR List.mem_cons_self).1
                rw [(hb3_flds g.idR).2.2.1, gs.idR_fields.2.2.1] at h1
                have h2 := hest3_le2 g.repL
                change vget est3 g.repL ≤ vget sL.1 g.repL at h2
                rw [hsL_eq, ite_eq_left hi1] at h2
                exact h2.trans h1
              have hML_pos : (0 : ℝ) < (CS.ML : ℝ) := by
                exact_mod_cast (by have := CS.hML; omega : 0 < CS.ML)
              have h2mu_lt : 2 * muR * bxS.dmax < dist (p g.repL) (p j) := by
                have hrew : tR * bxS.dmax = (CS.ML : ℝ) * (2 * muR * bxS.dmax) := by
                  dsimp only [tR, muR]; ring
                nlinarith
              have hmu_nn : 0 ≤ muR * bxS.dmax := mul_nonneg (Nat.cast_nonneg _) hW_pos.le
              linarith
          · by_cases hiR : boxOf' i = g.idR
            · rw [hiR, (hb5_flds g.idR).2.1, gs.idR_fields.2.1] at hi1
              have hi_eq : i = g.repR := by
                have h := hrep_of_one g.idR gs.idR_fields.1
                  (by rw [gs.idR_fields.2.1]; exact hi1) i hiR
                rwa [gs.idR_fields.2.2.1] at h
              subst hi_eq
              have hj_neR : boxOf' j ≠ g.idR := fun h ↦
                hji ((hrep_of_one g.idR gs.idR_fields.1 (by rw [gs.idR_fields.2.1]; exact hi1) j
                  h).trans gs.idR_fields.2.2.1)
              by_cases hcand : boxOf' j ∈ g.idL :: bxS.near
              · obtain ⟨hle_rep, hbranch⟩ := hsR_cand (boxOf' j) hcand
                have he3_eq : vget est3 g.repR =
                    vget ((processNewSingletonM distM muR g.repR (g.idL :: bxS.near) est2
                      boxes4).eval (RealOp.honest inp)).1 g.repR := by
                  change vget sR.1 g.repR = _; rw [hsR_eq, ite_eq_left hi1]
                by_cases hj2 : 2 ≤ (vget boxes5 (boxOf' j)).cnt
                · have hj2_4 : 2 ≤ (vget boxes4 (boxOf' j)).cnt := by
                    rw [(hb4_flds (boxOf' j)).2.1, ← (hb5_flds3 (boxOf' j)).2.1]; exact hj2
                  rcases hbranch hj2_4 with hlt | hmem
                  · left
                    refine htri_box (boxOf' j) (vget est3 g.repR) rfl hj_gact ?_
                    rw [(hb4_flds (boxOf' j)).2.2.1, (hb3_flds (boxOf' j)).2.2.1,
                      (hb4_flds (boxOf' j)).2.2.2.2.2.2.2.2.2.1,
                      (hb3_flds (boxOf' j)).2.2.2.2.2.2.2.2.2.1] at hlt
                    rw [he3_eq]; exact hlt
                  · right
                    refine ⟨hj2, ?_⟩
                    change g.repR ∈ (vget sR.2 (boxOf' j)).attractors
                    rw [hsR_eq, ite_eq_left hi1]; exact hmem
                · left
                  have hj1 : (vget g.boxes (boxOf' j)).cnt = 1 := by
                    rw [(hb5_flds (boxOf' j)).2.1] at hj2
                    have := (gs.active_cnt (boxOf' j) hj_gact).2.1; omega
                  have hj_rep := hrep_of_one (boxOf' j) hj_gact hj1 j rfl
                  rw [hj_rep, ← (hb3_flds (boxOf' j)).2.2.1, ← (hb4_flds (boxOf' j)).2.2.1, he3_eq]
                  exact hle_rep
              · left
                have hj_old_act : (vget st.boxes (boxOf' j)).active = true ∧ boxOf' j ≠ bStar := by
                  rcases (gs.act_iff (boxOf' j)).mp hj_gact with hL | hR | h
                  · exact absurd (hL ▸ List.mem_cons_self) hcand
                  · exact absurd hR hj_neR
                  · exact h
                have hj_not_near : boxOf' j ∉ bxS.near := fun h ↦ hcand (List.mem_cons_of_mem _ h)
                have hj_box_eq : boxOf j = boxOf' j :=
                  (gs.boxOf'_eq_other j (boxOf' j) hj_old_act.2 (hidL_ne_act _ hj_old_act.1)
                    (hidR_ne_act _ hj_old_act.1)).mp rfl
                have hfar : tR * bxS.dmax < boxesDistInf (vget bxS.lo) (vget bxS.hi)
                    (vget (vget st.boxes (boxOf' j)).lo) (vget (vget st.boxes (boxOf' j)).hi) := by
                  by_contra hle; push Not at hle
                  exact hj_not_near ((inv.near_iff bStar hbS_act hbS_2 (boxOf' j)).mpr
                    ⟨hj_old_act.1, hj_old_act.2, hle⟩)
                have hdist_far : boxesDistInf (vget bxS.lo) (vget bxS.hi)
                    (vget (vget st.boxes (boxOf' j)).lo) (vget (vget st.boxes (boxOf' j)).hi) ≤
                    (CS.ML : ℝ) * dist (p g.repR) (p j) :=
                  boxesDistInf_le_ML_mul_dist CS
                    (fun a ↦ (inv.bbox_mem bStar hbS_act a).1 g.repR gs.repR_old)
                    (fun a ↦ (inv.bbox_mem (boxOf' j) hj_old_act.1 a).1 j hj_box_eq)
                have hdist_sib : dist (p g.repR) (p g.repL) ≤ muR * bxS.dmax :=
                  dist_le_MU_mul_dmax CS hW_pos.le
                    (fun a ↦ (inv.bbox_mem bStar hbS_act a).2.2.2)
                    (fun a ↦ (inv.bbox_mem bStar hbS_act a).1 g.repR gs.repR_old)
                    (fun a ↦ (inv.bbox_mem bStar hbS_act a).1 g.repL gs.repL_old)
                have he3_sib : vget est3 g.repR ≤ dist (p g.repR) (p g.repL) := by
                  have h1 := (hsR_cand g.idL List.mem_cons_self).1
                  rw [(hb4_flds g.idL).2.2.1, (hb3_flds g.idL).2.2.1, gs.idL_fields.2.2.1] at h1
                  change vget sR.1 g.repR ≤ _; rw [hsR_eq, ite_eq_left hi1]; exact h1
                have hML_pos : (0 : ℝ) < (CS.ML : ℝ) := by
                  exact_mod_cast (by have := CS.hML; omega : 0 < CS.ML)
                have h2mu_lt : 2 * muR * bxS.dmax < dist (p g.repR) (p j) := by
                  have hrew : tR * bxS.dmax = (CS.ML : ℝ) * (2 * muR * bxS.dmax) := by
                    dsimp only [tR, muR]; ring
                  nlinarith
                have hmu_nn : 0 ≤ muR * bxS.dmax := mul_nonneg (Nat.cast_nonneg _) hW_pos.le
                linarith
            · -- Old singleton `i` (`boxOf i ≠ bStar`)
              have hi_old_neS : boxOf i ≠ bStar := fun h ↦ by
                rcases gs.boxOf'_split i h with hL | hR
                · exact hiL hL
                · exact hiR hR
              have hi_cnt1_old : (vget st.boxes (boxOf i)).cnt = 1 := by
                rw [gs.boxOf'_other i hi_old_neS, (hb5_flds (boxOf i)).2.1,
                  (gs.other_fields (boxOf i) hi_old_neS (hidL_ne_act _ (inv.boxOf_active i))
                    (hidR_ne_act _ (inv.boxOf_active i))).2.1] at hi1
                exact hi1
              rcases inv.est_sing i j hi_cnt1_old hji with hle0 | ⟨hj2_old, hi_att_old⟩
              · exact Or.inl ((hest3_le0 i).trans hle0)
              · by_cases hbj : boxOf j = bStar
                · rw [hbj] at hi_att_old
                  rcases hpa_spec i hi_att_old with hpruned | ⟨hleL, hleR, hbrL, hbrR⟩
                  · left
                    have hdist_jS : dist (p j) (p bxS.rep) ≤ muR * bxS.dmax :=
                      dist_le_MU_mul_dmax CS hW_pos.le
                        (fun a ↦ (inv.bbox_mem bStar hbS_act a).2.2.2)
                        (fun a ↦ (inv.bbox_mem bStar hbS_act a).1 j hbj)
                        (fun a ↦ (inv.bbox_mem bStar hbS_act a).1 _
                          (inv.active_cnt bStar hbS_act).2.2)
                    have htri : dist (p i) (p bxS.rep) ≤
                        dist (p i) (p j) + dist (p j) (p bxS.rep) := dist_triangle _ _ _
                    have he3 := hest3_le1 i
                    linarith
                  · rcases gs.boxOf'_split j hbj with hjL | hjR
                    · rw [hjL]
                      by_cases h2L : 2 ≤ g.cntL
                      · rcases hbrL h2L with hlt | hmem
                        · left
                          refine htri_box g.idL (vget est3 i) hjL gs.idL_fields.1 ?_
                          rw [gs.idL_fields.2.2.1, gs.idL_fields.2.2.2.1]
                          have he3 := hest3_le1 i; linarith
                        · right
                          refine ⟨by rw [(hb5_flds g.idL).2.1, gs.idL_fields.2.1]; exact h2L,
                            hatt_mono45 g.idL i (hatt_mono34 g.idL i (by rw [hb3_L]; exact hmem))⟩
                      · left
                        have h1L : g.cntL = 1 := by have := gs.cntL_pos; omega
                        have hj_rep : j = g.repL := by
                          have h := hrep_of_one g.idL gs.idL_fields.1
                            (by rw [gs.idL_fields.2.1]; exact h1L) j hjL
                          rwa [gs.idL_fields.2.2.1] at h
                        rw [hj_rep]; exact (hest3_le1 i).trans hleL
                    · rw [hjR]
                      by_cases h2R : 2 ≤ g.cntR
                      · rcases hbrR h2R with hlt | hmem
                        · left
                          refine htri_box g.idR (vget est3 i) hjR gs.idR_fields.1 ?_
                          rw [gs.idR_fields.2.2.1, gs.idR_fields.2.2.2.1]
                          have he3 := hest3_le1 i; linarith
                        · right
                          refine ⟨by rw [(hb5_flds g.idR).2.1, gs.idR_fields.2.1]; exact h2R,
                            hatt_mono45 g.idR i (hatt_mono34 g.idR i (by rw [hb3_R]; exact hmem))⟩
                      · left
                        have h1R : g.cntR = 1 := by have := gs.cntR_pos; omega
                        have hj_rep : j = g.repR := by
                          have h := hrep_of_one g.idR gs.idR_fields.1
                            (by rw [gs.idR_fields.2.1]; exact h1R) j hjR
                          rwa [gs.idR_fields.2.2.1] at h
                        rw [hj_rep]; exact (hest3_le1 i).trans hleR
                · have hjL := hidL_ne_act (boxOf j) (inv.boxOf_active j)
                  have hjR := hidR_ne_act (boxOf j) (inv.boxOf_active j)
                  right
                  rw [gs.boxOf'_other j hbj]
                  refine ⟨by rw [(hb5_flds (boxOf j)).2.1,
                      (gs.other_fields (boxOf j) hbj hjL hjR).2.1]; exact hj2_old,
                    hatt_mono45 (boxOf j) i (hatt_mono34 (boxOf j) i ?_)⟩
                  rw [hb3_ot (boxOf j) hjL hjR,
                    (gs.other_fields (boxOf j) hbj hjL hjR).2.2.2.2.2.2.2.2.2.2.2]
                  exact hi_att_old
        attr_nd := fun b hb h2 ↦ by
          dsimp only [st'] at hb h2 ⊢
          have hnd3 : ∀ c, (vget boxes3 c).active = true → 2 ≤ (vget boxes3 c).cnt →
              (vget boxes3 c).attractors.Nodup := by
            intro c hc hc2
            by_cases hcL : c = g.idL
            · subst hcL; rw [hb3_L]; exact hpa_ndL
            · by_cases hcR : c = g.idR
              · subst hcR; rw [hb3_R]; exact hpa_ndR
              · rw [hb3_ot c hcL hcR] at hc hc2 ⊢
                by_cases hcS : c = bStar
                · rw [hcS, gs.bStar_dead.1] at hc; cases hc
                · have hot := gs.other_fields c hcS hcL hcR
                  rw [hot.1] at hc; rw [hot.2.1] at hc2
                  rw [hot.2.2.2.2.2.2.2.2.2.2.2]
                  exact inv.attr_nd c hc hc2
          have hnd4 : (vget boxes4 b).attractors.Nodup := by
            have h3 := hnd3 b (by rw [← (hb5_flds3 b).1]; exact hb)
              (by rw [← (hb5_flds3 b).2.1]; exact h2)
            change (vget sL.2 b).attractors.Nodup; rw [hsL_eq]; split_ifs
            · by_cases hbm : b ∈ g.idR :: bxS.near
              · exact hsL_nd b hbm h3
              · rw [hsL_bot b hbm]; exact h3
            · exact h3
          change (vget sR.2 b).attractors.Nodup; rw [hsR_eq]; split_ifs
          · by_cases hbm : b ∈ g.idL :: bxS.near
            · exact hsR_nd b hbm hnd4
            · rw [hsR_bot b hbm]; exact hnd4
          · exact hnd4
        attr_mem := fun b _ _ i hi ↦ by
          dsimp only [st'] at hi ⊢
          have h := hatt5_mem b i hi
          exact ⟨h.1, h.2.2.2⟩ }
    -- 9. Potential drop (`boxPot`, `attrSum`) and single-step amortized query inequality
    have hpot_drop : boxPot st' + (g.m : ℝ) * Real.log 2 ≤ boxPot st := by
      rw [boxPot_eq, boxPot_eq]
      have hcongr : (∑ b : Fin (2 * n), splitPot (vget st'.boxes b).cnt) =
          ∑ b : Fin (2 * n), splitPot (vget g.boxes b).cnt :=
        Finset.sum_congr rfl fun b _ ↦ by dsimp only [st']; rw [(hb5_flds b).2.1]
      rw [hcongr]
      exact gs.pot_drop
    have hattr_bd : attrSum st' + bxS.attractors.length ≤
        attrSum st + 2 * survList.length + 2 * (bxS.near.length + 1) := by
      have hsum3 : (∑ c : Fin (2 * n), (vget boxes3 c).attractors.length) =
          (∑ c : Fin (2 * n), (vget g.boxes c).attractors.length) + attL.length + attR.length := by
        have h3 := sum_replace_three
          (fun c : Fin (2 * n) ↦ (vget boxes3 c).attractors.length)
          (fun c : Fin (2 * n) ↦ (vget g.boxes c).attractors.length)
          bStar g.idL g.idR gs.bStar_ne_L gs.bStar_ne_R gs.idLR_ne
          (fun c _ hcL hcR ↦ by rw [hb3_ot c hcL hcR])
        rw [hb3_ot bStar gs.bStar_ne_L gs.bStar_ne_R, hb3_L, hb3_R,
          gs.idL_fields.2.2.2.2, gs.idR_fields.2.2.2.2] at h3
        simp only [List.length_nil, add_zero] at h3
        omega
      have hsum4 : (∑ c : Fin (2 * n), (vget boxes4 c).attractors.length) ≤
          (∑ c : Fin (2 * n), (vget boxes3 c).attractors.length) + (bxS.near.length + 1) := by
        dsimp only [boxes4]; rw [hsL_eq]; split_ifs
        · simpa [List.length_cons] using hsL_sum
        · simp
      have hsum5 : attrSum st' ≤
          (∑ c : Fin (2 * n), (vget boxes4 c).attractors.length) + (bxS.near.length + 1) := by
        rw [attrSum_eq]; dsimp only [st', boxes5]; rw [hsR_eq]; split_ifs
        · simpa [List.length_cons] using hsR_sum
        · simp
      have hgs_att : (∑ b : Fin (2 * n), (vget g.boxes b).attractors.length) +
          bxS.attractors.length = attrSum st := gs.attr_sum_eq
      simp only [List.length_nil, zero_add] at hpa_lenL hpa_lenR
      omega
    have hcost_raw : (vaidyaStepM hn hd tR muR 0 coordM distM st).countQueries (RealOp.honest inp) ≤
        g.m * (2 * Bc + 3 + d * (Bc + 4 + 2 * Nat.clog 2 n)) +
        bxS.attractors.length * (Bd + 4) +
        vaidyaNearCap d CS.ML CS.MU * (vaidyaNearCap d CS.ML CS.MU + 12 * d + 6) +
        2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (6 * d + 4)) +
        vaidyaSurvCap d CS.ML CS.MU * (2 * Bd + 8) +
        2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (Bd + 5)) +
        2 * (d * (2 * Bc + 3) + (2 * Bc + 2)) +
        d + 2 * Bc + 22 + 9 * Nat.clog 2 (2 * n + 1) := by
      have hc_sL : (optNewSingletonM g.cntL distM muR g.repL (g.idR :: bxS.near) est1
          boxes3).countQueries (RealOp.honest inp) ≤ (bxS.near.length + 1) * (Bd + 5) := by
        unfold optNewSingletonM; split_ifs
        · simpa [List.length_cons] using hsL_c
        · simp
      have hc_sR : (optNewSingletonM g.cntR distM muR g.repR (g.idL :: bxS.near) est2
          boxes4).countQueries (RealOp.honest inp) ≤ (bxS.near.length + 1) * (Bd + 5) := by
        unfold optNewSingletonM; split_ifs
        · simpa [List.length_cons] using hsR_c
        · simp
      have hc_h2 : (optUpsertBoxM (Q := Q) g.cntL (0 : ℝ) g.dmaxL g.idL heap1).countQueries
          (RealOp.honest inp) ≤ 3 * Nat.clog 2 (2 * n + 1) + 6 := by
        unfold optUpsertBoxM; split_ifs
        · rw [FreeM.countQueries_bind, cost_rSub, eval_rSub]; omega
        · simp
      have hc_h3 : (optUpsertBoxM (Q := Q) g.cntR (0 : ℝ) g.dmaxR g.idR heap2).countQueries
          (RealOp.honest inp) ≤ 3 * Nat.clog 2 (2 * n + 1) + 6 := by
        unfold optUpsertBoxM; split_ifs
        · rw [FreeM.countQueries_bind, cost_rSub, eval_rSub]; omega
        · simp
      have hns_c' : (bxS.near.length + 1) * (Bd + 5) ≤
          (vaidyaNearCap d CS.ML CS.MU + 1) * (Bd + 5) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hnearS_len 1)
      have hsurv_c' : survList.length * (2 * Bd + 8) ≤
          vaidyaSurvCap d CS.ML CS.MU * (2 * Bd + 8) :=
        Nat.mul_le_mul_right _ hsurv_len
      unfold vaidyaStepM
      rw [FreeM.countQueries_bind, hex_ev]; dsimp -zetaDelta only
      rw [hmTop]; dsimp -zetaDelta only
      rw [dite_eq_left hnext]
      rw [FreeM.countQueries_bind, hg_ev, FreeM.countQueries_bind, hpa_ev,
        FreeM.countQueries_bind, hsL_ev, FreeM.countQueries_bind, hsR_ev,
        FreeM.countQueries_bind, hh2_ev, FreeM.countQueries_bind, hh3_ev,
        FreeM.countQueries_pure]
      have hg_cost' :
          (vaidyaSplitGeomM hn hd tR coordM st bStar hnext).countQueries (RealOp.honest inp) ≤ _ :=
        hg_cost
      have htotal :
          (IdxMinHeap.extractMinM (Q := Q) st.heap).countQueries (RealOp.honest inp) +
          ((vaidyaSplitGeomM hn hd tR coordM st bStar hnext).countQueries (RealOp.honest inp) +
          ((processAttractorsAuxM distM muR bxS.rep bxS.dmax g.cntL g.repL g.dmaxL
            g.cntR g.repR g.dmaxR bxS.attractors st.est [] []).countQueries (RealOp.honest inp) +
          ((optNewSingletonM g.cntL distM muR g.repL (g.idR :: bxS.near) est1 boxes3).countQueries
            (RealOp.honest inp) +
          ((optNewSingletonM g.cntR distM muR g.repR (g.idL :: bxS.near) est2 boxes4).countQueries
            (RealOp.honest inp) +
          ((optUpsertBoxM (Q := Q) g.cntL (0 : ℝ) g.dmaxL g.idL heap1).countQueries
            (RealOp.honest inp) +
          ((optUpsertBoxM (Q := Q) g.cntR (0 : ℝ) g.dmaxR g.idR heap2).countQueries
            (RealOp.honest inp) + 0)))))) ≤
          g.m * (2 * Bc + 3 + d * (Bc + 4 + 2 * Nat.clog 2 n)) +
          bxS.attractors.length * (Bd + 4) +
          vaidyaNearCap d CS.ML CS.MU * (vaidyaNearCap d CS.ML CS.MU + 12 * d + 6) +
          2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (6 * d + 4)) +
          vaidyaSurvCap d CS.ML CS.MU * (2 * Bd + 8) +
          2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (Bd + 5)) +
          2 * (d * (2 * Bc + 3) + (2 * Bc + 2)) +
          d + 2 * Bc + 22 + 9 * Nat.clog 2 (2 * n + 1) := by
        omega
      exact htotal
    have hpot_final :
        ((vaidyaStepM hn hd tR muR 0 coordM distM st).countQueries (RealOp.honest inp) : ℝ) +
          vaidyaPot n d Bc Bd st' ≤
        vaidyaPot n d Bc Bd st +
          ((vaidyaStepFixed d CS.ML CS.MU Bc Bd + 9 * Nat.clog 2 (2 * n + 1) : ℕ) : ℝ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      let Wm : ℕ := 2 * Bc + 3 + d * (Bc + 4 + 2 * Nat.clog 2 n)
      have hsplit_term : ((g.m * Wm : ℕ) : ℝ) + ((Wm : ℝ) / Real.log 2) * boxPot st' ≤
          ((Wm : ℝ) / Real.log 2) * boxPot st := by
        have h1 := mul_le_mul_of_nonneg_left hpot_drop
          (div_nonneg (Nat.cast_nonneg Wm) hlog2_pos.le)
        have h2 : (Wm : ℝ) / Real.log 2 * ((g.m : ℝ) * Real.log 2) = ((g.m * Wm : ℕ) : ℝ) := by
          push_cast; field_simp
        linarith
      have hattr_term : ((bxS.attractors.length * (Bd + 4) : ℕ) : ℝ) +
          ((Bd + 4 : ℕ) : ℝ) * (attrSum st' : ℝ) ≤
          ((Bd + 4 : ℕ) : ℝ) * (attrSum st : ℝ) +
          (((Bd + 4) * (2 * vaidyaSurvCap d CS.ML CS.MU +
            2 * (vaidyaNearCap d CS.ML CS.MU + 1)) : ℕ) : ℝ) := by
        have hnat : bxS.attractors.length * (Bd + 4) + (Bd + 4) * attrSum st' ≤
            (Bd + 4) * attrSum st +
            (Bd + 4) * (2 * vaidyaSurvCap d CS.ML CS.MU +
              2 * (vaidyaNearCap d CS.ML CS.MU + 1)) := by
          have h1 : attrSum st' + bxS.attractors.length ≤
              attrSum st + (2 * vaidyaSurvCap d CS.ML CS.MU +
                2 * (vaidyaNearCap d CS.ML CS.MU + 1)) := by omega
          have h2 := Nat.mul_le_mul_left (Bd + 4) h1
          linarith
        exact_mod_cast hnat
      have hraw_nat : (vaidyaStepM hn hd tR muR 0 coordM distM st).countQueries
            (RealOp.honest inp) ≤
          g.m * Wm + bxS.attractors.length * (Bd + 4) +
          (vaidyaNearCap d CS.ML CS.MU * (vaidyaNearCap d CS.ML CS.MU + 12 * d + 6) +
            2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (6 * d + 4)) +
            vaidyaSurvCap d CS.ML CS.MU * (2 * Bd + 8) +
            2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (Bd + 5)) +
            2 * (d * (2 * Bc + 3) + (2 * Bc + 2)) +
            d + 2 * Bc + 22 + 9 * Nat.clog 2 (2 * n + 1)) := by
        dsimp only [Wm]; omega
      have hrawR : ((vaidyaStepM hn hd tR muR 0 coordM distM st).countQueries
            (RealOp.honest inp) : ℝ) ≤
          ((g.m * Wm : ℕ) : ℝ) + ((bxS.attractors.length * (Bd + 4) : ℕ) : ℝ) +
          ((vaidyaNearCap d CS.ML CS.MU * (vaidyaNearCap d CS.ML CS.MU + 12 * d + 6) +
            2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (6 * d + 4)) +
            vaidyaSurvCap d CS.ML CS.MU * (2 * Bd + 8) +
            2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (Bd + 5)) +
            2 * (d * (2 * Bc + 3) + (2 * Bc + 2)) +
            d + 2 * Bc + 22 + 9 * Nat.clog 2 (2 * n + 1) : ℕ) : ℝ) := by
        exact_mod_cast hraw_nat
      have hfix_cast :
          ((vaidyaStepFixed d CS.ML CS.MU Bc Bd + 9 * Nat.clog 2 (2 * n + 1) : ℕ) : ℝ) =
          ((vaidyaNearCap d CS.ML CS.MU * (vaidyaNearCap d CS.ML CS.MU + 12 * d + 6) +
            2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (6 * d + 4)) +
            vaidyaSurvCap d CS.ML CS.MU * (2 * Bd + 8) +
            2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (Bd + 5)) +
            2 * (d * (2 * Bc + 3) + (2 * Bc + 2)) +
            d + 2 * Bc + 22 + 9 * Nat.clog 2 (2 * n + 1) : ℕ) : ℝ) +
          (((Bd + 4) * (2 * vaidyaSurvCap d CS.ML CS.MU +
            2 * (vaidyaNearCap d CS.ML CS.MU + 1)) : ℕ) : ℝ) := by
        unfold vaidyaStepFixed; push_cast; ring
      unfold vaidyaPot
      change _ + ((Wm : ℝ) / Real.log 2 * boxPot st' + ((Bd + 4 : ℕ) : ℝ) * (attrSum st' : ℝ)) ≤
        ((Wm : ℝ) / Real.log 2 * boxPot st + ((Bd + 4 : ℕ) : ℝ) * (attrSum st : ℝ)) + _
      linarith
    dsimp only
    rw [hev]
    exact ⟨(fun h ↦ False.elim (Bool.false_ne_true h.symm)), fun _ ↦ ⟨⟨boxOf', hinv'⟩, hac_eq⟩,
      hpot_final⟩

end StepProof

end Papers.arxiv_1607_02184
