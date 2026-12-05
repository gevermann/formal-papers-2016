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

public import Papers.arxiv_1607_02184.VaidyaInit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vaidya Geometric Box Split, DLL Partition, and `Near`-List Maintenance

Implements the geometric half of a single box split in Vaidya's all-nearest-neighbors algorithm
(`main.tex:526-527`): given the active non-singleton box `bStar` of maximum side length `dmax`,
splits its `d` sorted axis DLLs along `longAxis` at the midpoint `mid` via `dllScanSplitM` and
`dllSplitAxesM`, computes tight bounding boxes and interior-disjoint unshrunk boxes for both
children `idL` and `idR`, updates `Near` lists for all peers in `Near(bStar)`, and constructs
`Near(idL)` and `Near(idR)` via `filterNearChildM`.

## Main definitions

* `VaidyaSplitGeomResult`: output record of the geometric box split.
* `vaidyaSplitGeomM`: counted Real-RAM subroutine performing the geometric + `Near` split.
* `VaidyaGeomSplitSpec`: complete geometric, DLL, `bbox`, `ubox`, `Near`, and potential-drop
  specification of `vaidyaSplitGeomM`.

## Main results

* `vaidyaSplitGeomM_spec_and_cost`: proves `VaidyaGeomSplitSpec` and the exact query-cost bound.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow Finset

/-! ### Geometric Box-Split Subroutine & Specification Structure -/

section GeomDefs

/-- Output of the geometric/DLL/`Near` half of one Vaidya box split. -/
structure VaidyaSplitGeomResult (R : Type) (n d : ℕ) where
  /-- Updated per-axis doubly-linked lists after splitting the box. -/
  dlls : Vector (AxisDLL n) d
  /-- Updated box table with `bStar` deactivated and children `idL`, `idR` installed. -/
  boxes : Vector (VaidyaBox R n d) (2 * n)
  /-- Slot index allocated to the left child box. -/
  idL : Fin (2 * n)
  /-- Slot index allocated to the right child box. -/
  idR : Fin (2 * n)
  /-- Point count in the left child box. -/
  cntL : ℕ
  /-- Point count in the right child box. -/
  cntR : ℕ
  /-- Size of the smaller half (`min cntL cntR`) moved during the DLL split. -/
  m : ℕ
  /-- Representative point of the left child box. -/
  repL : Fin n
  /-- Representative point of the right child box. -/
  repR : Fin n
  /-- Maximum bounding-box side length of the left child box. -/
  dmaxL : R
  /-- Maximum bounding-box side length of the right child box. -/
  dmaxR : R

/-- Conditionally build `Near(idC)` via `filterNearChildM` iff `2 ≤ cntC`. -/
def optFilterNearChildM {R Q : Type} {n d : ℕ} (cntC : ℕ) (threshScale : R)
    (idC : Fin (2 * n)) (boxes : Vector (VaidyaBox R n d) (2 * n)) (cands : List (Fin (2 * n))) :
    RealM R Q (List (Fin (2 * n))) :=
  if 2 ≤ cntC then filterNearChildM threshScale idC boxes cands else pure []

/-- Geometric, DLL, bounding-box, unshrunk-box, and `Near`-list half of splitting `bStar`. -/
def vaidyaSplitGeomM {R Q : Type} {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (threshScale : R)
    (coordM : Fin n → Fin d → RealM R Q R)
    (st : VaidyaState R n d) (bStar : Fin (2 * n)) (hnext : st.nextId + 1 < 2 * n) :
    RealM R Q (VaidyaSplitGeomResult R n d) := do
  let bxS := vget st.boxes bStar
  let aStar := bxS.longAxis
  let sumAx ← rAdd (vget bxS.lo aStar) (vget bxS.hi aStar)
  let twoR ← rOfNat 2
  let mid ← rDiv sumAx twoR
  let scanRes ← dllScanSplitM (vget st.dlls aStar)
    (fun x ↦ coordM x aStar) mid bxS.cnt (vget bxS.heads aStar) (vget bxS.tails aStar)
  let leftSmall := scanRes.1
  let smallList := scanRes.2
  let splitRes ← dllSplitAxesM coordM smallList st.dlls bxS.heads bxS.tails
  let dlls1 := splitRes.1
  let bigHeads := splitRes.2.1.1
  let bigTails := splitRes.2.1.2
  let smHeads := splitRes.2.2.1
  let smTails := splitRes.2.2.2
  let m := smallList.length
  let cntL := if leftSmall then m else bxS.cnt - m
  let cntR := if leftSmall then bxS.cnt - m else m
  let headsL := if leftSmall then smHeads else bigHeads
  let tailsL := if leftSmall then smTails else bigTails
  let headsR := if leftSmall then bigHeads else smHeads
  let tailsR := if leftSmall then bigTails else smTails
  let p0 : Fin n := ⟨0, by omega⟩
  let a0 : Fin d := ⟨0, hd⟩
  let bbL ← boxBBoxM hd coordM headsL tailsL p0
  let loL := bbL.1
  let hiL := bbL.2.1
  let dmaxL := bbL.2.2.1
  let axL := bbL.2.2.2
  let bbR ← boxBBoxM hd coordM headsR tailsR p0
  let loR := bbR.1
  let hiR := bbR.2.1
  let dmaxR := bbR.2.2.1
  let axR := bbR.2.2.2
  let repL := (vget headsL a0).getD p0
  let repR := (vget headsR a0).getD p0
  let idL : Fin (2 * n) := ⟨st.nextId, by omega⟩
  let idR : Fin (2 * n) := ⟨st.nextId + 1, hnext⟩
  let bxL0 : VaidyaBox R n d :=
    ⟨true, cntL, repL, headsL, tailsL, loL, hiL,
      bxS.ulo, vset bxS.uhi aStar mid, dmaxL, axL, [], []⟩
  let bxR0 : VaidyaBox R n d :=
    ⟨true, cntR, repR, headsR, tailsR, loR, hiR,
      vset bxS.ulo aStar mid, bxS.uhi, dmaxR, axR, [], []⟩
  let bxSDead : VaidyaBox R n d :=
    { bxS with active := false, cnt := 0, near := [], attractors := [] }
  let boxes1 := vset (vset (vset st.boxes bStar bxSDead) idL bxL0) idR bxR0
  let boxes2 ← updateNearPeersM threshScale bStar idL idR bxS.near boxes1
  let nearL ← optFilterNearChildM cntL threshScale idL boxes2 (idR :: bxS.near)
  let nearR ← optFilterNearChildM cntR threshScale idR boxes2 (idL :: bxS.near)
  let boxes3 := vset (vset boxes2 idL { bxL0 with near := nearL }) idR { bxR0 with near := nearR }
  pure ⟨dlls1, boxes3, idL, idR, cntL, cntR, m, repL, repR, dmaxL, dmaxR⟩

/-- Specification bundle summarizing all invariants established by `vaidyaSplitGeomM`. -/
structure VaidyaGeomSplitSpec {n d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (CS : CoordSpace d E) (p : Fin n → E) (st : VaidyaState ℝ n d)
    (boxOf boxOf' : Fin n → Fin (2 * n)) (bStar : Fin (2 * n))
    (res : VaidyaSplitGeomResult ℝ n d) : Prop where
  idL_val : res.idL.val = st.nextId
  idR_val : res.idR.val = st.nextId + 1
  idLR_ne : res.idL ≠ res.idR
  bStar_ne_L : bStar ≠ res.idL
  bStar_ne_R : bStar ≠ res.idR
  idL_inact : (vget st.boxes res.idL).active = false
  idR_inact : (vget st.boxes res.idR).active = false
  cntL_pos : 1 ≤ res.cntL
  cntR_pos : 1 ≤ res.cntR
  cnt_sum : res.cntL + res.cntR = (vget st.boxes bStar).cnt
  m_eq_min : res.m = min res.cntL res.cntR
  repL_old : boxOf res.repL = bStar
  repR_old : boxOf res.repR = bStar
  repL_new : boxOf' res.repL = res.idL
  repR_new : boxOf' res.repR = res.idR
  repLR_ne : res.repL ≠ res.repR
  boxOf'_split : ∀ i, boxOf i = bStar → boxOf' i = res.idL ∨ boxOf' i = res.idR
  boxOf'_other : ∀ i, boxOf i ≠ bStar → boxOf' i = boxOf i
  boxOf'_eq_other : ∀ i c, c ≠ bStar → c ≠ res.idL → c ≠ res.idR → (boxOf' i = c ↔ boxOf i = c)
  act_iff : ∀ c, (vget res.boxes c).active = true ↔
    c = res.idL ∨ c = res.idR ∨ ((vget st.boxes c).active = true ∧ c ≠ bStar)
  bStar_dead : (vget res.boxes bStar).active = false ∧ (vget res.boxes bStar).cnt = 0 ∧
    (vget res.boxes bStar).attractors = []
  idL_fields : (vget res.boxes res.idL).active = true ∧ (vget res.boxes res.idL).cnt = res.cntL ∧
    (vget res.boxes res.idL).rep = res.repL ∧ (vget res.boxes res.idL).dmax = res.dmaxL ∧
    (vget res.boxes res.idL).attractors = []
  idR_fields : (vget res.boxes res.idR).active = true ∧ (vget res.boxes res.idR).cnt = res.cntR ∧
    (vget res.boxes res.idR).rep = res.repR ∧ (vget res.boxes res.idR).dmax = res.dmaxR ∧
    (vget res.boxes res.idR).attractors = []
  other_fields : ∀ c, c ≠ bStar → c ≠ res.idL → c ≠ res.idR →
    (vget res.boxes c).active = (vget st.boxes c).active ∧
    (vget res.boxes c).cnt = (vget st.boxes c).cnt ∧
    (vget res.boxes c).rep = (vget st.boxes c).rep ∧
    (vget res.boxes c).heads = (vget st.boxes c).heads ∧
    (vget res.boxes c).tails = (vget st.boxes c).tails ∧
    (vget res.boxes c).lo = (vget st.boxes c).lo ∧
    (vget res.boxes c).hi = (vget st.boxes c).hi ∧
    (vget res.boxes c).ulo = (vget st.boxes c).ulo ∧
    (vget res.boxes c).uhi = (vget st.boxes c).uhi ∧
    (vget res.boxes c).dmax = (vget st.boxes c).dmax ∧
    (vget res.boxes c).longAxis = (vget st.boxes c).longAxis ∧
    (vget res.boxes c).attractors = (vget st.boxes c).attractors
  active_cnt : ∀ b, (vget res.boxes b).active = true →
    (vget res.boxes b).cnt = (boxPts boxOf' b).card ∧ 1 ≤ (vget res.boxes b).cnt ∧
    boxOf' (vget res.boxes b).rep = b
  singleton_near_nil : ∀ b, (vget res.boxes b).active = true → (vget res.boxes b).cnt = 1 →
    (vget res.boxes b).near = []
  dll_spec : ∀ b, (vget res.boxes b).active = true → ∀ a : Fin d,
    ∃ L : List (Fin n), (∀ x, x ∈ L ↔ boxOf' x = b) ∧
      (L.Pairwise fun u v ↦ CS.equiv (p u) a ≤ CS.equiv (p v) a) ∧
      (vget res.dlls a).Represents (vget (vget res.boxes b).heads a)
        (vget (vget res.boxes b).tails a) L
  bbox_mem : ∀ b, (vget res.boxes b).active = true → ∀ a : Fin d,
    (∀ i, boxOf' i = b → vget (vget res.boxes b).lo a ≤ CS.equiv (p i) a ∧
      CS.equiv (p i) a ≤ vget (vget res.boxes b).hi a) ∧
    (∃ i, boxOf' i = b ∧ CS.equiv (p i) a = vget (vget res.boxes b).lo a) ∧
    (∃ i, boxOf' i = b ∧ CS.equiv (p i) a = vget (vget res.boxes b).hi a) ∧
    vget (vget res.boxes b).hi a - vget (vget res.boxes b).lo a ≤ (vget res.boxes b).dmax
  bbox_longAxis : ∀ b, (vget res.boxes b).active = true →
    vget (vget res.boxes b).hi (vget res.boxes b).longAxis -
      vget (vget res.boxes b).lo (vget res.boxes b).longAxis = (vget res.boxes b).dmax
  ubox_sub : ∀ b, (vget res.boxes b).active = true → ∀ a : Fin d,
    vget (vget res.boxes b).ulo a ≤ vget (vget res.boxes b).lo a ∧
    vget (vget res.boxes b).hi a ≤ vget (vget res.boxes b).uhi a
  ubox_disj : ∀ b₁ b₂,
    (vget res.boxes b₁).active = true → (vget res.boxes b₂).active = true → b₁ ≠ b₂ →
    ∃ a : Fin d, vget (vget res.boxes b₁).uhi a ≤ vget (vget res.boxes b₂).ulo a ∨
      vget (vget res.boxes b₂).uhi a ≤ vget (vget res.boxes b₁).ulo a
  ubox_side : ∀ b b',
    (vget res.boxes b).active = true → (vget res.boxes b').active = true → ∀ a : Fin d,
    (vget res.boxes b').dmax / 2 ≤
      vget (vget res.boxes b).uhi a - vget (vget res.boxes b).ulo a
  near_nd : ∀ b, (vget res.boxes b).active = true → 2 ≤ (vget res.boxes b).cnt →
    (vget res.boxes b).near.Nodup
  near_iff : ∀ b, (vget res.boxes b).active = true → 2 ≤ (vget res.boxes b).cnt →
    ∀ c, c ∈ (vget res.boxes b).near ↔
      (vget res.boxes c).active = true ∧ c ≠ b ∧
      boxesDistInf (vget (vget res.boxes b).lo) (vget (vget res.boxes b).hi)
        (vget (vget res.boxes c).lo) (vget (vget res.boxes c).hi) ≤
        (2 * (CS.ML : ℝ) * (CS.MU : ℝ)) * (vget res.boxes b).dmax
  active_count_eq :
    (Finset.univ.filter fun b : Fin (2 * n) ↦ (vget res.boxes b).active = true).card =
      activeCount st + 1
  pot_drop :
    (∑ b : Fin (2 * n), splitPot (vget res.boxes b).cnt) + (res.m : ℝ) * Real.log 2 ≤ boxPot st
  attr_sum_eq :
    (∑ b : Fin (2 * n), (vget res.boxes b).attractors.length) +
      (vget st.boxes bStar).attractors.length = attrSum st

end GeomDefs

/-! ### Private Helpers and Proof of `vaidyaSplitGeomM_spec_and_cost` -/

section GeomProof

private theorem sorted_head_tail_bounds' {n : ℕ} {f : Fin n → ℝ} {L : List (Fin n)}
    (hsort : L.Pairwise fun u v ↦ f u ≤ f v) (hne : L ≠ []) :
    ∃ u₀ u₁ : Fin n, L.head? = some u₀ ∧ L.getLast? = some u₁ ∧ u₀ ∈ L ∧ u₁ ∈ L ∧
      (∀ x ∈ L, f u₀ ≤ f x ∧ f x ≤ f u₁) := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    obtain ⟨hx_le, hrest_sort⟩ := List.pairwise_cons.mp hsort
    cases rest with
    | nil =>
      refine ⟨x, x, rfl, rfl, List.mem_cons_self, List.mem_cons_self, fun y hy ↦ ?_⟩
      rw [List.mem_singleton.mp hy]
      exact ⟨le_rfl, le_rfl⟩
    | cons y ys =>
      obtain ⟨u₀, u₁, hh, ht, _, hu₁_mem, hbd⟩ := ih hrest_sort (List.cons_ne_nil y ys)
      have hlast : (x :: y :: ys).getLast? = some u₁ := by
        simpa [List.getLast?_cons_cons] using ht
      refine ⟨x, u₁, rfl, hlast, List.mem_cons_self, List.mem_cons_of_mem _ hu₁_mem, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨le_rfl, hx_le u₁ hu₁_mem⟩
      · exact ⟨hx_le z hz', (hbd z hz').2⟩

private theorem list_length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x ↦ !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

private theorem nodup_length_eq_card_of_mem_iff {n : ℕ} {L : List (Fin n)}
    (hnd : L.Nodup) {S : Finset (Fin n)} (hmem : ∀ x, x ∈ L ↔ x ∈ S) :
    L.length = S.card := by
  classical
  have hts : L.toFinset = S := by ext x; simp [hmem]
  rw [← hts, List.toFinset_card_of_nodup hnd]

private theorem bbox_from_dll_rep {n d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (CS : CoordSpace d E) (p : Fin n → E)
    {boxOf : Fin n → Fin (2 * n)} {idC : Fin (2 * n)}
    {dlls : Vector (AxisDLL n) d} {heads tails : Vector (Option (Fin n)) d}
    {lo hi : Vector ℝ d} {p0 : Fin n}
    (hlo : ∀ a, vget lo a = CS.equiv (p ((vget heads a).getD p0)) a)
    (hhi : ∀ a, vget hi a = CS.equiv (p ((vget tails a).getD p0)) a)
    (hdll : ∀ a, ∃ L : List (Fin n), (∀ x, x ∈ L ↔ boxOf x = idC) ∧
      (L.Pairwise fun u v ↦ CS.equiv (p u) a ≤ CS.equiv (p v) a) ∧
      (vget dlls a).Represents (vget heads a) (vget tails a) L)
    (hne : ∃ x, boxOf x = idC) (a : Fin d) :
    (∀ i, boxOf i = idC → vget lo a ≤ CS.equiv (p i) a ∧ CS.equiv (p i) a ≤ vget hi a) ∧
    (∃ i, boxOf i = idC ∧ CS.equiv (p i) a = vget lo a) ∧
    (∃ i, boxOf i = idC ∧ CS.equiv (p i) a = vget hi a) ∧
    boxOf ((vget heads a).getD p0) = idC := by
  obtain ⟨L, hL_mem, hL_sort, hL_rep⟩ := hdll a
  obtain ⟨x0, hx0⟩ := hne
  have hL_ne : L ≠ [] := fun h ↦ by
    have := (hL_mem x0).mpr hx0; rw [h] at this; cases this
  obtain ⟨u₀, u₁, hh, ht, hu₀, hu₁, hbd⟩ := sorted_head_tail_bounds' hL_sort hL_ne
  have hhd_eq : (vget heads a).getD p0 = u₀ := by
    have := hL_rep.head_eq; rw [hh] at this; rw [this]; rfl
  have htl_eq : (vget tails a).getD p0 = u₁ := by
    have := hL_rep.tail_eq; rw [ht] at this; rw [this]; rfl
  have hlo_a : vget lo a = CS.equiv (p u₀) a := by rw [hlo a, hhd_eq]
  have hhi_a : vget hi a = CS.equiv (p u₁) a := by rw [hhi a, htl_eq]
  refine ⟨fun i hi ↦ ?_, ⟨u₀, (hL_mem u₀).mp hu₀, hlo_a.symm⟩,
    ⟨u₁, (hL_mem u₁).mp hu₁, hhi_a.symm⟩, by rw [hhd_eq]; exact (hL_mem u₀).mp hu₀⟩
  rw [hlo_a, hhi_a]
  exact hbd i ((hL_mem i).mpr hi)

/-- Full specification and query-cost bound of `vaidyaSplitGeomM`. -/
theorem vaidyaSplitGeomM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d Bc : ℕ}
    (hn : 2 ≤ n) (hd : 1 ≤ d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {p : Fin n → E} (hinj : Function.Injective p)
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc_ev : ∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (p v) a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    {st : VaidyaState ℝ n d} {boxOf : Fin n → Fin (2 * n)}
    (inv : VaidyaInv CS p st boxOf)
    {bStar : Fin (2 * n)} (hbS_act : (vget st.boxes bStar).active = true)
    (hbS_2 : 2 ≤ (vget st.boxes bStar).cnt)
    (hmax_dmax : ∀ c : Fin (2 * n), (vget st.boxes c).active = true →
      (vget st.boxes c).dmax ≤ (vget st.boxes bStar).dmax)
    (hnext : st.nextId + 1 < 2 * n) :
    let tR : ℝ := 2 * (CS.ML : ℝ) * (CS.MU : ℝ)
    let res := (vaidyaSplitGeomM hn hd tR coordM st bStar hnext).eval (RealOp.honest inp)
    (∃ boxOf', VaidyaGeomSplitSpec CS p st boxOf boxOf' bStar res) ∧
    (vaidyaSplitGeomM hn hd tR coordM st bStar hnext).countQueries (RealOp.honest inp) ≤
      res.m * (2 * Bc + 3 + d * (Bc + 4 + 2 * Nat.clog 2 n)) +
      vaidyaNearCap d CS.ML CS.MU * (vaidyaNearCap d CS.ML CS.MU + 12 * d + 6) +
      2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (6 * d + 4)) +
      2 * (d * (2 * Bc + 3) + (2 * Bc + 2)) + d + 2 * Bc + 6 := by
  classical
  let tR : ℝ := 2 * (CS.ML : ℝ) * (CS.MU : ℝ)
  set bxS := vget st.boxes bStar
  set aStar := bxS.longAxis
  have hW_pos : 0 < bxS.dmax := inv.dmax_pos_of_two_le hinj hbS_act hbS_2
  let mid : ℝ := (vget bxS.lo aStar + vget bxS.hi aStar) / 2
  have hlo_lt_mid : vget bxS.lo aStar < mid := by
    have hax := inv.bbox_longAxis bStar hbS_act
    change vget bxS.hi aStar - vget bxS.lo aStar = bxS.dmax at hax
    dsimp only [mid]; linarith
  have hmid_lt_hi : mid < vget bxS.hi aStar := by
    have hax := inv.bbox_longAxis bStar hbS_act
    change vget bxS.hi aStar - vget bxS.lo aStar = bxS.dmax at hax
    dsimp only [mid]; linarith
  -- Axis DLL lists for `bStar`
  have hdll_ex : ∀ a : Fin d, ∃ L : List (Fin n), (∀ x, x ∈ L ↔ boxOf x = bStar) ∧
      (L.Pairwise fun u v ↦ CS.equiv (p u) a ≤ CS.equiv (p v) a) ∧
      (vget st.dlls a).Represents (vget bxS.heads a) (vget bxS.tails a) L :=
    fun a ↦ inv.dll_spec bStar hbS_act a
  let Ls : Fin d → List (Fin n) := fun a ↦ Classical.choose (hdll_ex a)
  have hLs_spec : ∀ a : Fin d, (∀ x, x ∈ Ls a ↔ boxOf x = bStar) ∧
      ((Ls a).Pairwise fun u v ↦ CS.equiv (p u) a ≤ CS.equiv (p v) a) ∧
      (vget st.dlls a).Represents (vget bxS.heads a) (vget bxS.tails a) (Ls a) :=
    fun a ↦ Classical.choose_spec (hdll_ex a)
  have hLs_len : ∀ a : Fin d, (Ls a).length = bxS.cnt := fun a ↦ by
    have h1 := nodup_length_eq_card_of_mem_iff (hLs_spec a).2.2.nodup (S := boxPts boxOf bStar)
      (fun x ↦ by rw [mem_boxPts]; exact (hLs_spec a).1 x)
    exact h1.trans (inv.active_cnt bStar hbS_act).1.symm
  have hL_ne_ex : ∃ x ∈ Ls aStar, CS.equiv (p x) aStar ≤ mid := by
    obtain ⟨i, hbi, hlo_i⟩ := (inv.bbox_mem bStar hbS_act aStar).2.1
    exact ⟨i, ((hLs_spec aStar).1 i).mpr hbi, by linarith⟩
  have hR_ne_ex : ∃ x ∈ Ls aStar, mid < CS.equiv (p x) aStar := by
    obtain ⟨j, hbj, hhi_j⟩ := (inv.bbox_mem bStar hbS_act aStar).2.2.1
    exact ⟨j, ((hLs_spec aStar).1 j).mpr hbj, by linarith⟩
  -- 1. Lockstep scan split on `aStar`
  have hscan_raw := dllScanSplitM_spec_and_cost (Q := Q) inp (hLs_spec aStar).2.2
    (hLs_spec aStar).2.1 (fun x ↦ hc_ev x aStar) (fun x ↦ hcB x aStar) hL_ne_ex hR_ne_ex
  rw [hLs_len aStar] at hscan_raw
  obtain ⟨hmL_pos, hmR_pos, hsm_nd, hsm_len, hsm_true, hsm_false, hscan_c⟩ := hscan_raw
  set mL := ((Ls aStar).filter fun x ↦ decide (CS.equiv (p x) aStar ≤ mid)).length
  set mR := bxS.cnt - mL
  set scanOut := (dllScanSplitM (vget st.dlls aStar) (fun x ↦ coordM x aStar) mid bxS.cnt
    (vget bxS.heads aStar) (vget bxS.tails aStar)).eval (RealOp.honest inp)
  set leftSmall := scanOut.1
  set smallList := scanOut.2
  have hsm_sub : ∀ a : Fin d, ∀ x ∈ smallList, x ∈ Ls a := fun a x hx ↦ by
    have hxS : x ∈ Ls aStar := by
      cases hls : leftSmall
      · exact ((hsm_false hls x).mp hx).1
      · exact ((hsm_true hls x).mp hx).1
    exact ((hLs_spec a).1 x).mpr (((hLs_spec aStar).1 x).mp hxS)
  -- 2. Split all `d` axes via `dllSplitAxesM`
  obtain ⟨hsplit_spec, hsplit_c⟩ := dllSplitAxesM_spec_and_cost (Q := Q) inp hc_ev hcB hsm_nd
    st.dlls bxS.heads bxS.tails (fun a ↦ (hLs_spec a).2.2) (fun a ↦ (hLs_spec a).2.1) hsm_sub
  set splitOut := (dllSplitAxesM coordM smallList st.dlls bxS.heads bxS.tails).eval
    (RealOp.honest inp)
  set dlls1 := splitOut.1
  set bigHeads := splitOut.2.1.1
  set bigTails := splitOut.2.1.2
  set smHeads := splitOut.2.2.1
  set smTails := splitOut.2.2.2
  set m := smallList.length
  set cntL := if leftSmall then m else bxS.cnt - m
  set cntR := if leftSmall then bxS.cnt - m else m
  set headsL := if leftSmall then smHeads else bigHeads
  set tailsL := if leftSmall then smTails else bigTails
  set headsR := if leftSmall then bigHeads else smHeads
  set tailsR := if leftSmall then bigTails else smTails
  have hmL_le_cnt : mL ≤ bxS.cnt := by
    have := List.length_filter_le (fun x ↦ decide (CS.equiv (p x) aStar ≤ mid)) (Ls aStar)
    have hlen := hLs_len aStar
    omega
  have hcntL_eq : cntL = mL := by
    dsimp only [cntL]
    cases hls : leftSmall
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hlen_sm : m = mR := by
        have hcard_sm : smallList.length =
            ((Ls aStar).filter fun x ↦ decide (mid < CS.equiv (p x) aStar)).length := by
          have h1 := nodup_length_eq_card_of_mem_iff hsm_nd
            (S := ((Ls aStar).filter fun x ↦ decide (mid < CS.equiv (p x) aStar)).toFinset)
            (fun x ↦ by
              rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
              exact hsm_false hls x)
          have h2 := List.toFinset_card_of_nodup ((hLs_spec aStar).2.2.nodup.filter
            (fun x ↦ decide (mid < CS.equiv (p x) aStar)))
          omega
        have hpart_len : mL + ((Ls aStar).filter fun x ↦
            decide (mid < CS.equiv (p x) aStar)).length = bxS.cnt := by
          have hsum := list_length_filter_add_not (Ls aStar)
            (fun x ↦ decide (CS.equiv (p x) aStar ≤ mid))
          have hcongr : (Ls aStar).filter (fun x ↦ !decide (CS.equiv (p x) aStar ≤ mid)) =
              (Ls aStar).filter (fun x ↦ decide (mid < CS.equiv (p x) aStar)) := by
            refine List.filter_congr fun x _ ↦ ?_
            by_cases hle : CS.equiv (p x) aStar ≤ mid
            · simp [hle, not_lt.mpr hle]
            · simp [hle, lt_of_not_ge hle]
          rw [hcongr, hLs_len aStar] at hsum
          exact hsum
        omega
      omega
    · simp only [↓reduceIte]
      have hcard_sm : smallList.length = mL := by
        have h1 := nodup_length_eq_card_of_mem_iff hsm_nd
          (S := ((Ls aStar).filter fun x ↦ decide (CS.equiv (p x) aStar ≤ mid)).toFinset)
          (fun x ↦ by
            rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
            exact hsm_true hls x)
        have h2 := List.toFinset_card_of_nodup ((hLs_spec aStar).2.2.nodup.filter
          (fun x ↦ decide (CS.equiv (p x) aStar ≤ mid)))
        omega
      exact hcard_sm
  have hcntR_eq : cntR = mR := by
    have hcntL_def : cntL = if leftSmall then m else bxS.cnt - m := rfl
    have hcntR_def : cntR = if leftSmall then bxS.cnt - m else m := rfl
    have hmR_def : mR = bxS.cnt - mL := rfl
    cases hls : leftSmall
    · rw [hls] at hcntL_def hcntR_def
      simp only [Bool.false_eq_true, ↓reduceIte] at hcntL_def hcntR_def
      omega
    · rw [hls] at hcntL_def hcntR_def
      simp only [↓reduceIte] at hcntL_def hcntR_def
      omega
  have hcntL_pos : 1 ≤ cntL := by omega
  have hcntR_pos : 1 ≤ cntR := by omega
  have hcnt_sum : cntL + cntR = bxS.cnt := by omega
  have hm_min : m = min cntL cntR := by rw [hsm_len, hcntL_eq, hcntR_eq]
  have hm_le_n : m ≤ n := by
    have hsum := inv.sum_cnt_eq
    have hbmem : bStar ∈ Finset.univ.filter
        (fun b : Fin (2 * n) ↦ (vget st.boxes b).active = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS_act⟩
    have hle : bxS.cnt ≤ ∑ b ∈ Finset.univ.filter
        (fun b : Fin (2 * n) ↦ (vget st.boxes b).active = true), (vget st.boxes b).cnt :=
      Finset.single_le_sum (f := fun b ↦ (vget st.boxes b).cnt) (fun _ _ ↦ Nat.zero_le _) hbmem
    omega
  -- 3. New `idL`, `idR`, and `boxOf'`
  let p0 : Fin n := ⟨0, by omega⟩
  let a0 : Fin d := ⟨0, hd⟩
  let idL : Fin (2 * n) := ⟨st.nextId, by omega⟩
  let idR : Fin (2 * n) := ⟨st.nextId + 1, hnext⟩
  have hidLR : idL ≠ idR := fun h ↦ by
    have := congrArg Fin.val h; dsimp [idL, idR] at this; omega
  have hidL_ne_act : ∀ b : Fin (2 * n), (vget st.boxes b).active = true → b ≠ idL :=
    fun b hb heq ↦ by
      have hlt := inv.active_lt_nextId b hb
      have := congrArg Fin.val heq; dsimp [idL] at this; omega
  have hidR_ne_act : ∀ b : Fin (2 * n), (vget st.boxes b).active = true → b ≠ idR :=
    fun b hb heq ↦ by
      have hlt := inv.active_lt_nextId b hb
      have := congrArg Fin.val heq; dsimp [idR] at this; omega
  have hbS_ne_L : bStar ≠ idL := hidL_ne_act bStar hbS_act
  have hbS_ne_R : bStar ≠ idR := hidR_ne_act bStar hbS_act
  have hidL_inact : (vget st.boxes idL).active = false := by
    cases h : (vget st.boxes idL).active
    · rfl
    · exact absurd rfl (hidL_ne_act idL h)
  have hidR_inact : (vget st.boxes idR).active = false := by
    cases h : (vget st.boxes idR).active
    · rfl
    · exact absurd rfl (hidR_ne_act idR h)
  let boxOf' : Fin n → Fin (2 * n) := fun i ↦
    if boxOf i = bStar then (if CS.equiv (p i) aStar ≤ mid then idL else idR) else boxOf i
  have hboxOf'_L : ∀ i, boxOf' i = idL ↔ boxOf i = bStar ∧ CS.equiv (p i) aStar ≤ mid := by
    intro i; dsimp only [boxOf']
    by_cases hbi : boxOf i = bStar
    · rw [ite_eq_left hbi]
      by_cases hle : CS.equiv (p i) aStar ≤ mid
      · simp [hle, hbi]
      · simp [hle, hidLR.symm]
    · rw [ite_eq_right hbi]
      exact ⟨fun h ↦ absurd h (hidL_ne_act (boxOf i) (inv.boxOf_active i)), fun h ↦ absurd h.1 hbi⟩
  have hboxOf'_R : ∀ i, boxOf' i = idR ↔ boxOf i = bStar ∧ mid < CS.equiv (p i) aStar := by
    intro i; dsimp only [boxOf']
    by_cases hbi : boxOf i = bStar
    · rw [ite_eq_left hbi]
      by_cases hle : CS.equiv (p i) aStar ≤ mid
      · simp [hle, hidLR, not_lt.mpr hle]
      · simp [hle, lt_of_not_ge hle, hbi]
    · rw [ite_eq_right hbi]
      exact ⟨fun h ↦ absurd h (hidR_ne_act (boxOf i) (inv.boxOf_active i)), fun h ↦ absurd h.1 hbi⟩
  have hboxOf'_eq_other : ∀ i b, b ≠ bStar → b ≠ idL → b ≠ idR →
      (boxOf' i = b ↔ boxOf i = b) := by
    intro i b h1 h2 h3; dsimp only [boxOf']
    by_cases hbi : boxOf i = bStar
    · rw [ite_eq_left hbi]; split_ifs <;> simp [h1.symm, h2.symm, h3.symm, hbi]
    · rw [ite_eq_right hbi]
  -- DLL specs for `idL` and `idR`
  have hdll_L : ∀ a : Fin d, ∃ L : List (Fin n), (∀ x, x ∈ L ↔ boxOf' x = idL) ∧
      (L.Pairwise fun u v ↦ CS.equiv (p u) a ≤ CS.equiv (p v) a) ∧
      (vget dlls1 a).Represents (vget headsL a) (vget tailsL a) L := by
    intro a
    obtain ⟨hbig_rep, hbig_sort, ⟨Lsm, hLsm_perm, hLsm_sort, hLsm_rep⟩, _⟩ := hsplit_spec a
    cases hls : leftSmall
    · refine ⟨(Ls a).filter fun y ↦ decide (y ∉ smallList), fun x ↦ ?_, hbig_sort, ?_⟩
      · rw [List.mem_filter, decide_eq_true_eq, hboxOf'_L, (hLs_spec a).1 x]
        constructor
        · rintro ⟨hxb, hnot⟩
          refine ⟨hxb, ?_⟩
          by_contra hgt; push Not at hgt
          exact hnot ((hsm_false hls x).mpr ⟨((hLs_spec aStar).1 x).mpr hxb, hgt⟩)
        · rintro ⟨hxb, hle⟩
          refine ⟨hxb, fun hm ↦ ?_⟩
          have := ((hsm_false hls x).mp hm).2; linarith
      · simpa [headsL, tailsL, hls] using hbig_rep
    · refine ⟨Lsm, fun x ↦ ?_, hLsm_sort, ?_⟩
      · rw [hLsm_perm.mem_iff, hsm_true hls x, (hLs_spec aStar).1 x, hboxOf'_L]
      · simpa [headsL, tailsL, hls] using hLsm_rep
  have hdll_R : ∀ a : Fin d, ∃ L : List (Fin n), (∀ x, x ∈ L ↔ boxOf' x = idR) ∧
      (L.Pairwise fun u v ↦ CS.equiv (p u) a ≤ CS.equiv (p v) a) ∧
      (vget dlls1 a).Represents (vget headsR a) (vget tailsR a) L := by
    intro a
    obtain ⟨hbig_rep, hbig_sort, ⟨Lsm, hLsm_perm, hLsm_sort, hLsm_rep⟩, _⟩ := hsplit_spec a
    cases hls : leftSmall
    · refine ⟨Lsm, fun x ↦ ?_, hLsm_sort, ?_⟩
      · rw [hLsm_perm.mem_iff, hsm_false hls x, (hLs_spec aStar).1 x, hboxOf'_R]
      · simpa [headsR, tailsR, hls] using hLsm_rep
    · refine ⟨(Ls a).filter fun y ↦ decide (y ∉ smallList), fun x ↦ ?_, hbig_sort, ?_⟩
      · rw [List.mem_filter, decide_eq_true_eq, hboxOf'_R, (hLs_spec a).1 x]
        constructor
        · rintro ⟨hxb, hnot⟩
          refine ⟨hxb, ?_⟩
          by_contra hle; push Not at hle
          exact hnot ((hsm_true hls x).mpr ⟨((hLs_spec aStar).1 x).mpr hxb, hle⟩)
        · rintro ⟨hxb, hgt⟩
          refine ⟨hxb, fun hm ↦ ?_⟩
          have := ((hsm_true hls x).mp hm).2; linarith
      · simpa [headsR, tailsR, hls] using hbig_rep
  -- 4. Bounding boxes for `idL` and `idR`
  obtain ⟨hloL_ev, hhiL_ev, hdmaxL_le, hdmaxL_eq, hbboxL_c⟩ :=
    boxBBoxM_spec_and_cost (Q := Q) inp hd hc_ev hcB headsL tailsL p0
  obtain ⟨hloR_ev, hhiR_ev, hdmaxR_le, hdmaxR_eq, hbboxR_c⟩ :=
    boxBBoxM_spec_and_cost (Q := Q) inp hd hc_ev hcB headsR tailsR p0
  set bbL := (boxBBoxM hd coordM headsL tailsL p0).eval (RealOp.honest inp)
  set bbR := (boxBBoxM hd coordM headsR tailsR p0).eval (RealOp.honest inp)
  set loL := bbL.1; set hiL := bbL.2.1; set dmaxL := bbL.2.2.1; set axL := bbL.2.2.2
  set loR := bbR.1; set hiR := bbR.2.1; set dmaxR := bbR.2.2.1; set axR := bbR.2.2.2
  let repL := (vget headsL a0).getD p0
  let repR := (vget headsR a0).getD p0
  have hL_nonempty : ∃ x, boxOf' x = idL := by
    obtain ⟨x, hx, hle⟩ := hL_ne_ex
    exact ⟨x, (hboxOf'_L x).mpr ⟨((hLs_spec aStar).1 x).mp hx, hle⟩⟩
  have hR_nonempty : ∃ x, boxOf' x = idR := by
    obtain ⟨x, hx, hgt⟩ := hR_ne_ex
    exact ⟨x, (hboxOf'_R x).mpr ⟨((hLs_spec aStar).1 x).mp hx, hgt⟩⟩
  have hbbL_spec := fun a ↦ bbox_from_dll_rep CS p hloL_ev hhiL_ev hdll_L hL_nonempty a
  have hbbR_spec := fun a ↦ bbox_from_dll_rep CS p hloR_ev hhiR_ev hdll_R hR_nonempty a
  have hrepL_box : boxOf' repL = idL := (hbbL_spec a0).2.2.2
  have hrepR_box : boxOf' repR = idR := (hbbR_spec a0).2.2.2
  have hrepL_old : boxOf repL = bStar := ((hboxOf'_L repL).mp hrepL_box).1
  have hrepR_old : boxOf repR = bStar := ((hboxOf'_R repR).mp hrepR_box).1
  have hrepLR_ne : repL ≠ repR := fun h ↦ hidLR (hrepL_box.symm.trans (h ▸ hrepR_box))
  have hcntL_card : cntL = (boxPts boxOf' idL).card := by
    obtain ⟨L, hL_mem, _, hL_rep⟩ := hdll_L aStar
    have h1 := nodup_length_eq_card_of_mem_iff hL_rep.nodup (S := boxPts boxOf' idL)
      (fun x ↦ by rw [mem_boxPts]; exact hL_mem x)
    have h2 : L.length = mL := by
      have h3 := nodup_length_eq_card_of_mem_iff hL_rep.nodup
        (S := ((Ls aStar).filter fun x ↦ decide (CS.equiv (p x) aStar ≤ mid)).toFinset)
        (fun x ↦ by
          rw [hL_mem x, hboxOf'_L x, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
            (hLs_spec aStar).1 x])
      have h4 := List.toFinset_card_of_nodup ((hLs_spec aStar).2.2.nodup.filter
        (fun x ↦ decide (CS.equiv (p x) aStar ≤ mid)))
      omega
    omega
  have hcntR_card : cntR = (boxPts boxOf' idR).card := by
    have hcard_bS : (boxPts boxOf bStar).card = bxS.cnt := (inv.active_cnt bStar hbS_act).1.symm
    have hdisj : Disjoint (boxPts boxOf' idL) (boxPts boxOf' idR) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rw [mem_boxPts] at h1 h2; exact hidLR (h1.symm.trans h2)
    have hunion : boxPts boxOf' idL ∪ boxPts boxOf' idR = boxPts boxOf bStar := by
      ext x
      simp only [Finset.mem_union, mem_boxPts, hboxOf'_L, hboxOf'_R]
      by_cases hle : CS.equiv (p x) aStar ≤ mid
      · simp [hle, not_lt.mpr hle]
      · simp [hle, lt_of_not_ge hle]
    have hsum_c := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_bS] at hsum_c
    omega
  have hbbL_sub_bS : ∀ a : Fin d, vget bxS.lo a ≤ vget loL a ∧ vget hiL a ≤ vget bxS.hi a := by
    intro a
    obtain ⟨i, hbi, hlo_i⟩ := (hbbL_spec a).2.1
    obtain ⟨j, hbj, hhi_j⟩ := (hbbL_spec a).2.2.1
    have hmi := (inv.bbox_mem bStar hbS_act a).1 i ((hboxOf'_L i).mp hbi).1
    have hmj := (inv.bbox_mem bStar hbS_act a).1 j ((hboxOf'_L j).mp hbj).1
    exact ⟨by linarith, by linarith⟩
  have hbbR_sub_bS : ∀ a : Fin d, vget bxS.lo a ≤ vget loR a ∧ vget hiR a ≤ vget bxS.hi a := by
    intro a
    obtain ⟨i, hbi, hlo_i⟩ := (hbbR_spec a).2.1
    obtain ⟨j, hbj, hhi_j⟩ := (hbbR_spec a).2.2.1
    have hmi := (inv.bbox_mem bStar hbS_act a).1 i ((hboxOf'_R i).mp hbi).1
    have hmj := (inv.bbox_mem bStar hbS_act a).1 j ((hboxOf'_R j).mp hbj).1
    exact ⟨by linarith, by linarith⟩
  have hdmaxL_le_bS : dmaxL ≤ bxS.dmax := by
    have hsub := hbbL_sub_bS axL
    have hdm := (inv.bbox_mem bStar hbS_act axL).2.2.2
    linarith [hdmaxL_eq]
  have hdmaxR_le_bS : dmaxR ≤ bxS.dmax := by
    have hsub := hbbR_sub_bS axR
    have hdm := (inv.bbox_mem bStar hbS_act axR).2.2.2
    linarith [hdmaxR_eq]
  -- 5. Build `boxes1`, `boxes2`, `boxes3`
  let bxL0 : VaidyaBox ℝ n d :=
    ⟨true, cntL, repL, headsL, tailsL, loL, hiL,
      bxS.ulo, vset bxS.uhi aStar mid, dmaxL, axL, [], []⟩
  let bxR0 : VaidyaBox ℝ n d :=
    ⟨true, cntR, repR, headsR, tailsR, loR, hiR,
      vset bxS.ulo aStar mid, bxS.uhi, dmaxR, axR, [], []⟩
  let bxSDead : VaidyaBox ℝ n d :=
    { bxS with active := false, cnt := 0, near := [], attractors := [] }
  let boxes1 := vset (vset (vset st.boxes bStar bxSDead) idL bxL0) idR bxR0
  have hboxes1_L : vget boxes1 idL = bxL0 := by
    simp [boxes1, vget_vset_ne _ _ hidLR.symm, vget_vset_self]
  have hboxes1_R : vget boxes1 idR = bxR0 := by simp [boxes1, vget_vset_self]
  have hboxes1_S : vget boxes1 bStar = bxSDead := by
    simp [boxes1, vget_vset_ne _ _ hbS_ne_R.symm, vget_vset_ne _ _ hbS_ne_L.symm, vget_vset_self]
  have hboxes1_ot : ∀ c, c ≠ bStar → c ≠ idL → c ≠ idR → vget boxes1 c = vget st.boxes c :=
    fun c h1 h2 h3 ↦ by
      simp [boxes1, vget_vset_ne _ _ h3.symm, vget_vset_ne _ _ h2.symm, vget_vset_ne _ _ h1.symm]
  have hnearS_nd : bxS.near.Nodup := inv.near_nd bStar hbS_act hbS_2
  have hnearS_len : bxS.near.length ≤ vaidyaNearCap d CS.ML CS.MU :=
    inv.near_length_le hinj hbS_act hbS_2
  have hnearS_props : ∀ c ∈ bxS.near, (vget st.boxes c).active = true ∧ c ≠ bStar ∧
      c ≠ idL ∧ c ≠ idR := fun c hc ↦ by
    have h1 := (inv.near_iff bStar hbS_act hbS_2 c).mp hc
    exact ⟨h1.1, h1.2.1, hidL_ne_act c h1.1, hidR_ne_act c h1.1⟩
  have hLnot_nearS : idL ∉ bxS.near := fun h ↦ (hnearS_props idL h).2.2.1 rfl
  have hRnot_nearS : idR ∉ bxS.near := fun h ↦ (hnearS_props idR h).2.2.2 rfl
  have hSnot_nearS : bStar ∉ bxS.near := fun h ↦ (hnearS_props bStar h).2.1 rfl
  have hpeer_cap : ∀ c ∈ bxS.near, (vget boxes1 c).near.length ≤ vaidyaNearCap d CS.ML CS.MU := by
    intro c hc
    obtain ⟨hc_act, hcS, hcL, hcR⟩ := hnearS_props c hc
    rw [hboxes1_ot c hcS hcL hcR]
    by_cases hc2 : 2 ≤ (vget st.boxes c).cnt
    · exact inv.near_length_le hinj hc_act hc2
    · have hc1 : (vget st.boxes c).cnt = 1 := by
        have := (inv.active_cnt c hc_act).2.1; omega
      rw [inv.singleton_near_nil c hc_act hc1]; simp
  have hpeer_nd : ∀ c ∈ bxS.near, (vget boxes1 c).near.Nodup ∧ idL ∉ (vget boxes1 c).near ∧
      idR ∉ (vget boxes1 c).near := by
    intro c hc
    obtain ⟨hc_act, hcS, hcL, hcR⟩ := hnearS_props c hc
    rw [hboxes1_ot c hcS hcL hcR]
    by_cases hc2 : 2 ≤ (vget st.boxes c).cnt
    · refine ⟨inv.near_nd c hc_act hc2, fun hm ↦ ?_, fun hm ↦ ?_⟩
      · exact hidL_ne_act idL ((inv.near_iff c hc_act hc2 idL).mp hm).1 rfl
      · exact hidR_ne_act idR ((inv.near_iff c hc_act hc2 idR).mp hm).1 rfl
    · have hc1 : (vget st.boxes c).cnt = 1 := by
        have := (inv.active_cnt c hc_act).2.1; omega
      rw [inv.singleton_near_nil c hc_act hc1]; simp
  obtain ⟨hb2_ot, hb2_flds, hb2_nd, hb2_iff, hb2_nil, hb2_cost⟩ :=
    updateNearPeersM_spec_and_cost (Q := Q) inp tR bStar idL idR bxS.near boxes1
      hnearS_nd hLnot_nearS hRnot_nearS hidLR hpeer_cap hpeer_nd
  set boxes2 := (updateNearPeersM (Q := Q) tR bStar idL idR bxS.near boxes1).eval
    (RealOp.honest inp)
  have hb2_L : vget boxes2 idL = bxL0 := (hb2_ot idL hLnot_nearS).trans hboxes1_L
  have hb2_R : vget boxes2 idR = bxR0 := (hb2_ot idR hRnot_nearS).trans hboxes1_R
  have hb2_S : vget boxes2 bStar = bxSDead := (hb2_ot bStar hSnot_nearS).trans hboxes1_S
  obtain ⟨hfL_nd, hfL_iff, hfL_c⟩ :=
    filterNearChildM_spec_and_cost (Q := Q) inp tR idL boxes2 (idR :: bxS.near)
  obtain ⟨hfR_nd, hfR_iff, hfR_c⟩ :=
    filterNearChildM_spec_and_cost (Q := Q) inp tR idR boxes2 (idL :: bxS.near)
  set nearL := if 2 ≤ cntL then
    (filterNearChildM (Q := Q) tR idL boxes2 (idR :: bxS.near)).eval (RealOp.honest inp) else []
  set nearR := if 2 ≤ cntR then
    (filterNearChildM (Q := Q) tR idR boxes2 (idL :: bxS.near)).eval (RealOp.honest inp) else []
  let bxL1 : VaidyaBox ℝ n d := { bxL0 with near := nearL }
  let bxR1 : VaidyaBox ℝ n d := { bxR0 with near := nearR }
  let boxes3 := vset (vset boxes2 idL bxL1) idR bxR1
  have hb3_L : vget boxes3 idL = bxL1 := by
    simp [boxes3, vget_vset_ne _ _ hidLR.symm, vget_vset_self]
  have hb3_R : vget boxes3 idR = bxR1 := by simp [boxes3, vget_vset_self]
  have hb3_ot : ∀ c, c ≠ idL → c ≠ idR → vget boxes3 c = vget boxes2 c := fun c hL hR ↦ by
    simp [boxes3, vget_vset_ne _ _ hR.symm, vget_vset_ne _ _ hL.symm]
  have hb3_S : vget boxes3 bStar = bxSDead :=
    (hb3_ot bStar hbS_ne_L hbS_ne_R).trans hb2_S
  let res : VaidyaSplitGeomResult ℝ n d :=
    ⟨dlls1, boxes3, idL, idR, cntL, cntR, m, repL, repR, dmaxL, dmaxR⟩
  have hscan_ev : (dllScanSplitM (vget st.dlls aStar) (fun x ↦ coordM x aStar) mid bxS.cnt
      (vget bxS.heads aStar) (vget bxS.tails aStar)).eval (RealOp.honest inp) = scanOut := rfl
  have hsplit_ev : (dllSplitAxesM coordM smallList st.dlls bxS.heads bxS.tails).eval
      (RealOp.honest inp) = splitOut := rfl
  have hbbL_ev : (boxBBoxM hd coordM headsL tailsL p0).eval (RealOp.honest inp) = bbL := rfl
  have hbbR_ev : (boxBBoxM hd coordM headsR tailsR p0).eval (RealOp.honest inp) = bbR := rfl
  have hup_ev : (updateNearPeersM (Q := Q) tR bStar idL idR bxS.near boxes1).eval
      (RealOp.honest inp) = boxes2 := rfl
  have hnearL_eq : (optFilterNearChildM (Q := Q) cntL tR idL boxes2 (idR :: bxS.near)).eval
      (RealOp.honest inp) = nearL := by
    unfold optFilterNearChildM; dsimp only [nearL]; split_ifs <;> simp
  have hnearR_eq : (optFilterNearChildM (Q := Q) cntR tR idR boxes2 (idL :: bxS.near)).eval
      (RealOp.honest inp) = nearR := by
    unfold optFilterNearChildM; dsimp only [nearR]; split_ifs <;> simp
  have hev : (vaidyaSplitGeomM hn hd tR coordM st bStar hnext).eval (RealOp.honest inp) = res := by
    unfold vaidyaSplitGeomM
    dsimp -zetaDelta only
    rw [FreeM.eval_bind, eval_rAdd, FreeM.eval_bind, eval_rOfNat, Nat.cast_ofNat,
      FreeM.eval_bind, eval_rDiv, FreeM.eval_bind, hscan_ev, FreeM.eval_bind, hsplit_ev,
      FreeM.eval_bind, hbbL_ev, FreeM.eval_bind, hbbR_ev, FreeM.eval_bind, hup_ev,
      FreeM.eval_bind, hnearL_eq, FreeM.eval_bind, hnearR_eq, FreeM.eval_pure]
  have hb3_act_iff : ∀ c, (vget boxes3 c).active = true ↔
      c = idL ∨ c = idR ∨ ((vget st.boxes c).active = true ∧ c ≠ bStar) := by
    intro c
    by_cases hcL : c = idL
    · subst hcL; simp [hb3_L, bxL1, bxL0]
    · by_cases hcR : c = idR
      · subst hcR; simp [hb3_R, bxR1, bxR0]
      · rw [hb3_ot c hcL hcR, (hb2_flds c).1]
        by_cases hcS : c = bStar
        · subst hcS; simp [hboxes1_S, bxSDead, hcL, hcR]
        · rw [hboxes1_ot c hcS hcL hcR]; simp [hcL, hcR, hcS]
  have hb3_ot_flds : ∀ c, c ≠ bStar → c ≠ idL → c ≠ idR →
      (vget boxes3 c).active = (vget st.boxes c).active ∧
      (vget boxes3 c).cnt = (vget st.boxes c).cnt ∧
      (vget boxes3 c).rep = (vget st.boxes c).rep ∧
      (vget boxes3 c).heads = (vget st.boxes c).heads ∧
      (vget boxes3 c).tails = (vget st.boxes c).tails ∧
      (vget boxes3 c).lo = (vget st.boxes c).lo ∧
      (vget boxes3 c).hi = (vget st.boxes c).hi ∧
      (vget boxes3 c).ulo = (vget st.boxes c).ulo ∧
      (vget boxes3 c).uhi = (vget st.boxes c).uhi ∧
      (vget boxes3 c).dmax = (vget st.boxes c).dmax ∧
      (vget boxes3 c).longAxis = (vget st.boxes c).longAxis ∧
      (vget boxes3 c).attractors = (vget st.boxes c).attractors := by
    intro c hcS hcL hcR
    rw [hb3_ot c hcL hcR]
    have h2 := hb2_flds c
    rwa [hboxes1_ot c hcS hcL hcR] at h2
  have hspec : VaidyaGeomSplitSpec CS p st boxOf boxOf' bStar res :=
    { idL_val := rfl
      idR_val := rfl
      idLR_ne := hidLR
      bStar_ne_L := hbS_ne_L
      bStar_ne_R := hbS_ne_R
      idL_inact := hidL_inact
      idR_inact := hidR_inact
      cntL_pos := hcntL_pos
      cntR_pos := hcntR_pos
      cnt_sum := hcnt_sum
      m_eq_min := hm_min
      repL_old := hrepL_old
      repR_old := hrepR_old
      repL_new := hrepL_box
      repR_new := hrepR_box
      repLR_ne := hrepLR_ne
      boxOf'_split := fun i hi ↦ by
        dsimp only [boxOf']; rw [ite_eq_left hi]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      boxOf'_other := fun i hi ↦ by dsimp only [boxOf']; rw [ite_eq_right hi]
      boxOf'_eq_other := hboxOf'_eq_other
      act_iff := hb3_act_iff
      bStar_dead := by simp [res, hb3_S, bxSDead]
      idL_fields := by simp [res, hb3_L, bxL1, bxL0]
      idR_fields := by simp [res, hb3_R, bxR1, bxR0]
      other_fields := hb3_ot_flds
      active_cnt := fun b hb ↦ by
        rcases (hb3_act_iff b).mp hb with rfl | rfl | ⟨hb_old, hbS⟩
        · simp only [res, hb3_L, bxL1, bxL0]; exact ⟨hcntL_card, hcntL_pos, hrepL_box⟩
        · simp only [res, hb3_R, bxR1, bxR0]; exact ⟨hcntR_card, hcntR_pos, hrepR_box⟩
        · have hbL := hidL_ne_act b hb_old
          have hbR := hidR_ne_act b hb_old
          have hot := hb3_ot_flds b hbS hbL hbR
          dsimp only [res]; rw [hot.2.1, hot.2.2.1]
          have hpts_eq : boxPts boxOf' b = boxPts boxOf b := by
            ext i; simp only [mem_boxPts]; exact hboxOf'_eq_other i b hbS hbL hbR
          obtain ⟨hc1, hc2, hrep⟩ := inv.active_cnt b hb_old
          exact ⟨by rw [hpts_eq]; exact hc1, hc2, (hboxOf'_eq_other _ b hbS hbL hbR).mpr hrep⟩
      singleton_near_nil := fun b hb h1 ↦ by
        dsimp only [res] at hb h1 ⊢
        rcases (hb3_act_iff b).mp hb with rfl | rfl | ⟨hb_old, hbS⟩
        · rw [hb3_L] at h1 ⊢; dsimp only [bxL1, bxL0, nearL] at h1 ⊢; rw [ite_eq_right (by omega)]
        · rw [hb3_R] at h1 ⊢; dsimp only [bxR1, bxR0, nearR] at h1 ⊢; rw [ite_eq_right (by omega)]
        · have hbL := hidL_ne_act b hb_old
          have hbR := hidR_ne_act b hb_old
          rw [(hb3_ot_flds b hbS hbL hbR).2.1] at h1
          have hnil_old := inv.singleton_near_nil b hb_old h1
          rw [hb3_ot b hbL hbR]
          by_cases hbm : b ∈ bxS.near
          · exact hb2_nil b hbm (by rw [hboxes1_ot b hbS hbL hbR]; omega)
              (by rw [hboxes1_ot b hbS hbL hbR]; exact hnil_old)
          · rw [hb2_ot b hbm, hboxes1_ot b hbS hbL hbR]; exact hnil_old
      dll_spec := fun b hb a ↦ by
        dsimp only [res] at hb ⊢
        rcases (hb3_act_iff b).mp hb with rfl | rfl | ⟨hb_old, hbS⟩
        · rw [hb3_L]; exact hdll_L a
        · rw [hb3_R]; exact hdll_R a
        · have hbL := hidL_ne_act b hb_old
          have hbR := hidR_ne_act b hb_old
          have hot := hb3_ot_flds b hbS hbL hbR
          rw [hot.2.2.2.1, hot.2.2.2.2.1]
          obtain ⟨Lb, hLb_mem, hLb_sort, hLb_rep⟩ := inv.dll_spec b hb_old a
          refine ⟨Lb, fun x ↦ ?_, hLb_sort, ?_⟩
          · rw [hLb_mem x]; exact (hboxOf'_eq_other x b hbS hbL hbR).symm
          · refine AxisDLL.represents_congr (fun y hy ↦ ?_) hLb_rep
            have hy_not : y ∉ Ls a := fun hm ↦
              hbS (((hLb_mem y).mp hy).symm.trans (((hLs_spec a).1 y).mp hm))
            have hfr := (hsplit_spec a).2.2.2 y hy_not
            exact ⟨hfr.1.symm, hfr.2.symm⟩
      bbox_mem := fun b hb a ↦ by
        dsimp only [res] at hb ⊢
        rcases (hb3_act_iff b).mp hb with rfl | rfl | ⟨hb_old, hbS⟩
        · rw [hb3_L]; exact ⟨(hbbL_spec a).1, (hbbL_spec a).2.1, (hbbL_spec a).2.2.1, hdmaxL_le a⟩
        · rw [hb3_R]; exact ⟨(hbbR_spec a).1, (hbbR_spec a).2.1, (hbbR_spec a).2.2.1, hdmaxR_le a⟩
        · have hbL := hidL_ne_act b hb_old
          have hbR := hidR_ne_act b hb_old
          have hot := hb3_ot_flds b hbS hbL hbR
          rw [hot.2.2.2.2.2.1, hot.2.2.2.2.2.2.1, hot.2.2.2.2.2.2.2.2.2.1]
          obtain ⟨h1, ⟨i, hbi, hi⟩, ⟨j, hbj, hj⟩, hdm⟩ := inv.bbox_mem b hb_old a
          exact ⟨fun x hx ↦ h1 x ((hboxOf'_eq_other x b hbS hbL hbR).mp hx),
            ⟨i, (hboxOf'_eq_other i b hbS hbL hbR).mpr hbi, hi⟩,
            ⟨j, (hboxOf'_eq_other j b hbS hbL hbR).mpr hbj, hj⟩, hdm⟩
      bbox_longAxis := fun b hb ↦ by
        dsimp only [res] at hb ⊢
        rcases (hb3_act_iff b).mp hb with rfl | rfl | ⟨hb_old, hbS⟩
        · rw [hb3_L]; exact hdmaxL_eq
        · rw [hb3_R]; exact hdmaxR_eq
        · have hot := hb3_ot_flds b hbS (hidL_ne_act b hb_old) (hidR_ne_act b hb_old)
          rw [hot.2.2.2.2.2.1, hot.2.2.2.2.2.2.1, hot.2.2.2.2.2.2.2.2.2.1,
            hot.2.2.2.2.2.2.2.2.2.2.1]
          exact inv.bbox_longAxis b hb_old
      ubox_sub := fun b hb a ↦ by
        dsimp only [res] at hb ⊢
        rcases (hb3_act_iff b).mp hb with rfl | rfl | ⟨hb_old, hbS⟩
        · rw [hb3_L]; dsimp only [bxL1, bxL0]
          have hsubS := inv.ubox_sub bStar hbS_act a
          have hsubL := hbbL_sub_bS a
          refine ⟨hsubS.1.trans hsubL.1, ?_⟩
          by_cases ha : a = aStar
          · subst ha; rw [vget_vset_self]
            obtain ⟨j, hbj, hhi_j⟩ := (hbbL_spec aStar).2.2.1
            linarith [((hboxOf'_L j).mp hbj).2]
          · rw [vget_vset_ne _ _ (Ne.symm ha)]; exact hsubL.2.trans hsubS.2
        · rw [hb3_R]; dsimp only [bxR1, bxR0]
          have hsubS := inv.ubox_sub bStar hbS_act a
          have hsubR := hbbR_sub_bS a
          refine ⟨?_, hsubR.2.trans hsubS.2⟩
          by_cases ha : a = aStar
          · subst ha; rw [vget_vset_self]
            obtain ⟨i, hbi, hlo_i⟩ := (hbbR_spec aStar).2.1
            linarith [((hboxOf'_R i).mp hbi).2]
          · rw [vget_vset_ne _ _ (Ne.symm ha)]; exact hsubS.1.trans hsubR.1
        · have hot := hb3_ot_flds b hbS (hidL_ne_act b hb_old) (hidR_ne_act b hb_old)
          rw [hot.2.2.2.2.2.1, hot.2.2.2.2.2.2.1, hot.2.2.2.2.2.2.2.1, hot.2.2.2.2.2.2.2.2.1]
          exact inv.ubox_sub b hb_old a
      ubox_disj := fun b₁ b₂ h1 h2 hne ↦ by
        dsimp only [res] at h1 h2 ⊢
        have hub_subS : ∀ c, (c = idL ∨ c = idR) → ∀ a,
            vget bxS.ulo a ≤ vget (vget boxes3 c).ulo a ∧
            vget (vget boxes3 c).uhi a ≤ vget bxS.uhi a := by
          intro c hc a
          have hsubS := inv.ubox_sub bStar hbS_act a
          rcases hc with rfl | rfl
          · rw [hb3_L]; dsimp only [bxL1, bxL0]; refine ⟨le_rfl, ?_⟩
            by_cases ha : a = aStar
            · subst ha; rw [vget_vset_self]; linarith
            · rw [vget_vset_ne _ _ (Ne.symm ha)]
          · rw [hb3_R]; dsimp only [bxR1, bxR0]; refine ⟨?_, le_rfl⟩
            by_cases ha : a = aStar
            · subst ha; rw [vget_vset_self]; linarith
            · rw [vget_vset_ne _ _ (Ne.symm ha)]
        rcases (hb3_act_iff b₁).mp h1 with rfl | rfl | ⟨h1_old, h1S⟩ <;>
        rcases (hb3_act_iff b₂).mp h2 with rfl | rfl | ⟨h2_old, h2S⟩
        · exact absurd rfl hne
        · refine ⟨aStar, Or.inl ?_⟩
          rw [hb3_L, hb3_R]; simp [bxL1, bxL0, bxR1, bxR0, vget_vset_self]
        · obtain ⟨a, ha | ha⟩ := inv.ubox_disj bStar b₂ hbS_act h2_old h2S.symm
          · refine ⟨a, Or.inl ?_⟩
            rw [(hb3_ot_flds b₂ h2S (hidL_ne_act b₂ h2_old)
              (hidR_ne_act b₂ h2_old)).2.2.2.2.2.2.2.1]
            exact (hub_subS idL (Or.inl rfl) a).2.trans ha
          · refine ⟨a, Or.inr ?_⟩
            rw [(hb3_ot_flds b₂ h2S (hidL_ne_act b₂ h2_old)
              (hidR_ne_act b₂ h2_old)).2.2.2.2.2.2.2.2.1]
            exact ha.trans (hub_subS idL (Or.inl rfl) a).1
        · refine ⟨aStar, Or.inr ?_⟩
          rw [hb3_L, hb3_R]; simp [bxL1, bxL0, bxR1, bxR0, vget_vset_self]
        · exact absurd rfl hne
        · obtain ⟨a, ha | ha⟩ := inv.ubox_disj bStar b₂ hbS_act h2_old h2S.symm
          · refine ⟨a, Or.inl ?_⟩
            rw [(hb3_ot_flds b₂ h2S (hidL_ne_act b₂ h2_old)
              (hidR_ne_act b₂ h2_old)).2.2.2.2.2.2.2.1]
            exact (hub_subS idR (Or.inr rfl) a).2.trans ha
          · refine ⟨a, Or.inr ?_⟩
            rw [(hb3_ot_flds b₂ h2S (hidL_ne_act b₂ h2_old)
              (hidR_ne_act b₂ h2_old)).2.2.2.2.2.2.2.2.1]
            exact ha.trans (hub_subS idR (Or.inr rfl) a).1
        · obtain ⟨a, ha | ha⟩ := inv.ubox_disj b₁ bStar h1_old hbS_act h1S
          · refine ⟨a, Or.inl ?_⟩
            rw [(hb3_ot_flds b₁ h1S (hidL_ne_act b₁ h1_old)
              (hidR_ne_act b₁ h1_old)).2.2.2.2.2.2.2.2.1]
            exact ha.trans (hub_subS idL (Or.inl rfl) a).1
          · refine ⟨a, Or.inr ?_⟩
            rw [(hb3_ot_flds b₁ h1S (hidL_ne_act b₁ h1_old)
              (hidR_ne_act b₁ h1_old)).2.2.2.2.2.2.2.1]
            exact (hub_subS idL (Or.inl rfl) a).2.trans ha
        · obtain ⟨a, ha | ha⟩ := inv.ubox_disj b₁ bStar h1_old hbS_act h1S
          · refine ⟨a, Or.inl ?_⟩
            rw [(hb3_ot_flds b₁ h1S (hidL_ne_act b₁ h1_old)
              (hidR_ne_act b₁ h1_old)).2.2.2.2.2.2.2.2.1]
            exact ha.trans (hub_subS idR (Or.inr rfl) a).1
          · refine ⟨a, Or.inr ?_⟩
            rw [(hb3_ot_flds b₁ h1S (hidL_ne_act b₁ h1_old)
              (hidR_ne_act b₁ h1_old)).2.2.2.2.2.2.2.1]
            exact (hub_subS idR (Or.inr rfl) a).2.trans ha
        · obtain ⟨a, ha | ha⟩ := inv.ubox_disj b₁ b₂ h1_old h2_old hne
          · refine ⟨a, Or.inl ?_⟩
            rw [(hb3_ot_flds b₁ h1S (hidL_ne_act b₁ h1_old)
                (hidR_ne_act b₁ h1_old)).2.2.2.2.2.2.2.2.1,
              (hb3_ot_flds b₂ h2S (hidL_ne_act b₂ h2_old)
                (hidR_ne_act b₂ h2_old)).2.2.2.2.2.2.2.1]
            exact ha
          · refine ⟨a, Or.inr ?_⟩
            rw [(hb3_ot_flds b₂ h2S (hidL_ne_act b₂ h2_old)
                (hidR_ne_act b₂ h2_old)).2.2.2.2.2.2.2.2.1,
              (hb3_ot_flds b₁ h1S (hidL_ne_act b₁ h1_old)
                (hidR_ne_act b₁ h1_old)).2.2.2.2.2.2.2.1]
            exact ha
      ubox_side := fun b b' hb hb' a ↦ by
        dsimp only [res] at hb hb' ⊢
        have hdm_le : (vget boxes3 b').dmax ≤ bxS.dmax := by
          rcases (hb3_act_iff b').mp hb' with rfl | rfl | ⟨ho, hS⟩
          · rw [hb3_L]; exact hdmaxL_le_bS
          · rw [hb3_R]; exact hdmaxR_le_bS
          · rw [(hb3_ot_flds b' hS (hidL_ne_act b' ho) (hidR_ne_act b' ho)).2.2.2.2.2.2.2.2.2.1]
            exact hmax_dmax b' ho
        have hge_half : bxS.dmax / 2 ≤
            vget (vget boxes3 b).uhi a - vget (vget boxes3 b).ulo a := by
          rcases (hb3_act_iff b).mp hb with rfl | rfl | ⟨hb_old, hbS⟩
          · rw [hb3_L]; dsimp only [bxL1, bxL0]
            by_cases ha : a = aStar
            · subst ha; rw [vget_vset_self]
              have hax := inv.bbox_longAxis bStar hbS_act
              have hsub := (inv.ubox_sub bStar hbS_act aStar).1
              dsimp only [mid]; linarith
            · rw [vget_vset_ne _ _ (Ne.symm ha)]
              exact inv.ubox_side bStar bStar hbS_act hbS_act a
          · rw [hb3_R]; dsimp only [bxR1, bxR0]
            by_cases ha : a = aStar
            · subst ha; rw [vget_vset_self]
              have hax := inv.bbox_longAxis bStar hbS_act
              have hsub := (inv.ubox_sub bStar hbS_act aStar).2
              dsimp only [mid]; linarith
            · rw [vget_vset_ne _ _ (Ne.symm ha)]
              exact inv.ubox_side bStar bStar hbS_act hbS_act a
          · have hot := hb3_ot_flds b hbS (hidL_ne_act b hb_old) (hidR_ne_act b hb_old)
            rw [hot.2.2.2.2.2.2.2.1, hot.2.2.2.2.2.2.2.2.1]
            exact inv.ubox_side b bStar hb_old hbS_act a
        linarith
      near_nd := fun b hb h2 ↦ by
        dsimp only [res] at hb h2 ⊢
        rcases (hb3_act_iff b).mp hb with rfl | rfl | ⟨hb_old, hbS⟩
        · rw [hb3_L] at h2 ⊢; dsimp only [bxL1, bxL0, nearL] at h2 ⊢
          rw [ite_eq_left h2]; exact hfL_nd (List.nodup_cons.mpr ⟨hRnot_nearS, hnearS_nd⟩)
        · rw [hb3_R] at h2 ⊢; dsimp only [bxR1, bxR0, nearR] at h2 ⊢
          rw [ite_eq_left h2]; exact hfR_nd (List.nodup_cons.mpr ⟨hLnot_nearS, hnearS_nd⟩)
        · have hbL := hidL_ne_act b hb_old
          have hbR := hidR_ne_act b hb_old
          rw [hb3_ot b hbL hbR]
          by_cases hbm : b ∈ bxS.near
          · exact hb2_nd b hbm
          · rw [hb2_ot b hbm, hboxes1_ot b hbS hbL hbR]
            rw [(hb3_ot_flds b hbS hbL hbR).2.1] at h2
            exact inv.near_nd b hb_old h2
      near_iff := fun b hb h2 c ↦ by
        dsimp only [res] at hb h2 ⊢
        have hlo3 : ∀ x, vget (vget boxes3 x).lo = vget (vget boxes2 x).lo ∧
            vget (vget boxes3 x).hi = vget (vget boxes2 x).hi ∧
            (vget boxes3 x).dmax = (vget boxes2 x).dmax := fun x ↦ by
          by_cases hxL : x = idL
          · subst hxL; rw [hb3_L, hb2_L]; exact ⟨rfl, rfl, rfl⟩
          · by_cases hxR : x = idR
            · subst hxR; rw [hb3_R, hb2_R]; exact ⟨rfl, rfl, rfl⟩
            · rw [hb3_ot x hxL hxR]; exact ⟨rfl, rfl, rfl⟩
        rcases (hb3_act_iff b).mp hb with rfl | rfl | ⟨hb_old, hbS⟩
        · rw [hb3_L] at h2 ⊢; dsimp only [bxL1, bxL0, nearL] at h2 ⊢
          rw [ite_eq_left h2, hfL_iff c, (hlo3 c).1, (hlo3 c).2.1, hb2_L]
          constructor
          · rintro ⟨hmem, hdist⟩
            refine ⟨?_, ?_, hdist⟩
            · rcases List.mem_cons.mp hmem with rfl | hcn
              · exact (hb3_act_iff idR).mpr (Or.inr (Or.inl rfl))
              · obtain ⟨hca, hcS, _, _⟩ := hnearS_props c hcn
                exact (hb3_act_iff c).mpr (Or.inr (Or.inr ⟨hca, hcS⟩))
            · rcases List.mem_cons.mp hmem with rfl | hcn
              · exact hidLR.symm
              · exact (hnearS_props c hcn).2.2.1
          · rintro ⟨hc_act, hcL, hdist⟩
            refine ⟨?_, hdist⟩
            rcases (hb3_act_iff c).mp hc_act with rfl | rfl | ⟨hc_old, hcS⟩
            · exact absurd rfl hcL
            · exact List.mem_cons_self
            · refine List.mem_cons_of_mem _
                ((inv.near_iff bStar hbS_act hbS_2 c).mpr ⟨hc_old, hcS, ?_⟩)
              have hmono : boxesDistInf (vget bxS.lo) (vget bxS.hi)
                  (vget (vget st.boxes c).lo) (vget (vget st.boxes c).hi) ≤
                  boxesDistInf (vget loL) (vget hiL)
                  (vget (vget st.boxes c).lo) (vget (vget st.boxes c).hi) :=
                boxesDistInf_mono hbbL_sub_bS
              have hcb : (vget boxes2 c).lo = (vget st.boxes c).lo ∧
                  (vget boxes2 c).hi = (vget st.boxes c).hi := by
                have h2c := hb2_flds c
                rw [hboxes1_ot c hcS (hidL_ne_act c hc_old) (hidR_ne_act c hc_old)] at h2c
                exact ⟨h2c.2.2.2.2.2.1, h2c.2.2.2.2.2.2.1⟩
              rw [hcb.1, hcb.2] at hdist
              have ht_nn : 0 ≤ tR := by dsimp only [tR]; positivity
              exact hmono.trans (hdist.trans (mul_le_mul_of_nonneg_left hdmaxL_le_bS ht_nn))
        · rw [hb3_R] at h2 ⊢; dsimp only [bxR1, bxR0, nearR] at h2 ⊢
          rw [ite_eq_left h2, hfR_iff c, (hlo3 c).1, (hlo3 c).2.1, hb2_R]
          constructor
          · rintro ⟨hmem, hdist⟩
            refine ⟨?_, ?_, hdist⟩
            · rcases List.mem_cons.mp hmem with rfl | hcn
              · exact (hb3_act_iff idL).mpr (Or.inl rfl)
              · obtain ⟨hca, hcS, _, _⟩ := hnearS_props c hcn
                exact (hb3_act_iff c).mpr (Or.inr (Or.inr ⟨hca, hcS⟩))
            · rcases List.mem_cons.mp hmem with rfl | hcn
              · exact hidLR
              · exact (hnearS_props c hcn).2.2.2
          · rintro ⟨hc_act, hcR, hdist⟩
            refine ⟨?_, hdist⟩
            rcases (hb3_act_iff c).mp hc_act with rfl | rfl | ⟨hc_old, hcS⟩
            · exact List.mem_cons_self
            · exact absurd rfl hcR
            · refine List.mem_cons_of_mem _
                ((inv.near_iff bStar hbS_act hbS_2 c).mpr ⟨hc_old, hcS, ?_⟩)
              have hmono : boxesDistInf (vget bxS.lo) (vget bxS.hi)
                  (vget (vget st.boxes c).lo) (vget (vget st.boxes c).hi) ≤
                  boxesDistInf (vget loR) (vget hiR)
                  (vget (vget st.boxes c).lo) (vget (vget st.boxes c).hi) :=
                boxesDistInf_mono hbbR_sub_bS
              have hcb : (vget boxes2 c).lo = (vget st.boxes c).lo ∧
                  (vget boxes2 c).hi = (vget st.boxes c).hi := by
                have h2c := hb2_flds c
                rw [hboxes1_ot c hcS (hidL_ne_act c hc_old) (hidR_ne_act c hc_old)] at h2c
                exact ⟨h2c.2.2.2.2.2.1, h2c.2.2.2.2.2.2.1⟩
              rw [hcb.1, hcb.2] at hdist
              have ht_nn : 0 ≤ tR := by dsimp only [tR]; positivity
              exact hmono.trans (hdist.trans (mul_le_mul_of_nonneg_left hdmaxR_le_bS ht_nn))
        · have hbL := hidL_ne_act b hb_old
          have hbR := hidR_ne_act b hb_old
          have hotb := hb3_ot_flds b hbS hbL hbR
          rw [hotb.2.1] at h2
          rw [hotb.2.2.2.2.2.1, hotb.2.2.2.2.2.2.1, hotb.2.2.2.2.2.2.2.2.2.1, hb3_ot b hbL hbR]
          by_cases hbm : b ∈ bxS.near
          · rw [hb2_iff b hbm (by rw [hboxes1_ot b hbS hbL hbR]; exact h2) c,
              hboxes1_ot b hbS hbL hbR, hboxes1_L, hboxes1_R, inv.near_iff b hb_old h2 c,
              hb3_act_iff c]
            by_cases hcL : c = idL
            · subst hcL; simp [hb3_L, hidL_inact, hidLR, hbL.symm, bxL1, bxL0, tR]
            · by_cases hcR : c = idR
              · subst hcR; simp [hb3_R, hidR_inact, hidLR.symm, hbR.symm, bxR1, bxR0, tR]
              · by_cases hcS : c = bStar
                · subst hcS; simp [hcL, hcR]
                · have hotc := hb3_ot_flds c hcS hcL hcR
                  simp [hcL, hcR, hcS, hotc.2.2.2.2.2.1, hotc.2.2.2.2.2.2.1]
          · rw [hb2_ot b hbm, hboxes1_ot b hbS hbL hbR, inv.near_iff b hb_old h2 c, hb3_act_iff c]
            have hgt_bS : tR * bxS.dmax < boxesDistInf (vget bxS.lo) (vget bxS.hi)
                (vget (vget st.boxes b).lo) (vget (vget st.boxes b).hi) := by
              by_contra hle; push Not at hle
              exact hbm ((inv.near_iff bStar hbS_act hbS_2 b).mpr ⟨hb_old, hbS, hle⟩)
            have hdm_b := hmax_dmax b hb_old
            have ht_nn : 0 ≤ tR := by dsimp only [tR]; positivity
            have hmul_b : tR * (vget st.boxes b).dmax ≤ tR * bxS.dmax :=
              mul_le_mul_of_nonneg_left hdm_b ht_nn
            by_cases hcL : c = idL
            · subst hcL
              have hgtL : ¬ boxesDistInf (vget (vget st.boxes b).lo) (vget (vget st.boxes b).hi)
                  (vget (vget boxes3 idL).lo) (vget (vget boxes3 idL).hi) ≤
                  (2 * (CS.ML : ℝ) * (CS.MU : ℝ)) * (vget st.boxes b).dmax := by
                rw [hb3_L]
                have hmono : boxesDistInf (vget bxS.lo) (vget bxS.hi)
                    (vget (vget st.boxes b).lo) (vget (vget st.boxes b).hi) ≤
                    boxesDistInf (vget loL) (vget hiL)
                    (vget (vget st.boxes b).lo) (vget (vget st.boxes b).hi) :=
                  boxesDistInf_mono hbbL_sub_bS
                rw [boxesDistInf_comm (vget (vget st.boxes b).lo)]
                dsimp only [bxL1, bxL0, tR] at hgt_bS hmul_b ⊢; linarith
              simp [hidL_inact, hgtL]
            · by_cases hcR : c = idR
              · subst hcR
                have hgtR : ¬ boxesDistInf (vget (vget st.boxes b).lo) (vget (vget st.boxes b).hi)
                    (vget (vget boxes3 idR).lo) (vget (vget boxes3 idR).hi) ≤
                    (2 * (CS.ML : ℝ) * (CS.MU : ℝ)) * (vget st.boxes b).dmax := by
                  rw [hb3_R]
                  have hmono : boxesDistInf (vget bxS.lo) (vget bxS.hi)
                      (vget (vget st.boxes b).lo) (vget (vget st.boxes b).hi) ≤
                      boxesDistInf (vget loR) (vget hiR)
                      (vget (vget st.boxes b).lo) (vget (vget st.boxes b).hi) :=
                    boxesDistInf_mono hbbR_sub_bS
                  rw [boxesDistInf_comm (vget (vget st.boxes b).lo)]
                  dsimp only [bxR1, bxR0, tR] at hgt_bS hmul_b ⊢; linarith
                simp [hidR_inact, hgtR]
              · by_cases hcS : c = bStar
                · subst hcS
                  have hgtS : ¬ boxesDistInf (vget (vget st.boxes b).lo)
                      (vget (vget st.boxes b).hi) (vget bxS.lo) (vget bxS.hi) ≤
                      (2 * (CS.ML : ℝ) * (CS.MU : ℝ)) * (vget st.boxes b).dmax := by
                    rw [boxesDistInf_comm (vget (vget st.boxes b).lo)]
                    dsimp only [tR] at hgt_bS hmul_b ⊢; linarith
                  exact ⟨fun h ↦ absurd h.2.2 hgtS, fun h ↦ by simp [hcL, hcR] at h⟩
                · have hotc := hb3_ot_flds c hcS hcL hcR
                  simp [hcL, hcR, hcS, hotc.2.2.2.2.2.1, hotc.2.2.2.2.2.2.1]
      active_count_eq := by
        rw [activeCount_eq]
        exact filter_card_replace_three
          (fun c : Fin (2 * n) ↦ (vget st.boxes c).active = true)
          (fun c : Fin (2 * n) ↦ (vget boxes3 c).active = true)
          bStar idL idR hbS_ne_L hbS_ne_R hidLR hbS_act
          (by simp [hidL_inact]) (by simp [hidR_inact])
          (by simp [hb3_act_iff, hbS_ne_L, hbS_ne_R])
          (by simp [hb3_act_iff]) (by simp [hb3_act_iff])
          (fun c hcS hcL hcR ↦ by simp [hb3_act_iff, hcS, hcL, hcR])
      pot_drop := by
        rw [boxPot_eq]
        have hsum3 := sum_replace_three
          (fun c : Fin (2 * n) ↦ splitPot (vget boxes3 c).cnt)
          (fun c : Fin (2 * n) ↦ splitPot (vget st.boxes c).cnt)
          bStar idL idR hbS_ne_L hbS_ne_R hidLR
          (fun c hcS hcL hcR ↦ by rw [(hb3_ot_flds c hcS hcL hcR).2.1])
        rw [hb3_S, hb3_L, hb3_R, (inv.inactive_clean idL hidL_inact).1,
          (inv.inactive_clean idR hidR_inact).1] at hsum3
        simp only [bxSDead, bxL1, bxL0, bxR1, bxR0, splitPot_zero, add_zero] at hsum3
        have hdrop := splitPot_drop_ge hcntL_pos hcntR_pos
        rw [hcnt_sum] at hdrop
        have hmin_cast : (m : ℝ) = min (cntL : ℝ) (cntR : ℝ) := by
          rw [hm_min]; exact_mod_cast Nat.cast_min cntL cntR
        dsimp only [res]; rw [hmin_cast]; linarith
      attr_sum_eq := by
        rw [attrSum_eq]
        have hsum3 := sum_replace_three
          (fun c : Fin (2 * n) ↦ (vget boxes3 c).attractors.length)
          (fun c : Fin (2 * n) ↦ (vget st.boxes c).attractors.length)
          bStar idL idR hbS_ne_L hbS_ne_R hidLR
          (fun c hcS hcL hcR ↦ by rw [(hb3_ot_flds c hcS hcL hcR).2.2.2.2.2.2.2.2.2.2.2])
        rw [hb3_S, hb3_L, hb3_R, (inv.inactive_clean idL hidL_inact).2,
          (inv.inactive_clean idR hidR_inact).2] at hsum3
        simp only [bxSDead, bxL1, bxL0, bxR1, bxR0, List.length_nil, add_zero] at hsum3
        exact hsum3 }
  have hcost : (vaidyaSplitGeomM hn hd tR coordM st bStar hnext).countQueries (RealOp.honest inp) ≤
      m * (2 * Bc + 3 + d * (Bc + 4 + 2 * Nat.clog 2 n)) +
      vaidyaNearCap d CS.ML CS.MU * (vaidyaNearCap d CS.ML CS.MU + 12 * d + 6) +
      2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (6 * d + 4)) +
      2 * (d * (2 * Bc + 3) + (2 * Bc + 2)) + d + 2 * Bc + 6 := by
    have hc_nL : (optFilterNearChildM (Q := Q) cntL tR idL boxes2 (idR :: bxS.near)).countQueries
        (RealOp.honest inp) ≤ (bxS.near.length + 1) * (6 * d + 4) := by
      unfold optFilterNearChildM; split_ifs
      · simpa [List.length_cons] using hfL_c
      · simp
    have hc_nR : (optFilterNearChildM (Q := Q) cntR tR idR boxes2 (idL :: bxS.near)).countQueries
        (RealOp.honest inp) ≤ (bxS.near.length + 1) * (6 * d + 4) := by
      unfold optFilterNearChildM; split_ifs
      · simpa [List.length_cons] using hfR_c
      · simp
    have hclog_m : Nat.clog 2 m ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hm_le_n
    have hsplit_c' : d * (m * (Bc + 4 + 2 * Nat.clog 2 m) + 1) ≤
        d * (m * (Bc + 4 + 2 * Nat.clog 2 n) + 1) :=
      Nat.mul_le_mul_left d (Nat.add_le_add_right
        (Nat.mul_le_mul_left m (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hclog_m) (Bc + 4))) 1)
    have hsplit_expand : m * (2 * Bc + 3 + d * (Bc + 4 + 2 * Nat.clog 2 n)) + d + (2 * Bc + 3) =
        (m + 1) * (2 * Bc + 3) + d * (m * (Bc + 4 + 2 * Nat.clog 2 n) + 1) := by ring
    have hpeer_c' : bxS.near.length * (vaidyaNearCap d CS.ML CS.MU + 12 * d + 6) ≤
        vaidyaNearCap d CS.ML CS.MU * (vaidyaNearCap d CS.ML CS.MU + 12 * d + 6) :=
      Nat.mul_le_mul_right _ hnearS_len
    have hnf_c' : (bxS.near.length + 1) * (6 * d + 4) ≤
        (vaidyaNearCap d CS.ML CS.MU + 1) * (6 * d + 4) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hnearS_len 1)
    have hscan_c' : (dllScanSplitM (vget st.dlls aStar) (fun x ↦ coordM x aStar) mid bxS.cnt
        (vget bxS.heads aStar) (vget bxS.tails aStar)).countQueries (RealOp.honest inp) ≤
        (m + 1) * (2 * Bc + 3) := by
      rw [hsm_len]; exact hscan_c
    unfold vaidyaSplitGeomM
    dsimp -zetaDelta only
    rw [FreeM.countQueries_bind, cost_rAdd, eval_rAdd,
      FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_ofNat,
      FreeM.countQueries_bind, cost_rDiv, eval_rDiv,
      FreeM.countQueries_bind, hscan_ev, FreeM.countQueries_bind, hsplit_ev,
      FreeM.countQueries_bind, hbbL_ev, FreeM.countQueries_bind, hbbR_ev,
      FreeM.countQueries_bind, hup_ev, FreeM.countQueries_bind, hnearL_eq,
      FreeM.countQueries_bind, hnearR_eq, FreeM.countQueries_pure]
    have htotal : 1 + (1 + (1 +
        ((dllScanSplitM (vget st.dlls aStar) (fun x ↦ coordM x aStar) mid bxS.cnt
          (vget bxS.heads aStar) (vget bxS.tails aStar)).countQueries (RealOp.honest inp) +
        ((dllSplitAxesM coordM smallList st.dlls bxS.heads bxS.tails).countQueries
          (RealOp.honest inp) +
        ((boxBBoxM hd coordM headsL tailsL p0).countQueries (RealOp.honest inp) +
        ((boxBBoxM hd coordM headsR tailsR p0).countQueries (RealOp.honest inp) +
        ((updateNearPeersM (Q := Q) tR bStar idL idR bxS.near boxes1).countQueries
          (RealOp.honest inp) +
        ((optFilterNearChildM (Q := Q) cntL tR idL boxes2 (idR :: bxS.near)).countQueries
          (RealOp.honest inp) +
        ((optFilterNearChildM (Q := Q) cntR tR idR boxes2 (idL :: bxS.near)).countQueries
          (RealOp.honest inp) + 0))))))))) ≤
        m * (2 * Bc + 3 + d * (Bc + 4 + 2 * Nat.clog 2 n)) +
        vaidyaNearCap d CS.ML CS.MU * (vaidyaNearCap d CS.ML CS.MU + 12 * d + 6) +
        2 * ((vaidyaNearCap d CS.ML CS.MU + 1) * (6 * d + 4)) +
        2 * (d * (2 * Bc + 3) + (2 * Bc + 2)) + d + 2 * Bc + 6 := by
      omega
    exact htotal
  dsimp only
  rw [hev]
  exact ⟨⟨boxOf', hspec⟩, hcost⟩

end GeomProof

end Papers.arxiv_1607_02184
