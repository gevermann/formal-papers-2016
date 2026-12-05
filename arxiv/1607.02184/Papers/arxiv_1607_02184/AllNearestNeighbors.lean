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

public import Papers.arxiv_1607_02184.VaidyaStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vaidya All-Nearest-Neighbors Algorithm (`O(n log^2 n)` Real-RAM)

Completes Vaidya's box-splitting all-nearest-neighbors algorithm (`main.tex:526-527`) for any
`d`-dimensional coordinate-equipped normed space (`CoordSpace d E`, covering both Euclidean space
`ℝ^d` and arbitrary convex distance functions `ConvexDistSpace B`).

Iterating `vaidyaStepM` for at most `n` steps from `vaidyaInitM` splits every non-singleton box
into `n` active singletons (since `activeCount` begins at `1`, increases by `1` per split, and
never exceeds `n`), guaranteeing `heap.peekMin = none` and exact nearest-neighbor distances at
termination. Telescoping the single-step potential bound of `vaidyaStepM_spec_and_cost` yields an
explicit `O(n log^2 n)` Real-RAM query bound, which is `o(n^{2 - 1/d})` for all `d ≥ 2`.

## Main definitions

* `vaidyaLoopM`: bounded split loop terminating as soon as the non-singleton heap empties.
* `allNearestNeighborsM`: full all-nearest-neighbors algorithm in `RealM`.
* `vaidyaConst`: explicit nonnegative dimension- and metric-constant factor for the query bound.

## Main results

* `vaidyaLoopM_spec_and_cost`: loop invariant, termination, and telescoped potential bound.
* `allNearestNeighborsM_spec_and_cost`: exact `nearestNeighborDist` correctness and
  `O(n log^2 n)` Real-RAM query bound.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow Finset

/-! ### Loop & All-Nearest-Neighbors Algorithm -/

section LoopDefs

/-- Run up to `fuel` iterations of `vaidyaStepM`, stopping early once the heap is empty. -/
def vaidyaLoopM {R Q : Type} {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (tR muR z0 : R)
    (coordM : Fin n → Fin d → RealM R Q R)
    (distM : Fin n → Fin n → RealM R Q R) :
    ℕ → VaidyaState R n d → RealM R Q (VaidyaState R n d)
  | 0, st => pure st
  | fuel + 1, st => do
    let r ← vaidyaStepM hn hd tR muR z0 coordM distM st
    if r.1 then vaidyaLoopM hn hd tR muR z0 coordM distM fuel r.2 else pure r.2

/-- Complete Vaidya box-splitting all-nearest-neighbors algorithm in `RealM`. Given coordinate
and distance oracles for `n ≥ 2` distinct points in a `d`-dimensional `CoordSpace` with norm
equivalence constants `(ml, mu)`, returns a `Vector R n` of exact nearest-neighbor distances. -/
def allNearestNeighborsM {R Q : Type} {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (ml mu : ℕ)
    (coordM : Fin n → Fin d → RealM R Q R)
    (distM : Fin n → Fin n → RealM R Q R) : RealM R Q (Vector R n) := do
  let z0 ← rOfNat 0
  let muR ← rOfNat mu
  let tR ← rOfNat (2 * ml * mu)
  let st0 ← vaidyaInitM hn hd coordM distM
  let stF ← vaidyaLoopM hn hd tR muR z0 coordM distM n st0
  pure stF.est

/-- Explicit nonnegative constant factor in the `O(n log^2 n)` query bound for
`allNearestNeighborsM`. -/
@[expose]
noncomputable def vaidyaConst (d ML MU Bc Bd : ℕ) : ℝ :=
  let cInv : ℝ := 1 / (Real.log 2) ^ 2
  cInv * ((Bd + 1 + d * (Bc + 3) + 2 * Bc + 3 + d * (Bc + 4) +
    vaidyaStepFixed d ML MU Bc Bd : ℕ) : ℝ) +
  cInv * ((8 * d + 48 : ℕ) : ℝ) +
  ((d * (2 * Bc + 6) + 2 * Bc + 12 : ℕ) : ℝ)

theorem vaidyaConst_nonneg (d ML MU Bc Bd : ℕ) :
    0 ≤ vaidyaConst d ML MU Bc Bd := by
  unfold vaidyaConst
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

end LoopDefs

/-! ### Logarithmic Helpers & Correctness / Cost Proofs -/

section LoopProofs

private theorem clog_two_le_log_div {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 2 / Real.log 2 * Real.log (n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1_le_clog : 1 ≤ Nat.clog 2 n := by
    by_contra h
    have h0 : Nat.clog 2 n = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) n
    rw [h0] at hle; omega
  have hlt_pow : 2 ^ (Nat.clog 2 n - 1) < n := by
    have h := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
    simpa [Nat.pred_eq_sub_one] using h
  have hpow_pos : (0 : ℝ) < ((2 ^ (Nat.clog 2 n - 1) : ℕ) : ℝ) := by positivity
  have hltR : ((2 ^ (Nat.clog 2 n - 1) : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hlt_pow
  have hlog_lt : Real.log ((2 ^ (Nat.clog 2 n - 1) : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.log_lt_log hpow_pos hltR).le
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_lt
  have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) h1_le_clog
  rw [hsub] at hlog_lt
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hmul : (Nat.clog 2 n : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by linarith
  have hdiv := (le_div_iff₀ hlog2_pos).mpr hmul
  linarith [show 2 * Real.log (n : ℝ) / Real.log 2 = 2 / Real.log 2 * Real.log (n : ℝ) by ring]

private theorem clog_two_mul_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (2 * n + 1) ≤ Nat.clog 2 n + 2 := by
  rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
  have hle := Nat.le_pow_clog (by norm_num : 1 < 2) n
  have hpow : 2 ^ (Nat.clog 2 n + 2) = 4 * 2 ^ Nat.clog 2 n := by ring
  omega

private theorem peekMin_none_of_activeCount_eq {n d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {CS : CoordSpace d E}
    {p : Fin n → E} {st : VaidyaState ℝ n d} {boxOf : Fin n → Fin (2 * n)}
    (inv : VaidyaInv CS p st boxOf) (hfull : activeCount st = n) :
    st.heap.peekMin = none := by
  classical
  have hno_two : ∀ b : Fin (2 * n), (vget st.boxes b).active = true →
      ¬ (2 ≤ (vget st.boxes b).cnt) := by
    intro b hb h2
    let S : Finset (Fin (2 * n)) :=
      Finset.univ.filter fun c : Fin (2 * n) ↦ (vget st.boxes c).active = true
    have hbS : b ∈ S := by simp [S, hb]
    have hsum_eq : ∑ c ∈ S, (vget st.boxes c).cnt = n := inv.sum_cnt_eq
    have hS_card : S.card = n := hfull
    have hge : S.card + 1 ≤ ∑ c ∈ S, (vget st.boxes c).cnt := by
      have hdecomp := Finset.add_sum_erase S (fun c ↦ (vget st.boxes c).cnt) hbS
      have hrest : (S.erase b).card ≤ ∑ c ∈ S.erase b, (vget st.boxes c).cnt := by
        simpa using Finset.card_nsmul_le_sum (S.erase b) (fun c ↦ (vget st.boxes c).cnt) 1
          (fun c hc ↦ (inv.active_cnt c (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).2).2.1)
      have herase : (S.erase b).card + 1 = S.card := Finset.card_erase_add_one hbS
      omega
    omega
  cases hp : st.heap.peekMin with
  | none => rfl
  | some pTop =>
    obtain ⟨hm, _, _⟩ := inv.heap_valid.peekMin_spec.2 pTop.1 pTop.2 hp
    obtain ⟨hact, h2⟩ := (inv.heap_mem pTop.1).mp hm
    exact absurd h2 (hno_two pTop.1 hact)

/-- Loop invariant, guaranteed termination when `n - activeCount st ≤ fuel`, and telescoped
potential-amortized query bound for `vaidyaLoopM`. -/
theorem vaidyaLoopM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d Bc Bd : ℕ}
    (hn : 2 ≤ n) (hd : 1 ≤ d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {p : Fin n → E} (hinj : Function.Injective p)
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hc_ev : ∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (p v) a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (p u) (p v))
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    (fuel : ℕ) :
    ∀ (st : VaidyaState ℝ n d) (boxOf : Fin n → Fin (2 * n)),
      VaidyaInv CS p st boxOf →
      n - activeCount st ≤ fuel →
      let tR : ℝ := 2 * (CS.ML : ℝ) * (CS.MU : ℝ)
      let muR : ℝ := (CS.MU : ℝ)
      let stF := (vaidyaLoopM hn hd tR muR 0 coordM distM fuel st).eval (RealOp.honest inp)
      (∃ boxOfF, VaidyaInv CS p stF boxOfF ∧ stF.heap.peekMin = none) ∧
      ((vaidyaLoopM hn hd tR muR 0 coordM distM fuel st).countQueries (RealOp.honest inp) : ℝ) +
          vaidyaPot n d Bc Bd stF ≤
        vaidyaPot n d Bc Bd st +
          (fuel : ℝ) *
            ((vaidyaStepFixed d CS.ML CS.MU Bc Bd + 9 * Nat.clog 2 (2 * n + 1) : ℕ) : ℝ) := by
  induction fuel with
  | zero =>
    intro st boxOf inv hfuel
    have hac_le : activeCount st ≤ n := inv.activeCount_le
    have hfull : activeCount st = n := by omega
    have hdone : st.heap.peekMin = none := peekMin_none_of_activeCount_eq inv hfull
    simp only [vaidyaLoopM, FreeM.eval_pure, FreeM.countQueries_pure, Nat.cast_zero, zero_add,
      zero_mul, add_zero]
    exact ⟨⟨boxOf, inv, hdone⟩, le_rfl⟩
  | succ fuel ih =>
    intro st boxOf inv hfuel
    let tR : ℝ := 2 * (CS.ML : ℝ) * (CS.MU : ℝ)
    let muR : ℝ := (CS.MU : ℝ)
    let Cstep : ℝ :=
      ((vaidyaStepFixed d CS.ML CS.MU Bc Bd + 9 * Nat.clog 2 (2 * n + 1) : ℕ) : ℝ)
    have hCstep_nn : 0 ≤ Cstep := Nat.cast_nonneg _
    obtain ⟨hfalse, htrue, hstep_cost⟩ := vaidyaStepM_spec_and_cost (Q := Q) inp hn hd CS hinj
      hc_ev hcB hd_ev hdB inv
    set r := (vaidyaStepM hn hd tR muR 0 coordM distM st).eval (RealOp.honest inp)
    have hr_ev : (vaidyaStepM hn hd tR muR 0 coordM distM st).eval (RealOp.honest inp) = r := rfl
    cases hr1 : r.1 with
    | false =>
      obtain ⟨hdone, hr2_eq⟩ := hfalse hr1
      have hev : (vaidyaLoopM hn hd tR muR 0 coordM distM (fuel + 1) st).eval
          (RealOp.honest inp) = st := by
        unfold vaidyaLoopM
        rw [FreeM.eval_bind, hr_ev]
        rw [hr1]; simp [hr2_eq]
      have hcq : (vaidyaLoopM hn hd tR muR 0 coordM distM (fuel + 1) st).countQueries
            (RealOp.honest inp) =
          (vaidyaStepM hn hd tR muR 0 coordM distM st).countQueries (RealOp.honest inp) := by
        unfold vaidyaLoopM
        rw [FreeM.countQueries_bind, hr_ev]
        rw [hr1]; simp
      dsimp only
      rw [hev, hcq]
      refine ⟨⟨boxOf, inv, hdone⟩, ?_⟩
      rw [hr2_eq] at hstep_cost
      have hcast : ((fuel + 1 : ℕ) : ℝ) * Cstep = Cstep + (fuel : ℝ) * Cstep := by
        push_cast; ring
      have hnn : 0 ≤ (fuel : ℝ) * Cstep := mul_nonneg (Nat.cast_nonneg _) hCstep_nn
      dsimp only [Cstep] at hcast hnn
      linarith
    | true =>
      obtain ⟨⟨boxOf', inv'⟩, hac'⟩ := htrue hr1
      have hac'_le : activeCount r.2 ≤ n := inv'.activeCount_le
      have hfuel' : n - activeCount r.2 ≤ fuel := by omega
      obtain ⟨hih_spec, hih_cost⟩ := ih r.2 boxOf' inv' hfuel'
      have hev : (vaidyaLoopM hn hd tR muR 0 coordM distM (fuel + 1) st).eval
            (RealOp.honest inp) =
          (vaidyaLoopM hn hd tR muR 0 coordM distM fuel r.2).eval (RealOp.honest inp) := by
        conv_lhs => unfold vaidyaLoopM
        rw [FreeM.eval_bind, hr_ev, hr1]; simp
      have hcq : (vaidyaLoopM hn hd tR muR 0 coordM distM (fuel + 1) st).countQueries
            (RealOp.honest inp) =
          (vaidyaStepM hn hd tR muR 0 coordM distM st).countQueries (RealOp.honest inp) +
          (vaidyaLoopM hn hd tR muR 0 coordM distM fuel r.2).countQueries (RealOp.honest inp) := by
        conv_lhs => unfold vaidyaLoopM
        rw [FreeM.countQueries_bind, hr_ev, hr1]; simp
      dsimp only
      rw [hev, hcq]
      refine ⟨hih_spec, ?_⟩
      have hcast : ((fuel + 1 : ℕ) : ℝ) * Cstep = Cstep + (fuel : ℝ) * Cstep := by
        push_cast; ring
      have hcq_add : (((vaidyaStepM hn hd tR muR 0 coordM distM st).countQueries
            (RealOp.honest inp) +
          (vaidyaLoopM hn hd tR muR 0 coordM distM fuel r.2).countQueries
            (RealOp.honest inp) : ℕ) : ℝ) =
          ((vaidyaStepM hn hd tR muR 0 coordM distM st).countQueries (RealOp.honest inp) : ℝ) +
          ((vaidyaLoopM hn hd tR muR 0 coordM distM fuel r.2).countQueries
            (RealOp.honest inp) : ℝ) := by
        push_cast; rfl
      rw [hcq_add]
      dsimp only [Cstep, tR, muR] at hcast hstep_cost hih_cost ⊢
      linarith

/-- Main correctness and `O(n log^2 n)` Real-RAM query-cost theorem for `allNearestNeighborsM`. -/
theorem allNearestNeighborsM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d Bc Bd : ℕ}
    (hn : 2 ≤ n) (hd : 1 ≤ d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {p : Fin n → E} (hinj : Function.Injective p)
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hc_ev : ∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (p v) a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (p u) (p v))
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd) :
    let out := (allNearestNeighborsM hn hd CS.ML CS.MU coordM distM).eval (RealOp.honest inp)
    (∀ i : Fin n, vget out i = nearestNeighborDist p i) ∧
    ((allNearestNeighborsM hn hd CS.ML CS.MU coordM distM).countQueries (RealOp.honest inp) : ℝ) ≤
      vaidyaConst d CS.ML CS.MU Bc Bd *
        ((n : ℝ) * (Real.log (max 2 (n : ℝ))) ^ 2 + 1) := by
  let tR : ℝ := 2 * (CS.ML : ℝ) * (CS.MU : ℝ)
  let muR : ℝ := (CS.MU : ℝ)
  have htR_eq : ((2 * CS.ML * CS.MU : ℕ) : ℝ) = tR := by dsimp only [tR]; push_cast; ring
  obtain ⟨hinv0, hac0, hpot0, hattr0, hinit_c⟩ :=
    vaidyaInitM_spec_and_cost (Q := Q) inp hn hd CS hc_ev hcB hd_ev hdB
  set st0 := (vaidyaInitM hn hd coordM distM).eval (RealOp.honest inp)
  have hst0_ev : (vaidyaInitM hn hd coordM distM).eval (RealOp.honest inp) = st0 := rfl
  obtain ⟨⟨boxOfF, hinvF, hdoneF⟩, hloop_c⟩ :=
    vaidyaLoopM_spec_and_cost (Q := Q) inp hn hd CS hinj hc_ev hcB hd_ev hdB n st0 _ hinv0
      (by omega)
  set stF := (vaidyaLoopM hn hd tR muR 0 coordM distM n st0).eval (RealOp.honest inp)
  have hstF_ev : (vaidyaLoopM hn hd tR muR 0 coordM distM n st0).eval (RealOp.honest inp) = stF :=
    rfl
  have hev : (allNearestNeighborsM hn hd CS.ML CS.MU coordM distM).eval (RealOp.honest inp) =
      stF.est := by
    unfold allNearestNeighborsM
    rw [FreeM.eval_bind, eval_rOfNat, Nat.cast_zero, FreeM.eval_bind, eval_rOfNat,
      FreeM.eval_bind, eval_rOfNat, htR_eq, FreeM.eval_bind, hst0_ev,
      FreeM.eval_bind, hstF_ev, FreeM.eval_pure]
  have hcq : (allNearestNeighborsM hn hd CS.ML CS.MU coordM distM).countQueries
        (RealOp.honest inp) =
      3 + (vaidyaInitM hn hd coordM distM).countQueries (RealOp.honest inp) +
        (vaidyaLoopM hn hd tR muR 0 coordM distM n st0).countQueries (RealOp.honest inp) := by
    unfold allNearestNeighborsM
    rw [FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_zero,
      FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat,
      FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, htR_eq,
      FreeM.countQueries_bind, hst0_ev,
      FreeM.countQueries_bind, hstF_ev, FreeM.countQueries_pure]
    dsimp only [muR]
    omega
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [hev]; exact hinvF.est_eq_nearestNeighborDist hdoneF i
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_sq_pos : 0 < (Real.log 2) ^ 2 := by positivity
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmax_eq : max (2 : ℝ) (n : ℝ) = (n : ℝ) := max_eq_right hnR
    rw [hmax_eq]
    set L : ℝ := Real.log (n : ℝ)
    have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hnR
    have hL_pos : 0 < L := lt_of_lt_of_le hlog2_pos hL_ge
    have hclog_n : (Nat.clog 2 n : ℝ) ≤ 2 / Real.log 2 * L := clog_two_le_log_div hn
    have hclog_2n : (Nat.clog 2 (2 * n + 1) : ℝ) ≤ 4 / Real.log 2 * L := by
      have h1 : (Nat.clog 2 (2 * n + 1) : ℝ) ≤ (Nat.clog 2 n : ℝ) + 2 := by
        exact_mod_cast clog_two_mul_add_one_le hn
      have h2 : (2 : ℝ) ≤ 2 / Real.log 2 * L := by
        have := (le_div_iff₀ hlog2_pos).mpr (show 2 * Real.log 2 ≤ 2 * L by linarith)
        linarith [show 2 * L / Real.log 2 = 2 / Real.log 2 * L by ring]
      have h4 : 2 / Real.log 2 * L + 2 / Real.log 2 * L = 4 / Real.log 2 * L := by ring
      linarith
    have h1_le_L2 : (1 : ℝ) ≤ 1 / (Real.log 2) ^ 2 * L ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hlog2_sq_pos, one_mul]
      nlinarith [hL_ge, hlog2_pos]
    have hL_div_le : L / Real.log 2 ≤ 1 / (Real.log 2) ^ 2 * L ^ 2 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ hlog2_pos hlog2_sq_pos]
      have hmul := mul_le_mul_of_nonneg_left hL_ge (mul_nonneg hL_pos.le hlog2_pos.le)
      nlinarith
    have hpotF_nn : 0 ≤ vaidyaPot n d Bc Bd stF := vaidyaPot_nonneg n d Bc Bd stF
    have hpot0_eq : vaidyaPot n d Bc Bd st0 =
        (((2 * Bc + 3 + d * (Bc + 4 + 2 * Nat.clog 2 n)) : ℕ) : ℝ) / Real.log 2 *
          ((n : ℝ) * L) := by
      rw [vaidyaPot_eq, hpot0, hattr0, splitPot_eq]; simp [L]
    have hpot0_le : vaidyaPot n d Bc Bd st0 ≤
        1 / (Real.log 2) ^ 2 * ((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * ((4 * d : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) := by
      rw [hpot0_eq]
      have hnum : (((2 * Bc + 3 + d * (Bc + 4 + 2 * Nat.clog 2 n)) : ℕ) : ℝ) ≤
          ((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) + 4 * (d : ℝ) / Real.log 2 * L := by
        push_cast
        have hdmul : (d : ℝ) * (2 * (Nat.clog 2 n : ℝ)) ≤
            (d : ℝ) * (2 * (2 / Real.log 2 * L)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
        have hring : (d : ℝ) * (2 * (2 / Real.log 2 * L)) = 4 * (d : ℝ) / Real.log 2 * L := by
          ring
        linarith
      have hdiv := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hnum hlog2_pos.le) (by positivity : 0 ≤ (n : ℝ) * L)
      have hterm1 : ((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) / Real.log 2 * ((n : ℝ) * L) ≤
          1 / (Real.log 2) ^ 2 * ((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) := by
        have h1 : ((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) / Real.log 2 * ((n : ℝ) * L) =
            ((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) * (n : ℝ) * (L / Real.log 2) := by ring
        have h2 : 1 / (Real.log 2) ^ 2 * ((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) *
            ((n : ℝ) * L ^ 2) =
            ((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) * (n : ℝ) *
              (1 / (Real.log 2) ^ 2 * L ^ 2) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left hL_div_le (by positivity)
      have hterm2 : 4 * (d : ℝ) / Real.log 2 * L / Real.log 2 * ((n : ℝ) * L) =
          1 / (Real.log 2) ^ 2 * ((4 * d : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) := by
        push_cast; field_simp
      have hsplit : (((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) +
          4 * (d : ℝ) / Real.log 2 * L) / Real.log 2 * ((n : ℝ) * L) =
          ((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) / Real.log 2 * ((n : ℝ) * L) +
          4 * (d : ℝ) / Real.log 2 * L / Real.log 2 * ((n : ℝ) * L) := by ring
      linarith
    have hinit_r : (3 + (vaidyaInitM hn hd coordM distM).countQueries (RealOp.honest inp) : ℝ) ≤
        1 / (Real.log 2) ^ 2 * ((Bd + 1 + d * (Bc + 3) : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * ((4 * d + 12 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        ((d * (2 * Bc + 6) + 2 * Bc + 12 : ℕ) : ℝ) := by
      have hinit_cast : ((vaidyaInitM hn hd coordM distM).countQueries (RealOp.honest inp) : ℝ) ≤
          ((n * (Bd + 1) + d * (n * (Bc + 3 + 2 * Nat.clog 2 n) + 2 * Bc + 6) +
            (2 * Bc + 3 * Nat.clog 2 (2 * n + 1) + 9) : ℕ) : ℝ) := by
        exact_mod_cast hinit_c
      have hA : ((Bd + 1 + d * (Bc + 3) : ℕ) : ℝ) * (n : ℝ) ≤
          1 / (Real.log 2) ^ 2 * ((Bd + 1 + d * (Bc + 3) : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) := by
        have h1 : 1 / (Real.log 2) ^ 2 * ((Bd + 1 + d * (Bc + 3) : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) =
            ((Bd + 1 + d * (Bc + 3) : ℕ) : ℝ) * (n : ℝ) * (1 / (Real.log 2) ^ 2 * L ^ 2) := by
          ring
        rw [h1]
        simpa using mul_le_mul_of_nonneg_left h1_le_L2 (by positivity :
          0 ≤ ((Bd + 1 + d * (Bc + 3) : ℕ) : ℝ) * (n : ℝ))
      have hB : 2 * (d : ℝ) * (n : ℝ) * (Nat.clog 2 n : ℝ) ≤
          1 / (Real.log 2) ^ 2 * ((4 * d : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) := by
        have h1 : 2 * (d : ℝ) * (n : ℝ) * (Nat.clog 2 n : ℝ) ≤
            2 * (d : ℝ) * (n : ℝ) * (2 / Real.log 2 * L) :=
          mul_le_mul_of_nonneg_left hclog_n (by positivity)
        have h2 : 2 * (d : ℝ) * (n : ℝ) * (2 / Real.log 2 * L) =
            4 * (d : ℝ) * (n : ℝ) * (L / Real.log 2) := by ring
        have h3 : 4 * (d : ℝ) * (n : ℝ) * (L / Real.log 2) ≤
            4 * (d : ℝ) * (n : ℝ) * (1 / (Real.log 2) ^ 2 * L ^ 2) :=
          mul_le_mul_of_nonneg_left hL_div_le (by positivity)
        have h4 : 4 * (d : ℝ) * (n : ℝ) * (1 / (Real.log 2) ^ 2 * L ^ 2) =
            1 / (Real.log 2) ^ 2 * ((4 * d : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) := by
          push_cast; ring
        linarith
      have hC : 3 * (Nat.clog 2 (2 * n + 1) : ℝ) ≤
          1 / (Real.log 2) ^ 2 * ((12 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) := by
        have h1 : 3 * (Nat.clog 2 (2 * n + 1) : ℝ) ≤ 3 * (4 / Real.log 2 * L) := by linarith
        have h2 : 3 * (4 / Real.log 2 * L) = 12 * (L / Real.log 2) := by ring
        have h3 : 12 * (L / Real.log 2) ≤ 12 * (n : ℝ) * (L / Real.log 2) := by
          have : (0 : ℝ) ≤ L / Real.log 2 := div_nonneg hL_pos.le hlog2_pos.le
          nlinarith
        have h4 : 12 * (n : ℝ) * (L / Real.log 2) ≤
            12 * (n : ℝ) * (1 / (Real.log 2) ^ 2 * L ^ 2) :=
          mul_le_mul_of_nonneg_left hL_div_le (by positivity)
        have h5 : 12 * (n : ℝ) * (1 / (Real.log 2) ^ 2 * L ^ 2) =
            1 / (Real.log 2) ^ 2 * ((12 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) := by
          push_cast; ring
        linarith
      have hsplit_init :
          3 + ((n * (Bd + 1) + d * (n * (Bc + 3 + 2 * Nat.clog 2 n) + 2 * Bc + 6) +
            (2 * Bc + 3 * Nat.clog 2 (2 * n + 1) + 9) : ℕ) : ℝ) =
          ((Bd + 1 + d * (Bc + 3) : ℕ) : ℝ) * (n : ℝ) +
          2 * (d : ℝ) * (n : ℝ) * (Nat.clog 2 n : ℝ) +
          3 * (Nat.clog 2 (2 * n + 1) : ℝ) +
          ((d * (2 * Bc + 6) + 2 * Bc + 12 : ℕ) : ℝ) := by
        push_cast; ring
      have h4d12 : 1 / (Real.log 2) ^ 2 * ((4 * d : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
          1 / (Real.log 2) ^ 2 * ((12 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) =
          1 / (Real.log 2) ^ 2 * ((4 * d + 12 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) := by
        push_cast; ring
      linarith only [hinit_cast, hA, hB, hC, hsplit_init, h4d12]
    have hsum_A_aux : ∀ S : ℕ,
        1 / (Real.log 2) ^ 2 * ((Bd + 1 + d * (Bc + 3) : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * ((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * (S : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * ((4 * d + 12 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * ((4 * d : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * ((36 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        ((d * (2 * Bc + 6) + 2 * Bc + 12 : ℕ) : ℝ) ≤
        (1 / (Real.log 2) ^ 2 * ((Bd + 1 + d * (Bc + 3) + 2 * Bc + 3 + d * (Bc + 4) +
          S : ℕ) : ℝ) +
         1 / (Real.log 2) ^ 2 * ((8 * d + 48 : ℕ) : ℝ) +
         ((d * (2 * Bc + 6) + 2 * Bc + 12 : ℕ) : ℝ)) * ((n : ℝ) * L ^ 2 + 1) := by
      intro S
      set A : ℝ := 1 / (Real.log 2) ^ 2 * ((Bd + 1 + d * (Bc + 3) + 2 * Bc + 3 + d * (Bc + 4) +
        S : ℕ) : ℝ) + 1 / (Real.log 2) ^ 2 * ((8 * d + 48 : ℕ) : ℝ)
      set B : ℝ := ((d * (2 * Bc + 6) + 2 * Bc + 12 : ℕ) : ℝ)
      have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
      have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
      have hnL2_nn : 0 ≤ (n : ℝ) * L ^ 2 := by positivity
      have hlhs :
          1 / (Real.log 2) ^ 2 * ((Bd + 1 + d * (Bc + 3) : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
          1 / (Real.log 2) ^ 2 * ((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
          1 / (Real.log 2) ^ 2 * (S : ℝ) * ((n : ℝ) * L ^ 2) +
          1 / (Real.log 2) ^ 2 * ((4 * d + 12 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
          1 / (Real.log 2) ^ 2 * ((4 * d : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
          1 / (Real.log 2) ^ 2 * ((36 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
          ((d * (2 * Bc + 6) + 2 * Bc + 12 : ℕ) : ℝ) =
          A * ((n : ℝ) * L ^ 2) + B := by
        dsimp only [A, B]; push_cast; ring
      rw [hlhs]
      have hAB : (A + B) * ((n : ℝ) * L ^ 2 + 1) =
          A * ((n : ℝ) * L ^ 2) + B + A + B * ((n : ℝ) * L ^ 2) := by ring
      have hBn : 0 ≤ B * ((n : ℝ) * L ^ 2) := mul_nonneg hB_nn hnL2_nn
      linarith only [hAB, hA_nn, hBn]
    have hstep_r_aux : ∀ S : ℕ, (n : ℝ) *
          ((S + 9 * Nat.clog 2 (2 * n + 1) : ℕ) : ℝ) ≤
        1 / (Real.log 2) ^ 2 * (S : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * ((36 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) := by
      intro S
      have hA : (n : ℝ) * (S : ℝ) ≤
          1 / (Real.log 2) ^ 2 * (S : ℝ) * ((n : ℝ) * L ^ 2) := by
        have h1 : 1 / (Real.log 2) ^ 2 * (S : ℝ) * ((n : ℝ) * L ^ 2) =
            (n : ℝ) * (S : ℝ) * (1 / (Real.log 2) ^ 2 * L ^ 2) := by ring
        rw [h1]
        simpa using mul_le_mul_of_nonneg_left h1_le_L2 (by positivity : 0 ≤ (n : ℝ) * (S : ℝ))
      have hB : 9 * (n : ℝ) * (Nat.clog 2 (2 * n + 1) : ℝ) ≤
          1 / (Real.log 2) ^ 2 * ((36 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) := by
        have h1 : 9 * (n : ℝ) * (Nat.clog 2 (2 * n + 1) : ℝ) ≤
            9 * (n : ℝ) * (4 / Real.log 2 * L) :=
          mul_le_mul_of_nonneg_left hclog_2n (by positivity)
        have h2 : 9 * (n : ℝ) * (4 / Real.log 2 * L) = 36 * (n : ℝ) * (L / Real.log 2) := by ring
        have h3 : 36 * (n : ℝ) * (L / Real.log 2) ≤
            36 * (n : ℝ) * (1 / (Real.log 2) ^ 2 * L ^ 2) :=
          mul_le_mul_of_nonneg_left hL_div_le (by positivity)
        have h4 : 36 * (n : ℝ) * (1 / (Real.log 2) ^ 2 * L ^ 2) =
            1 / (Real.log 2) ^ 2 * ((36 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) := by
          push_cast; ring
        linarith only [h1, h2, h3, h4]
      have hsplit_s : (n : ℝ) * ((S + 9 * Nat.clog 2 (2 * n + 1) : ℕ) : ℝ) =
          (n : ℝ) * (S : ℝ) + 9 * (n : ℝ) * (Nat.clog 2 (2 * n + 1) : ℝ) := by
        push_cast; ring
      linarith only [hA, hB, hsplit_s]
    have hstep_r := hstep_r_aux (vaidyaStepFixed d CS.ML CS.MU Bc Bd)
    have hsum_A :
        1 / (Real.log 2) ^ 2 * ((Bd + 1 + d * (Bc + 3) : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * ((2 * Bc + 3 + d * (Bc + 4) : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * (vaidyaStepFixed d CS.ML CS.MU Bc Bd : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * ((4 * d + 12 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * ((4 * d : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        1 / (Real.log 2) ^ 2 * ((36 : ℕ) : ℝ) * ((n : ℝ) * L ^ 2) +
        ((d * (2 * Bc + 6) + 2 * Bc + 12 : ℕ) : ℝ) ≤
        vaidyaConst d CS.ML CS.MU Bc Bd * ((n : ℝ) * L ^ 2 + 1) :=
      hsum_A_aux (vaidyaStepFixed d CS.ML CS.MU Bc Bd)
    have hcq_r : ((allNearestNeighborsM hn hd CS.ML CS.MU coordM distM).countQueries
          (RealOp.honest inp) : ℝ) =
        (3 + (vaidyaInitM hn hd coordM distM).countQueries (RealOp.honest inp) : ℝ) +
        ((vaidyaLoopM hn hd tR muR 0 coordM distM n st0).countQueries (RealOp.honest inp) : ℝ) := by
      rw [hcq]; push_cast; ring
    have hcombine : ∀ (cI cL p0 pF sStep x1 x2 x3 x4 x5 x6 kB rhs : ℝ),
        cL + pF ≤ p0 + sStep →
        0 ≤ pF →
        p0 ≤ x2 + x5 →
        cI ≤ x1 + x4 + kB →
        sStep ≤ x3 + x6 →
        x1 + x2 + x3 + x4 + x5 + x6 + kB ≤ rhs →
        cI + cL ≤ rhs := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 ↦ by
      linarith only [h1, h2, h3, h4, h5, h6]
    rw [hcq_r]
    exact hcombine _ _ _ _ _ _ _ _ _ _ _ _ _ hloop_c hpotF_nn hpot0_le hinit_r hstep_r hsum_A

end LoopProofs

end Papers.arxiv_1607_02184
