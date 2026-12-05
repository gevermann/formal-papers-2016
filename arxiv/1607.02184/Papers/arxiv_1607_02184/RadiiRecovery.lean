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

public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import Papers.arxiv_1607_02184.MatchingAndRadii
public import Papers.arxiv_1607_02184.RealRAM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Time Radius Recovery (Algorithmic Lemma 10)

Provides a counted linear-time Real-RAM algorithm `clampedAvgRadiiM` in `RealM R Q` implementing
the repaired Lemma 10 (`lem:avg-radius`, `main.tex:315-326`, `main.tex:382`) of David Eppstein,
*"Maximizing the Sum of Radii of Disjoint Balls or Disks"* (`arXiv:1607.02184`).

Given a permutation encoding a tight perfect matching of `2G` (for any graph `G ≥ 𝒩`) and
feasible tight duals `(a, b)`, `clampedAvgRadiiM`:
1. computes the averaged radii `r_i = (a_i + b_i) / 2` in `O(n)` arithmetic operations,
2. traces each cycle of the matching in `O(n)` total steps, splitting every even cycle of length
   `≥ 4` into adjacent `2`-cycles while preserving odd cycles, and
3. clamps negative `2`-cycle endpoints to `(0, d(p_i, p_j))` in `O(n)` distance queries.

## Main definitions

* `traceCycleM`, `applyPairsM`, `splitEvenCyclesM`: counted `O(n)` even-cycle splitting.
* `clampedAvgRadiiM`: counted `O(n)` optimal radius recovery from a tight matching and duals.

## Main results

* `splitEvenCyclesM_cost`: `O(n)` query/step complexity of cycle splitting.
* `clampedAvgRadiiM_correct`: unconditional optimality (`IsMaxRadiusSum p`) on any `G ≥ 𝒩`.
* `clampedAvgRadiiM_cost`, `lemma_avg_radius_linear_cost`: `O(n)` complexity (`CostIsBigO`).
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow Finset

/-! ### Counted Linear-Time Even-Cycle Splitting -/

section CycleSplit

variable {R Q : Type} {n : ℕ}

/-- Trace an unvisited cycle of `perm` starting at `cur`, marking each visited vertex and charging
one `.step` per step. -/
def traceCycleM (perm : Fin n → Fin n) :
    ℕ → Fin n → Vector Bool n → List (Fin n) → RealM R Q (Vector Bool n × List (Fin n))
  | 0, _, vis, acc => pure (vis, acc.reverse)
  | fuel + 1, cur, vis, acc => do
    let _ ← rStep
    if vget vis cur then
      pure (vis, acc.reverse)
    else
      traceCycleM perm fuel (perm cur) (vset vis cur true) (cur :: acc)

/-- Pair consecutive elements of an even-length cycle into `2`-cycles in `sigma`. -/
def applyPairsM (sigma : Vector (Fin n) n) : List (Fin n) → RealM R Q (Vector (Fin n) n)
  | a :: b :: rest => do
    let _ ← rStep
    applyPairsM (vset (vset sigma a b) b a) rest
  | _ => pure sigma

/-- One iteration of the cycle-splitting scan over vertex `i : Fin n`. -/
def splitEvenCycleStepM (perm : Fin n → Fin n) (i : Fin n)
    (st : Vector Bool n × Vector (Fin n) n) : RealM R Q (Vector Bool n × Vector (Fin n) n) := do
  if vget st.1 i then
    pure st
  else
    let (vis', cyc) ← traceCycleM perm (n + 1) i st.1 []
    if cyc.length % 2 = 0 then
      let sigma' ← applyPairsM st.2 cyc
      pure (vis', sigma')
    else
      pure (vis', st.2)

/-- Split every even cycle of `perm` into `2`-cycles while leaving odd cycles unchanged. -/
def splitEvenCyclesM (perm : Fin n → Fin n) : RealM R Q (Vector (Fin n) n) := do
  let (_, sigma) ← forFinM n (Vector.replicate n false, Vector.ofFn perm) (splitEvenCycleStepM perm)
  pure sigma

end CycleSplit

section CycleSplitProofs

variable {Q : Type} (inp : Q → ℝ) {n : ℕ}

private def unvisitedCount (vis : Vector Bool n) : ℕ :=
  (univ.filter fun i : Fin n ↦ vget vis i = false).card

private theorem unvisitedCount_le (vis : Vector Bool n) : unvisitedCount vis ≤ n := by
  unfold unvisitedCount
  simpa using (Finset.card_le_univ (univ.filter fun i : Fin n ↦ vget vis i = false))

private theorem unvisitedCount_vset_true {vis : Vector Bool n} {i : Fin n}
    (hi : vget vis i = false) :
    unvisitedCount (vset vis i true) + 1 = unvisitedCount vis := by
  unfold unvisitedCount
  have hmem : i ∈ univ.filter (fun j : Fin n ↦ vget vis j = false) := by simp [hi]
  have heq : (univ.filter fun j : Fin n ↦ vget (vset vis i true) j = false) =
      (univ.filter fun j : Fin n ↦ vget vis j = false).erase i := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, vget_vset_ne _ _ (Ne.symm hji)]
  rw [heq, Finset.card_erase_add_one hmem]

private theorem traceCycleM_cost_and_unvisited (perm : Fin n → Fin n) :
    ∀ fuel (cur : Fin n) (vis : Vector Bool n) (acc : List (Fin n)),
      let res := (traceCycleM (Q := Q) perm fuel cur vis acc).eval (RealOp.honest inp)
      unvisitedCount res.1 ≤ unvisitedCount vis ∧
      unvisitedCount res.1 + res.2.length = unvisitedCount vis + acc.length ∧
      (traceCycleM (Q := Q) perm fuel cur vis acc).countQueries (RealOp.honest inp) ≤
        1 + 2 * (unvisitedCount vis - unvisitedCount res.1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur vis acc
    simp [traceCycleM]
  | succ fuel ih =>
    intro cur vis acc
    simp only [traceCycleM, FreeM.eval_bind, FreeM.countQueries_bind, cost_rStep]
    by_cases hv : vget vis cur = true
    · simp [hv]
    · have hv' : vget vis cur = false := Bool.eq_false_iff.mpr hv
      simp only [hv', Bool.false_eq_true, ↓reduceIte]
      have hsub := ih (perm cur) (vset vis cur true) (cur :: acc)
      have hdrop := unvisitedCount_vset_true hv'
      simp only [List.length_cons] at hsub
      refine ⟨by omega, by omega, by omega⟩

private theorem applyPairsM_cost (sigma : Vector (Fin n) n) :
    ∀ (cyc : List (Fin n)),
      (applyPairsM (Q := Q) sigma cyc).countQueries (RealOp.honest inp) ≤ cyc.length
  | [] => by simp [applyPairsM]
  | [_] => by simp [applyPairsM]
  | a :: b :: rest => by
    simp only [applyPairsM, FreeM.countQueries_bind, cost_rStep, List.length_cons]
    have hrec := applyPairsM_cost (vset (vset sigma a b) b a) rest
    omega

private theorem splitEvenCycleStepM_cost (perm : Fin n → Fin n) (i : Fin n)
    (st : Vector Bool n × Vector (Fin n) n) :
    let st' := (splitEvenCycleStepM (Q := Q) perm i st).eval (RealOp.honest inp)
    unvisitedCount st'.1 ≤ unvisitedCount st.1 ∧
    (splitEvenCycleStepM (Q := Q) perm i st).countQueries (RealOp.honest inp) ≤
      1 + 3 * (unvisitedCount st.1 - unvisitedCount st'.1) := by
  simp only [splitEvenCycleStepM]
  by_cases hv : vget st.1 i = true
  · simp [hv]
  · have hv' : vget st.1 i = false := Bool.eq_false_iff.mpr hv
    simp only [hv', Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, FreeM.countQueries_bind]
    have htr := traceCycleM_cost_and_unvisited inp perm (n + 1) i st.1 []
    set tr := (traceCycleM (Q := Q) perm (n + 1) i st.1 []).eval (RealOp.honest inp)
    simp only [List.length_nil, add_zero] at htr
    split_ifs with heven
    · simp only [FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
        FreeM.countQueries_pure, add_zero]
      have hap := applyPairsM_cost inp st.2 tr.2
      constructor <;> omega
    · simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
      constructor <;> omega

/-- `splitEvenCyclesM` runs in `≤ 5 * n` steps. -/
theorem splitEvenCyclesM_cost (perm : Fin n → Fin n) :
    (splitEvenCyclesM (Q := Q) perm).countQueries (RealOp.honest inp) ≤ 5 * n := by
  have haux : ∀ k (hk : k ≤ n) (init : Vector Bool n × Vector (Fin n) n),
      let res := (forFinAux (Q := Q) n (splitEvenCycleStepM perm) k hk init).eval
        (RealOp.honest inp)
      unvisitedCount res.1 ≤ unvisitedCount init.1 ∧
      (forFinAux (Q := Q) n (splitEvenCycleStepM perm) k hk init).countQueries
        (RealOp.honest inp) ≤ 2 * k + 3 * (unvisitedCount init.1 - unvisitedCount res.1) := by
    intro k
    induction k with
    | zero =>
      intro hk init
      simp
    | succ k ih =>
      intro hk init
      simp only [eval_forFinAux_succ, countQueries_forFinAux_succ]
      have h1 := ih (Nat.le_of_succ_le hk) init
      set mid := (forFinAux (Q := Q) n (splitEvenCycleStepM perm) k
        (Nat.le_of_succ_le hk) init).eval (RealOp.honest inp)
      have h2 := splitEvenCycleStepM_cost inp perm ⟨k, hk⟩ mid
      constructor <;> omega
  simp only [splitEvenCyclesM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
    countQueries_forFinM]
  have h := (haux n le_rfl (Vector.replicate n false, Vector.ofFn perm)).2
  have hu := unvisitedCount_le (Vector.replicate n false)
  dsimp only at h
  omega

private theorem minimalPeriod_le_card (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Function.minimalPeriod σ x ≤ n := by
  have hper : x ∈ Function.periodicPts σ := σ.injective.mem_periodicPts x
  have hpos : 0 < Function.minimalPeriod σ x := Function.minimalPeriod_pos_of_mem_periodicPts hper
  let f : Fin (Function.minimalPeriod σ x) → Fin n := fun t ↦ (σ^[t.val]) x
  have hinj : Function.Injective f := by
    intro a b hab
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 hab)
  simpa using Fintype.card_le_of_injective f hinj

private theorem traceCycleM_eval_aux (σ : Equiv.Perm (Fin n)) (start : Fin n)
    (vis₀ : Vector Bool n) (hclosed : ∀ x, vget vis₀ (σ x) = vget vis₀ x)
    (hstart : vget vis₀ start = false) :
    let k := Function.minimalPeriod σ start
    ∀ d (m : ℕ), m + d = k →
      ∀ fuel, d + 1 ≤ fuel →
      ∀ (vis : Vector Bool n),
        (∀ x, vget vis x = true ↔
          vget vis₀ x = true ∨ ∃ t < m, (σ^[t]) start = x) →
        let res := (traceCycleM (Q := Q) σ fuel ((σ^[m]) start) vis
          (((List.range m).map fun t ↦ (σ^[t]) start).reverse)).eval (RealOp.honest inp)
        res.2 = (List.range k).map (fun t ↦ (σ^[t]) start) ∧
        ∀ x, vget res.1 x = true ↔
          vget vis₀ x = true ∨ ∃ t < k, (σ^[t]) start = x := by
  intro k d
  have hk_pos : 0 < k :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts _)
  induction d with
  | zero =>
    intro m hm fuel hfuel vis hvis
    have hmk : m = k := by omega
    subst hmk
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hcur : (σ^[k]) start = start := Function.isPeriodicPt_minimalPeriod σ start
    have hv_true : vget vis ((σ^[k]) start) = true := by
      rw [hcur, hvis]
      exact Or.inr ⟨0, hk_pos, rfl⟩
    simp only [traceCycleM, FreeM.eval_bind, hv_true, ↓reduceIte, FreeM.eval_pure,
      List.reverse_reverse]
    exact ⟨trivial, hvis⟩
  | succ d ih =>
    intro m hm fuel hfuel vis hvis
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hmlt : m < k := by omega
    have hvis₀_cur : vget vis₀ ((σ^[m]) start) = false := by
      have hiter : ∀ t, vget vis₀ ((σ^[t]) start) = vget vis₀ start := fun t ↦ by
        induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply', hclosed, iht]
      rw [hiter m, hstart]
    have hv_false : vget vis ((σ^[m]) start) = false := by
      rw [Bool.eq_false_iff]
      intro htr
      rcases (hvis _).mp htr with h0 | ⟨t, ht, hEq⟩
      · exact Bool.false_ne_true (hvis₀_cur.symm.trans h0)
      · have := Function.iterate_injOn_Iio_minimalPeriod (lt_trans ht hmlt) hmlt hEq
        omega
    simp only [traceCycleM, FreeM.eval_bind, hv_false, Bool.false_eq_true, ↓reduceIte]
    have hnext : σ ((σ^[m]) start) = (σ^[m + 1]) start :=
      (Function.iterate_succ_apply' σ m start).symm
    have hacc : (σ^[m]) start :: ((List.range m).map fun t ↦ (σ^[t]) start).reverse =
        ((List.range (m + 1)).map fun t ↦ (σ^[t]) start).reverse := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
    rw [hnext, hacc]
    refine ih (m + 1) (by omega) fuel' (by omega) (vset vis ((σ^[m]) start) true) ?_
    intro x
    by_cases hxm : x = (σ^[m]) start
    · subst hxm
      simp only [vget_vset_self, true_iff]
      exact Or.inr ⟨m, Nat.lt_succ_self m, rfl⟩
    · rw [vget_vset_ne _ _ (Ne.symm hxm), hvis x]
      constructor
      · rintro (h0 | ⟨t, ht, hEq⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hEq⟩
      · rintro (h0 | ⟨t, ht, hEq⟩)
        · exact Or.inl h0
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
          · exact Or.inr ⟨t, ht', hEq⟩
          · exact (hxm hEq.symm).elim

private theorem applyPairsM_eval :
    ∀ (cyc : List (Fin n)) (sigma : Vector (Fin n) n),
      cyc.Nodup → cyc.length % 2 = 0 →
      let s' := (applyPairsM (Q := Q) sigma cyc).eval (RealOp.honest inp)
      (∀ x ∉ cyc, vget s' x = vget sigma x) ∧
      (∀ (m : ℕ) (h1 : 2 * m + 1 < cyc.length),
        vget s' (cyc[2 * m]'(by omega)) = cyc[2 * m + 1]'h1 ∧
        vget s' (cyc[2 * m + 1]'h1) = cyc[2 * m]'(by omega))
  | [], sigma, _, _ => by
    simp [applyPairsM]
  | [_], sigma, _, heven => by
    simp at heven
  | a :: b :: rest, sigma, hnd, heven => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hab, ha_rest⟩, hb_rest, hnd_rest⟩ := hnd
    have hrest_even : rest.length % 2 = 0 := by simp at heven; omega
    simp only [applyPairsM, FreeM.eval_bind]
    have ih := applyPairsM_eval rest (vset (vset sigma a b) b a) hnd_rest hrest_even
    set s' := (applyPairsM (Q := Q) (vset (vset sigma a b) b a) rest).eval (RealOp.honest inp)
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, not_or] at hx
      rw [ih.1 x hx.2.2, vget_vset_ne _ _ (Ne.symm hx.2.1), vget_vset_ne _ _ (Ne.symm hx.1)]
    · intro m h1
      cases m with
      | zero =>
        simp only [Nat.mul_zero, zero_add, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [ih.1 a ha_rest, ih.1 b hb_rest, vget_vset_ne _ _ (Ne.symm hab), vget_vset_self,
          vget_vset_self]
        exact ⟨rfl, rfl⟩
      | succ m =>
        have h1' : 2 * m + 1 < rest.length := by simp at h1; omega
        have hEq1 : (a :: b :: rest)[2 * (m + 1)]'(by omega) = rest[2 * m]'(by omega) := rfl
        have hEq2 : (a :: b :: rest)[2 * (m + 1) + 1]'h1 = rest[2 * m + 1]'h1' := rfl
        rw [hEq1, hEq2]
        exact ih.2 m h1'

private def SplitInv (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (vis : Vector Bool n) (sigma : Vector (Fin n) n) : Prop :=
  (∀ x, vget vis (σ x) = vget vis x) ∧
  (∀ i : Fin n, i.val < k → vget vis i = true) ∧
  (∀ x, vget vis x = false → vget sigma x = σ x) ∧
  (∀ x, vget vis x = true →
    (Odd (Function.minimalPeriod σ x) ∧ ∀ t, vget sigma ((σ^[t]) x) = σ ((σ^[t]) x)) ∨
    (vget sigma (vget sigma x) = x ∧ (vget sigma x = σ x ∨ vget sigma x = σ⁻¹ x)))

private theorem minimalPeriod_perm_apply (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Function.minimalPeriod σ (σ x) = Function.minimalPeriod σ x := by
  have hiff : ∀ t, Function.IsPeriodicPt σ t (σ x) ↔ Function.IsPeriodicPt σ t x := fun t ↦ by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply', σ.injective.eq_iff]
  have hp1 : σ x ∈ Function.periodicPts σ := σ.injective.mem_periodicPts _
  have hp2 : x ∈ Function.periodicPts σ := σ.injective.mem_periodicPts _
  simp only [Function.minimalPeriod, dite_eq_left hp1, dite_eq_left hp2]
  congr 1; funext t; exact propext (and_congr_right fun _ ↦ hiff t)

private theorem splitEvenCyclesM_eval (σ : Equiv.Perm (Fin n)) :
    let res := (splitEvenCyclesM (Q := Q) σ).eval (RealOp.honest inp)
    ∃ τ : Equiv.Perm (Fin n),
      (∀ i, vget res i = τ i) ∧
      (∀ i, τ i = σ i ∨ τ i = σ⁻¹ i) ∧
      (∀ i, (τ (τ i) = i) ∨ Odd (Function.minimalPeriod τ i)) := by
  have haux : ∀ k (hk : k ≤ n),
      let res := (forFinAux (Q := Q) n (splitEvenCycleStepM σ) k hk
        (Vector.replicate n false, Vector.ofFn σ)).eval (RealOp.honest inp)
      SplitInv σ k res.1 res.2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [eval_forFinAux_zero, SplitInv]
      refine ⟨fun x ↦ by simp, fun i hi ↦ by omega, fun x _ ↦ by simp [vget],
        fun x hx ↦ by simp at hx⟩
    | succ k ih =>
      intro hk
      simp only [eval_forFinAux_succ]
      have hprev := ih (Nat.le_of_succ_le hk)
      set st := (forFinAux (Q := Q) n (splitEvenCycleStepM σ) k (Nat.le_of_succ_le hk)
        (Vector.replicate n false, Vector.ofFn σ)).eval (RealOp.honest inp)
      obtain ⟨hclosed, hlt, hunvis, hvis_inv⟩ := hprev
      set i0 : Fin n := ⟨k, hk⟩
      simp only [splitEvenCycleStepM]
      by_cases hvi : vget st.1 i0 = true
      · simp only [hvi, ↓reduceIte, FreeM.eval_pure]
        refine ⟨hclosed, fun i hi ↦ ?_, hunvis, hvis_inv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | heq
        · exact hlt i hi'
        · exact (Fin.ext heq : i = i0) ▸ hvi
      · have hvi' : vget st.1 i0 = false := Bool.eq_false_iff.mpr hvi
        simp only [hvi', Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind]
        set p := Function.minimalPeriod σ i0
        have hp_pos : 0 < p :=
          Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i0)
        have hp_le : p ≤ n := minimalPeriod_le_card σ i0
        have htr := traceCycleM_eval_aux inp σ i0 st.1 hclosed hvi' p 0 (by omega) (n + 1)
          (by omega) st.1 (fun x ↦ by simp)
        set tr := (traceCycleM (Q := Q) σ (n + 1) i0 st.1 []).eval (RealOp.honest inp)
        obtain ⟨hcyc, hvis'⟩ := htr
        change tr.2 = (List.range p).map (fun t ↦ (σ^[t]) i0) at hcyc
        change ∀ x, vget tr.1 x = true ↔ vget st.1 x = true ∨ ∃ t < p, (σ^[t]) i0 = x at hvis'
        have hclosed' : ∀ x, vget tr.1 (σ x) = vget tr.1 x := by
          intro x
          apply Bool.eq_iff_iff.mpr
          rw [hvis' (σ x), hvis' x, hclosed x]
          constructor
          · rintro (h0 | ⟨t, ht, hEq⟩)
            · exact Or.inl h0
            · refine Or.inr ⟨(t + p - 1) % p, Nat.mod_lt _ hp_pos, ?_⟩
              apply σ.injective
              rw [← Function.iterate_succ_apply' σ]
              have hmod : ((t + p - 1) % p + 1) % p = t % p := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : t + p - 1 + 1 = t + p := by omega
                rw [this, Nat.add_mod_right]
              have hper := Function.isPeriodicPt_minimalPeriod σ i0
              rw [← hper.iterate_mod_apply, hmod, Nat.mod_eq_of_lt ht, hEq]
          · rintro (h0 | ⟨t, ht, hEq⟩)
            · exact Or.inl h0
            · refine Or.inr ⟨(t + 1) % p, Nat.mod_lt _ hp_pos, ?_⟩
              rw [← hEq, ← Function.iterate_succ_apply' σ]
              exact (Function.isPeriodicPt_minimalPeriod σ i0).iterate_mod_apply (t + 1)
        have hlt' : ∀ i : Fin n, i.val < k + 1 → vget tr.1 i = true := by
          intro i hi
          rw [hvis']
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | heq
          · exact Or.inl (hlt i hi')
          · exact Or.inr ⟨0, hp_pos, (Fin.ext heq : i = i0).symm⟩
        have hcyc_len : tr.2.length = p := by rw [hcyc, List.length_map, List.length_range]
        have hcyc_nodup : tr.2.Nodup := by
          rw [hcyc, List.nodup_map_iff_inj_on List.nodup_range]
          intro a ha b hb hab
          exact Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.mp ha)
            (List.mem_range.mp hb) hab
        have hmem_cyc : ∀ x, x ∈ tr.2 ↔ ∃ t < p, (σ^[t]) i0 = x := by
          intro x; rw [hcyc, List.mem_map]; simp
        split_ifs with heven
        · simp only [FreeM.eval_bind, FreeM.eval_pure]
          have hap := applyPairsM_eval inp tr.2 st.2 hcyc_nodup heven
          set sigma' := (applyPairsM (Q := Q) st.2 tr.2).eval (RealOp.honest inp)
          refine ⟨hclosed', hlt', ?_, ?_⟩
          · intro x hx
            have hx_not : x ∉ tr.2 := fun hmem ↦ by
              have := (hvis' x).mpr (Or.inr ((hmem_cyc x).mp hmem))
              exact Bool.false_ne_true (hx.symm.trans this)
            have hx_old : vget st.1 x = false := by
              rw [Bool.eq_false_iff]
              intro htr0
              exact Bool.false_ne_true (hx.symm.trans ((hvis' x).mpr (Or.inl htr0)))
            rw [hap.1 x hx_not, hunvis x hx_old]
          · intro x hx
            rcases (hvis' x).mp hx with hx_old | ⟨t, ht, rfl⟩
            · have hnot : x ∉ tr.2 := fun hmem ↦ by
                obtain ⟨t, _, rfl⟩ := (hmem_cyc x).mp hmem
                have hiter : ∀ s, vget st.1 ((σ^[s]) i0) = vget st.1 i0 := fun s ↦ by
                  induction s with
                  | zero => rfl
                  | succ s ihs => rw [Function.iterate_succ_apply', hclosed, ihs]
                rw [hiter t, hvi'] at hx_old
                exact Bool.false_ne_true hx_old
              rcases hvis_inv x hx_old with ⟨hodd, hall⟩ | ⟨hinv, hdir⟩
              · refine Or.inl ⟨hodd, fun s ↦ ?_⟩
                have hnot_s : (σ^[s]) x ∉ tr.2 := fun hmem ↦ by
                  obtain ⟨t, _, hEq⟩ := (hmem_cyc _).mp hmem
                  have hiter : ∀ u y, vget st.1 ((σ^[u]) y) = vget st.1 y := fun u y ↦ by
                    induction u with
                    | zero => rfl
                    | succ u ihu => rw [Function.iterate_succ_apply', hclosed, ihu]
                  have h1 : vget st.1 ((σ^[s]) x) = true := by rw [hiter, hx_old]
                  have h2 : vget st.1 ((σ^[t]) i0) = false := by rw [hiter, hvi']
                  rw [hEq] at h2
                  exact Bool.false_ne_true (h2.symm.trans h1)
                rw [hap.1 _ hnot_s, hall s]
              · have hnot_sx : vget st.2 x ∉ tr.2 := fun hmem ↦ by
                  have hvis_sx : vget st.1 (vget st.2 x) = true := by
                    rcases hdir with hd | hd
                    · rw [hd, hclosed, hx_old]
                    · rw [hd]
                      have := hclosed (σ⁻¹ x)
                      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
                      exact this.symm.trans hx_old
                  obtain ⟨t, _, hEq⟩ := (hmem_cyc _).mp hmem
                  have hiter : ∀ u, vget st.1 ((σ^[u]) i0) = vget st.1 i0 := fun u ↦ by
                    induction u with
                    | zero => rfl
                    | succ u ihu => rw [Function.iterate_succ_apply', hclosed, ihu]
                  rw [← hEq, hiter, hvi'] at hvis_sx
                  exact Bool.false_ne_true hvis_sx
                refine Or.inr ⟨?_, ?_⟩
                · rw [hap.1 x hnot, hap.1 (vget st.2 x) hnot_sx, hinv]
                · rwa [hap.1 x hnot]
            · refine Or.inr ?_
              have hm_bound : 2 * (t / 2) + 1 < tr.2.length := by rw [hcyc_len]; omega
              have hpair := hap.2 (t / 2) hm_bound
              have hget : ∀ (u : ℕ) (hu : u < tr.2.length), tr.2[u]'hu = (σ^[u]) i0 := fun u hu ↦ by
                simp only [hcyc, List.getElem_map, List.getElem_range]
              rw [hget (2 * (t / 2)) (by omega), hget (2 * (t / 2) + 1) hm_bound] at hpair
              rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
              · have ht2 : (m + m) / 2 = m := by omega
                have h2m : 2 * ((m + m) / 2) = m + m := by omega
                rw [h2m] at hpair
                refine ⟨by rw [hpair.1, hpair.2], Or.inl ?_⟩
                rw [hpair.1, Function.iterate_succ_apply']
              · have h2m : 2 * ((2 * m + 1) / 2) = 2 * m := by omega
                rw [h2m] at hpair
                refine ⟨by rw [hpair.2, hpair.1], Or.inr ?_⟩
                rw [hpair.2]
                apply σ.injective
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
                exact (Function.iterate_succ_apply' σ (2 * m) i0).symm
        · simp only [FreeM.eval_pure]
          have hp_odd : Odd p := by
            rw [Nat.odd_iff]; omega
          refine ⟨hclosed', hlt', ?_, ?_⟩
          · intro x hx
            have hx_old : vget st.1 x = false := by
              rw [Bool.eq_false_iff]
              intro htr0
              exact Bool.false_ne_true (hx.symm.trans ((hvis' x).mpr (Or.inl htr0)))
            exact hunvis x hx_old
          · intro x hx
            rcases (hvis' x).mp hx with hx_old | ⟨t, _, rfl⟩
            · exact hvis_inv x hx_old
            · refine Or.inl ⟨?_, fun s ↦ ?_⟩
              · have hmp : Function.minimalPeriod σ ((σ^[t]) i0) = p := by
                  have h1 : ∀ u, Function.minimalPeriod σ ((σ^[u]) i0) = p := fun u ↦ by
                    induction u with
                    | zero => rfl
                    | succ u ihu =>
                      rw [Function.iterate_succ_apply', minimalPeriod_perm_apply, ihu]
                  exact h1 t
                rw [hmp]; exact hp_odd
              · apply hunvis
                have hiter : ∀ u, vget st.1 ((σ^[u]) i0) = vget st.1 i0 := fun u ↦ by
                  induction u with
                  | zero => rfl
                  | succ u ihu => rw [Function.iterate_succ_apply', hclosed, ihu]
                rw [← Function.iterate_add_apply, hiter, hvi']
  have hfinal := haux n le_rfl
  simp only [splitEvenCyclesM, FreeM.eval_bind, FreeM.eval_pure, eval_forFinM]
  set res := (forFinAux (Q := Q) n (splitEvenCycleStepM σ) n le_rfl
    (Vector.replicate n false, Vector.ofFn σ)).eval (RealOp.honest inp)
  obtain ⟨_, hall_vis, _, hvis_inv⟩ := hfinal
  have hvis_all : ∀ x : Fin n, vget res.1 x = true := fun x ↦ hall_vis x x.2
  have hspec : ∀ x : Fin n,
      (Odd (Function.minimalPeriod σ x) ∧ ∀ t, vget res.2 ((σ^[t]) x) = σ ((σ^[t]) x)) ∨
      (vget res.2 (vget res.2 x) = x ∧ (vget res.2 x = σ x ∨ vget res.2 x = σ⁻¹ x)) :=
    fun x ↦ hvis_inv x (hvis_all x)
  have hdir : ∀ x : Fin n, vget res.2 x = σ x ∨ vget res.2 x = σ⁻¹ x := fun x ↦ by
    rcases hspec x with ⟨_, hall⟩ | ⟨_, hd⟩
    · exact Or.inl (hall 0)
    · exact hd
  have hinj : Function.Injective (vget res.2) := by
    intro x y hxy
    rcases hspec x with ⟨hodd_x, hall_x⟩ | ⟨hinv_x, _⟩
    · rcases hspec y with ⟨_, hall_y⟩ | ⟨hinv_y, _⟩
      · exact σ.injective ((hall_x 0).symm.trans (hxy.trans (hall_y 0)))
      · have hx_eq : vget res.2 x = σ x := hall_x 0
        have hx1 : vget res.2 (σ x) = σ (σ x) := by simpa using hall_x 1
        have hsy : y = σ (σ x) := by
          have : vget res.2 (σ x) = y := by rw [← hx_eq, hxy, hinv_y]
          exact this.symm.trans hx1
        have hx3 : vget res.2 (σ (σ x)) = σ (σ (σ x)) := by simpa using hall_x 2
        have h3 : σ (σ (σ x)) = σ x := by
          rw [← hx3, ← hsy, hxy.symm, hx_eq]
        have h2 : Function.IsPeriodicPt σ 2 x := by
          simpa [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply'] using
            σ.injective h3
        have hdvd := h2.minimalPeriod_dvd
        rcases hodd_x with ⟨m, hm⟩
        have hle : Function.minimalPeriod σ x ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        have hpos : 0 < Function.minimalPeriod σ x :=
          Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
        have h1 : Function.minimalPeriod σ x = 1 := by omega
        have hfix : σ x = x := by
          simpa [Function.IsPeriodicPt, Function.IsFixedPt, h1] using
            Function.isPeriodicPt_minimalPeriod σ x
        rw [hsy, hfix, hfix]
    · rcases hspec y with ⟨hodd_y, hall_y⟩ | ⟨hinv_y, _⟩
      · have hsym := hxy.symm
        have hy_eq : vget res.2 y = σ y := hall_y 0
        have hy1 : vget res.2 (σ y) = σ (σ y) := by simpa using hall_y 1
        have hx_eq : x = σ (σ y) := by
          have : vget res.2 (σ y) = x := by rw [← hy_eq, hsym, hinv_x]
          exact this.symm.trans hy1
        have hx2 : vget res.2 (σ (σ y)) = σ (σ (σ y)) := by simpa using hall_y 2
        have hper_eq : σ (σ (σ y)) = σ y := by
          rw [← hx2, ← hx_eq, ← hsym, hy_eq]
        have h2 : Function.IsPeriodicPt σ 2 y := by
          simpa [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply'] using
            σ.injective hper_eq
        have hdvd := h2.minimalPeriod_dvd
        rcases hodd_y with ⟨m, hm⟩
        have hle : Function.minimalPeriod σ y ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        have hpos : 0 < Function.minimalPeriod σ y :=
          Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts y)
        have h1 : Function.minimalPeriod σ y = 1 := by omega
        have hfix : σ y = y := by
          simpa [Function.IsPeriodicPt, Function.IsFixedPt, h1] using
            Function.isPeriodicPt_minimalPeriod σ y
        rw [hx_eq, hfix, hfix]
      · rw [← hinv_x, hxy, hinv_y]
  let τ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (vget res.2) (Finite.injective_iff_bijective.mp hinj)
  refine ⟨τ, fun i ↦ rfl, hdir, fun i ↦ ?_⟩
  rcases hspec i with ⟨hodd, hall⟩ | ⟨hinv, _⟩
  · right
    have hiter : ∀ t, (τ^[t]) i = (σ^[t]) i := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t iht =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iht]
        exact hall t
    have hiff : ∀ t, Function.IsPeriodicPt τ t i ↔ Function.IsPeriodicPt σ t i := fun t ↦ by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
    have hp1 : i ∈ Function.periodicPts τ := τ.injective.mem_periodicPts _
    have hp2 : i ∈ Function.periodicPts σ := σ.injective.mem_periodicPts _
    have hmp : Function.minimalPeriod τ i = Function.minimalPeriod σ i := by
      simp only [Function.minimalPeriod, dite_eq_left hp1, dite_eq_left hp2]
      congr 1; funext t; exact propext (and_congr_right fun _ ↦ hiff t)
    rw [hmp]; exact hodd
  · exact Or.inl hinv

end CycleSplitProofs

/-! ### Counted Linear-Time Radius Recovery (`clampedAvgRadiiM`, Lemma 10) -/

section ClampedAvgRadii

variable {R Q : Type} {n : ℕ}

/-- Compute the averaged radii `r_i = (a_i + b_i) / 2` in `O(n)` operations. -/
def avgRadiiM (a b : Fin n → R) : RealM R Q (Vector R n) := do
  let z0 ← rOfNat 0
  let two ← rOfNat 2
  forFinM n (Vector.replicate n z0) fun i acc ↦ do
    let s ← rAdd (a i) (b i)
    let r ← rDiv s two
    pure (vset acc i r)

/-- Clamp negative `2`-cycle radii along `sigma` using distance oracle `distM`, in `O(n)` steps. -/
def clampRadiiM (distM : Fin n → Fin n → RealM R Q R) (sigma : Vector (Fin n) n)
    (rVec : Vector R n) : RealM R Q (Vector R n) := do
  let z0 ← rOfNat 0
  forFinM n (Vector.replicate n z0) fun i acc ↦ do
    let j := vget sigma i
    if vget sigma j = i then
      let negI ← rLt (vget rVec i) z0
      if negI then
        pure (vset acc i z0)
      else
        let negJ ← rLt (vget rVec j) z0
        if negJ then
          let d ← distM i j
          pure (vset acc i d)
        else
          pure (vset acc i (vget rVec i))
    else
      pure (vset acc i (vget rVec i))

/-- Counted linear-time algorithm implementing the repaired Lemma 10 (`lem:avg-radius`):
recovers an optimal nonoverlapping radius assignment from a tight matching permutation `perm`
of `2G` (`G ≥ 𝒩`) and feasible tight duals `(a, b)` in `O(n)` Real-RAM operations. -/
def clampedAvgRadiiM (distM : Fin n → Fin n → RealM R Q R)
    (perm : Fin n → Fin n) (a b : Fin n → R) : RealM R Q (Vector R n) := do
  let rVec ← avgRadiiM a b
  let sigma ← splitEvenCyclesM perm
  clampRadiiM distM sigma rVec

end ClampedAvgRadii

section ClampedAvgRadiiProofs

variable {Q : Type} (inp : Q → ℝ) {n : ℕ}

private theorem avgRadiiM_eval (a b : Fin n → ℝ) (i : Fin n) :
    vget ((avgRadiiM (Q := Q) a b).eval (RealOp.honest inp)) i = avgRadius a b i := by
  have haux : ∀ k (hk : k ≤ n) (init : Vector ℝ n) (j : Fin n),
      vget ((forFinAux (Q := Q) n (fun idx acc ↦ do
        let s ← rAdd (a idx) (b idx)
        let r ← rDiv s (2 : ℝ)
        pure (vset acc idx r)) k hk init).eval (RealOp.honest inp)) j =
        if j.val < k then avgRadius a b j else vget init j := by
    intro k
    induction k with
    | zero => intro hk init j; simp
    | succ k ih =>
      intro hk init j
      simp only [eval_forFinAux_succ, FreeM.eval_bind, eval_rAdd, eval_rDiv, FreeM.eval_pure]
      by_cases hj : j = ⟨k, hk⟩
      · subst hj; simp [avgRadius_eq]
      · rw [vget_vset_ne _ _ (Ne.symm hj), ih (Nat.le_of_succ_le hk) init j]
        have hne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
        by_cases hlt : j.val < k
        · have hlt' : j.val < k + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ j.val < k + 1 := by omega
          simp [hlt, hlt']
  simp only [avgRadiiM, FreeM.eval_bind, eval_rOfNat, Nat.cast_zero, Nat.cast_ofNat, eval_forFinM]
  simpa [i.2] using haux n le_rfl (Vector.replicate n 0) i

private theorem avgRadiiM_cost (a b : Fin n → ℝ) :
    (avgRadiiM (Q := Q) a b).countQueries (RealOp.honest inp) ≤ 3 * n + 2 := by
  simp only [avgRadiiM, FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_zero,
    Nat.cast_ofNat, countQueries_forFinM]
  have h := cost_forFinAux_le inp (n := n) (B := 2)
    (f := fun i acc ↦ do
      let s ← rAdd (a i) (b i)
      let r ← rDiv s (2 : ℝ)
      pure (vset acc i r))
    (fun i acc ↦ by simp) n le_rfl (Vector.replicate n 0)
  omega

private theorem clampRadiiM_eval {X : Type*} [PseudoMetricSpace X] {p : Fin n → X}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hdist : ∀ i j, (distM i j).eval (RealOp.honest inp) = dist (p i) (p j))
    (σ : Equiv.Perm (Fin n)) (sigma : Vector (Fin n) n) (hsigma : ∀ i, vget sigma i = σ i)
    (rVec : Vector ℝ n) (r : Fin n → ℝ) (hr : ∀ i, vget rVec i = r i) (i : Fin n) :
    vget ((clampRadiiM distM sigma rVec).eval (RealOp.honest inp)) i =
      clampedAvgRadius p σ r i := by
  classical
  have haux : ∀ k (hk : k ≤ n) (init : Vector ℝ n) (j : Fin n),
      vget ((forFinAux (Q := Q) n (fun idx acc ↦ do
        let nb := vget sigma idx
        if vget sigma nb = idx then
          let negI ← rLt (vget rVec idx) (0 : ℝ)
          if negI then pure (vset acc idx (0 : ℝ))
          else
            let negJ ← rLt (vget rVec nb) (0 : ℝ)
            if negJ then do
              let d ← distM idx nb
              pure (vset acc idx d)
            else pure (vset acc idx (vget rVec idx))
        else pure (vset acc idx (vget rVec idx))) k hk init).eval (RealOp.honest inp)) j =
        if j.val < k then clampedAvgRadius p σ r j else vget init j := by
    intro k
    induction k with
    | zero => intro hk init j; simp
    | succ k ih =>
      intro hk init j
      simp only [eval_forFinAux_succ]
      set prev := (forFinAux (Q := Q) n _ k (Nat.le_of_succ_le hk) init).eval (RealOp.honest inp)
      set idx : Fin n := ⟨k, hk⟩
      by_cases hj : j = idx
      · subst hj
        have hidx_lt : idx.val < k + 1 := Nat.lt_succ_self k
        simp only [hidx_lt, ↓reduceIte, clampedAvgRadius_eq]
        by_cases htwo : σ (σ idx) = idx
        · simp only [htwo, ↓reduceIte, true_and, FreeM.eval_bind, eval_rLt, hr, hsigma]
          by_cases hnegI : r idx < 0
          · simp [hnegI]
          · simp only [hnegI, decide_false, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind,
              eval_rLt]
            by_cases hnegJ : r (σ idx) < 0
            · simp [hnegJ, hdist]
            · simp [hnegJ]
        · have htwo' : ¬ vget sigma (vget sigma idx) = idx := by rw [hsigma, hsigma]; exact htwo
          simp [htwo', htwo, hr]
      · have hne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
        have hpres : vget ((if vget sigma (vget sigma idx) = idx then
            (rLt (vget rVec idx) (0 : ℝ) >>= fun negI ↦
              if negI then pure (vset prev idx (0 : ℝ))
              else rLt (vget rVec (vget sigma idx)) (0 : ℝ) >>= fun negJ ↦
                if negJ then distM idx (vget sigma idx) >>= fun d ↦
                  pure (vset prev idx d)
                else pure (vset prev idx (vget rVec idx)))
          else pure (vset prev idx (vget rVec idx))).eval (RealOp.honest inp)) j =
            vget prev j := by
          split_ifs
          · simp only [FreeM.eval_bind, eval_rLt]
            split_ifs
            · simp [vget_vset_ne _ _ (Ne.symm hj)]
            · simp only [FreeM.eval_bind, eval_rLt]
              split_ifs
              · simp [vget_vset_ne _ _ (Ne.symm hj)]
              · simp [vget_vset_ne _ _ (Ne.symm hj)]
          · simp [vget_vset_ne _ _ (Ne.symm hj)]
        rw [hpres, ih (Nat.le_of_succ_le hk) init j]
        by_cases hlt : j.val < k
        · have hlt' : j.val < k + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ j.val < k + 1 := by omega
          simp [hlt, hlt']
  simp only [clampRadiiM, FreeM.eval_bind, eval_rOfNat, Nat.cast_zero, eval_forFinM]
  simpa [i.2] using haux n le_rfl (Vector.replicate n 0) i

private theorem clampRadiiM_cost {B : ℕ} {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hB : ∀ i j, (distM i j).countQueries (RealOp.honest inp) ≤ B)
    (sigma : Vector (Fin n) n) (rVec : Vector ℝ n) :
    (clampRadiiM distM sigma rVec).countQueries (RealOp.honest inp) ≤ (B + 3) * n + 1 := by
  classical
  simp only [clampRadiiM, FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_zero,
    countQueries_forFinM]
  have h := cost_forFinAux_le inp (n := n) (B := B + 2)
    (f := fun i acc ↦
      if vget sigma (vget sigma i) = i then do
        let negI ← rLt (vget rVec i) (0 : ℝ)
        if negI then pure (vset acc i (0 : ℝ))
        else do
          let negJ ← rLt (vget rVec (vget sigma i)) (0 : ℝ)
          if negJ then do
            let d ← distM i (vget sigma i)
            pure (vset acc i d)
          else pure (vset acc i (vget rVec i))
      else pure (vset acc i (vget rVec i)))
    (fun i acc ↦ by
      split_ifs
      · simp only [FreeM.countQueries_bind, cost_rLt, eval_rLt]
        split_ifs
        · simp
        · simp only [FreeM.countQueries_bind, cost_rLt, eval_rLt]
          split_ifs
          · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
            have := hB i (vget sigma i); omega
          · simp
      · simp) n le_rfl (Vector.replicate n 0)
  have : n * (B + 2 + 1) = (B + 3) * n := by ring
  omega

/-- Exact query/step bound for `clampedAvgRadiiM`: `≤ (B + 11) * n + 3`. -/
theorem clampedAvgRadiiM_cost {B : ℕ} {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hB : ∀ i j, (distM i j).countQueries (RealOp.honest inp) ≤ B)
    (perm : Fin n → Fin n) (a b : Fin n → ℝ) :
    (clampedAvgRadiiM distM perm a b).countQueries (RealOp.honest inp) ≤ (B + 11) * n + 3 := by
  simp only [clampedAvgRadiiM, FreeM.countQueries_bind]
  have h1 := avgRadiiM_cost inp a b
  have h2 := splitEvenCyclesM_cost inp perm
  have h3 := clampRadiiM_cost inp hB
    ((splitEvenCyclesM (Q := Q) perm).eval (RealOp.honest inp))
    ((avgRadiiM (Q := Q) a b).eval (RealOp.honest inp))
  have hmul : (B + 11) * n = 3 * n + 5 * n + (B + 3) * n := by ring
  omega

/-- **Algorithmic Lemma 10 (`lem:avg-radius`, `main.tex:315-326`, `main.tex:382`)**:
on any finite pseudometric space with `2 ≤ n` points and any subgraph `G ≥ 𝒩`, given a tight
perfect matching `M = permMatching σ₀` of `2G` and feasible tight duals `(a, b)`,
`clampedAvgRadiiM` returns an unconditionally optimal nonoverlapping radius assignment
(`IsMaxRadiusSum p`). -/
theorem clampedAvgRadiiM_correct {X : Type*} [PseudoMetricSpace X] {p : Fin n → X}
    (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hNG : nearestNeighborOverlapGraph p ≤ G)
    {σ₀ : Equiv.Perm (Fin n)}
    (hM : IsPerfectMatching (bipartiteDoubleCoverAdj G) (permMatching σ₀))
    {a b : Fin n → ℝ}
    (hfeas : IsFeasiblePotential (bipartiteDoubleCoverAdj G)
      (fun q ↦ dist (p q.1) (p q.2)) a b)
    (htight : ∀ e ∈ permMatching σ₀, a e.1 + b e.2 = dist (p e.1) (p e.2))
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hdist : ∀ i j, (distM i j).eval (RealOp.honest inp) = dist (p i) (p j)) :
    IsMaxRadiusSum p (vget ((clampedAvgRadiiM distM σ₀ a b).eval (RealOp.honest inp))) := by
  classical
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨τ, hτ_eval, hτ_dir, hτ_cyc⟩ := splitEvenCyclesM_eval inp σ₀
  have hadj₀ : ∀ i, G.Adj i (σ₀ i) := fun i ↦ by
    have hmem : (i, σ₀ i) ∈ permMatching σ₀ := (mem_permMatching (σ := σ₀)).mpr rfl
    exact (bipartiteDoubleCoverAdj_eq_true_iff_adj G i (σ₀ i)).mp (hM.1.1 _ hmem)
  have hpairG : ∀ i j, G.Adj i j → avgRadius a b i + avgRadius a b j ≤ dist (p i) (p j) := by
    intro i j hadj
    have h1 := hfeas i j ((bipartiteDoubleCoverAdj_eq_true_iff_adj G i j).mpr hadj)
    have h2 := hfeas j i ((bipartiteDoubleCoverAdj_eq_true_iff_adj G j i).mpr hadj.symm)
    dsimp only at h1 h2
    rw [dist_comm (p j) (p i)] at h2
    simp only [avgRadius_eq]
    linarith
  have htight₀ : ∀ i, avgRadius a b i + avgRadius a b (σ₀ i) = dist (p i) (p (σ₀ i)) := by
    have hsum0 : ∑ i : Fin n,
        (dist (p i) (p (σ₀ i)) - (avgRadius a b i + avgRadius a b (σ₀ i))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ₀ (avgRadius a b)]
      have hpot := (hM.potential_eq_cost_iff (c := fun q : Fin n × Fin n ↦ dist (p q.1) (p q.2))
        hfeas).mpr htight
      rw [matchingCost_permMatching] at hpot
      simp only [avgRadius_eq, ← Finset.sum_div, Finset.sum_add_distrib]
      linarith
    have hnn : ∀ i ∈ (univ : Finset (Fin n)),
        0 ≤ dist (p i) (p (σ₀ i)) - (avgRadius a b i + avgRadius a b (σ₀ i)) := fun i _ ↦
      sub_nonneg.mpr (hpairG i (σ₀ i) (hadj₀ i))
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (mem_univ i)
    linarith
  have hτ_adj : ∀ i, G.Adj i (τ i) := fun i ↦ by
    rcases hτ_dir i with hd | hd
    · rw [hd]; exact hadj₀ i
    · rw [hd]
      have h0 := hadj₀ (σ₀⁻¹ i)
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h0
      exact h0.symm
  have hτ_tight : ∀ i, avgRadius a b i + avgRadius a b (τ i) = dist (p i) (p (τ i)) := fun i ↦ by
    rcases hτ_dir i with hd | hd
    · rw [hd]; exact htight₀ i
    · rw [hd]
      have h0 := htight₀ (σ₀⁻¹ i)
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h0
      rw [add_comm, dist_comm]; exact h0
  have hτ_no : PermHasNoLongEvenCycles τ := by
    rw [permHasNoLongEvenCycles_iff]
    intro i
    rcases hτ_cyc i with h2 | hodd
    · exact Or.inl ⟨h2, (hτ_adj i).ne.symm⟩
    · exact Or.inr hodd
  have heq : vget ((clampedAvgRadiiM distM σ₀ a b).eval (RealOp.honest inp)) =
      clampedAvgRadius p τ (avgRadius a b) := by
    funext i
    simp only [clampedAvgRadiiM, FreeM.eval_bind]
    exact clampRadiiM_eval inp hdist τ
      ((splitEvenCyclesM (Q := Q) σ₀).eval (RealOp.honest inp)) hτ_eval
      ((avgRadiiM (Q := Q) a b).eval (RealOp.honest inp)) (avgRadius a b)
      (avgRadiiM_eval inp a b) i
  rw [heq]
  exact clampedAvgRadius_isMaxRadiusSum hcard hNG hτ_adj hτ_no hpairG hτ_tight

/-- Asymptotic `O(n)` running-time certificate (`CostIsBigO`) for Lemma 10 radius recovery
using a constant-time distance oracle `Fin n × Fin n → ℝ`. -/
theorem lemma_avg_radius_linear_cost :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun inst : (n : ℕ) × (Fin n × Fin n → ℝ) × (Fin n → Fin n) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        inst.1)
      (fun inst ↦ (clampedAvgRadiiM (fun i j ↦ rQuery (i, j)) inst.2.2.1 inst.2.2.2.1
        inst.2.2.2.2).countQueries (RealOp.honest inst.2.1)) := by
  refine CostIsBigO.of_le_add_mul 3 12 fun ⟨n, inp, perm, a, b⟩ ↦ ?_
  dsimp only
  have h := clampedAvgRadiiM_cost inp (B := 1) (distM := fun i j ↦ rQuery (i, j))
    (fun i j ↦ by simp) perm a b
  omega

end ClampedAvgRadiiProofs

end Papers.arxiv_1607_02184
