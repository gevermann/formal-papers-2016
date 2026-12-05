module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa J. Infeld, "Uniform Avoidance Coupling
   of Simple Random Walks", arXiv:1610.03418, https://arxiv.org/abs/1610.03418. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_1610_03418.SRWUniform

/-!
# Avoidance Couplings of Simple Random Walks on Cycle Graphs

This module formalizes cycle-graph avoidance couplings, rigidity theorems, counterexamples, and
sharp repaired characterizations on `SimpleGraph.cycleGraph n` (`4 ≤ n`) from Ewa J. Infeld,
*Uniform Avoidance Coupling of Simple Random Walks* (`arXiv:1610.03418v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1610_03418.cycleCwDist`, `cycleFixedDistMeasure`, `cycleFixedDistKernel`:
  clockwise distance and synchronized fixed-distance coupling on `cycleGraph n`
  (`isUniformSRWAvoidanceCoupling_cycleFixedDist`,
  `isMinEntropyUniformSRWAvoidanceCoupling_cycleFixedDist`,
  `admitsUniformSRWAvoidanceCoupling_cycleGraph`,
  `exists_isUniformSRWAvoidanceCoupling_measure_ne_zero_cycleGraph_iff`,
  `isMultiMarkovianAvoidanceCoupling_cycleMultiFixedDist`).
* `IsUniformSRWAvoidanceCoupling.eq_cycleFixedDistKernel`,
  `IsUniformSRWAvoidanceCoupling.cycleCwDist_eq_of_step`,
  `IsUniformSRWAvoidanceCoupling.ae_cycleCwDist_eq_zero`: kernel rigidity and a.s. trajectory
  constancy of clockwise distance for uniform avoidance couplings on `cycleGraph n`.
* `Papers.arxiv_1610_03418.alternatingCycleMeasure`, `alternatingCycleKernel`: turn-based
  super-Markovian avoidance coupling alternating between clockwise distances `d₀` and `d₀ + 2`
  (`isSRWMarkovianAvoidanceCoupling_alternatingCycle`,
  `not_isUniformSRWAvoidanceCoupling_alternatingCycle`,
  `exists_step_cycleCwDist_gt_of_min_alternatingCycle`, `not_adj_of_alternatingCycleMeasure_two`).
* `Papers.arxiv_1610_03418.isUniformSRWAvoidanceCoupling_cycleGraph_iff_cycleCwDist_le`,
  `IsSRWMarkovianAvoidanceCoupling.isUniformSRWAvoidanceCoupling_cycleGraph_four`,
  `IsSRWMarkovianAvoidanceCoupling.isUniformSRWAvoidanceCoupling_cycleGraph_five`: sharp repaired
  characterizations on `cycleGraph n` (`4 ≤ n`, `n = 4`, `n = 5`).

## Source correspondence

* `uac2.tex:119-182`, `uac2.tex:441`: `cycleFixedDistMeasure`, `cycleFixedDistKernel`,
  `isUniformSRWAvoidanceCoupling_cycleFixedDist`,
  `isMultiMarkovianAvoidanceCoupling_cycleMultiFixedDist`.
* `uac2.tex:542-570`:
  `IsSRWMarkovianAvoidanceCoupling.isUniformSRWAvoidanceCoupling_cycleGraph_four`,
  `IsSRWMarkovianAvoidanceCoupling.isUniformSRWAvoidanceCoupling_cycleGraph_five`.
* `uac2.tex:572-601`: `IsUniformSRWAvoidanceCoupling.eq_cycleFixedDistKernel`,
  `IsUniformSRWAvoidanceCoupling.cycleCwDist_eq_of_step`,
  `isUniformSRWAvoidanceCoupling_cycleGraph_iff_cycleCwDist_le`.
* `uac2.tex:614-616`: `exists_isUniformSRWAvoidanceCoupling_measure_ne_zero_cycleGraph_iff`.

## Formalization notes

In Section 6 of `arXiv:1610.03418v1` (`uac2.tex:542-601`), uniqueness for Markovian avoidance
couplings on `C_4`, `C_5`, and `C_n` (`4 ≤ n`) and the minimum clockwise distance lemma
(`uac2.tex:579-581`) omit turn-based couplings alternating between clockwise distances `d₀` and
`d₀ + 2` (`alternatingCycleKernel n 1` for `4 ≤ n`, and `alternatingCycleKernel n 2` with
non-adjacent support for `6 ≤ n`). Excluding adjacent stationary support repairs `C_4` and `C_5`,
and non-increasing clockwise distance characterizes uniform couplings for all `4 ≤ n`. In Example
7.2 (`uac2.tex:614-616`), diagonal pairs `(x, x)` are also forbidden alongside adjacent pairs.
-/

public section

namespace Papers.arxiv_1610_03418

open MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability InformationTheory
open scoped ENNReal

section CyclePreliminaries

/-- On `SimpleGraph.cycleGraph n` for `3 ≤ n`, every vertex has degree `2`. -/
theorem cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  match n, hn with | _ + 3, _ => exact cycleGraph_degree_three_le

private theorem cycleGraph_degree_pos {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    0 < (cycleGraph n).degree v := by
  rw [cycleGraph_degree_eq_two hn]; exact Nat.zero_lt_two

/-- Clockwise distance from `x` to `y` around `Fin n`, valued in `{0, ..., n - 1}`. -/
def cycleCwDist {n : ℕ} (x y : Fin n) : ℕ := (y - x).val

theorem cycleCwDist_def {n : ℕ} (x y : Fin n) : cycleCwDist x y = (y - x).val := by rfl

@[simp] theorem cycleCwDist_self {n : ℕ} (x : Fin n) : cycleCwDist x x = 0 := by
  have : NeZero n := ⟨x.pos.ne'⟩; simp [cycleCwDist]

theorem cycleCwDist_lt {n : ℕ} (x y : Fin n) : cycleCwDist x y < n := (y - x).isLt

@[simp] theorem cycleCwDist_eq_zero_iff {n : ℕ} {x y : Fin n} : cycleCwDist x y = 0 ↔ x = y := by
  have : NeZero n := ⟨x.pos.ne'⟩; rw [cycleCwDist, Fin.val_eq_zero_iff, sub_eq_zero, eq_comm]

theorem cycleCwDist_add_right {n : ℕ} [NeZero n] (x δ : Fin n) :
    cycleCwDist x (x + δ) = δ.val := by simp [cycleCwDist]

@[simp] theorem cycleCwDist_add_same {n : ℕ} [NeZero n] (x y δ : Fin n) :
    cycleCwDist (x + δ) (y + δ) = cycleCwDist x y := by simp [cycleCwDist]

@[simp] theorem cycleCwDist_sub_same {n : ℕ} [NeZero n] (x y δ : Fin n) :
    cycleCwDist (x - δ) (y - δ) = cycleCwDist x y := by simp [cycleCwDist]

private theorem two_ne_zero_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n) ≠ 0 := fun h ↦ by
  have hv : 2 % n = 0 := congrArg Fin.val h; rw [Nat.mod_eq_of_lt (by lia)] at hv; lia

private theorem two_eq_one_add_one {n : ℕ} [NeZero n] : (2 : Fin n) = 1 + 1 := by
  ext; change 2 % n = (1 % n + 1 % n) % n; rw [← Nat.add_mod]

private theorem sub_one_ne_add_one_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    x - 1 ≠ x + 1 := fun h ↦
  two_ne_zero_fin hn <| two_eq_one_add_one.trans <|
    (by abel : (1 : Fin n) + 1 = (x + 1) - (x - 1)).trans (sub_eq_zero.mpr h.symm)

/-- Adjacency in `SimpleGraph.cycleGraph n` (`2 ≤ n`) means stepping `-1` or `+1` in `Fin n`. -/
theorem cycleGraph_adj_iff_eq_sub_or_add {n : ℕ} [NeZero n] (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ v = u - 1 ∨ v = u + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← mem_neighborSet, cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Adjacency in `SimpleGraph.cycleGraph n` (`2 ≤ n`) in terms of `cycleCwDist`. -/
theorem cycleGraph_adj_iff_cycleCwDist {n : ℕ} (hn : 2 ≤ n) {x y : Fin n} :
    (cycleGraph n).Adj x y ↔ cycleCwDist x y = 1 ∨ cycleCwDist x y = n - 1 := by
  by_cases hxy : x = y
  · subst hxy; simp only [SimpleGraph.irrefl, cycleCwDist_self]; lia
  · have : NeZero n := ⟨x.pos.ne'⟩
    have hmod : ((y - x).val + (x - y).val) % n = 0 := by
      have hv := congrArg Fin.val ((sub_add_sub_cancel y x y).trans (sub_self y))
      rwa [Fin.add_def, Fin.val_zero] at hv
    have hp1 : 0 < (y - x).val := Nat.pos_of_ne_zero fun h ↦ hxy (cycleCwDist_eq_zero_iff.mp h)
    have hp2 : 0 < (x - y).val :=
      Nat.pos_of_ne_zero fun h ↦ Ne.symm hxy (cycleCwDist_eq_zero_iff.mp h)
    have hl1 := (y - x).isLt; have hl2 := (x - y).isLt
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hsum : cycleCwDist x y + cycleCwDist y x = n := by
      unfold cycleCwDist; rcases k with _ | _ | k <;> lia
    rw [cycleGraph_adj']; change cycleCwDist y x = 1 ∨ cycleCwDist x y = 1 ↔ _; lia

/-- Distinct non-adjacent pairs on `SimpleGraph.cycleGraph n` (`4 ≤ n`) satisfy
`2 ≤ cycleCwDist x y ≤ n - 2`. -/
theorem ne_and_not_adj_cycleGraph_iff_cycleCwDist {n : ℕ} (hn : 4 ≤ n) {x y : Fin n} :
    (x ≠ y ∧ ¬ (cycleGraph n).Adj x y) ↔ 2 ≤ cycleCwDist x y ∧ cycleCwDist x y ≤ n - 2 := by
  have h0 : x ≠ y ↔ cycleCwDist x y ≠ 0 := not_congr cycleCwDist_eq_zero_iff.symm
  rw [h0, cycleGraph_adj_iff_cycleCwDist (by lia)]; have hlt := cycleCwDist_lt x y; lia

private theorem cycleCwDist_add_one_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) {x y : Fin n}
    (hd : 2 ≤ cycleCwDist x y) : cycleCwDist (x + 1) (y - 1) = cycleCwDist x y - 2 := by
  have h2val : ((2 : Fin n)).val = 2 := Nat.mod_eq_of_lt (by lia)
  have hle : (2 : Fin n) ≤ y - x := by rw [Fin.le_iff_val_le_val, h2val]; exact hd
  rw [cycleCwDist,
    show (y - 1) - (x + 1) = (y - x) - 2 by rw [two_eq_one_add_one]; abel,
    Fin.sub_val_of_le hle, h2val]; rfl

private theorem eq_add_one_or_sub_one_of_cycleCwDist_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {x y x' y' : Fin n} (hx : (cycleGraph n).Adj x x') (hy : (cycleGraph n).Adj y y')
    (hd : cycleCwDist x' y' = cycleCwDist x y) :
    (x' = x + 1 ∧ y' = y + 1) ∨ (x' = x - 1 ∧ y' = y - 1) := by
  have hfin : y' - x' = y - x := Fin.ext hd
  rcases (cycleGraph_adj_iff_eq_sub_or_add (by lia)).mp hx with rfl | rfl <;>
    rcases (cycleGraph_adj_iff_eq_sub_or_add (by lia)).mp hy with rfl | rfl
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd (two_eq_one_add_one.trans <|
      (by abel : (1 : Fin n) + 1 = (y + 1) - (x - 1) - (y - x)).trans (sub_eq_zero.mpr hfin))
      (two_ne_zero_fin hn)
  · refine absurd ?_ (two_ne_zero_fin hn)
    rw [← sub_eq_zero.mpr hfin.symm,
      show (y - 1) - (x + 1) = (y - x) - 2 by rw [two_eq_one_add_one]; abel,
      sub_sub_cancel]
  · exact Or.inl ⟨rfl, rfl⟩

private theorem sum_pair_of_zero {α β : Type*} [AddCommMonoid β]
    (s : Finset α) {f : α → β} (a b : α) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (h0 : ∀ x ∈ s, x ≠ a → x ≠ b → f x = 0) : ∑ x ∈ s, f x = f a + f b := by
  classical
  have hsub : ({a, b} : Finset α) ⊆ s := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact ha
    · exact (Finset.mem_singleton.mp hx2).symm ▸ hb
  rw [← Finset.sum_subset hsub fun x hx hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; exact h0 x hx hn.1 hn.2,
    Finset.sum_pair hab]

private theorem tsum_pair_of_zero {α β : Type*} [Finite α] [AddCommMonoid β]
    [TopologicalSpace β] {f : α → β} (a b : α) (hab : a ≠ b)
    (h0 : ∀ x, x ≠ a → x ≠ b → f x = 0) : ∑' x, f x = f a + f b := by
  let _ := Fintype.ofFinite α; rw [tsum_fintype]
  exact sum_pair_of_zero Finset.univ a b (Finset.mem_univ a) (Finset.mem_univ b) hab
    fun x _ ↦ h0 x

private theorem sum_measureReal_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ q : α, μ.real {q} = 1 := by
  have htr := ENNReal.toReal_sum (s := Finset.univ) (f := fun q : α ↦ μ {q})
    fun q _ ↦ measure_ne_top μ {q}
  rw [show ∑ q : α, μ {q} = 1 by simp, ENNReal.toReal_one] at htr; exact htr.symm

private theorem invariant_measureReal_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Measure α} [IsFiniteMeasure s] {T : Kernel α α}
    [IsMarkovKernel T] (hinv : T.Invariant s) (q : α) :
    s.real {q} = ∑ p : α, s.real {p} * (T p).real {q} := by
  have hi := (Kernel.invariant_iff_singleton.mp hinv) q; rw [tsum_fintype] at hi
  rw [Measure.real, ← hi, ENNReal.toReal_sum fun p _ ↦
    ENNReal.mul_ne_top (measure_ne_top s _) (measure_ne_top (T p) _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

end CyclePreliminaries

/-! ### Synchronized fixed-distance uniform avoidance coupling on cycles -/

section FixedDistanceCoupling

/-- Uniform stationary distribution on pairs `(x, x + Fin.ofNat n k)` on `Fin n`. -/
noncomputable def cycleFixedDistMeasure (n k : ℕ) [NeZero n] : Measure (Fin n × Fin n) :=
  ((PMF.uniformFintype (Fin n)).map (fun x : Fin n ↦ (x, x + Fin.ofNat n k))).toMeasure

instance instIsProbabilityMeasureCycleFixedDistMeasure (n k : ℕ) [NeZero n] :
    IsProbabilityMeasure (cycleFixedDistMeasure n k) := by
  unfold cycleFixedDistMeasure; infer_instance

@[simp] theorem cycleFixedDistMeasure_apply_singleton (n k : ℕ) [NeZero n] (x y : Fin n) :
    cycleFixedDistMeasure n k {(x, y)} =
      if y = x + Fin.ofNat n k then (n : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [cycleFixedDistMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply, tsum_eq_single x]
  · by_cases hy : y = x + Fin.ofNat n k
    · subst hy; simp
    · rw [ite_eq_right hy, ite_eq_right]; rintro ⟨_, rfl⟩; exact hy rfl
  · intro u hu; simp [Prod.ext_iff, hu.symm]

/-- Synchronized fixed-distance transition kernel on `Fin n × Fin n`. -/
noncomputable def cycleFixedDistKernel (n : ℕ) [NeZero n] :
    Kernel (Fin n × Fin n) (Fin n × Fin n) :=
  Kernel.ofPMF fun p ↦ (PMF.uniformFintype Bool).map fun b : Bool ↦
    if b then (p.1 + 1, p.2 + 1) else (p.1 - 1, p.2 - 1)

instance instIsMarkovKernelCycleFixedDistKernel (n : ℕ) [NeZero n] :
    IsMarkovKernel (cycleFixedDistKernel n) := by
  unfold cycleFixedDistKernel; infer_instance

theorem cycleFixedDistKernel_apply_singleton {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (p q : Fin n × Fin n) :
    cycleFixedDistKernel n p {q} =
      if q = (p.1 + 1, p.2 + 1) ∨ q = (p.1 - 1, p.2 - 1) then (2 : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [cycleFixedDistKernel, Kernel.ofPMF_apply_singleton, PMF.map_apply, tsum_fintype,
    Fintype.sum_bool]
  have hne : (p.1 + 1, p.2 + 1) ≠ (p.1 - 1, p.2 - 1) := fun h ↦
    (sub_one_ne_add_one_fin hn p.1) (congrArg Prod.fst h).symm
  by_cases h1 : q = (p.1 + 1, p.2 + 1)
  · subst h1; simp [hne]
  · by_cases h2 : q = (p.1 - 1, p.2 - 1)
    · subst h2; simp [hne.symm]
    · simp [h1, h2]

private theorem cycleGraph_srwPMF_eq_map_bool {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hdeg : ∀ v, 0 < (cycleGraph n).degree v) (u : Fin n) :
    (cycleGraph n).srwPMF hdeg u =
      (PMF.uniformFintype Bool).map (fun b : Bool ↦ if b then u + 1 else u - 1) := by
  ext v
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have hne : u + 1 ≠ u - 1 := (sub_one_ne_add_one_fin hn u).symm
  by_cases hadj : (cycleGraph n).Adj u v
  · rw [(cycleGraph n).srwPMF_apply_of_adj hdeg hadj, cycleGraph_degree_eq_two hn u]
    rcases (cycleGraph_adj_iff_eq_sub_or_add (by lia)).mp hadj with rfl | rfl
    · simp [hne.symm]
    · simp [hne]
  · rw [(cycleGraph n).srwPMF_apply_of_not_adj hdeg hadj]
    have hv1 : v ≠ u + 1 :=
      fun h ↦ hadj ((cycleGraph_adj_iff_eq_sub_or_add (by lia)).mpr (.inr h))
    have hv2 : v ≠ u - 1 :=
      fun h ↦ hadj ((cycleGraph_adj_iff_eq_sub_or_add (by lia)).mpr (.inl h))
    simp [hv1, hv2]

private theorem cycleGraph_srwKernel_apply_singleton {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hdeg : ∀ v, 0 < (cycleGraph n).degree v) (u v : Fin n) :
    (cycleGraph n).srwKernel hdeg u {v} =
      if v = u + 1 ∨ v = u - 1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hadj : (cycleGraph n).Adj u v
  · have hv : v = u + 1 ∨ v = u - 1 := by
      simpa [or_comm] using (cycleGraph_adj_iff_eq_sub_or_add (by lia)).mp hadj
    rw [(cycleGraph n).srwKernel_apply_singleton_of_adj hdeg hadj,
      cycleGraph_degree_eq_two hn u, ite_eq_left hv]; norm_num
  · have hv : ¬ (v = u + 1 ∨ v = u - 1) := by
      simpa [or_comm] using mt (cycleGraph_adj_iff_eq_sub_or_add (by lia)).mpr hadj
    rw [(cycleGraph n).srwKernel_apply_singleton_of_not_adj hdeg hadj, ite_eq_right hv]

private theorem cycleFixedDistKernel_map_fst {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hdeg : ∀ v, 0 < (cycleGraph n).degree v) (p : Fin n × Fin n) :
    (cycleFixedDistKernel n p).map Prod.fst = (cycleGraph n).srwKernel hdeg p.1 := by
  rw [cycleFixedDistKernel, Kernel.ofPMF_apply, PMF.toMeasure_map _ _ measurable_fst,
    PMF.map_comp, srwKernel_def, Kernel.ofPMF_apply, cycleGraph_srwPMF_eq_map_bool hn hdeg p.1]
  congr 2; ext (_ | _) <;> rfl

private theorem cycleFixedDistKernel_map_snd {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hdeg : ∀ v, 0 < (cycleGraph n).degree v) (p : Fin n × Fin n) :
    (cycleFixedDistKernel n p).map Prod.snd = (cycleGraph n).srwKernel hdeg p.2 := by
  rw [cycleFixedDistKernel, Kernel.ofPMF_apply, PMF.toMeasure_map _ _ measurable_snd,
    PMF.map_comp, srwKernel_def, Kernel.ofPMF_apply, cycleGraph_srwPMF_eq_map_bool hn hdeg p.2]
  congr 2; ext (_ | _) <;> rfl

private theorem invariant_srwKernel_uniformFin {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hdeg : ∀ v, 0 < (cycleGraph n).degree v) :
    ((cycleGraph n).srwKernel hdeg).Invariant (PMF.uniformFintype (Fin n)).toMeasure := by
  rw [Kernel.invariant_iff_singleton]; intro x'
  have hs : ∀ u : Fin n, (PMF.uniformFintype (Fin n)).toMeasure {u} = (n : ℝ≥0∞)⁻¹ :=
    fun u ↦ by simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u)]
  rw [tsum_pair_of_zero (x' - 1) (x' + 1) (sub_one_ne_add_one_fin hn x') fun u h1 h2 ↦ by
    have hnadj : ¬ (cycleGraph n).Adj u x' := fun hadj ↦ by
      rcases (cycleGraph_adj_iff_eq_sub_or_add (by lia)).mp hadj with rfl | rfl
      · exact h2 (sub_add_cancel u 1).symm
      · exact h1 (add_sub_cancel_right u 1).symm
    rw [(cycleGraph n).srwKernel_apply_singleton_of_not_adj hdeg hnadj, mul_zero]]
  rw [hs, hs, hs, cycleGraph_srwKernel_apply_singleton hn hdeg,
    ite_eq_left (Or.inl (sub_add_cancel x' 1).symm), cycleGraph_srwKernel_apply_singleton hn hdeg,
    ite_eq_left (Or.inr (add_sub_cancel_right x' 1).symm), ← mul_add,
    ENNReal.inv_two_add_inv_two, mul_one]

private theorem invariant_map_of_intertwine {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] {κ₁ : Kernel α α} {κ₂ : Kernel β β}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {φ : α → β} (hφ : Measurable φ)
    (hinv : κ₁.Invariant μ) (hint : ∀ x, (κ₁ x).map φ = κ₂ (φ x)) :
    κ₂.Invariant (μ.map φ) := by
  have heval1 : (markovChainLaw (μ.map φ) κ₂).map (fun ω ↦ ω 1) = μ.map φ := by
    rw [← Measure.markovChainLaw_map_comp μ κ₁ κ₂ hφ hint,
      Measure.map_map (measurable_pi_apply 1) (by fun_prop),
      show ((fun ω : ℕ → β ↦ ω 1) ∘ fun (ω : ℕ → α) t ↦ φ (ω t)) = φ ∘ (fun ω ↦ ω 1) from rfl,
      ← Measure.map_map hφ (measurable_pi_apply 1), markovChainLaw_map_eval_of_invariant hinv 1]
  have hstep1 := markovChainLaw_map_eval_succ (μ.map φ) κ₂ 0
  rw [markovChainLaw_map_eval_zero] at hstep1; exact hstep1.symm.trans heval1

/-- `cycleFixedDistMeasure n k` is invariant under `cycleFixedDistKernel n` (`3 ≤ n`). -/
theorem invariant_cycleFixedDistMeasure {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : ℕ) :
    (cycleFixedDistKernel n).Invariant (cycleFixedDistMeasure n k) := by
  let φ : Fin n → Fin n × Fin n := fun x ↦ (x, x + Fin.ofNat n k)
  have hφ : Measurable φ := measurable_of_countable φ
  rw [cycleFixedDistMeasure, ← PMF.toMeasure_map _ _ hφ]
  refine invariant_map_of_intertwine hφ (invariant_srwKernel_uniformFin hn
    (cycleGraph_degree_pos hn)) fun x ↦ ?_
  rw [srwKernel_def, Kernel.ofPMF_apply, PMF.toMeasure_map _ _ hφ,
    cycleGraph_srwPMF_eq_map_bool hn (cycleGraph_degree_pos hn) x, PMF.map_comp,
    cycleFixedDistKernel, Kernel.ofPMF_apply]
  congr 2; ext (_ | _) <;> simp [φ, add_right_comm, sub_add_eq_add_sub]

/-- **Synchronized fixed-distance uniform avoidance coupling on `SimpleGraph.cycleGraph n`**:
for `4 ≤ n` and `2 ≤ k ≤ n - 2`, `(cycleFixedDistMeasure n k, cycleFixedDistKernel n)` is a
uniform avoidance coupling of two simple random walks on `cycleGraph n`. -/
theorem isUniformSRWAvoidanceCoupling_cycleFixedDist {n k : ℕ} [NeZero n]
    (hn : 4 ≤ n) (hk₁ : 2 ≤ k) (hk₂ : k ≤ n - 2)
    (hdeg : ∀ v, 0 < (cycleGraph n).degree v) :
    IsUniformSRWAvoidanceCoupling (cycleGraph n) hdeg
      (cycleFixedDistMeasure n k) (cycleFixedDistKernel n) := by
  have hkval : (Fin.ofNat n k).val = k := Nat.mod_eq_of_lt (by lia)
  have h1val : ((1 : Fin n)).val = 1 := Nat.mod_eq_of_lt (by lia)
  rw [isUniformSRWAvoidanceCoupling_iff, isUniformAvoidanceCoupling_iff,
    isMarkovianAvoidanceProcess_iff]
  refine ⟨⟨inferInstance, invariant_cycleFixedDistMeasure (by lia) k, ?_, ?_⟩, fun x y _ ↦
    ⟨cycleFixedDistKernel_map_fst (by lia) hdeg (x, y),
      cycleFixedDistKernel_map_snd (by lia) hdeg (x, y)⟩⟩
  · intro x; rw [cycleFixedDistMeasure_apply_singleton, ite_eq_right]; intro h
    have hv := congrArg Fin.val ((by abel : Fin.ofNat n k = (x + Fin.ofNat n k) - x).trans
      (sub_eq_zero.mpr h.symm))
    rw [hkval, Fin.val_zero] at hv; lia
  · intro x y z hxy; rw [cycleFixedDistMeasure_apply_singleton] at hxy
    by_cases hy : y = x + Fin.ofNat n k
    · subst hy; rw [cycleFixedDistKernel_apply_singleton (by lia), ite_eq_right]
      rintro (h1 | h2)
      · have hv := congrArg Fin.val (add_left_cancel (congrArg Prod.fst h1))
        rw [hkval, h1val] at hv; lia
      · have hv := congrArg Fin.val ((by abel : Fin.ofNat n k + 1 =
            (x + Fin.ofNat n k) - (x - 1)).trans (sub_eq_zero.mpr (congrArg Prod.fst h2)))
        rw [Fin.val_add, hkval, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by lia)] at hv; lia
    · rw [ite_eq_right hy] at hxy; exact absurd rfl hxy

/-- `(cycleFixedDistMeasure n k, cycleFixedDistKernel n)` has minimum transition Shannon entropy
`log 2` at every state (`4 ≤ n`, `2 ≤ k ≤ n - 2`). -/
theorem isMinEntropyUniformSRWAvoidanceCoupling_cycleFixedDist {n k : ℕ} [NeZero n]
    (hn : 4 ≤ n) (hk₁ : 2 ≤ k) (hk₂ : k ≤ n - 2)
    (hdeg : ∀ v, 0 < (cycleGraph n).degree v) :
    IsMinEntropyUniformSRWAvoidanceCoupling (cycleGraph n) hdeg
      (cycleFixedDistMeasure n k) (cycleFixedDistKernel n) := by
  rw [isMinEntropyUniformSRWAvoidanceCoupling_iff]
  refine ⟨isUniformSRWAvoidanceCoupling_cycleFixedDist hn hk₁ hk₂ hdeg, fun x y _ ↦ ?_⟩
  rw [cycleGraph_degree_eq_two (by lia) x, cycleGraph_degree_eq_two (by lia) y, max_self,
    shannonEntropyReal_def, sum_pair_of_zero Finset.univ (x + 1, y + 1) (x - 1, y - 1)
      (Finset.mem_univ _) (Finset.mem_univ _)
      (fun h ↦ (sub_one_ne_add_one_fin (by lia) x) (congrArg Prod.fst h).symm)
      fun q _ h1 h2 ↦ by rw [Measure.real, cycleFixedDistKernel_apply_singleton (by lia),
        ite_eq_right (not_or.mpr ⟨h1, h2⟩), ENNReal.toReal_zero, Real.negMulLog_zero]]
  simp only [Measure.real]
  rw [cycleFixedDistKernel_apply_singleton (by lia), ite_eq_left (Or.inl rfl),
    cycleFixedDistKernel_apply_singleton (by lia), ite_eq_left (Or.inr rfl),
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.negMulLog, Real.log_inv]; ring_nf

/-- Every `SimpleGraph.cycleGraph n` (`4 ≤ n`) admits a minimum-entropy uniform avoidance coupling
of two simple random walks. -/
theorem admitsMinEntropyUniformSRWAvoidanceCoupling_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    AdmitsMinEntropyUniformSRWAvoidanceCoupling (cycleGraph n) := by
  have : NeZero n := ⟨by lia⟩; rw [admitsMinEntropyUniformSRWAvoidanceCoupling_iff]
  exact ⟨cycleGraph_degree_pos (by lia), cycleFixedDistMeasure n 2, cycleFixedDistKernel n,
    inferInstance, isMinEntropyUniformSRWAvoidanceCoupling_cycleFixedDist hn (le_refl 2) (by lia)
      _⟩

/-- Every `SimpleGraph.cycleGraph n` (`4 ≤ n`) admits a uniform avoidance coupling of two simple
random walks. -/
theorem admitsUniformSRWAvoidanceCoupling_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    AdmitsUniformSRWAvoidanceCoupling (cycleGraph n) := by
  obtain ⟨hdeg, s, T, hT, hmin⟩ := (admitsMinEntropyUniformSRWAvoidanceCoupling_iff _).mp
    (admitsMinEntropyUniformSRWAvoidanceCoupling_cycleGraph hn)
  rw [admitsUniformSRWAvoidanceCoupling_iff]
  exact ⟨hdeg, s, T, hT, ((isMinEntropyUniformSRWAvoidanceCoupling_iff _ _ _ _).mp hmin).1⟩

/-- **Semantic forbidden-state characterization on `SimpleGraph.cycleGraph n`** (`4 ≤ n`):
`(x, y)` has positive stationary probability in some uniform avoidance coupling on `cycleGraph n`
iff `x ≠ y` and `¬ (cycleGraph n).Adj x y`. -/
theorem exists_isUniformSRWAvoidanceCoupling_measure_ne_zero_cycleGraph_iff {n : ℕ}
    (hn : 4 ≤ n) (hdeg : ∀ v, 0 < (cycleGraph n).degree v) (x y : Fin n) :
    (∃ (s : Measure (Fin n × Fin n)) (T : Kernel (Fin n × Fin n) (Fin n × Fin n))
      (_ : IsMarkovKernel T),
        IsUniformSRWAvoidanceCoupling (cycleGraph n) hdeg s T ∧ s {(x, y)} ≠ 0) ↔
      x ≠ y ∧ ¬ (cycleGraph n).Adj x y := by
  have : NeZero n := ⟨by lia⟩
  refine ⟨fun ⟨_, _, _, h, hxy⟩ ↦ ⟨h.ne_of_measure_ne_zero hxy, h.not_adj_of_measure_ne_zero hxy⟩,
    fun hxy ↦ ?_⟩
  obtain ⟨hk₁, hk₂⟩ := (ne_and_not_adj_cycleGraph_iff_cycleCwDist hn).mp hxy
  refine ⟨cycleFixedDistMeasure n (cycleCwDist x y), cycleFixedDistKernel n, inferInstance,
    isUniformSRWAvoidanceCoupling_cycleFixedDist hn hk₁ hk₂ hdeg, ?_⟩
  have hc : Fin.ofNat n (cycleCwDist x y) = y - x := by
    ext; change cycleCwDist x y % n = (y - x).val
    rw [Nat.mod_eq_of_lt (cycleCwDist_lt x y), cycleCwDist_def]
  rw [cycleFixedDistMeasure_apply_singleton, ite_eq_left (by rw [hc, add_sub_cancel])]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)

/-- Stationary distribution for `k` synchronized walks spaced `2` apart around `Fin n`. -/
noncomputable def cycleMultiFixedDistMeasure (n k : ℕ) [NeZero n] :
    Measure (Fin k → Fin n) :=
  ((PMF.uniformFintype (Fin n)).map
    (fun x : Fin n ↦ fun i : Fin k ↦ x + Fin.ofNat n (2 * i.val))).toMeasure

/-- Synchronized `k`-token transition kernel on `Fin k → Fin n`. -/
noncomputable def cycleMultiFixedDistKernel (n k : ℕ) [NeZero n] :
    Kernel (Fin k → Fin n) (Fin k → Fin n) :=
  Kernel.ofPMF fun v ↦
    (PMF.uniformFintype Bool).map fun b : Bool ↦ fun i : Fin k ↦ if b then v i + 1 else v i - 1

instance instIsMarkovKernelCycleMultiFixedDistKernel (n k : ℕ) [NeZero n] :
    IsMarkovKernel (cycleMultiFixedDistKernel n k) := by
  unfold cycleMultiFixedDistKernel; infer_instance

/-- **Synchronized `k`-walk Markovian avoidance coupling on `SimpleGraph.cycleGraph n`**: for
`4 ≤ n` and `2 * k ≤ n`, `(cycleMultiFixedDistMeasure n k, cycleMultiFixedDistKernel n k)` is a
stationary Markovian avoidance coupling of `k` simple random walks on `cycleGraph n`. -/
theorem isMultiMarkovianAvoidanceCoupling_cycleMultiFixedDist {n k : ℕ} [NeZero n]
    (hn : 4 ≤ n) (hk : 2 * k ≤ n) (hdeg : ∀ v, 0 < (cycleGraph n).degree v) :
    IsMultiMarkovianAvoidanceCoupling (fun _ : Fin k ↦ (cycleGraph n).srwKernel hdeg)
      (cycleMultiFixedDistMeasure n k) (cycleMultiFixedDistKernel n k) := by
  let φ : Fin n → (Fin k → Fin n) := fun x i ↦ x + Fin.ofNat n (2 * i.val)
  let ν : Measure (Fin n) := (PMF.uniformFintype (Fin n)).toMeasure
  have hν_prob : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hφ : Measurable φ := measurable_of_countable φ
  have hs_eq : cycleMultiFixedDistMeasure n k = ν.map φ := by
    rw [cycleMultiFixedDistMeasure, PMF.toMeasure_map _ _ hφ]
  have hs_prob : IsProbabilityMeasure (cycleMultiFixedDistMeasure n k) := by
    rw [hs_eq]; exact (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr hν_prob
  have hint : ∀ x : Fin n, ((cycleGraph n).srwKernel hdeg x).map φ =
      cycleMultiFixedDistKernel n k (φ x) := fun x ↦ by
    rw [srwKernel_def, Kernel.ofPMF_apply, PMF.toMeasure_map _ _ hφ,
      cycleGraph_srwPMF_eq_map_bool (by lia) hdeg x, PMF.map_comp,
      cycleMultiFixedDistKernel, Kernel.ofPMF_apply]
    congr 2; ext (_ | _) i <;> simp [φ, add_right_comm, sub_add_eq_add_sub]
  rw [isMultiMarkovianAvoidanceCoupling_iff, isMultiMarkovianAvoidanceProcess_iff,
    isMultiCouplingOfKernels_iff]
  refine ⟨⟨hs_prob, hs_eq ▸ invariant_map_of_intertwine hφ
    (invariant_srwKernel_uniformFin (by lia) hdeg) hint, ?_, ?_⟩, inferInstance, fun i ↦ ?_⟩
  · intro v ⟨i, j, hij, hvij⟩
    rw [hs_eq, Measure.map_apply hφ (measurableSet_singleton v)]
    convert measure_empty (μ := ν); ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hφx
    have hval : 2 * i.val % n = 2 * j.val % n := congrArg Fin.val
      (add_left_cancel ((congrFun hφx i).trans (hvij.trans (congrFun hφx j).symm)))
    rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)] at hval
    exact hij (Fin.ext (by lia))
  · intro v w hv ⟨i, j, hij, hwij⟩
    rw [hs_eq, Measure.map_apply hφ (measurableSet_singleton v)] at hv
    obtain ⟨x, hx⟩ : (φ ⁻¹' {v}).Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ by
      rw [he, measure_empty] at hv; exact hv rfl
    have hvx : v = φ x := hx.symm; subst hvx
    rw [cycleMultiFixedDistKernel, Kernel.ofPMF_apply_singleton, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun b ↦ ?_
    classical
    by_contra hne
    have hwb : w = fun m : Fin k ↦ if b then φ x m + 1 else φ x m - 1 := by
      by_contra hnw; simp [hnw] at hne
    have hbi := congrFun hwb i; rw [hwij] at hbi
    have hij_nat : i.val < j.val := hij; clear hij
    have hi_lt := i.isLt; have hj_lt := j.isLt
    have hc : cycleCwDist (φ x i) (φ x j) = 2 * j.val - 2 * i.val := by
      have hd : φ x j - φ x i = Fin.ofNat n (2 * j.val - 2 * i.val) := by
        apply add_left_cancel (a := Fin.ofNat n (2 * i.val))
        have ha : Fin.ofNat n (2 * i.val) + Fin.ofNat n (2 * j.val - 2 * i.val) =
            Fin.ofNat n (2 * j.val) := by
          ext; change (2 * i.val % n + (2 * j.val - 2 * i.val) % n) % n = 2 * j.val % n
          rw [← Nat.add_mod, Nat.add_sub_of_le (Nat.mul_le_mul_left 2 hij_nat.le)]
        rw [ha]; dsimp only [φ]; abel
      rw [cycleCwDist, hd]; exact Nat.mod_eq_of_lt (by omega)
    have hadj : (cycleGraph n).Adj (φ x i) (φ x j) := by
      rw [cycleGraph_adj_iff_eq_sub_or_add (by omega)]
      cases b <;> [exact Or.inl hbi; exact Or.inr hbi]
    rw [cycleGraph_adj_iff_cycleCwDist (by omega), hc] at hadj; omega
  · rw [isMarkovChainWithKernel_iff]
    have hmeas_i : ∀ t : ℕ, Measurable (fun ω : ℕ → Fin k → Fin n ↦ ω t i) :=
      fun t ↦ (measurable_pi_apply i).comp (measurable_pi_apply t)
    refine ⟨hmeas_i, ⟨(measurable_pi_iff.mpr hmeas_i).aemeasurable, ?_⟩⟩
    have hproj : ∀ v : Fin k → Fin n,
        (cycleMultiFixedDistKernel n k v).map (fun w ↦ w i) =
          (cycleGraph n).srwKernel hdeg (v i) := fun v ↦ by
      rw [cycleMultiFixedDistKernel, Kernel.ofPMF_apply,
        PMF.toMeasure_map _ _ (measurable_pi_apply i), PMF.map_comp, srwKernel_def,
        Kernel.ofPMF_apply, cycleGraph_srwPMF_eq_map_bool (by lia) hdeg (v i)]; congr 2
    have heval0 :
        (markovChainLaw (cycleMultiFixedDistMeasure n k) (cycleMultiFixedDistKernel n k)).map
          (fun ω ↦ ω 0 i) = (cycleMultiFixedDistMeasure n k).map (fun w ↦ w i) := by
      rw [show (fun ω : ℕ → Fin k → Fin n ↦ ω 0 i) = (fun w : Fin k → Fin n ↦ w i) ∘
        (fun ω ↦ ω 0) from rfl, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply 0),
        markovChainLaw_map_eval_zero]
    rw [heval0]; exact Measure.markovChainLaw_map_comp _ _ _ (measurable_pi_apply i) hproj

end FixedDistanceCoupling

/-! ### Rigidity and fixed clockwise distance of uniform avoidance couplings on cycles -/

section UniformCycleRigidity

private theorem eq_cycleFixedDistKernel_of_half {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {μ : Measure (Fin n × Fin n)} [IsProbabilityMeasure μ] {p : Fin n × Fin n}
    (h1 : μ {(p.1 + 1, p.2 + 1)} = (2 : ℝ≥0∞)⁻¹)
    (h2 : μ {(p.1 - 1, p.2 - 1)} = (2 : ℝ≥0∞)⁻¹) :
    μ = cycleFixedDistKernel n p := by
  let S : Finset (Fin n × Fin n) := {(p.1 + 1, p.2 + 1), (p.1 - 1, p.2 - 1)}
  have hpair : (p.1 + 1, p.2 + 1) ≠ (p.1 - 1, p.2 - 1) := fun h ↦
    (sub_one_ne_add_one_fin hn p.1) (congrArg Prod.fst h).symm
  have hrest : ∑ q ∈ Finset.univ \ S, μ.real {q} = 0 := by
    have hsumS : ∑ q ∈ S, μ.real {q} = 1 := by
      rw [Finset.sum_pair hpair, Measure.real, Measure.real, h1, h2]; norm_num
    linarith [Finset.sum_sdiff (f := fun q ↦ μ.real {q}) (Finset.subset_univ S),
      sum_measureReal_eq_one μ]
  refine Measure.ext_of_singleton fun q ↦ ?_
  rw [cycleFixedDistKernel_apply_singleton hn]
  by_cases hq1 : q = (p.1 + 1, p.2 + 1)
  · subst hq1; rw [ite_eq_left (Or.inl rfl), h1]
  · by_cases hq2 : q = (p.1 - 1, p.2 - 1)
    · subst hq2; rw [ite_eq_left (Or.inr rfl), h2]
    · have hmem : q ∈ Finset.univ \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, by simp [S, hq1, hq2]⟩
      have hr := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).mp hrest q hmem
      rw [ite_eq_right (not_or.mpr ⟨hq1, hq2⟩),
        (measureReal_eq_zero_iff (h := measure_ne_top μ {q})).mp hr]

/-- **Every uniform avoidance coupling on `SimpleGraph.cycleGraph n` (`4 ≤ n`) agrees with the
synchronized fixed-distance kernel on its stationary support**. -/
theorem IsUniformSRWAvoidanceCoupling.eq_cycleFixedDistKernel {n : ℕ} [NeZero n]
    {hdeg : ∀ v, 0 < (cycleGraph n).degree v} {s : Measure (Fin n × Fin n)}
    {T : Kernel (Fin n × Fin n) (Fin n × Fin n)} [IsMarkovKernel T] (hn : 4 ≤ n)
    (h : IsUniformSRWAvoidanceCoupling (cycleGraph n) hdeg s T) {x y : Fin n}
    (hxy : s {(x, y)} ≠ 0) :
    T (x, y) = cycleFixedDistKernel n (x, y) := by
  have hn3 : 3 ≤ n := by lia
  have huac : IsUniformAvoidanceCoupling ((cycleGraph n).srwKernel hdeg)
      ((cycleGraph n).srwKernel hdeg) s T := (isUniformSRWAvoidanceCoupling_iff _ _ _ _).mp h
  have hproc := (isMarkovianAvoidanceProcess_iff s T).mp h.isMarkovianAvoidanceProcess
  have hsprob : IsProbabilityMeasure s := hproc.1
  have hind : ∀ d : ℕ,
      (∀ u v : Fin n, s {(u, v)} ≠ 0 → cycleCwDist u v = d →
        T (u, v) = cycleFixedDistKernel n (u, v)) ∧
      (∀ q p : Fin n × Fin n, s {q} ≠ 0 → cycleCwDist p.1 p.2 = d →
        cycleCwDist q.1 q.2 ≠ d → T q {p} = 0) := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      have ha : ∀ u v : Fin n, s {(u, v)} ≠ 0 → cycleCwDist u v = d →
          T (u, v) = cycleFixedDistKernel n (u, v) := fun u v huv hd ↦ by
        obtain ⟨hd2, _⟩ := (ne_and_not_adj_cycleGraph_iff_cycleCwDist hn).mp
          ⟨h.ne_of_measure_ne_zero huv, h.not_adj_of_measure_ne_zero huv⟩
        have hfst : T (u, v) {(u + 1, v - 1)} + T (u, v) {(u + 1, v + 1)} = (2 : ℝ≥0∞)⁻¹ := by
          have hs1 := huac.tsum_fst_eq huv (u + 1)
          rwa [tsum_pair_of_zero (v - 1) (v + 1) (sub_one_ne_add_one_fin hn3 v) fun v' h1 h2 ↦ by
            by_contra hne
            exact (not_or.mpr ⟨h1, h2⟩)
              ((cycleGraph_adj_iff_eq_sub_or_add (by lia)).mp
                (h.adj_and_not_adj_of_step huv hne).2.1),
            cycleGraph_srwKernel_apply_singleton hn3 hdeg, ite_eq_left (Or.inl rfl)] at hs1
        have hsnd : T (u, v) {(u - 1, v - 1)} + T (u, v) {(u + 1, v - 1)} = (2 : ℝ≥0∞)⁻¹ := by
          have hs2 := huac.tsum_snd_eq huv (v - 1)
          rwa [tsum_pair_of_zero (u - 1) (u + 1) (sub_one_ne_add_one_fin hn3 u) fun u' h1 h2 ↦ by
            by_contra hne
            exact (not_or.mpr ⟨h1, h2⟩)
              ((cycleGraph_adj_iff_eq_sub_or_add (by lia)).mp
                (h.adj_and_not_adj_of_step huv hne).1),
            cycleGraph_srwKernel_apply_singleton hn3 hdeg, ite_eq_left (Or.inr rfl)] at hs2
        have hcw := cycleCwDist_add_one_sub_one hn3 hd2; rw [hd] at hcw hd2
        have h0 := (ih (d - 2) (by lia)).2 (u, v) (u + 1, v - 1) huv hcw (by lia)
        rw [h0, zero_add] at hfst; rw [h0, add_zero] at hsnd
        exact eq_cycleFixedDistKernel_of_half hn3 hfst hsnd
      refine ⟨ha, fun q p hsq hpd hqd ↦ ?_⟩
      let D : Finset (Fin n × Fin n) := Finset.univ.filter fun r ↦ cycleCwDist r.1 r.2 = d
      have hD_cl : ∀ r ∈ D, s.real {r} * (∑ p' ∈ D, (T r).real {p'}) = s.real {r} := fun r hr ↦ by
        by_cases hsr : s {r} = 0
        · simp [Measure.real, hsr]
        · have hrd := (Finset.mem_filter.mp hr).2
          rw [ha r.1 r.2 hsr hrd, sum_pair_of_zero D (r.1 + 1, r.2 + 1) (r.1 - 1, r.2 - 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hrd]⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hrd]⟩)
            (fun he ↦ (sub_one_ne_add_one_fin hn3 r.1) (congrArg Prod.fst he).symm)
            fun z _ h1 h2 ↦ by rw [Measure.real, cycleFixedDistKernel_apply_singleton hn3,
              ite_eq_right (not_or.mpr ⟨h1, h2⟩), ENNReal.toReal_zero]]
          simp only [Measure.real]
          rw [cycleFixedDistKernel_apply_singleton hn3, ite_eq_left (Or.inl rfl),
            cycleFixedDistKernel_apply_singleton hn3, ite_eq_left (Or.inr rfl)]; norm_num
      have hbal : ∑ r ∈ Finset.univ \ D, ∑ p' ∈ D, s.real {r} * (T r).real {p'} = 0 := by
        have hsumD : ∑ p' ∈ D, s.real {p'} =
            ∑ r : Fin n × Fin n, ∑ p' ∈ D, s.real {r} * (T r).real {p'} := by
          rw [Finset.sum_congr rfl fun p' _ ↦ invariant_measureReal_eq hproc.2.1 p',
            Finset.sum_comm]
        rw [← Finset.sum_sdiff (Finset.subset_univ D)] at hsumD
        have hDin : ∑ r ∈ D, ∑ p' ∈ D, s.real {r} * (T r).real {p'} = ∑ r ∈ D, s.real {r} :=
          Finset.sum_congr rfl fun r hr ↦ by rw [← Finset.mul_sum, hD_cl r hr]
        linarith
      have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg measureReal_nonneg measureReal_nonneg).mp hbal q
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, fun hm ↦ hqd (Finset.mem_filter.mp hm).2⟩)
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_nonneg measureReal_nonneg measureReal_nonneg).mp hrow0 p
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpd⟩)
      exact (measureReal_eq_zero_iff (h := measure_ne_top (T q) {p})).mp <|
        (mul_eq_zero.mp ht0).resolve_left <|
          mt (measureReal_eq_zero_iff (h := measure_ne_top s {q})).mp hsq
  exact (hind (cycleCwDist x y)).1 x y hxy rfl

/-- **Every uniform avoidance coupling on `SimpleGraph.cycleGraph n` (`4 ≤ n`) preserves clockwise
distance on every transition of positive probability from its stationary support**. -/
theorem IsUniformSRWAvoidanceCoupling.cycleCwDist_eq_of_step {n : ℕ}
    {hdeg : ∀ v, 0 < (cycleGraph n).degree v} {s : Measure (Fin n × Fin n)}
    {T : Kernel (Fin n × Fin n) (Fin n × Fin n)} [IsMarkovKernel T] (hn : 4 ≤ n)
    (h : IsUniformSRWAvoidanceCoupling (cycleGraph n) hdeg s T) {x y x' y' : Fin n}
    (hxy : s {(x, y)} ≠ 0) (ht : T (x, y) {(x', y')} ≠ 0) :
    cycleCwDist x' y' = cycleCwDist x y := by
  have : NeZero n := ⟨by lia⟩
  rw [h.eq_cycleFixedDistKernel hn hxy, cycleFixedDistKernel_apply_singleton (by lia)] at ht
  by_cases hc : (x', y') = (x + 1, y + 1) ∨ (x', y') = (x - 1, y - 1)
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [ite_eq_right hc] at ht; exact absurd rfl ht

/-- **Any uniform avoidance coupling on `SimpleGraph.cycleGraph n` (`4 ≤ n`) has constant
clockwise distance from `X` to `Y` along almost every trajectory**. -/
theorem IsUniformSRWAvoidanceCoupling.ae_cycleCwDist_eq_zero {n : ℕ}
    {hdeg : ∀ v, 0 < (cycleGraph n).degree v} {s : Measure (Fin n × Fin n)}
    {T : Kernel (Fin n × Fin n) (Fin n × Fin n)} [IsMarkovKernel T] (hn : 4 ≤ n)
    (h : IsUniformSRWAvoidanceCoupling (cycleGraph n) hdeg s T) :
    ∀ᵐ ω ∂markovChainLaw s T, ∀ t : ℕ,
      cycleCwDist (fstCoord t ω) (sndCoord t ω) =
        cycleCwDist (fstCoord 0 ω) (sndCoord 0 ω) := by
  have hproc := (isMarkovianAvoidanceProcess_iff s T).mp h.isMarkovianAvoidanceProcess
  have : IsProbabilityMeasure s := hproc.1
  simp only [fstCoord_apply, sndCoord_apply]
  suffices h1 : ∀ᵐ ω ∂markovChainLaw s T, ∀ t : ℕ,
      cycleCwDist (ω (t + 1)).1 (ω (t + 1)).2 = cycleCwDist (ω t).1 (ω t).2 by
    filter_upwards [h1] with ω hω t
    induction t with | zero => rfl | succ t ih => exact (hω t).trans ih
  rw [ae_all_iff]; intro t
  let E : Set ((Fin n × Fin n) × (Fin n × Fin n)) :=
    {r | cycleCwDist r.2.1 r.2.2 ≠ cycleCwDist r.1.1 r.1.2}
  have hmeas : MeasurableSet E := E.to_countable.measurableSet
  have hpair := markovChainLaw_map_pair_succ s T t
  rw [markovChainLaw_map_eval_of_invariant hproc.2.1 t] at hpair
  have hzero : markovChainLaw s T ((fun ω : ℕ → Fin n × Fin n ↦ (ω t, ω (t + 1))) ⁻¹' E) = 0 := by
    rw [← Measure.map_apply (by fun_prop) hmeas, hpair,
      ← Measure.tsum_indicator_apply_singleton (s ⊗ₘ T) E hmeas]
    refine tsum_eq_zero_iff.mpr fun ⟨p, q⟩ ↦ ?_
    by_cases hmem : (p, q) ∈ E
    · rw [Set.indicator_of_mem hmem,
        show ({(p, q)} : Set _) = {p} ×ˢ {q} by ext ⟨_, _⟩; simp [Prod.ext_iff],
        Measure.compProd_apply_prod (measurableSet_singleton p) (measurableSet_singleton q),
        lintegral_singleton]
      by_cases hp : s {p} = 0
      · simp [hp]
      · simp [show T p {q} = 0 by by_contra hne; exact hmem (h.cycleCwDist_eq_of_step hn hp hne)]
    · exact Set.indicator_of_notMem hmem _
  exact ae_iff.mpr (by simpa [E, Classical.not_not] using hzero)

end UniformCycleRigidity

/-! ### Alternating clockwise-distance counterexamples on cycles -/

section AlternatingCycleCounterexample

private theorem ofNat_add_two_fin {n : ℕ} [NeZero n] (d₀ : ℕ) :
    Fin.ofNat n (d₀ + 2) = Fin.ofNat n d₀ + 2 := by
  ext; change (d₀ + 2) % n = (d₀ % n + 2 % n) % n; rw [← Nat.add_mod]

private theorem ofNat_ne_ofNat_add_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) (d₀ : ℕ) :
    Fin.ofNat n d₀ ≠ Fin.ofNat n (d₀ + 2) := fun h ↦
  two_ne_zero_fin hn <| (by abel : (2 : Fin n) = (Fin.ofNat n d₀ + 2) - Fin.ofNat n d₀).trans <|
    by rw [← ofNat_add_two_fin, h, sub_self]

/-- Uniform stationary mass on `{(x, x + d₀)} ∪ {(x, x + (d₀ + 2))}` in `Fin n × Fin n`. -/
noncomputable def alternatingCycleMeasure (n d₀ : ℕ) [NeZero n] : Measure (Fin n × Fin n) :=
  ((PMF.uniformFintype (Fin n × Bool)).map fun xb : Fin n × Bool ↦
    (xb.1, xb.1 + if xb.2 then Fin.ofNat n d₀ else Fin.ofNat n (d₀ + 2))).toMeasure

instance instIsProbabilityMeasureAlternatingCycleMeasure (n d₀ : ℕ) [NeZero n] :
    IsProbabilityMeasure (alternatingCycleMeasure n d₀) := by
  unfold alternatingCycleMeasure; infer_instance

theorem alternatingCycleMeasure_apply_singleton {n : ℕ} [NeZero n] (hn : 3 ≤ n) (d₀ : ℕ)
    (x y : Fin n) :
    alternatingCycleMeasure n d₀ {(x, y)} =
      if y = x + Fin.ofNat n d₀ ∨ y = x + Fin.ofNat n (d₀ + 2) then
        (n : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  rw [alternatingCycleMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x _ (by simp)]
  · rw [Fintype.sum_bool]
    have hc : ∀ b, (PMF.uniformFintype (Fin n × Bool)) (x, b) = (n : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ :=
      fun _ ↦ by simp [Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne n)))
          (Or.inl (ENNReal.natCast_ne_top n))]
    simp only [Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq, true_and, hc]
    have hne : x + Fin.ofNat n d₀ ≠ x + Fin.ofNat n (d₀ + 2) := fun h ↦
      ofNat_ne_ofNat_add_two hn d₀ (add_left_cancel h)
    by_cases h1 : y = x + Fin.ofNat n d₀
    · rw [ite_eq_left h1, ite_eq_right fun h2 ↦ hne (h1.symm.trans h2),
        ite_eq_left (Or.inl h1), add_zero]
    · by_cases h2 : y = x + Fin.ofNat n (d₀ + 2)
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2), zero_add]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩), add_zero]
  · intro u _ hu; rw [Fintype.sum_bool]; simp [Prod.ext_iff, hu.symm]

/-- First-token step kernel for the alternating-distance coupling on `Fin n`. -/
noncomputable def alternatingCycleFstKernel (n d₀ : ℕ) [NeZero n] :
    Kernel (Fin n × Fin n) (Fin n) :=
  Kernel.ofPMF fun p ↦
    if p.2 = p.1 + Fin.ofNat n d₀ then PMF.pure (p.1 - 1)
    else if p.2 = p.1 + Fin.ofNat n (d₀ + 2) then PMF.pure (p.1 + 1)
    else (PMF.uniformFintype Bool).map fun b : Bool ↦ if b then p.1 + 1 else p.1 - 1

instance instIsMarkovKernelAlternatingCycleFstKernel (n d₀ : ℕ) [NeZero n] :
    IsMarkovKernel (alternatingCycleFstKernel n d₀) := by
  unfold alternatingCycleFstKernel; infer_instance

/-- Second-token step kernel for the alternating-distance coupling on `Fin n`. -/
noncomputable def alternatingCycleSndKernel (n : ℕ) [NeZero n] :
    Kernel (Fin n × Fin n) (Fin n) :=
  Kernel.ofPMF fun p ↦
    (PMF.uniformFintype Bool).map fun b : Bool ↦ if b then p.2 + 1 else p.2 - 1

instance instIsMarkovKernelAlternatingCycleSndKernel (n : ℕ) [NeZero n] :
    IsMarkovKernel (alternatingCycleSndKernel n) := by
  unfold alternatingCycleSndKernel; infer_instance

/-- Combined one-round Markov kernel of the alternating-distance coupling on `Fin n`. -/
noncomputable def alternatingCycleKernel (n d₀ : ℕ) [NeZero n] :
    Kernel (Fin n × Fin n) (Fin n × Fin n) :=
  superMarkovianKernel (alternatingCycleFstKernel n d₀) (alternatingCycleSndKernel n)

instance instIsMarkovKernelAlternatingCycleKernel (n d₀ : ℕ) [NeZero n] :
    IsMarkovKernel (alternatingCycleKernel n d₀) := by
  unfold alternatingCycleKernel; infer_instance

private theorem alternatingCycleSndKernel_eq_srwKernel {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hdeg : ∀ v, 0 < (cycleGraph n).degree v) (p : Fin n × Fin n) :
    alternatingCycleSndKernel n p = (cycleGraph n).srwKernel hdeg p.2 := by
  rw [alternatingCycleSndKernel, Kernel.ofPMF_apply, srwKernel_def, Kernel.ofPMF_apply,
    cycleGraph_srwPMF_eq_map_bool hn hdeg p.2]

private theorem alternatingCycleKernel_map_snd {n d₀ : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hdeg : ∀ v, 0 < (cycleGraph n).degree v) (p : Fin n × Fin n) :
    (alternatingCycleKernel n d₀ p).map Prod.snd = (cycleGraph n).srwKernel hdeg p.2 := by
  refine Measure.ext_of_singleton fun y' ↦ ?_
  rw [Measure.map_apply measurable_snd (measurableSet_singleton y'),
    ← Measure.tsum_indicator_apply_singleton _ _
      ((measurableSet_singleton y').preimage measurable_snd),
    tsum_fintype, Fintype.sum_prod_type]
  have hcol : ∀ x' : Fin n,
      (∑ v : Fin n, ((Prod.snd : Fin n × Fin n → Fin n) ⁻¹' {y'}).indicator
        (fun q ↦ alternatingCycleKernel n d₀ p {q}) (x', v)) =
      alternatingCycleFstKernel n d₀ p {x'} *
        (cycleGraph n).srwKernel hdeg p.2 {y'} := fun x' ↦ by
    rw [Finset.sum_eq_single y' (fun v _ hv ↦ Set.indicator_of_notMem hv _) (by simp)]
    have hm : (x', y') ∈ (Prod.snd : Fin n × Fin n → Fin n) ⁻¹' {y'} := rfl
    rw [Set.indicator_of_mem hm, alternatingCycleKernel, superMarkovianKernel_apply_singleton,
      alternatingCycleSndKernel_eq_srwKernel hn hdeg]
  simp_rw [hcol, ← Finset.sum_mul]
  rw [show ∑ x' : Fin n, alternatingCycleFstKernel n d₀ p {x'} = 1 by simp, one_mul]

/-- **Turn-based alternating-distance avoidance coupling on `SimpleGraph.cycleGraph n`** (`4 ≤ n`,
`1 ≤ d₀`, `d₀ + 3 ≤ n`). -/
theorem isSRWStationarySuperMarkovianAvoidanceCoupling_alternatingCycle {n d₀ : ℕ} [NeZero n]
    (hn : 4 ≤ n) (hd₁ : 1 ≤ d₀) (hd₂ : d₀ + 3 ≤ n)
    (hdeg : ∀ v, 0 < (cycleGraph n).degree v) :
    IsSRWStationarySuperMarkovianAvoidanceCoupling (cycleGraph n) hdeg
      (alternatingCycleMeasure n d₀) (alternatingCycleFstKernel n d₀)
      (alternatingCycleSndKernel n) := by
  let a : Fin n := Fin.ofNat n d₀
  let b : Fin n := Fin.ofNat n (d₀ + 2)
  have hb : b = a + 2 := ofNat_add_two_fin d₀
  have hab : a ≠ b := ofNat_ne_ofNat_add_two (by lia) d₀
  have haval : a.val = d₀ := Nat.mod_eq_of_lt (by lia)
  have hbval : b.val = d₀ + 2 := Nat.mod_eq_of_lt (by lia)
  have hn3 : 3 ≤ n := by lia
  let ν : Measure (Fin n) := (PMF.uniformFintype (Fin n)).toMeasure
  let q : Fin n → Fin n → ℝ≥0∞ := fun x y ↦ if y = x + a ∨ y = x + b then (2 : ℝ≥0∞)⁻¹ else 0
  let T := alternatingCycleKernel n d₀
  have h0 : ∀ x y : Fin n, alternatingCycleMeasure n d₀ {(x, y)} = ν {x} * q x y := fun x y ↦ by
    rw [alternatingCycleMeasure_apply_singleton hn3, show ν {x} = (n : ℝ≥0∞)⁻¹ by
      simp [ν, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]]
    dsimp only [q]
    by_cases hy : y = x + a ∨ y = x + b
    · rw [ite_eq_left hy, ite_eq_left hy]
    · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]
  have hnorm : ∀ x : Fin n, ∑' y : Fin n, q x y = 1 := fun x ↦ by
    rw [tsum_pair_of_zero (x + a) (x + b) (fun h ↦ hab (add_left_cancel h))
      fun y h1 h2 ↦ ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
    rw [ite_eq_left (Or.inl (rfl : x + a = x + a)), ite_eq_left (Or.inr (rfl : x + b = x + b)),
      ENNReal.inv_two_add_inv_two]
  have hstep : ∀ x x' y' : Fin n,
      ∑' y : Fin n, q x y * T (x, y) {(x', y')} =
        (cycleGraph n).srwKernel hdeg x {x'} * q x' y' := fun x x' y' ↦ by
    have hne : x + a ≠ x + b := fun h ↦ hab (add_left_cancel h)
    rw [tsum_pair_of_zero (x + a) (x + b) hne fun y h1 h2 ↦ by
      rw [show q x y = 0 from ite_eq_right (not_or.mpr ⟨h1, h2⟩), zero_mul]]
    have hTa : T (x, x + a) {(x', y')} = (if x' = x - 1 then 1 else 0) * q x' y' := by
      rw [show T = superMarkovianKernel _ _ from rfl, superMarkovianKernel_apply_singleton,
        alternatingCycleSndKernel_eq_srwKernel hn3 hdeg,
        cycleGraph_srwKernel_apply_singleton hn3 hdeg]
      change (Kernel.ofPMF _ (x, x + a) {x'}) * _ = _
      rw [Kernel.ofPMF_apply_singleton, ite_eq_left (rfl : x + a = x + a), PMF.pure_apply]
      by_cases hx' : x' = x - 1
      · subst hx'; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
        dsimp only [q]
        rw [show x + a + 1 = x - 1 + b by rw [hb, two_eq_one_add_one]; abel,
          show x + a - 1 = x - 1 + a by abel]; simp only [or_comm]
      · simp [hx']
    have hTb : T (x, x + b) {(x', y')} = (if x' = x + 1 then 1 else 0) * q x' y' := by
      rw [show T = superMarkovianKernel _ _ from rfl, superMarkovianKernel_apply_singleton,
        alternatingCycleSndKernel_eq_srwKernel hn3 hdeg,
        cycleGraph_srwKernel_apply_singleton hn3 hdeg]
      change (Kernel.ofPMF _ (x, x + b) {x'}) * _ = _
      rw [Kernel.ofPMF_apply_singleton, ite_eq_right hne.symm,
        ite_eq_left (rfl : x + b = x + b), PMF.pure_apply]
      by_cases hx' : x' = x + 1
      · subst hx'; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]
        dsimp only [q]
        rw [show x + b + 1 = x + 1 + b by abel,
          show x + b - 1 = x + 1 + a by rw [hb, two_eq_one_add_one]; abel]
        simp only [or_comm]
      · simp [hx']
    rw [show q x (x + a) = (2 : ℝ≥0∞)⁻¹ from ite_eq_left (Or.inl rfl),
      show q x (x + b) = (2 : ℝ≥0∞)⁻¹ from ite_eq_left (Or.inr rfl),
      hTa, hTb, cycleGraph_srwKernel_apply_singleton hn3 hdeg]
    have hxpm : x + 1 ≠ x - 1 := (sub_one_ne_add_one_fin hn3 x).symm
    by_cases hx1 : x' = x + 1
    · subst hx1; simp [hxpm]
    · by_cases hx2 : x' = x - 1
      · subst hx2; simp [hxpm.symm]
      · simp [hx1, hx2]
  have hinv : T.Invariant (alternatingCycleMeasure n d₀) := by
    rw [Kernel.invariant_iff_singleton]; rintro ⟨x', y'⟩
    rw [tsum_prod']; simp_rw [h0, mul_assoc, ENNReal.tsum_mul_left, hstep, ← mul_assoc,
      ENNReal.tsum_mul_right]
    rw [Kernel.invariant_iff_singleton.mp (invariant_srwKernel_uniformFin hn3 hdeg) x']
  have hs_fst : (alternatingCycleMeasure n d₀).map Prod.fst = ν := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [Measure.map_apply measurable_fst (measurableSet_singleton x),
      ← Measure.tsum_indicator_apply_singleton _ _
        ((measurableSet_singleton x).preimage measurable_fst),
      tsum_prod', tsum_eq_single x]
    · have hm : ∀ v : Fin n, (x, v) ∈ (Prod.fst : Fin n × Fin n → Fin n) ⁻¹' {x} := fun _ ↦ rfl
      simp_rw [Set.indicator_of_mem (hm _), h0, ENNReal.tsum_mul_left, hnorm, mul_one]
    · intro u hu; refine tsum_eq_zero_iff.mpr fun v ↦ Set.indicator_of_notMem hu _
  rw [isSRWStationarySuperMarkovianAvoidanceCoupling_iff,
    isStationarySuperMarkovianAvoidanceCoupling_iff, isMarkovianAvoidanceCoupling_iff,
    isMarkovianAvoidanceProcess_iff, isCouplingOfKernels_iff]
  refine ⟨⟨inferInstance, hinv, ?_, ?_⟩, inferInstance, ?_, ?_⟩
  · intro x; rw [alternatingCycleMeasure_apply_singleton hn3, ite_eq_right]
    rintro (ha0 | hb0)
    · have hv := congrArg Fin.val ((by abel : a = (x + a) - x).trans (sub_eq_zero.mpr ha0.symm))
      rw [haval, Fin.val_zero] at hv; lia
    · have hv := congrArg Fin.val ((by abel : b = (x + b) - x).trans (sub_eq_zero.mpr hb0.symm))
      rw [hbval, Fin.val_zero] at hv; lia
  · intro x y z hxy; rw [alternatingCycleMeasure_apply_singleton hn3] at hxy
    have hyab : y = x + a ∨ y = x + b := by
      by_contra hc; rw [ite_eq_right hc] at hxy; exact hxy rfl
    have ha1_ne : a + 1 ≠ 0 := fun hc ↦ by
      have hv := congrArg Fin.val hc
      have h1v : ((1 : Fin n)).val = 1 := Nat.mod_eq_of_lt (by lia)
      rw [Fin.val_add, haval, h1v, Fin.val_zero, Nat.mod_eq_of_lt (by lia)] at hv; lia
    rw [superMarkovianKernel_apply_singleton]
    rcases hyab with rfl | rfl
    · change (Kernel.ofPMF _ (x, x + a) {x + a}) * _ = 0
      rw [Kernel.ofPMF_apply_singleton, ite_eq_left rfl, PMF.pure_apply, ite_eq_right, zero_mul]
      exact fun hc ↦ ha1_ne ((by abel : a + 1 = (x + a) - (x - 1)).trans (sub_eq_zero.mpr hc))
    · have hne : x + b ≠ x + a := fun hc ↦ hab (add_left_cancel hc).symm
      change (Kernel.ofPMF _ (x, x + b) {x + b}) * _ = 0
      rw [Kernel.ofPMF_apply_singleton, ite_eq_right hne, ite_eq_left rfl, PMF.pure_apply,
        ite_eq_right, zero_mul]
      exact fun hc ↦ ha1_ne
        ((by rw [hb, two_eq_one_add_one]; abel : a + 1 = (x + b) - (x + 1)).trans
          (sub_eq_zero.mpr hc))
  · rw [isMarkovChainWithKernel_iff, markovChainLaw_map_fstCoord_zero, hs_fst]
    exact ⟨measurable_fstCoord, hasLaw_fstCoord_of_filtering q h0 hnorm hstep⟩
  · rw [isMarkovChainWithKernel_iff, markovChainLaw_map_sndCoord_zero]
    refine ⟨measurable_sndCoord, ⟨(measurable_pi_iff.mpr measurable_sndCoord).aemeasurable, ?_⟩⟩
    simp only [sndCoord_apply]
    exact Measure.markovChainLaw_map_comp _ T ((cycleGraph n).srwKernel hdeg) measurable_snd
      (alternatingCycleKernel_map_snd hn3 hdeg)

/-- `(alternatingCycleMeasure n d₀, alternatingCycleKernel n d₀)` is a Markovian avoidance
coupling of two simple random walks on `SimpleGraph.cycleGraph n`. -/
theorem isSRWMarkovianAvoidanceCoupling_alternatingCycle {n d₀ : ℕ} [NeZero n]
    (hn : 4 ≤ n) (hd₁ : 1 ≤ d₀) (hd₂ : d₀ + 3 ≤ n)
    (hdeg : ∀ v, 0 < (cycleGraph n).degree v) :
    IsSRWMarkovianAvoidanceCoupling (cycleGraph n) hdeg
      (alternatingCycleMeasure n d₀) (alternatingCycleKernel n d₀) := by
  simpa [alternatingCycleKernel] using
    isSRWStationarySuperMarkovianAvoidanceCoupling_alternatingCycle hn hd₁ hd₂ hdeg

/-- **`alternatingCycleKernel n d₀` is not a uniform avoidance coupling** (`4 ≤ n`). -/
theorem not_isUniformSRWAvoidanceCoupling_alternatingCycle {n d₀ : ℕ} [NeZero n]
    (hn : 4 ≤ n) (hdeg : ∀ v, 0 < (cycleGraph n).degree v) :
    ¬ IsUniformSRWAvoidanceCoupling (cycleGraph n) hdeg
      (alternatingCycleMeasure n d₀) (alternatingCycleKernel n d₀) := fun hu ↦ by
  let a : Fin n := Fin.ofNat n d₀
  have hs0 : alternatingCycleMeasure n d₀ {(0, a)} ≠ 0 := by
    rw [alternatingCycleMeasure_apply_singleton (by lia), ite_eq_left (Or.inl (zero_add a).symm)]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)) (by norm_num)
  have heq := congrArg (fun μ : Measure (Fin n × Fin n) ↦ μ {(1, a + 1)})
    (hu.eq_cycleFixedDistKernel hn hs0)
  rw [cycleFixedDistKernel_apply_singleton (by lia), ite_eq_left (Or.inl (by simp)),
    alternatingCycleKernel, superMarkovianKernel_apply_singleton] at heq
  change (Kernel.ofPMF _ (0, a) {1}) * _ = _ at heq
  have h1ne : (1 : Fin n) ≠ 0 - 1 := by
    simpa using (sub_one_ne_add_one_fin (n := n) (by lia) 0).symm
  rw [Kernel.ofPMF_apply_singleton, ite_eq_left (zero_add a).symm, PMF.pure_apply,
    ite_eq_right h1ne, zero_mul] at heq
  exact ENNReal.inv_ne_zero.mpr (by norm_num) heq.symm

/-- **Counterexample to the minimum clockwise distance step lemma** (`4 ≤ n`, `d₀ + 3 ≤ n`). -/
theorem exists_step_cycleCwDist_gt_of_min_alternatingCycle {n d₀ : ℕ} [NeZero n]
    (hn : 4 ≤ n) (hd₂ : d₀ + 3 ≤ n) :
    ∃ x y x' y' : Fin n,
      alternatingCycleMeasure n d₀ {(x, y)} ≠ 0 ∧
      (∀ u v : Fin n, alternatingCycleMeasure n d₀ {(u, v)} ≠ 0 →
        cycleCwDist x y ≤ cycleCwDist u v) ∧
      alternatingCycleKernel n d₀ (x, y) {(x', y')} ≠ 0 ∧
      cycleCwDist x y < cycleCwDist x' y' := by
  let a : Fin n := Fin.ofNat n d₀
  let b : Fin n := Fin.ofNat n (d₀ + 2)
  have haval : a.val = d₀ := Nat.mod_eq_of_lt (by lia)
  have hbval : b.val = d₀ + 2 := Nat.mod_eq_of_lt (by lia)
  refine ⟨0, a, -1, a + 1, ?_, fun u v huv ↦ ?_, ?_, ?_⟩
  · rw [alternatingCycleMeasure_apply_singleton (by lia), ite_eq_left (Or.inl (zero_add a).symm)]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)) (by norm_num)
  · rw [alternatingCycleMeasure_apply_singleton (by lia)] at huv
    have hv : v = u + a ∨ v = u + b := by
      by_contra hc; rw [ite_eq_right hc] at huv; exact huv rfl
    rcases hv with rfl | rfl <;> simp [cycleCwDist, haval, hbval]
  · rw [alternatingCycleKernel, superMarkovianKernel_apply_singleton,
      alternatingCycleSndKernel_eq_srwKernel (by lia) (cycleGraph_degree_pos (by lia)),
      cycleGraph_srwKernel_apply_singleton (by lia), ite_eq_left (Or.inl rfl)]
    change (Kernel.ofPMF _ (0, a) {-1}) * _ ≠ 0
    rw [Kernel.ofPMF_apply_singleton, ite_eq_left (zero_add a).symm, PMF.pure_apply,
      ite_eq_left (zero_sub (1 : Fin n)).symm]; norm_num
  · have hcw1 : cycleCwDist 0 a = d₀ := by simp [cycleCwDist, haval]
    have hcw2 : cycleCwDist (-1) (a + 1) = d₀ + 2 := by
      rw [cycleCwDist, show (a + 1) - (-1 : Fin n) = b by
        dsimp only [b]; rw [ofNat_add_two_fin, two_eq_one_add_one]; abel, hbval]
    lia

/-- For `6 ≤ n`, `alternatingCycleMeasure n 2` is supported on non-adjacent vertex pairs. -/
theorem not_adj_of_alternatingCycleMeasure_two {n : ℕ} [NeZero n] (hn : 6 ≤ n) {x y : Fin n}
    (hxy : alternatingCycleMeasure n 2 {(x, y)} ≠ 0) :
    ¬ (cycleGraph n).Adj x y := by
  rw [alternatingCycleMeasure_apply_singleton (by lia)] at hxy
  have hy : y = x + Fin.ofNat n 2 ∨ y = x + Fin.ofNat n 4 := by
    by_contra hc; rw [ite_eq_right hc] at hxy; exact hxy rfl
  rw [cycleGraph_adj_iff_cycleCwDist (by lia)]
  rcases hy with rfl | rfl
  · rw [cycleCwDist_add_right]; change ¬ (2 % n = 1 ∨ 2 % n = n - 1)
    rw [Nat.mod_eq_of_lt (by lia)]; lia
  · rw [cycleCwDist_add_right]; change ¬ (4 % n = 1 ∨ 4 % n = n - 1)
    rw [Nat.mod_eq_of_lt (by lia)]; lia

end AlternatingCycleCounterexample

/-! ### Sharp repaired characterizations on cycle graphs -/

section RepairedCycleCharacterizations

private theorem sum_path_fst_eq {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {hdeg : ∀ v, 0 < G.degree v} {s : Measure (V × V)} {T : Kernel (V × V) (V × V)}
    [IsMarkovKernel T] (h : IsSRWMarkovianAvoidanceCoupling G hdeg s T)
    (m : ℕ) (w : Fin (m + 1) → V) :
    (∑ ys : Fin (m + 1) → V,
      s {(w 0, ys 0)} * ∏ i : Fin m, T (w i.castSucc, ys i.castSucc) {(w i.succ, ys i.succ)}) =
    (s.map Prod.fst) {w 0} * ∏ i : Fin m, G.srwKernel hdeg (w i.castSucc) {w i.succ} := by
  have hmc := (isMarkovianAvoidanceCoupling_iff _ _ s T).mp
    ((isSRWMarkovianAvoidanceCoupling_iff G hdeg s T).mp h)
  have hsprob : IsProbabilityMeasure s := ((isMarkovianAvoidanceProcess_iff s T).mp hmc.1).1
  have hfstprob : IsProbabilityMeasure (s.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hsprob
  have hlaw := ((isMarkovChainWithKernel_iff _ _ _).mp
    ((isCouplingOfKernels_iff _ _ _ _ _).mp hmc.2).2.1).2
  rw [markovChainLaw_map_fstCoord_zero] at hlaw
  have hp := (hasLaw_markovChainLaw_iff_prefixLaw_singleton (s.map Prod.fst) (G.srwKernel hdeg)
    (X := fstCoord) (μ := markovChainLaw s T)
    (fun t ↦ (measurable_fstCoord t).aemeasurable)).mp hlaw m w
  rwa [prefixLaw_fstCoord_singleton, tsum_fintype] at hp

private theorem sum_path_snd_eq {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {hdeg : ∀ v, 0 < G.degree v} {s : Measure (V × V)} {T : Kernel (V × V) (V × V)}
    [IsMarkovKernel T] (h : IsSRWMarkovianAvoidanceCoupling G hdeg s T)
    (m : ℕ) (w : Fin (m + 1) → V) :
    (∑ xs : Fin (m + 1) → V,
      s {(xs 0, w 0)} * ∏ i : Fin m, T (xs i.castSucc, w i.castSucc) {(xs i.succ, w i.succ)}) =
    (s.map Prod.snd) {w 0} * ∏ i : Fin m, G.srwKernel hdeg (w i.castSucc) {w i.succ} := by
  have hmc := (isMarkovianAvoidanceCoupling_iff _ _ s T).mp
    ((isSRWMarkovianAvoidanceCoupling_iff G hdeg s T).mp h)
  have hsprob : IsProbabilityMeasure s := ((isMarkovianAvoidanceProcess_iff s T).mp hmc.1).1
  have hsndprob : IsProbabilityMeasure (s.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hsprob
  have hlaw := ((isMarkovChainWithKernel_iff _ _ _).mp
    ((isCouplingOfKernels_iff _ _ _ _ _).mp hmc.2).2.2).2
  rw [markovChainLaw_map_sndCoord_zero] at hlaw
  have hp := (hasLaw_markovChainLaw_iff_prefixLaw_singleton (s.map Prod.snd) (G.srwKernel hdeg)
    (X := sndCoord) (μ := markovChainLaw s T)
    (fun t ↦ (measurable_sndCoord t).aemeasurable)).mp hlaw m w
  rwa [prefixLaw_sndCoord_singleton, tsum_fintype] at hp

/-- In any Markovian avoidance coupling of simple random walks on `G`, positive transitions from
the stationary support traverse edges of `G` in both coordinates. -/
theorem IsSRWMarkovianAvoidanceCoupling.adj_of_step {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {hdeg : ∀ v, 0 < G.degree v} {s : Measure (V × V)} {T : Kernel (V × V) (V × V)}
    [IsMarkovKernel T] (h : IsSRWMarkovianAvoidanceCoupling G hdeg s T)
    {x y x' y' : V} (hxy : s {(x, y)} ≠ 0) (ht : T (x, y) {(x', y')} ≠ 0) :
    G.Adj x x' ∧ G.Adj y y' := by
  constructor
  · by_contra hnadj
    let w : Fin 2 → V := fun i ↦ if i = 0 then x else x'
    let ys : Fin 2 → V := fun i ↦ if i = 0 then y else y'
    have hsum := sum_path_fst_eq h 1 w
    change _ = _ * (∏ _i : Fin 1, G.srwKernel hdeg x {x'}) at hsum
    rw [Fin.prod_univ_one, G.srwKernel_apply_singleton_of_not_adj hdeg hnadj, mul_zero] at hsum
    have hle := Finset.single_le_sum (f := fun ys : Fin 2 → V ↦
      s {(w 0, ys 0)} * ∏ i : Fin 1, T (w i.castSucc, ys i.castSucc) {(w i.succ, ys i.succ)})
      (fun _ _ ↦ bot_le) (Finset.mem_univ ys)
    rw [hsum, nonpos_iff_eq_zero, Fin.prod_univ_one] at hle
    exact mul_ne_zero hxy ht hle
  · by_contra hnadj
    let w : Fin 2 → V := fun i ↦ if i = 0 then y else y'
    let xs : Fin 2 → V := fun i ↦ if i = 0 then x else x'
    have hsum := sum_path_snd_eq h 1 w
    change _ = _ * (∏ _i : Fin 1, G.srwKernel hdeg y {y'}) at hsum
    rw [Fin.prod_univ_one, G.srwKernel_apply_singleton_of_not_adj hdeg hnadj, mul_zero] at hsum
    have hle := Finset.single_le_sum (f := fun xs : Fin 2 → V ↦
      s {(xs 0, w 0)} * ∏ i : Fin 1, T (xs i.castSucc, w i.castSucc) {(xs i.succ, w i.succ)})
      (fun _ _ ↦ bot_le) (Finset.mem_univ xs)
    rw [hsum, nonpos_iff_eq_zero, Fin.prod_univ_one] at hle
    exact mul_ne_zero hxy ht hle

private theorem step_eq_of_invariant_le {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Measure α} [IsProbabilityMeasure s] {T : Kernel α α}
    [IsMarkovKernel T] (hinv : T.Invariant s) {f : α → ℕ}
    (hle : ∀ p q : α, s {p} ≠ 0 → T p {q} ≠ 0 → f q ≤ f p) {p q : α}
    (hp : s {p} ≠ 0) (ht : T p {q} ≠ 0) :
    f q = f p := by
  let _ := Fintype.ofFinite α
  have hbal : ∑ u : α, ∑ r : α, s.real {u} * (T u).real {r} * ((f u : ℝ) - (f r : ℝ)) = 0 := by
    have h1 : ∑ u : α, ∑ r : α, s.real {u} * (T u).real {r} * (f u : ℝ) =
        ∑ u : α, s.real {u} * (f u : ℝ) := Finset.sum_congr rfl fun u _ ↦ by
      simp_rw [show ∀ r : α, s.real {u} * (T u).real {r} * (f u : ℝ) =
        (s.real {u} * (f u : ℝ)) * (T u).real {r} from fun _ ↦ by ring, ← Finset.mul_sum,
        sum_measureReal_eq_one (T u), mul_one]
    have h2 : ∑ u : α, ∑ r : α, s.real {u} * (T u).real {r} * (f r : ℝ) =
        ∑ r : α, s.real {r} * (f r : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [← Finset.sum_mul, ← invariant_measureReal_eq hinv r]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
  have hnn : ∀ u r : α, 0 ≤ s.real {u} * (T u).real {r} * ((f u : ℝ) - (f r : ℝ)) := fun u r ↦ by
    by_cases hsu : s {u} = 0
    · simp [Measure.real, hsu]
    · by_cases htr : T u {r} = 0
      · simp [Measure.real, htr]
      · exact mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
          (sub_nonneg.mpr (Nat.cast_le.mpr (hle u r hsu htr)))
  have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    Finset.sum_nonneg fun r _ ↦ hnn u r).mp hbal p (Finset.mem_univ p)
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hnn p r).mp hrow0 q
    (Finset.mem_univ q)
  have hsp : s.real {p} ≠ 0 := mt (measureReal_eq_zero_iff (h := measure_ne_top s {p})).mp hp
  have htq : (T p).real {q} ≠ 0 :=
    mt (measureReal_eq_zero_iff (h := measure_ne_top (T p) {q})).mp ht
  exact Nat.cast_inj (R := ℝ).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left (mul_ne_zero hsp htq))).symm

private theorem fin_nsmul_one_val {n : ℕ} [NeZero n] (k : ℕ) :
    (k • (1 : Fin n)).val = k % n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Fin.val_add, ih]; change (k % n + 1 % n) % n = (k + 1) % n; rw [← Nat.add_mod]

private theorem fin_nsmul_one_self {n : ℕ} [NeZero n] : n • (1 : Fin n) = 0 := by
  ext; rw [fin_nsmul_one_val, Nat.mod_self, Fin.val_zero]

private theorem fin_val_nsmul_one {n : ℕ} [NeZero n] (i : Fin n) :
    i.val • (1 : Fin n) = i := by ext; rw [fin_nsmul_one_val, Nat.mod_eq_of_lt i.isLt]

private theorem prod_le_one_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    nlinarith [h0 a (Finset.mem_insert_self a s), h1 a (Finset.mem_insert_self a s),
      ih (fun x hx ↦ h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ h1 x (Finset.mem_insert_of_mem hx)),
      Finset.prod_nonneg fun x hx ↦ h0 x (Finset.mem_insert_of_mem hx)]

/-- **Repaired cycle rigidity criterion (`4 ≤ n`)**: if a Markovian avoidance coupling `(s, T)` of
simple random walks on `SimpleGraph.cycleGraph n` has non-increasing clockwise distance on
transitions from its stationary support, then `(s, T)` is a uniform avoidance coupling. -/
theorem IsSRWMarkovianAvoidanceCoupling.isUniformSRWAvoidanceCoupling_of_cycleCwDist_le {n : ℕ}
    {hdeg : ∀ v, 0 < (cycleGraph n).degree v} {s : Measure (Fin n × Fin n)}
    {T : Kernel (Fin n × Fin n) (Fin n × Fin n)} [IsMarkovKernel T] (hn : 4 ≤ n)
    (h : IsSRWMarkovianAvoidanceCoupling (cycleGraph n) hdeg s T)
    (hle : ∀ x y x' y' : Fin n, s {(x, y)} ≠ 0 → T (x, y) {(x', y')} ≠ 0 →
      cycleCwDist x' y' ≤ cycleCwDist x y) :
    IsUniformSRWAvoidanceCoupling (cycleGraph n) hdeg s T := by
  have : NeZero n := ⟨by lia⟩
  have hn3 : 3 ≤ n := by lia
  have hproc := ((isMarkovianAvoidanceCoupling_iff _ _ s T).mp
    ((isSRWMarkovianAvoidanceCoupling_iff _ hdeg s T).mp h)).1
  have hsprob : IsProbabilityMeasure s := ((isMarkovianAvoidanceProcess_iff s T).mp hproc).1
  have hinv : T.Invariant s := ((isMarkovianAvoidanceProcess_iff s T).mp hproc).2.1
  have hstep_pair : ∀ x y x' y' : Fin n, s {(x, y)} ≠ 0 → T (x, y) {(x', y')} ≠ 0 →
      (x' = x + 1 ∧ y' = y + 1) ∨ (x' = x - 1 ∧ y' = y - 1) := fun x y x' y' hs ht ↦ by
    obtain ⟨hx, hy⟩ := h.adj_of_step hs ht
    exact eq_add_one_or_sub_one_of_cycleCwDist_eq hn3 hx hy
      (step_eq_of_invariant_le (f := fun p ↦ cycleCwDist p.1 p.2) hinv
        (fun p q hsp htq ↦ hle p.1 p.2 q.1 q.2 hsp htq) hs ht)
  let stepR (δ u v : Fin n) : ℝ := (T (u, v)).real {(u + δ, v + δ)}
  let loopP (δ x₀ y₀ : Fin n) : ℝ := ∏ i : Fin n, stepR δ (x₀ + i.val • δ) (y₀ + i.val • δ)
  have hdir_sum : ∀ (δ : Fin n), (δ = 1 ∨ δ = -1) → ∀ (x₀ : Fin n) (m : ℕ),
      (∑ y₀ : Fin n, s.real {(x₀, y₀)} *
        ∏ i : Fin m, stepR δ (x₀ + i.val • δ) (y₀ + i.val • δ)) =
      (s.map Prod.fst).real {x₀} * ((2 : ℝ)⁻¹) ^ m := fun δ hδ x₀ m ↦ by
    let w : Fin (m + 1) → Fin n := fun j ↦ x₀ + j.val • δ
    have hw_succ : ∀ i : Fin m, w i.succ = w i.castSucc + δ := fun i ↦ by
      dsimp only [w]; rw [Fin.val_succ, succ_nsmul, ← add_assoc]; rfl
    have hsrw_step : ∀ i : Fin m,
        (cycleGraph n).srwKernel hdeg (w i.castSucc) {w i.succ} = (2 : ℝ≥0∞)⁻¹ := fun i ↦ by
      rw [hw_succ i, cycleGraph_srwKernel_apply_singleton hn3 hdeg]
      rcases hδ with rfl | rfl
      · exact ite_eq_left (Or.inl rfl)
      · exact ite_eq_left (Or.inr (sub_eq_add_neg _ _).symm)
    have hpath_eq := sum_path_fst_eq h m w
    let g : Fin n → (Fin (m + 1) → Fin n) := fun y₀ j ↦ y₀ + j.val • δ
    have hvanish : ∀ ys : Fin (m + 1) → Fin n, ys ∉ Finset.univ.image g →
        s {(w 0, ys 0)} * ∏ i : Fin m, T (w i.castSucc, ys i.castSucc) {(w i.succ, ys i.succ)} =
          0 := fun ys hys ↦ by
      by_contra hne
      rcases mul_ne_zero_iff.mp hne with ⟨hs0, hprod⟩
      have hrec : ∀ (k : ℕ) (hk : k ≤ m),
          s {(w ⟨k, Nat.lt_succ_of_le hk⟩, ys ⟨k, Nat.lt_succ_of_le hk⟩)} ≠ 0 ∧
            ys ⟨k, Nat.lt_succ_of_le hk⟩ = ys 0 + k • δ := fun k ↦ by
        induction k with
        | zero => intro _; exact ⟨hs0, by simp⟩
        | succ k ih =>
          intro hk
          obtain ⟨hsk, hyk⟩ := ih (Nat.le_of_succ_le hk)
          let i : Fin m := ⟨k, hk⟩
          have hti := (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
          refine ⟨hproc.measure_singleton_ne_zero_of_step hsk hti, ?_⟩
          have hw_i := hw_succ i
          have hxpm := (sub_one_ne_add_one_fin hn3 (w i.castSucc)).symm
          have hys_step : ys i.succ = ys i.castSucc + δ := by
            rcases hδ with rfl | rfl <;>
              rcases hstep_pair _ _ _ _ hsk hti with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
            · exact hy1
            · exact absurd (hx2.symm.trans hw_i) hxpm.symm
            · exact absurd (hx1.symm.trans (hw_i.trans (sub_eq_add_neg _ _).symm)) hxpm
            · exact hy2.trans (sub_eq_add_neg _ _)
          change ys i.succ = ys 0 + (k + 1) • δ
          rw [hys_step, show ys i.castSucc = ys ⟨k, _⟩ from rfl, hyk, succ_nsmul, add_assoc]
      exact hys (Finset.mem_image.mpr ⟨ys 0, Finset.mem_univ _,
        funext fun j ↦ (hrec j.val (Nat.le_of_lt_succ j.isLt)).2.symm⟩)
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun ys _ hys ↦ hvanish ys hys),
      Finset.sum_image fun y₁ _ y₂ _ he ↦ by simpa [g] using congrFun he 0] at hpath_eq
    have hlhs : ∀ y₀ : Fin n,
        (s {(w 0, g y₀ 0)} *
          ∏ i : Fin m, T (w i.castSucc, g y₀ i.castSucc) {(w i.succ, g y₀ i.succ)}).toReal =
        s.real {(x₀, y₀)} * ∏ i : Fin m, stepR δ (x₀ + i.val • δ) (y₀ + i.val • δ) := fun y₀ ↦ by
      rw [show w 0 = x₀ by simp [w], show g y₀ 0 = y₀ by simp [g], ENNReal.toReal_mul,
        Measure.real, ENNReal.toReal_prod]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hw_succ i, show g y₀ i.succ = g y₀ i.castSucc + δ by
        dsimp only [g]; rw [Fin.val_succ, succ_nsmul, ← add_assoc]; rfl]; rfl
    have htr := congrArg ENNReal.toReal hpath_eq
    rw [ENNReal.toReal_sum fun y₀ _ ↦ ENNReal.mul_ne_top (measure_ne_top s _)
      (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _)] at htr
    simp_rw [hlhs, hsrw_step, Finset.prod_const, Finset.card_fin,
      show w 0 = x₀ by simp [w]] at htr
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at htr
  have hloop_eq : ∀ (δ : Fin n), (δ = 1 ∨ δ = -1) → ∀ x₀ y₀ : Fin n,
      s {(x₀, y₀)} ≠ 0 → loopP δ x₀ y₀ = ((2 : ℝ)⁻¹) ^ n := fun δ hδ x₀ y₀ hs0 ↦ by
    have hn_zero : n • δ = 0 := by
      rcases hδ with rfl | rfl
      · exact fin_nsmul_one_self
      · rw [smul_neg, fin_nsmul_one_self, neg_zero]
    have hm0 := hdir_sum δ hδ x₀ 0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero] at hm0
    have hm1 := hdir_sum δ hδ x₀ n
    have hm2 : ∑ y : Fin n, s.real {(x₀, y)} * (loopP δ x₀ y) ^ 2 =
        (s.map Prod.fst).real {x₀} * (((2 : ℝ)⁻¹) ^ n) ^ 2 := by
      have hd2 := hdir_sum δ hδ x₀ (n + n)
      have hsq : ∀ y : Fin n,
          (∏ i : Fin (n + n), stepR δ (x₀ + i.val • δ) (y + i.val • δ)) =
            (loopP δ x₀ y) ^ 2 := fun y ↦ by
        rw [Fin.prod_univ_add, sq]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [Fin.val_natAdd, add_nsmul, hn_zero, zero_add]
      simp_rw [hsq] at hd2; rwa [pow_add, ← sq] at hd2
    have hvar : ∑ y : Fin n, s.real {(x₀, y)} * (loopP δ x₀ y - ((2 : ℝ)⁻¹) ^ n) ^ 2 = 0 := by
      simp_rw [show ∀ y : Fin n, s.real {(x₀, y)} * (loopP δ x₀ y - ((2 : ℝ)⁻¹) ^ n) ^ 2 =
          s.real {(x₀, y)} * (loopP δ x₀ y) ^ 2 -
            2 * ((2 : ℝ)⁻¹) ^ n * (s.real {(x₀, y)} * loopP δ x₀ y) +
            (((2 : ℝ)⁻¹) ^ n) ^ 2 * s.real {(x₀, y)} from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hm2, hm1, hm0]; ring
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      mul_nonneg measureReal_nonneg (sq_nonneg _)).mp hvar y₀ (Finset.mem_univ y₀)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left
      (mt (measureReal_eq_zero_iff (h := measure_ne_top s _)).mp hs0)))
  have hT_eq : ∀ x₀ y₀ : Fin n, s {(x₀, y₀)} ≠ 0 →
      T (x₀, y₀) = cycleFixedDistKernel n (x₀, y₀) := fun x₀ y₀ hs0 ↦ by
    have hP1 := hloop_eq 1 (Or.inl rfl) x₀ y₀ hs0
    have hPm1 := hloop_eq (-1) (Or.inr rfl) x₀ y₀ hs0
    have hpos_P1 : 0 < loopP 1 x₀ y₀ := by rw [hP1]; positivity
    have hs_orbit : ∀ (k : ℕ), k ≤ n → s {(x₀ + k • (1 : Fin n), y₀ + k • (1 : Fin n))} ≠ 0 := by
      intro k
      induction k with
      | zero => intro _; simpa using hs0
      | succ k ih =>
        intro hk
        let j : Fin n := ⟨k, hk⟩
        have hfac_ne : stepR 1 (x₀ + j.val • 1) (y₀ + j.val • 1) ≠ 0 := fun hz ↦
          hpos_P1.ne' (Finset.prod_eq_zero (Finset.mem_univ j) hz)
        have ht_ne : T (x₀ + k • 1, y₀ + k • 1) {(x₀ + k • 1 + 1, y₀ + k • 1 + 1)} ≠ 0 :=
          mt (fun hz ↦ by simp [stepR, Measure.real, j, hz]) hfac_ne
        simpa [succ_nsmul, add_assoc] using
          hproc.measure_singleton_ne_zero_of_step (ih (Nat.le_of_succ_le hk)) ht_ne
    have hpq_sum : ∀ i : Fin n,
        stepR 1 (x₀ + i) (y₀ + i) + stepR (-1) (x₀ + i) (y₀ + i) = 1 := fun i ↦ by
      have hsi : s {(x₀ + i, y₀ + i)} ≠ 0 := by
        simpa [fin_val_nsmul_one] using hs_orbit i.val i.isLt.le
      have huniv := sum_measureReal_eq_one (T (x₀ + i, y₀ + i))
      rw [sum_pair_of_zero Finset.univ (x₀ + i + 1, y₀ + i + 1) (x₀ + i - 1, y₀ + i - 1)
        (Finset.mem_univ _) (Finset.mem_univ _)
        (fun he ↦ (sub_one_ne_add_one_fin hn3 (x₀ + i)) (congrArg Prod.fst he).symm)
        fun q _ h1 h2 ↦ by
          have ht0 : T (x₀ + i, y₀ + i) {q} = 0 := by
            by_contra hne
            rcases hstep_pair _ _ q.1 q.2 hsi hne with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
            · exact h1 (Prod.ext hx1 hy1)
            · exact h2 (Prod.ext hx2 hy2)
          simp [Measure.real, ht0]] at huniv
      simpa [stepR, sub_eq_add_neg] using huniv
    have hP1' : (∏ i : Fin n, stepR 1 (x₀ + i) (y₀ + i)) = ((2 : ℝ)⁻¹) ^ n := by
      simpa only [loopP, fin_val_nsmul_one] using hP1
    have hPm1' : (∏ i : Fin n, stepR (-1) (x₀ + i) (y₀ + i)) = ((2 : ℝ)⁻¹) ^ n := by
      have hrew : loopP (-1) x₀ y₀ = ∏ i : Fin n, stepR (-1) (x₀ + i) (y₀ + i) := by
        dsimp only [loopP]; rw [← Equiv.prod_comp (Equiv.neg (Fin n))]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hni : (-i).val • (-1 : Fin n) = i := by rw [smul_neg, fin_val_nsmul_one, neg_neg]
        rw [Equiv.neg_apply, hni]
      exact hrew.symm.trans hPm1
    let f : Fin n → ℝ := fun i ↦ 4 * stepR 1 (x₀ + i) (y₀ + i) * stepR (-1) (x₀ + i) (y₀ + i)
    have hf0 : ∀ i : Fin n, 0 ≤ f i := fun i ↦
      mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) measureReal_nonneg
    have h_ident : ∀ i : Fin n, 1 - f i = (2 * stepR 1 (x₀ + i) (y₀ + i) - 1) ^ 2 := fun i ↦ by
      have hq : stepR (-1) (x₀ + i) (y₀ + i) = 1 - stepR 1 (x₀ + i) (y₀ + i) := by
        linarith [hpq_sum i]
      dsimp only [f]; rw [hq]; ring
    have hf1 : ∀ i : Fin n, f i ≤ 1 := fun i ↦ by
      linarith [h_ident i, sq_nonneg (2 * stepR 1 (x₀ + i) (y₀ + i) - 1)]
    have hprod_f : ∏ i : Fin n, f i = 1 := by
      have hsplit : ∏ i : Fin n, f i =
          (∏ _i : Fin n, (4 : ℝ)) * (∏ i : Fin n, stepR 1 (x₀ + i) (y₀ + i)) *
            (∏ i : Fin n, stepR (-1) (x₀ + i) (y₀ + i)) := by
        simp only [f, Finset.prod_mul_distrib]
      rw [hsplit, Finset.prod_const, Finset.card_fin, hP1', hPm1', ← mul_pow, ← mul_pow]; norm_num
    have hf_zero_eq : f 0 = 1 := by
      by_contra hne
      nlinarith [lt_of_le_of_ne (hf1 0) hne,
        Finset.prod_erase_mul Finset.univ f (Finset.mem_univ (0 : Fin n)),
        prod_le_one_real (Finset.univ.erase (0 : Fin n)) (fun i _ ↦ hf0 i) (fun i _ ↦ hf1 i),
        hf0 0]
    have hp0_half : stepR 1 x₀ y₀ = (2 : ℝ)⁻¹ := by
      have hid0 := h_ident 0
      rw [hf_zero_eq, sub_self] at hid0; simp only [add_zero] at hid0
      linarith [sq_eq_zero_iff.mp hid0.symm]
    have hq0_half : stepR (-1) x₀ y₀ = (2 : ℝ)⁻¹ := by
      have hs := hpq_sum 0; simp only [add_zero] at hs; linarith
    have to_enn {z : Fin n × Fin n} (hr : (T (x₀, y₀)).real {z} = (2 : ℝ)⁻¹) :
        T (x₀, y₀) {z} = (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, hr,
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    exact eq_cycleFixedDistKernel_of_half hn3 (to_enn hp0_half)
      (by simpa [sub_eq_add_neg] using to_enn hq0_half)
  rw [isUniformSRWAvoidanceCoupling_iff, isUniformAvoidanceCoupling_iff]
  refine ⟨hproc, fun x y hxy ↦ ?_⟩
  rw [hT_eq x y hxy]
  exact ⟨cycleFixedDistKernel_map_fst hn3 hdeg (x, y),
    cycleFixedDistKernel_map_snd hn3 hdeg (x, y)⟩

/-- **Sharp characterization of uniform avoidance couplings on `SimpleGraph.cycleGraph n`**
(`4 ≤ n`). -/
theorem isUniformSRWAvoidanceCoupling_cycleGraph_iff_cycleCwDist_le {n : ℕ}
    {hdeg : ∀ v, 0 < (cycleGraph n).degree v} {s : Measure (Fin n × Fin n)}
    {T : Kernel (Fin n × Fin n) (Fin n × Fin n)} [IsMarkovKernel T] (hn : 4 ≤ n)
    (h : IsSRWMarkovianAvoidanceCoupling (cycleGraph n) hdeg s T) :
    IsUniformSRWAvoidanceCoupling (cycleGraph n) hdeg s T ↔
      ∀ x y x' y' : Fin n, s {(x, y)} ≠ 0 → T (x, y) {(x', y')} ≠ 0 →
        cycleCwDist x' y' ≤ cycleCwDist x y :=
  ⟨fun hu _ _ _ _ hs ht ↦ (hu.cycleCwDist_eq_of_step hn hs ht).le,
    h.isUniformSRWAvoidanceCoupling_of_cycleCwDist_le hn⟩

/-- **Repaired `C_4` uniqueness theorem**: every Markovian avoidance coupling of simple random
walks on `SimpleGraph.cycleGraph 4` with non-adjacent stationary support is uniform. -/
theorem IsSRWMarkovianAvoidanceCoupling.isUniformSRWAvoidanceCoupling_cycleGraph_four
    {hdeg : ∀ v, 0 < (cycleGraph 4).degree v} {s : Measure (Fin 4 × Fin 4)}
    {T : Kernel (Fin 4 × Fin 4) (Fin 4 × Fin 4)} [IsMarkovKernel T]
    (h : IsSRWMarkovianAvoidanceCoupling (cycleGraph 4) hdeg s T)
    (hnadj : ∀ x y : Fin 4, s {(x, y)} ≠ 0 → ¬ (cycleGraph 4).Adj x y) :
    IsUniformSRWAvoidanceCoupling (cycleGraph 4) hdeg s T := by
  have hproc := ((isMarkovianAvoidanceCoupling_iff _ _ s T).mp
    ((isSRWMarkovianAvoidanceCoupling_iff _ hdeg s T).mp h)).1
  have hdiag : ∀ u : Fin 4, s {(u, u)} = 0 :=
    ((isMarkovianAvoidanceProcess_iff s T).mp hproc).2.2.1
  have hcw2 : ∀ u v : Fin 4, s {(u, v)} ≠ 0 → cycleCwDist u v = 2 := fun u v huv ↦ by
    obtain ⟨h1, h2⟩ := (ne_and_not_adj_cycleGraph_iff_cycleCwDist (le_refl 4)).mp
      ⟨fun he : u = v ↦ huv (by rw [he]; exact hdiag v), hnadj u v huv⟩
    lia
  refine h.isUniformSRWAvoidanceCoupling_of_cycleCwDist_le (le_refl 4) fun x y x' y' hs ht ↦ ?_
  rw [hcw2 x y hs, hcw2 x' y' (hproc.measure_singleton_ne_zero_of_step hs ht)]

/-- Equivalence form of the repaired `C_4` theorem. -/
theorem isUniformSRWAvoidanceCoupling_cycleGraph_four_iff
    {hdeg : ∀ v, 0 < (cycleGraph 4).degree v} {s : Measure (Fin 4 × Fin 4)}
    {T : Kernel (Fin 4 × Fin 4) (Fin 4 × Fin 4)} [IsMarkovKernel T]
    (h : IsSRWMarkovianAvoidanceCoupling (cycleGraph 4) hdeg s T) :
    IsUniformSRWAvoidanceCoupling (cycleGraph 4) hdeg s T ↔
      ∀ x y : Fin 4, s {(x, y)} ≠ 0 → ¬ (cycleGraph 4).Adj x y :=
  ⟨fun hu _ _ hxy ↦ hu.not_adj_of_measure_ne_zero hxy,
    h.isUniformSRWAvoidanceCoupling_cycleGraph_four⟩

/-- **Repaired `C_5` uniqueness theorem**: every Markovian avoidance coupling of simple random
walks on `SimpleGraph.cycleGraph 5` with non-adjacent stationary support is uniform. -/
theorem IsSRWMarkovianAvoidanceCoupling.isUniformSRWAvoidanceCoupling_cycleGraph_five
    {hdeg : ∀ v, 0 < (cycleGraph 5).degree v} {s : Measure (Fin 5 × Fin 5)}
    {T : Kernel (Fin 5 × Fin 5) (Fin 5 × Fin 5)} [IsMarkovKernel T]
    (h : IsSRWMarkovianAvoidanceCoupling (cycleGraph 5) hdeg s T)
    (hnadj : ∀ x y : Fin 5, s {(x, y)} ≠ 0 → ¬ (cycleGraph 5).Adj x y) :
    IsUniformSRWAvoidanceCoupling (cycleGraph 5) hdeg s T := by
  have hproc := ((isMarkovianAvoidanceCoupling_iff _ _ s T).mp
    ((isSRWMarkovianAvoidanceCoupling_iff _ hdeg s T).mp h)).1
  have hdiag : ∀ u : Fin 5, s {(u, u)} = 0 :=
    ((isMarkovianAvoidanceProcess_iff s T).mp hproc).2.2.1
  have hcw23 : ∀ u v : Fin 5, s {(u, v)} ≠ 0 → 2 ≤ cycleCwDist u v ∧ cycleCwDist u v ≤ 3 :=
    fun u v huv ↦ (ne_and_not_adj_cycleGraph_iff_cycleCwDist (by decide)).mp
      ⟨fun he : u = v ↦ huv (by rw [he]; exact hdiag v), hnadj u v huv⟩
  refine h.isUniformSRWAvoidanceCoupling_of_cycleCwDist_le (by decide) fun x y x' y' hs ht ↦ ?_
  obtain ⟨hd1, hd2⟩ := hcw23 x y hs
  obtain ⟨hd1', hd2'⟩ := hcw23 x' y' (hproc.measure_singleton_ne_zero_of_step hs ht)
  obtain ⟨hx, hy⟩ := h.adj_of_step hs ht
  rcases (cycleGraph_adj_iff_eq_sub_or_add (by decide)).mp hx with rfl | rfl <;>
    rcases (cycleGraph_adj_iff_eq_sub_or_add (by decide)).mp hy with rfl | rfl
  · simp
  · have hc := cycleCwDist_add_one_sub_one (n := 5) (by decide) hd1'
    simp only [sub_add_cancel, add_sub_cancel_right] at hc; lia
  · have hc := cycleCwDist_add_one_sub_one (n := 5) (by decide) hd1; lia
  · simp

/-- Equivalence form of the repaired `C_5` theorem. -/
theorem isUniformSRWAvoidanceCoupling_cycleGraph_five_iff
    {hdeg : ∀ v, 0 < (cycleGraph 5).degree v} {s : Measure (Fin 5 × Fin 5)}
    {T : Kernel (Fin 5 × Fin 5) (Fin 5 × Fin 5)} [IsMarkovKernel T]
    (h : IsSRWMarkovianAvoidanceCoupling (cycleGraph 5) hdeg s T) :
    IsUniformSRWAvoidanceCoupling (cycleGraph 5) hdeg s T ↔
      ∀ x y : Fin 5, s {(x, y)} ≠ 0 → ¬ (cycleGraph 5).Adj x y :=
  ⟨fun hu _ _ hxy ↦ hu.not_adj_of_measure_ne_zero hxy,
    h.isUniformSRWAvoidanceCoupling_cycleGraph_five⟩

end RepairedCycleCharacterizations

end Papers.arxiv_1610_03418
