module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_1603_03068.ComplexityOne
public import Papers.arxiv_1603_03068.Defs
public import TauCeti.LinearAlgebra.Matrix.MaximalMinor

import PaperLib.Combinatorics.HypergraphRegularity.LinearRemoval

/-!
# Linear-System Removal and Dense-Subgroup Rigidity Without Small Prime Divisors

This module formalizes the Section 4 linear-removal, doubling-invariance, and dense-subgroup
rigidity engine, together with the subgroup density `> 1 / 2` zero-sum deduction, from Terence Tao
and Van Vu, *Sum-avoiding sets in groups* (`arXiv:1603.03068`).

## Main declarations

* `Papers.arxiv_1603_03068.upperTriPairsEquivFin`, `Papers.arxiv_1603_03068.sumAvoidingMatrix`,
  `Papers.arxiv_1603_03068.sumAvoidingMatrix_sum_smul_eq_zero_iff`,
  `Papers.arxiv_1603_03068.sumAvoidingMatrix_minorGcd`,
  `Papers.arxiv_1603_03068.sumAvoidingMatrix_minorGcd_natAbs_eq_one`: matrix $M$ and unit minor gcd.
* `Papers.arxiv_1603_03068.sumAvoidingColumnSets`,
  `Papers.arxiv_1603_03068.not_injective_of_finsetSumAvoidingNumber_lt`,
  `Papers.arxiv_1603_03068.card_solutions_sumAvoidingMatrix_le`,
  `Papers.arxiv_1603_03068.complexityOneForm_indicator_le_choose_two_mul_inv_card`: solution
  counting when $\phi(S) < k$ and diagonal bound `\label{sus}`.
* `Papers.arxiv_1603_03068.exists_removed_subsets_of_finsetSumAvoidingNumber_lt`,
  `Papers.arxiv_1603_03068.doubling_diff_indicator_le_of_removed`,
  `Papers.arxiv_1603_03068.exists_doubling_bound_of_finsetSumAvoidingNumber_lt`: removal and
  odd-order $L^1$ doubling invariance.
* `Papers.arxiv_1603_03068.dense_or_small_of_no_small_prime_divisors`: Section 4 dense subgroup
  dichotomy without small prime divisors.
* `Papers.arxiv_1603_03068.exists_add_eq_zero_mem_subgroup_of_gt_half`,
  `Papers.arxiv_1603_03068.exists_add_eq_zero_of_gt_half_subgroup`,
  `Papers.arxiv_1603_03068.exists_add_eq_zero_of_card_gt_half`: zero-sum pairs from subgroup
  density `> 1 / 2`.

## Source correspondence

* `taovu2016.tex` (Section 1, lines 274–275):
  `exists_add_eq_zero_mem_subgroup_of_gt_half`, `exists_add_eq_zero_of_gt_half_subgroup`,
  `exists_add_eq_zero_of_card_gt_half`.
* `taovu2016.tex` (Section 4, lines 650–674, 737–750):
  - `\label{match}` (lines 655–669): `upperTriPairsEquivFin`, `sumAvoidingMatrix`,
    `sumAvoidingMatrix_sum_smul_eq_zero_iff`, `sumAvoidingMatrix_minorGcd`,
    `sumAvoidingMatrix_minorGcd_natAbs_eq_one`, `sumAvoidingColumnSets`,
    `not_injective_of_finsetSumAvoidingNumber_lt`, `card_nonInjective_piFinset_le`,
    `card_sumAvoidingTuples_le`, `card_solutions_sumAvoidingMatrix_le`.
  - `\label{ahah2}` (lines 670–674): `exists_removed_subsets_of_finsetSumAvoidingNumber_lt`,
    `doubling_diff_indicator_le_of_removed`, `exists_doubling_bound_of_finsetSumAvoidingNumber_lt`.
  - `\label{ah}`, `\label{sus}` (lines 650–750):
    `complexityOneForm_indicator_le_choose_two_mul_inv_card`,
    `dense_or_small_of_no_small_prime_divisors`.

-/

@[expose] public section

namespace Papers.arxiv_1603_03068

open scoped BigOperators

/-! ### The $\binom{k}{2} \times (k + \binom{k}{2})$ Linear System Matrix $M$ -/

section LinearSystemMatrix

/-- Equivalence identifying upper-triangular index pairs `(i, j)` with `i < j` in `Fin k` and
`Fin (k.choose 2)`. -/
noncomputable def upperTriPairsEquivFin (k : ℕ) : UpperTriPairs k ≃ Fin (k.choose 2) :=
  Fintype.equivFinOfCardEq (card_upperTriPairs k)

/-- Definitional formula for `upperTriPairsEquivFin`. -/
theorem upperTriPairsEquivFin_def (k : ℕ) :
    upperTriPairsEquivFin k = Fintype.equivFinOfCardEq (card_upperTriPairs k) := rfl

/-- The $\binom{k}{2} \times (k + \binom{k}{2})$ integer matrix encoding the homogeneous linear
system $x_i + x_j - x_{ij} = 0$ over all upper-triangular index pairs $0 \le i < j < k$. -/
noncomputable def sumAvoidingMatrix (k : ℕ) :
    Matrix (Fin (k.choose 2)) (Fin (k + k.choose 2)) ℤ :=
  Matrix.of fun r c ↦
    let p := (upperTriPairsEquivFin k).symm r
    if h : c.1 < k then
      if (⟨c.1, h⟩ : Fin k) = p.1.1 ∨ (⟨c.1, h⟩ : Fin k) = p.1.2 then 1 else 0
    else if c.1 - k = r.1 then -1 else 0

/-- Definitional constructor formula for `sumAvoidingMatrix`. -/
theorem sumAvoidingMatrix_def (k : ℕ) :
    sumAvoidingMatrix k = Matrix.of fun r c ↦
      let p := (upperTriPairsEquivFin k).symm r
      if h : c.1 < k then
        if (⟨c.1, h⟩ : Fin k) = p.1.1 ∨ (⟨c.1, h⟩ : Fin k) = p.1.2 then 1 else 0
      else if c.1 - k = r.1 then -1 else 0 := rfl

/-- Entrywise evaluation of `sumAvoidingMatrix`. -/
@[simp, grind =]
theorem sumAvoidingMatrix_apply (k : ℕ) (r : Fin (k.choose 2)) (c : Fin (k + k.choose 2)) :
    sumAvoidingMatrix k r c =
      let p := (upperTriPairsEquivFin k).symm r
      if h : c.1 < k then
        if (⟨c.1, h⟩ : Fin k) = p.1.1 ∨ (⟨c.1, h⟩ : Fin k) = p.1.2 then 1 else 0
      else if c.1 - k = r.1 then -1 else 0 := rfl

/-- Entry of `sumAvoidingMatrix` on the left `k` columns `Fin.castAdd (k.choose 2) i`. -/
theorem sumAvoidingMatrix_castAdd (k : ℕ) (r : Fin (k.choose 2)) (i : Fin k) :
    sumAvoidingMatrix k r (Fin.castAdd (k.choose 2) i) =
      if i = ((upperTriPairsEquivFin k).symm r).1.1 ∨
          i = ((upperTriPairsEquivFin k).symm r).1.2 then 1 else 0 := by
  simp [sumAvoidingMatrix_apply, i.2]

/-- Entry of `sumAvoidingMatrix` on the right `k.choose 2` columns `Fin.natAdd k r'`. -/
theorem sumAvoidingMatrix_natAdd (k : ℕ) (r r' : Fin (k.choose 2)) :
    sumAvoidingMatrix k r (Fin.natAdd k r') = if r' = r then -1 else 0 := by
  simp [sumAvoidingMatrix_apply, Fin.ext_iff]

/-- Characterization of solutions `x : Fin (k + k.choose 2) → H` to the homogeneous integer linear
system `∀ r, ∑ c, sumAvoidingMatrix k r c • x c = 0`: for every upper-triangular pair `p`, the sum
of the two left coordinates at `p.1.1` and `p.1.2` equals the right coordinate indexed by `p`. -/
theorem sumAvoidingMatrix_sum_smul_eq_zero_iff {H : Type*} [AddCommGroup H] {k : ℕ}
    (x : Fin (k + k.choose 2) → H) :
    (∀ r : Fin (k.choose 2), ∑ c : Fin (k + k.choose 2), sumAvoidingMatrix k r c • x c = 0) ↔
      ∀ p : UpperTriPairs k,
        x (Fin.castAdd (k.choose 2) p.1.1) + x (Fin.castAdd (k.choose 2) p.1.2) =
          x (Fin.natAdd k (upperTriPairsEquivFin k p)) := by
  classical
  have hrow (r : Fin (k.choose 2)) :
      (∑ c : Fin (k + k.choose 2), sumAvoidingMatrix k r c • x c) =
        x (Fin.castAdd (k.choose 2) ((upperTriPairsEquivFin k).symm r).1.1) +
          x (Fin.castAdd (k.choose 2) ((upperTriPairsEquivFin k).symm r).1.2) -
          x (Fin.natAdd k r) := by
    let p := (upperTriPairsEquivFin k).symm r
    rw [Fin.sum_univ_add]
    have hleft :
        (∑ i : Fin k, sumAvoidingMatrix k r (Fin.castAdd (k.choose 2) i) •
            x (Fin.castAdd (k.choose 2) i)) =
          x (Fin.castAdd (k.choose 2) p.1.1) + x (Fin.castAdd (k.choose 2) p.1.2) := by
      simp_rw [sumAvoidingMatrix_castAdd]
      have hpair :
          Finset.univ.filter (fun i : Fin k ↦ i = p.1.1 ∨ i = p.1.2) = {p.1.1, p.1.2} := by
        ext i; simp
      have hite (i : Fin k) :
          (if i = p.1.1 ∨ i = p.1.2 then (1 : ℤ) else 0) • x (Fin.castAdd (k.choose 2) i) =
            if i = p.1.1 ∨ i = p.1.2 then x (Fin.castAdd (k.choose 2) i) else 0 := by
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun i _ ↦ hite i, ← Finset.sum_filter, hpair,
        Finset.sum_pair p.2.ne]
    have hright :
        (∑ r' : Fin (k.choose 2), sumAvoidingMatrix k r (Fin.natAdd k r') •
            x (Fin.natAdd k r')) = -x (Fin.natAdd k r) := by
      simp_rw [sumAvoidingMatrix_natAdd]
      have hite (r' : Fin (k.choose 2)) :
          (if r' = r then (-1 : ℤ) else 0) • x (Fin.natAdd k r') =
            if r' = r then -x (Fin.natAdd k r') else 0 := by split_ifs <;> simp
      simp_rw [hite]; simp
    rw [hleft, hright, sub_eq_add_neg]
  simp_rw [hrow, sub_eq_zero]
  exact ⟨fun h p ↦ by simpa using h (upperTriPairsEquivFin k p),
    fun h r ↦ by simpa using h ((upperTriPairsEquivFin k).symm r)⟩

/-- The maximal-minor gcd of `sumAvoidingMatrix k` equals `1` for every `k : ℕ`. -/
@[simp]
theorem sumAvoidingMatrix_minorGcd (k : ℕ) : (sumAvoidingMatrix k).minorGcd = 1 := by
  let colEmb : Fin (k.choose 2) ↪ Fin (k + k.choose 2) :=
    ⟨Fin.natAdd k, fun a b hab ↦ by simpa [Fin.ext_iff] using hab⟩
  have hsub : (sumAvoidingMatrix k).submatrix id colEmb =
      (-1 : Matrix (Fin (k.choose 2)) (Fin (k.choose 2)) ℤ) := by
    ext r r'
    change sumAvoidingMatrix k r (Fin.natAdd k r') =
      (-1 : Matrix (Fin (k.choose 2)) (Fin (k.choose 2)) ℤ) r r'
    rw [sumAvoidingMatrix_natAdd]
    by_cases h : r' = r <;> simp [h, Ne.symm]
  have hdvd : (sumAvoidingMatrix k).minorGcd ∣ (-1 : ℤ) ^ (k.choose 2) := by
    have h := Matrix.minorGcd_dvd (sumAvoidingMatrix k) colEmb
    rwa [hsub, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one] at h
  have hdvd_nat := Int.natAbs_dvd_natAbs.mpr hdvd
  rw [Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 by rfl, one_pow] at hdvd_nat
  have hnat : (sumAvoidingMatrix k).minorGcd.natAbs = 1 := Nat.dvd_one.mp hdvd_nat
  have hnn : 0 ≤ (sumAvoidingMatrix k).minorGcd := Matrix.minorGcd_nonneg (sumAvoidingMatrix k)
  omega

/-- The natural-number absolute value of `(sumAvoidingMatrix k).minorGcd` equals `1` for every
`k : ℕ`, ensuring coprimality with the order of every finite abelian group. -/
theorem sumAvoidingMatrix_minorGcd_natAbs_eq_one {k : ℕ} :
    (sumAvoidingMatrix k).minorGcd.natAbs = 1 := by simp

end LinearSystemMatrix

/-! ### Solution Count Bound when $\phi(S) < k$ and Diagonal Bound -/

section SolutionCount

/-- Column-set family for `sumAvoidingMatrix k` associated to `S : Finset H`: equal to `S` on the
first `k` coordinates and `Finset.univ \ S` on the remaining `k.choose 2` coordinates. -/
def sumAvoidingColumnSets {H : Type*} [Fintype H] [DecidableEq H] (k : ℕ) (S : Finset H) :
    Fin (k + k.choose 2) → Finset H :=
  fun c ↦ if c.1 < k then S else Finset.univ \ S

/-- Definitional formula for `sumAvoidingColumnSets`. -/
theorem sumAvoidingColumnSets_def {H : Type*} [Fintype H] [DecidableEq H] (k : ℕ) (S : Finset H) :
    sumAvoidingColumnSets k S = fun c ↦ if c.1 < k then S else Finset.univ \ S := rfl

/-- Coordinate evaluation of `sumAvoidingColumnSets`. -/
@[simp, grind =]
theorem sumAvoidingColumnSets_apply {H : Type*} [Fintype H] [DecidableEq H] (k : ℕ)
    (S : Finset H) (c : Fin (k + k.choose 2)) :
    sumAvoidingColumnSets k S c = if c.1 < k then S else Finset.univ \ S := rfl

private lemma sumAvoidingColumnSets_castAdd {H : Type*} [Fintype H] [DecidableEq H] (k : ℕ)
    (S : Finset H) (i : Fin k) : sumAvoidingColumnSets k S (Fin.castAdd (k.choose 2) i) = S := by
  simp [sumAvoidingColumnSets_apply, i.2]

private lemma sumAvoidingColumnSets_natAdd {H : Type*} [Fintype H] [DecidableEq H] (k : ℕ)
    (S : Finset H) (r : Fin (k.choose 2)) :
    sumAvoidingColumnSets k S (Fin.natAdd k r) = Finset.univ \ S := by
  simp [sumAvoidingColumnSets_apply]

/-- If `finsetSumAvoidingNumber S < k`, then no `k`-tuple `y : Fin k → H` taking values in `S`
with all pairwise sums `y i + y j` (`i < j`) outside `S` can be injective. -/
theorem not_injective_of_finsetSumAvoidingNumber_lt {H : Type*} [AddCommMonoid H] {k : ℕ}
    {S : Finset H} (hS : finsetSumAvoidingNumber S < k) {y : Fin k → H}
    (hyS : ∀ i, y i ∈ S) (hysum : ∀ p : UpperTriPairs k, y p.1.1 + y p.1.2 ∉ S) :
    ¬ Function.Injective y := by
  classical
  intro hinj
  let B : Finset H := Finset.univ.image y
  have hBS : B ⊆ S := fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩; exact hyS i
  have hBcard : B.card = k := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  have hBsum : IsSumAvoidingIn (B : Set H) (S : Set H) := fun b₁ hb₁ b₂ hb₂ hne ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₁) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb₂) with ⟨j, _, rfl⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hysum ⟨(i, j), hlt⟩
    · exact False.elim (hne rfl)
    · rw [add_comm]; exact hysum ⟨(j, i), hgt⟩
  have hle := card_le_finsetSumAvoidingNumber hBS hBsum
  omega

/-- Upper bound on the number of non-injective `k`-tuples in `S^k`: at most
`k.choose 2 * S.card ^ (k - 1)`. -/
theorem card_nonInjective_piFinset_le {α : Type*} [DecidableEq α] (k : ℕ) (S : Finset α) :
    ((Fintype.piFinset fun _ : Fin k ↦ S).filter fun y ↦ ¬ Function.Injective y).card ≤
      k.choose 2 * S.card ^ (k - 1) := by
  let U := Fintype.piFinset fun _ : Fin k ↦ S
  have hsub : U.filter (fun y ↦ ¬ Function.Injective y) ⊆
      Finset.univ.biUnion (fun p : UpperTriPairs k ↦ U.filter fun y ↦ y p.1.1 = y p.1.2) := by
    intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyU, hnot⟩
    rw [Function.Injective] at hnot; push Not at hnot
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot; rw [Finset.mem_biUnion]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ⟨⟨(i, j), hlt⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hyU, hij_eq⟩⟩
    · exact False.elim (hij_ne rfl)
    · exact ⟨⟨(j, i), hgt⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hyU, hij_eq.symm⟩⟩
  have hslice (p : UpperTriPairs k) :
      (U.filter fun y ↦ y p.1.1 = y p.1.2).card ≤ S.card ^ (k - 1) := by
    let R := {i : Fin k // i ≠ p.1.2}
    have hcard_eq : (U.filter fun y ↦ y p.1.1 = y p.1.2).card =
        (Fintype.piFinset fun _ : R ↦ S).card := by
      refine Finset.card_bij (fun y _ (i : R) ↦ y i.1) (fun y hy ↦ Fintype.mem_piFinset.mpr
        fun i ↦ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy).1) i.1) ?_ ?_
      · intro y₁ hy₁ y₂ hy₂ hEq; ext i; by_cases hi : i = p.1.2
        · subst hi; rw [← (Finset.mem_filter.mp hy₁).2, ← (Finset.mem_filter.mp hy₂).2]
          exact congrFun hEq ⟨p.1.1, p.2.ne⟩
        · exact congrFun hEq ⟨i, hi⟩
      · intro z hz; rw [Fintype.mem_piFinset] at hz
        let y : Fin k → α := fun i ↦ if hi : i = p.1.2 then z ⟨p.1.1, p.2.ne⟩ else z ⟨i, hi⟩
        refine ⟨y, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
          by simp [y, p.2.ne]⟩, funext fun i ↦ by simp [y, i.2]⟩
        dsimp [y]; split_ifs with hi <;> [exact hz ⟨p.1.1, p.2.ne⟩; exact hz ⟨i, hi⟩]
    have hcardR : Fintype.card R = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hcard_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcardR]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun p _ ↦ hslice p).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, card_upperTriPairs, smul_eq_mul]

/-- When `finsetSumAvoidingNumber S < k`, the number of `k`-tuples `y ∈ S^k` with all upper
pairwise sums `y i + y j` (`i < j`) outside `S` is at most `k.choose 2 * S.card ^ (k - 1)`. -/
theorem card_sumAvoidingTuples_le {H : Type*} [AddCommMonoid H] [DecidableEq H] {k : ℕ}
    {S : Finset H} (hS : finsetSumAvoidingNumber S < k) :
    ((Fintype.piFinset fun _ : Fin k ↦ S).filter
        fun y ↦ ∀ p : UpperTriPairs k, y p.1.1 + y p.1.2 ∉ S).card ≤
      k.choose 2 * S.card ^ (k - 1) :=
  (Finset.card_le_card fun _ hy ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
    not_injective_of_finsetSumAvoidingNumber_lt hS
      (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2⟩).trans
    (card_nonInjective_piFinset_le k S)

/-- When `finsetSumAvoidingNumber S < k`, the linear system `sumAvoidingMatrix k` admits at most
`k.choose 2 * S.card ^ (k - 1)` solutions in `Fintype.piFinset (sumAvoidingColumnSets k S)`. -/
theorem card_solutions_sumAvoidingMatrix_le {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {k : ℕ} {S : Finset H} (hS : finsetSumAvoidingNumber S < k) :
    ((Fintype.piFinset (sumAvoidingColumnSets k S)).filter
        fun x ↦ ∀ r, ∑ c, sumAvoidingMatrix k r c • x c = 0).card ≤
      k.choose 2 * S.card ^ (k - 1) := by
  have hbij : ((Fintype.piFinset (sumAvoidingColumnSets k S)).filter
        fun x ↦ ∀ r, ∑ c, sumAvoidingMatrix k r c • x c = 0).card =
      ((Fintype.piFinset fun _ : Fin k ↦ S).filter
        fun y ↦ ∀ p : UpperTriPairs k, y p.1.1 + y p.1.2 ∉ S).card := by
    refine Finset.card_bij (fun x _ i ↦ x (Fin.castAdd (k.choose 2) i)) ?_ ?_ ?_
    · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxX, hx0⟩
      rw [Fintype.mem_piFinset] at hxX; rw [sumAvoidingMatrix_sum_smul_eq_zero_iff] at hx0
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, fun p ↦ ?_⟩
      · have hmem := hxX (Fin.castAdd (k.choose 2) i); rwa [sumAvoidingColumnSets_castAdd] at hmem
      · have hmem := hxX (Fin.natAdd k (upperTriPairsEquivFin k p))
        rw [sumAvoidingColumnSets_natAdd, Finset.mem_sdiff] at hmem; rw [hx0 p]; exact hmem.2
    · intro x₁ hx₁ x₂ hx₂ hEq
      have hx₁0 := (sumAvoidingMatrix_sum_smul_eq_zero_iff x₁).mp (Finset.mem_filter.mp hx₁).2
      have hx₂0 := (sumAvoidingMatrix_sum_smul_eq_zero_iff x₂).mp (Finset.mem_filter.mp hx₂).2
      ext c; by_cases hc : c.1 < k
      · rw [show c = Fin.castAdd (k.choose 2) ⟨c.1, hc⟩ from Fin.ext rfl]
        exact congrFun hEq ⟨c.1, hc⟩
      · let r : Fin (k.choose 2) := ⟨c.1 - k, by omega⟩
        let p := (upperTriPairsEquivFin k).symm r
        have hr : upperTriPairsEquivFin k p = r := (upperTriPairsEquivFin k).apply_symm_apply r
        rw [show c = Fin.natAdd k r from Fin.ext (by simp [r]; omega), ← hr, ← hx₁0 p, ← hx₂0 p,
          congrFun hEq p.1.1, congrFun hEq p.1.2]
    · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyS, hysum⟩
      rw [Fintype.mem_piFinset] at hyS
      let x : Fin (k + k.choose 2) → H := Fin.addCases y fun r ↦
        y ((upperTriPairsEquivFin k).symm r).1.1 + y ((upperTriPairsEquivFin k).symm r).1.2
      refine ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun c ↦ ?_, ?_⟩,
        funext fun i ↦ by simp [x]⟩
      · by_cases hc : c.1 < k
        · rw [show c = Fin.castAdd (k.choose 2) ⟨c.1, hc⟩ from Fin.ext rfl,
            sumAvoidingColumnSets_castAdd]
          dsimp only [x]; rw [Fin.addCases_left]; exact hyS ⟨c.1, hc⟩
        · let r : Fin (k.choose 2) := ⟨c.1 - k, by omega⟩
          rw [show c = Fin.natAdd k r from Fin.ext (by simp [r]; omega),
            sumAvoidingColumnSets_natAdd, Finset.mem_sdiff]
          dsimp only [x]; rw [Fin.addCases_right]
          exact ⟨Finset.mem_univ _, hysum ((upperTriPairsEquivFin k).symm r)⟩
      · rw [sumAvoidingMatrix_sum_smul_eq_zero_iff]; intro p; simp [x]
  rw [hbij]; exact card_sumAvoidingTuples_le hS

/-- Diagonal upper bound for `complexityOneForm` applied to the indicator of `S` and its
complement when `finsetSumAvoidingNumber S < k`:
$\Lambda(\mathbf{1}_S, \dots, \mathbf{1}_S, (\mathbf{1}_{H \setminus S})_{i < j}) \le
\binom{k}{2} |H|^{-1}$. -/
theorem complexityOneForm_indicator_le_choose_two_mul_inv_card {H : Type*} [AddCommGroup H]
    [Fintype H] {k : ℕ} {S : Finset H} (hS : finsetSumAvoidingNumber S < k) :
    complexityOneForm (k := k) (fun _ ↦ (S : Set H).indicator (1 : H → ℝ))
        (fun _ ↦ ((S : Set H)ᶜ).indicator (1 : H → ℝ)) ≤
      (k.choose 2 : ℝ) * (Fintype.card H : ℝ)⁻¹ := by
  classical
  have hk_pos : 1 ≤ k := by omega
  let indS : H → ℝ := (S : Set H).indicator (1 : H → ℝ)
  let indC : H → ℝ := ((S : Set H)ᶜ).indicator (1 : H → ℝ)
  let good : Finset (Fin k → H) := (Fintype.piFinset fun _ : Fin k ↦ S).filter
    fun y ↦ ∀ p : UpperTriPairs k, y p.1.1 + y p.1.2 ∉ S
  have hterm (y : Fin k → H) :
      (∏ i : Fin k, indS (y i)) * (∏ p : UpperTriPairs k, indC (y p.1.1 + y p.1.2)) =
        if y ∈ good then 1 else 0 := by
    by_cases hy : y ∈ good
    · rcases Finset.mem_filter.mp hy with ⟨hyS, hysum⟩; rw [Fintype.mem_piFinset] at hyS
      rw [Finset.prod_eq_one fun i _ ↦ by simp [indS, hyS i],
        Finset.prod_eq_one fun p _ ↦ by simp [indC, hysum p], mul_one, ite_eq_left hy]
    · rw [ite_eq_right hy]
      by_cases hyS : ∀ i : Fin k, y i ∈ S
      · have hnot : ¬ ∀ p : UpperTriPairs k, y p.1.1 + y p.1.2 ∉ S := fun hysum ↦
          hy (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hyS, hysum⟩)
        push Not at hnot; obtain ⟨p, hp⟩ := hnot
        rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [indC, hp]), mul_zero]
      · push Not at hyS; obtain ⟨i, hi⟩ := hyS
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indS, hi]), zero_mul]
  have hsum_eq : ∑ y : Fin k → H,
      (∏ i : Fin k, indS (y i)) * (∏ p : UpperTriPairs k, indC (y p.1.1 + y p.1.2)) =
        (good.card : ℝ) := by simp_rw [hterm]; simp
  have hcardR_le : (good.card : ℝ) ≤ (k.choose 2 : ℝ) * (Fintype.card H : ℝ) ^ (k - 1) := by
    exact_mod_cast (card_sumAvoidingTuples_le hS).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left S.card_le_univ _))
  have hH_pos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hk_split : (Fintype.card H : ℝ) ^ k =
      (Fintype.card H : ℝ) ^ (k - 1) * (Fintype.card H : ℝ) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [complexityOneForm_def, hsum_eq]
  refine (mul_le_mul_of_nonneg_left hcardR_le (by positivity)).trans_eq ?_
  rw [hk_split, mul_inv]
  have hpow_ne : (Fintype.card H : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hH_pos.ne'
  field_simp

end SolutionCount

/-! ### Arithmetic Linear Removal and Odd-Order Doubling Invariance -/

section DoublingRemoval

private noncomputable def twoNsmulEquivOfOdd {H : Type*} [AddCommGroup H] [Fintype H]
    (hodd : Odd (Fintype.card H)) : H ≃ H :=
  Equiv.ofBijective (fun x : H ↦ 2 • x) <| by
    refine (Fintype.bijective_iff_injective_and_card (fun x : H ↦ 2 • x)).mpr ⟨?_, rfl⟩
    intro x y hxy
    have hdiff : 2 • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact hxy
    have hdvd2 : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hdiff
    have hcop : Nat.Coprime 2 (Fintype.card H) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ hodd.not_two_dvd_nat h2
    have hdvd1 : addOrderOf (x - y) ∣ 1 := by
      simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hdvd2 addOrderOf_dvd_card
    exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.mp hdvd1))

private lemma sdiff_biUnion_sdiff_card_le {α ι : Type*} [DecidableEq α] [Fintype ι]
    (Y : Finset α) (F : ι → Finset α) {ε₁ scale M : ℝ}
    (hε₁ : 0 < ε₁) (hscale_pos : 0 < scale) (hM : 0 ≤ M)
    (hcard_ι : (Fintype.card ι : ℝ) ≤ scale)
    (hF : ∀ j, ((Y \ F j).card : ℝ) ≤ (ε₁ / scale) * M) :
    let R := Finset.univ.biUnion fun j : ι ↦ Y \ F j
    ((Y \ (Y \ R)).card : ℝ) ≤ ε₁ * M ∧ ∀ a ∈ Y \ R, ∀ j : ι, a ∈ F j := by
  intro R
  have hR_sub : R ⊆ Y := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.sdiff_subset
  refine ⟨?_, fun a ha j ↦ ?_⟩
  · rw [sdiff_sdiff_right_self, Finset.inter_eq_right.mpr hR_sub]
    have hbi : (R.card : ℝ) ≤ ∑ j : ι, ((Y \ F j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hdiv_le : (Fintype.card ι : ℝ) * (ε₁ / scale) ≤ ε₁ := by
      rw [mul_div_assoc', div_le_iff₀ hscale_pos, mul_comm]
      exact mul_le_mul_of_nonneg_left hcard_ι hε₁.le
    calc
      (R.card : ℝ) ≤ ∑ _j : ι, (ε₁ / scale) * M := hbi.trans (Finset.sum_le_sum fun j _ ↦ hF j)
      _ = ((Fintype.card ι : ℝ) * (ε₁ / scale)) * M := by simp [mul_assoc]
      _ ≤ ε₁ * M := mul_le_mul_of_nonneg_right hdiv_le hM
  · rcases Finset.mem_sdiff.mp ha with ⟨haY, haR⟩
    by_contra hnot
    exact haR (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_sdiff.mpr ⟨haY, hnot⟩⟩)

universe u

/-- Arithmetic removal for sum-avoiding subsets: for every `k : ℕ` and `ε₁ > 0`, there exists
`C₀ ≥ 1` such that in every finite abelian group `H` with `|H| ≥ C₀`, every subset `S ⊆ H` with
`finsetSumAvoidingNumber S < k` admits subsets `A' ⊆ S` and `B' ⊆ Finset.univ \ S` obtained by
deleting at most `ε₁ |H|` elements from each so that no `k`-tuple in `A'` has all upper pairwise
sums in `B'` (in particular, `2 • a ∉ B'` for all `a ∈ A'`). -/
theorem exists_removed_subsets_of_finsetSumAvoidingNumber_lt (k : ℕ) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ {H : Type u} [AddCommGroup H] [Fintype H] [DecidableEq H] (S : Finset H),
        finsetSumAvoidingNumber S < k → C₀ ≤ (Fintype.card H : ℝ) →
        ∃ A' B' : Finset H, A' ⊆ S ∧ B' ⊆ Finset.univ \ S ∧
          ((S \ A').card : ℝ) ≤ ε₁ * (Fintype.card H : ℝ) ∧
          (((Finset.univ \ S) \ B').card : ℝ) ≤ ε₁ * (Fintype.card H : ℝ) ∧
          (∀ y : Fin k → H, (∀ i, y i ∈ A') →
            (∀ p : UpperTriPairs k, y p.1.1 + y p.1.2 ∈ B') → False) ∧
          (∀ a ∈ A', 2 • a ∉ B') := by
  rcases lt_or_ge k 2 with hk_lt | hk2
  · refine ⟨1, le_rfl, fun {H} _ _ _ S hphi _ ↦ ?_⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · omega
    · have hSe : S = ∅ := by
        by_contra hne
        have := one_le_finsetSumAvoidingNumber_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)
        omega
      subst hSe
      have h0 : ∀ T : Finset H, ((T \ T).card : ℝ) ≤ ε₁ * (Fintype.card H : ℝ) := fun T ↦ by
        rw [sdiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero]; positivity
      exact ⟨∅, Finset.univ \ ∅, Finset.Subset.rfl, Finset.Subset.rfl, h0 _, h0 _,
        fun y hy _ ↦ Finset.notMem_empty (y 0) (hy 0),
        fun a ha ↦ False.elim (Finset.notMem_empty a ha)⟩
  · let scale : ℝ := max (k : ℝ) (k.choose 2 : ℝ)
    have hscale_pos : 0 < scale := lt_of_lt_of_le (by positivity : (0 : ℝ) < k) (le_max_left _ _)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Matrix.abelian_linear_removal.{u} (sumAvoidingMatrix k) (div_pos hε₁ hscale_pos)
    refine ⟨max 1 ((k.choose 2 : ℝ) / δ), le_max_left _ _, fun {H} _ _ _ S hphi hcard ↦ ?_⟩
    have hcop : Nat.Coprime (Fintype.card H) (sumAvoidingMatrix k).minorGcd.natAbs := by
      rw [sumAvoidingMatrix_minorGcd_natAbs_eq_one]; exact Nat.coprime_one_right _
    have hH_nn : (0 : ℝ) ≤ Fintype.card H := Nat.cast_nonneg _
    have hchoose_le : (k.choose 2 : ℝ) ≤ δ * (Fintype.card H : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans hcard) hδ_pos.le
      rwa [mul_div_cancel₀ _ hδ_pos.ne'] at hmul
    have hsol :
        (((Fintype.piFinset (sumAvoidingColumnSets k S)).filter
            fun x ↦ ∀ r, ∑ c, sumAvoidingMatrix k r c • x c = 0).card : ℝ) ≤
          δ * (Fintype.card H : ℝ) ^ (((k + k.choose 2 : ℕ) : ℤ) - ((k.choose 2 : ℕ) : ℤ)) := by
      rw [show (((k + k.choose 2 : ℕ) : ℤ) - ((k.choose 2 : ℕ) : ℤ)) = (k : ℤ) by omega,
        zpow_natCast]
      have hcount :
          (((Fintype.piFinset (sumAvoidingColumnSets k S)).filter
              fun x ↦ ∀ r, ∑ c, sumAvoidingMatrix k r c • x c = 0).card : ℝ) ≤
            (k.choose 2 : ℝ) * (Fintype.card H : ℝ) ^ (k - 1) := by
        exact_mod_cast (card_solutions_sumAvoidingMatrix_le hphi).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left S.card_le_univ _))
      refine hcount.trans
        ((mul_le_mul_of_nonneg_right hchoose_le (pow_nonneg hH_nn _)).trans_eq ?_)
      rw [mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega]
    obtain ⟨X', _, hX'card, hX'no⟩ := hδ hcop (sumAvoidingColumnSets k S) hsol
    obtain ⟨hSA_le, hA'_mem⟩ := sdiff_biUnion_sdiff_card_le S
      (fun i : Fin k ↦ X' (Fin.castAdd (k.choose 2) i)) hε₁ hscale_pos hH_nn
      (by rw [Fintype.card_fin]; exact le_max_left _ _)
      (fun i ↦ by rw [← sumAvoidingColumnSets_castAdd k S i]; exact hX'card _)
    obtain ⟨hSB_le, hB'_mem⟩ := sdiff_biUnion_sdiff_card_le (Finset.univ \ S)
      (fun r : Fin (k.choose 2) ↦ X' (Fin.natAdd k r)) hε₁ hscale_pos hH_nn
      (by rw [Fintype.card_fin]; exact le_max_right _ _)
      (fun r ↦ by rw [← sumAvoidingColumnSets_natAdd k S r]; exact hX'card _)
    let A' := S \ Finset.univ.biUnion fun i : Fin k ↦ S \ X' (Fin.castAdd (k.choose 2) i)
    let B' := (Finset.univ \ S) \
      Finset.univ.biUnion fun r : Fin (k.choose 2) ↦ (Finset.univ \ S) \ X' (Fin.natAdd k r)
    have hno_tuple : ∀ y : Fin k → H, (∀ i, y i ∈ A') →
        (∀ p : UpperTriPairs k, y p.1.1 + y p.1.2 ∈ B') → False := by
      intro y hyA hyB
      let x : Fin (k + k.choose 2) → H := Fin.addCases y fun r ↦
        y ((upperTriPairsEquivFin k).symm r).1.1 + y ((upperTriPairsEquivFin k).symm r).1.2
      have hxX' : x ∈ Fintype.piFinset X' := by
        rw [Fintype.mem_piFinset]; intro c; by_cases hc : c.1 < k
        · rw [show c = Fin.castAdd (k.choose 2) ⟨c.1, hc⟩ from Fin.ext rfl]
          dsimp only [x]; rw [Fin.addCases_left]; exact hA'_mem _ (hyA ⟨c.1, hc⟩) ⟨c.1, hc⟩
        · let r : Fin (k.choose 2) := ⟨c.1 - k, by omega⟩
          rw [show c = Fin.natAdd k r from Fin.ext (by simp [r]; omega)]
          dsimp only [x]; rw [Fin.addCases_right]
          exact hB'_mem _ (hyB ((upperTriPairsEquivFin k).symm r)) r
      obtain ⟨r, hr⟩ := hX'no x hxX'
      exact hr ((sumAvoidingMatrix_sum_smul_eq_zero_iff x).mpr (fun p ↦ by simp [x]) r)
    exact ⟨A', B', Finset.sdiff_subset, Finset.sdiff_subset, hSA_le, hSB_le, hno_tuple,
      fun a ha h2a ↦ hno_tuple (fun _ ↦ a) (fun _ ↦ ha) (fun _ ↦ by simpa [two_nsmul] using h2a)⟩

/-- Odd-order $L^1$ doubling-invariance bound deduced from removed subsets `A'` and `B'` with
`|(S \ A')| ≤ ε₁ |H|`, `|((Finset.univ \ S) \ B')| ≤ ε₁ |H|`, and `∀ a ∈ A', 2 • a ∉ B'`. -/
theorem doubling_diff_indicator_le_of_removed {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] (hodd : Odd (Fintype.card H)) {S A' B' : Finset H} {ε₁ : ℝ}
    (hSA : ((S \ A').card : ℝ) ≤ ε₁ * (Fintype.card H : ℝ))
    (hSB : (((Finset.univ \ S) \ B').card : ℝ) ≤ ε₁ * (Fintype.card H : ℝ))
    (hno : ∀ a ∈ A', 2 • a ∉ B') :
    (Fintype.card H : ℝ)⁻¹ * ∑ x : H, |(S : Set H).indicator (1 : H → ℝ) x -
      (S : Set H).indicator (1 : H → ℝ) (2 • x)| ≤ 4 * ε₁ := by
  let e : H ≃ H := twoNsmulEquivOfOdd hodd
  have he (x : H) : e x = 2 • x := rfl
  let indS : H → ℝ := (S : Set H).indicator (1 : H → ℝ)
  let D₁ : Finset H := S.filter fun x ↦ 2 • x ∉ S
  let D₂ : Finset H := (Finset.univ \ S).filter fun x ↦ 2 • x ∈ S
  have hdisj : Disjoint D₁ D₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₂).1).2 (Finset.mem_filter.mp hx₁).1
  have hterm (x : H) : |indS x - indS (2 • x)| = if x ∈ D₁ ∪ D₂ then 1 else 0 := by
    by_cases hxS : x ∈ S <;> by_cases h2xS : 2 • x ∈ S <;> simp [indS, D₁, D₂, hxS, h2xS]
  have hsum_eq : ∑ x : H, |indS x - indS (2 • x)| = (D₁.card : ℝ) + (D₂.card : ℝ) := by
    simp_rw [hterm]; simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hcard_eq : D₁.card = D₂.card := by
    let T : Finset H := Finset.univ.filter fun x ↦ 2 • x ∈ S
    have hTeq : T.map e.toEmbedding = S := by
      ext y; simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding, he]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e.symm y, by simpa [← he] using hy,
        e.apply_symm_apply y⟩⟩
    have hpartS := Finset.card_filter_add_card_filter_not (s := S) (fun x ↦ 2 • x ∈ S)
    have hpartT := Finset.card_filter_add_card_filter_not (s := T) (· ∈ S)
    have hI : T.filter (· ∈ S) = S.filter fun x ↦ 2 • x ∈ S := by ext x; simp [T, and_comm]
    have hD₂ : T.filter (fun x ↦ x ∉ S) = D₂ := by ext x; simp [T, D₂, and_comm]
    have hTcard : T.card = S.card := by rw [← hTeq, Finset.card_map]
    rw [hI, hD₂, hTcard] at hpartT; dsimp [D₁]; omega
  have hD₁_sub : D₁ ⊆ (S \ A') ∪ (((Finset.univ \ S) \ B').map e.symm.toEmbedding) := by
    intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxS, h2xS⟩
    by_cases hxA : x ∈ A'
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨2 • x, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2xS⟩, hno x hxA⟩,
          e.symm_apply_apply x⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, hxA⟩)
  have hD₁_le : (D₁.card : ℝ) ≤ 2 * ε₁ * (Fintype.card H : ℝ) := by
    have hnat : D₁.card ≤ (S \ A').card + ((Finset.univ \ S) \ B').card :=
      (Finset.card_le_card hD₁_sub).trans ((Finset.card_union_le _ _).trans_eq (by simp))
    have hR : (D₁.card : ℝ) ≤ ((S \ A').card : ℝ) + (((Finset.univ \ S) \ B').card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hH_pos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  rw [hsum_eq, ← hcard_eq]
  have htot : (D₁.card : ℝ) + (D₁.card : ℝ) ≤ 4 * ε₁ * (Fintype.card H : ℝ) := by linarith
  refine (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hH_pos.le)).trans_eq ?_
  rw [mul_comm (4 * ε₁), ← mul_assoc, inv_mul_cancel₀ hH_pos.ne', one_mul]

/-- Odd-order $L^1$ doubling-invariance theorem: for every `k : ℕ` and `ε₁ > 0`, there exists
`C₀ ≥ 1` such that in every odd-order finite abelian group `H` with `|H| ≥ C₀`, every subset
`S ⊆ H` with `finsetSumAvoidingNumber S < k` satisfies
$|H|^{-1} \sum_{x \in H} |\mathbf{1}_S(x) - \mathbf{1}_S(2x)| \le 4 \varepsilon_1$. -/
theorem exists_doubling_bound_of_finsetSumAvoidingNumber_lt (k : ℕ) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {H : Type u} [AddCommGroup H] [Fintype H] (S : Finset H),
      Odd (Fintype.card H) → finsetSumAvoidingNumber S < k → C₀ ≤ (Fintype.card H : ℝ) →
      (Fintype.card H : ℝ)⁻¹ * ∑ x : H, |(S : Set H).indicator (1 : H → ℝ) x -
        (S : Set H).indicator (1 : H → ℝ) (2 • x)| ≤ 4 * ε₁ := by
  obtain ⟨C₀, hC₀_ge, hC₀⟩ := exists_removed_subsets_of_finsetSumAvoidingNumber_lt.{u} k hε₁
  refine ⟨C₀, hC₀_ge, fun {H} _ _ S hodd hphi hcard ↦ ?_⟩
  classical
  obtain ⟨A', B', _, _, hSA, hSB, _, hno⟩ := hC₀ S hphi hcard
  exact doubling_diff_indicator_le_of_removed hodd hSA hSB hno

end DoublingRemoval

/-! ### Dense Subgroup Dichotomy Theorem Without Small Prime Divisors -/

section DenseSubgroupDichotomy

universe u

/-- Dense-subgroup rigidity theorem for finite abelian groups without small prime divisors: for
every `k : ℕ`, lower density bound `c_den > 0`, and error parameter `ε > 0`, there exists `C₁ ≥ 1`
such that for every finite abelian group `H` with `|H| ≥ C₁` having no prime divisors smaller than
`C₁`, every subset `S ⊆ H` satisfying `finsetSumAvoidingNumber S < k` and `|S| ≥ c_den |H|` must
have `|S| > (1 - ε) |H|`. -/
theorem dense_or_small_of_no_small_prime_divisors (k : ℕ) {c_den ε : ℝ}
    (hc : 0 < c_den) (hε : 0 < ε) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ {H : Type u} [AddCommGroup H] [Fintype H] (S : Finset H),
      finsetSumAvoidingNumber S < k →
      (∀ p : ℕ, p.Prime → p ∣ Fintype.card H → C₁ ≤ (p : ℝ)) →
      C₁ ≤ (Fintype.card H : ℝ) → c_den * (Fintype.card H : ℝ) ≤ (S.card : ℝ) →
      (1 - ε) * (Fintype.card H : ℝ) < (S.card : ℝ) := by
  rcases lt_or_ge k 2 with hk_lt | hk2
  · refine ⟨1, le_rfl, fun {H} _ _ S hphi _ hcard hden ↦ ?_⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · omega
    · have hSe : S = ∅ := by
        by_contra hne
        have := one_le_finsetSumAvoidingNumber_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)
        omega
      subst hSe; simp only [Finset.card_empty, Nat.cast_zero] at hden
      linarith [mul_pos hc (by linarith : (0 : ℝ) < Fintype.card H)]
  · let ε' : ℝ := min ε (1 / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    let μ : ℝ := c_den ^ k * ε' ^ (k.choose 2)
    have hμ_pos : 0 < μ := mul_pos (pow_pos hc _) (pow_pos hε'_pos _)
    let K : ℝ := (k : ℝ) + (k.choose 2 : ℝ)
    have hK_pos : 0 < K := by dsimp [K]; positivity
    let t : ℝ := min (1 / 64) (μ / (3 * K))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hμ_pos (by positivity))
    let ε₁ : ℝ := t ^ 4
    have hε₁_pos : 0 < ε₁ := pow_pos ht_pos 4
    have hε₁_le : ε₁ ≤ (1 / 64 : ℝ) ^ 4 := pow_le_pow_left₀ ht_pos.le (min_le_left _ _) 4
    have hε₁_rpow : ε₁ ^ (1 / 4 : ℝ) = t := by
      dsimp [ε₁]; rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht_pos.le]; norm_num
    have hKt_le : K * t ≤ μ / 3 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_eq ?_; field_simp
    obtain ⟨C₀, _, hC₀⟩ := exists_doubling_bound_of_finsetSumAvoidingNumber_lt.{u} k hε₁_pos
    let M_pow : ℕ := 2 ^ Nat.floor (4 / t ^ 2) + 1
    let C₁ : ℝ := max 3 (max (M_pow : ℝ) (max C₀ (3 * (k.choose 2 : ℝ) / μ)))
    have hC₁_ge3 : 3 ≤ C₁ := le_max_left _ _
    have hC₁_geM : (M_pow : ℝ) ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
    have hC₁_geC₀ : C₀ ≤ C₁ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hC₁_geμ : 3 * (k.choose 2 : ℝ) / μ ≤ C₁ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨C₁, by linarith, fun {H} _ _ S hphi hprime hcard hden ↦ ?_⟩
    by_contra hnot_dense; push Not at hnot_dense
    have hH_pos : (0 : ℝ) < Fintype.card H := by linarith
    have hodd : Odd (Fintype.card H) := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2; have hp2 := hprime 2 Nat.prime_two h2; norm_num at hp2; linarith
    have hprime_pow : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H →
        2 ^ Nat.floor (4 / (ε₁ ^ (1 / 4 : ℝ)) ^ 2) < p := by
      intro p hp hdvd; rw [hε₁_rpow]
      have hpN : M_pow ≤ p := by exact_mod_cast hC₁_geM.trans (hprime p hp hdvd)
      dsimp [M_pow] at hpN; omega
    let indS : H → ℝ := (S : Set H).indicator (1 : H → ℝ)
    let indC : H → ℝ := ((S : Set H)ᶜ).indicator (1 : H → ℝ)
    have hindS_abs : ∀ x : H, |indS x| ≤ 1 := fun x ↦ by
      classical dsimp [indS]; by_cases hx : x ∈ S <;> simp [hx]
    have hdoub := hC₀ S hodd hphi (hC₁_geC₀.trans hcard)
    have hfour : ∀ ξ : AddChar H ℂ, ξ ≠ 0 → ‖realNormDft indS ξ‖ ≤ t := fun ξ hξ ↦ by
      rw [← hε₁_rpow]
      exact (norm_realNormDft_lt_of_doubling hε₁_pos hε₁_le hprime_pow hindS_abs hdoub hξ).le
    let σ : ℝ := (S.card : ℝ) / (Fintype.card H : ℝ)
    have hc_le_σ : c_den ≤ σ := (le_div_iff₀ hH_pos).mpr hden
    have hε'_le : ε' ≤ 1 - σ := by
      have hcard_le : (S.card : ℝ) ≤ (1 - ε') * (Fintype.card H : ℝ) :=
        hnot_dense.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) 1)
          hH_pos.le)
      linarith [(div_le_iff₀ hH_pos).mpr hcard_le]
    have hμ_le : μ ≤ σ ^ k * (1 - σ) ^ (k.choose 2) :=
      mul_le_mul (pow_le_pow_left₀ hc.le hc_le_σ k)
        (pow_le_pow_left₀ hε'_pos.le hε'_le (k.choose 2))
        (pow_nonneg hε'_pos.le _) (pow_nonneg (hc.le.trans hc_le_σ) _)
    have htele := abs_complexityOneForm_indicator_sub_density_le k S ht_pos.le hfour
    have htele_lower : σ ^ k * (1 - σ) ^ (k.choose 2) - K * t ≤
        complexityOneForm (k := k) (fun _ ↦ indS) (fun _ ↦ indC) := by
      linarith [(abs_le.mp htele).1]
    have hsus := complexityOneForm_indicator_le_choose_two_mul_inv_card hphi
    have hupper_μ : (k.choose 2 : ℝ) * (Fintype.card H : ℝ)⁻¹ ≤ μ / 3 := by
      have h2 : 3 * (k.choose 2 : ℝ) ≤ (Fintype.card H : ℝ) * μ :=
        (div_le_iff₀ hμ_pos).mp (hC₁_geμ.trans hcard)
      rw [← div_eq_mul_inv, div_le_div_iff₀ hH_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    linarith

end DenseSubgroupDichotomy

/-! ### Zero-Sum Pairs from Subgroup Density Exceeding $1 / 2$ -/

section ZeroSumFromDensity

/-- If `H` is a finite `AddSubgroup` of an additive commutative group `G` and `A : Finset G`
satisfies `((H : Set G).ncard : ℝ) / 2 < (((A : Set G) ∩ (H : Set G)).ncard : ℝ)`, then there
exist `a₁, a₂ ∈ A` lying in `H` with `a₁ + a₂ = 0`. -/
theorem exists_add_eq_zero_mem_subgroup_of_gt_half {G : Type*} [AddCommGroup G]
    {A : Finset G} {H : AddSubgroup G} (hH : (H : Set G).Finite)
    (hdens : ((H : Set G).ncard : ℝ) / 2 < (((A : Set G) ∩ (H : Set G)).ncard : ℝ)) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ∈ H ∧ a₂ ∈ H ∧ a₁ + a₂ = 0 := by
  classical
  let Hfin : Finset G := hH.toFinset
  let S : Finset G := A.filter (· ∈ H)
  let negS : Finset G := S.image (- ·)
  have hHcard : Hfin.card = (H : Set G).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hScard : S.card = ((A : Set G) ∩ (H : Set G)).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [S]
  have hSsub : S ⊆ Hfin := fun x hx ↦ hH.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  have hnegSsub : negS ⊆ Hfin := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hH.mem_toFinset.mpr (H.neg_mem (Finset.mem_filter.mp hx).2)
  have hunion_le : (S ∪ negS).card ≤ Hfin.card :=
    Finset.card_le_card (Finset.union_subset hSsub hnegSsub)
  have hneg_card : negS.card = S.card := Finset.card_image_of_injective S neg_injective
  have hsum_cards := Finset.card_union_add_card_inter S negS
  have hgt : Hfin.card < S.card + negS.card := by
    rw [hneg_card, hHcard, hScard]
    have hR : ((H : Set G).ncard : ℝ) < 2 * (((A : Set G) ∩ (H : Set G)).ncard : ℝ) := by linarith
    have hN : (H : Set G).ncard < 2 * ((A : Set G) ∩ (H : Set G)).ncard := by exact_mod_cast hR
    omega
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ negS).card)
  rcases Finset.mem_inter.mp ha₁ with ⟨ha₁S, ha₁neg⟩
  rcases Finset.mem_image.mp ha₁neg with ⟨a₂, ha₂S, ha₂eq⟩
  exact ⟨a₁, (Finset.mem_filter.mp ha₁S).1, a₂, (Finset.mem_filter.mp ha₂S).1,
    (Finset.mem_filter.mp ha₁S).2, (Finset.mem_filter.mp ha₂S).2, by rw [← ha₂eq, neg_add_cancel]⟩

/-- In any finite additive commutative group `G`, if a subset `A : Finset G` has density strictly
greater than `1 / 2` inside an `AddSubgroup` `H` of `G`, then `A` contains two elements `a₁, a₂`
with `a₁ + a₂ = 0`. -/
theorem exists_add_eq_zero_of_gt_half_subgroup {G : Type*} [AddCommGroup G] [Finite G]
    {A : Finset G} {H : AddSubgroup G}
    (hdens : ((H : Set G).ncard : ℝ) / 2 < (((A : Set G) ∩ (H : Set G)).ncard : ℝ)) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ + a₂ = 0 := by
  obtain ⟨a₁, ha₁A, a₂, ha₂A, _, _, hsum⟩ :=
    exists_add_eq_zero_mem_subgroup_of_gt_half (Set.toFinite (H : Set G)) hdens
  exact ⟨a₁, ha₁A, a₂, ha₂A, hsum⟩

/-- If a subset `S` of a finite additive abelian group `H` satisfies `|H| / 2 < |S|`, then `S`
contains two elements summing to `0`. -/
theorem exists_add_eq_zero_of_card_gt_half {H : Type*} [AddCommGroup H] [Fintype H]
    {S : Finset H} (hdens : (Fintype.card H : ℝ) / 2 < (S.card : ℝ)) :
    ∃ a₁ ∈ S, ∃ a₂ ∈ S, a₁ + a₂ = 0 := by
  refine exists_add_eq_zero_of_gt_half_subgroup (H := ⊤) ?_
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hdens

end ZeroSumFromDensity

end Papers.arxiv_1603_03068
