module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meiyun Liu, Jinchuan Hou, "Strong
   $3$-Commutativity Preserving Maps on Standard Operator Algebras", arXiv:1601.06336,
   https://arxiv.org/abs/1601.06336v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.FiniteRank
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Core Definitions: Iterated Commutators, Standard Operator Algebras, and Rank-One Idempotents

This module defines the foundational algebraic and operator-theoretic notions for the
formalization of Meiyun Liu and Jinchuan Hou, *"Strong $3$-Commutativity Preserving Maps on
Standard Operator Algebras"* (`arXiv:1601.06336v1`):

1. **Iterated `k`-commutators**: `kCommutator A B k` defines `[A, B]_k` recursively in any ring
   `R` by `[A, B]_0 = A` and `[A, B]_{k+1} = [A, B]_k * B - B * [A, B]_k`, together with low-order
   expansions (`k = 1, 2, 3`), linearity in the first slot, homogeneity in both slots, invariance
   under central shifts, and specialization to idempotents (`[A, P]_3 = [A, P]`) and square-zero
   elements (`[A, N]_3 = 0`).
2. **Strong `k`- and `3`-commutativity preservers**: `IsStrongKCommutativityPreserving` and
   `IsStrongThreeCommutativityPreserving` formalize self-maps `Φ : R → R` satisfying
   `[Φ A, Φ B]_k = [A, B]_k` for all `A, B : R`, and verify the sufficiency direction
   `Φ A = lam • A + algebraMap 𝕜 R (h A)` with `lam ^ 4 = 1` for `k = 3`.
3. **Square-zero elements**: `squareZeroSet R` denotes `{N : R | N ^ 2 = 0}`.
4. **Standard operator algebras**: `IsStandardOperatorAlgebra 𝒜` characterizes unital subalgebras
   `𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)` containing the two-sided ideal of continuous finite-rank
   endomorphisms (`ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 X`).
5. **Rank-one idempotents**: `IsRankOneIdempotent P` characterizes continuous rank-one
   idempotent operators `P = f.smulRight x` with `f x = 1`, proving idempotence, finite rank,
   non-vanishing, non-identity when `2 ≤ Module.rank 𝕜 X`, and equivalence with
   `IsIdempotentElem P ∧ Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) = 1` under
   `SeparatingDual 𝕜 X`.

## Main declarations

* `Papers.arxiv_1601_06336.kCommutator`,
  `Papers.arxiv_1601_06336.kCommutator_def`,
  `Papers.arxiv_1601_06336.kCommutator_zero`,
  `Papers.arxiv_1601_06336.kCommutator_succ`,
  `Papers.arxiv_1601_06336.kCommutator_one`,
  `Papers.arxiv_1601_06336.kCommutator_two`,
  `Papers.arxiv_1601_06336.kCommutator_three`,
  `Papers.arxiv_1601_06336.kCommutator_zero_left`,
  `Papers.arxiv_1601_06336.kCommutator_zero_right`,
  `Papers.arxiv_1601_06336.kCommutator_one_right`,
  `Papers.arxiv_1601_06336.kCommutator_add_left`,
  `Papers.arxiv_1601_06336.kCommutator_sub_left`,
  `Papers.arxiv_1601_06336.kCommutator_neg_left`,
  `Papers.arxiv_1601_06336.kCommutator_smul_left`,
  `Papers.arxiv_1601_06336.kCommutator_smul_right`,
  `Papers.arxiv_1601_06336.kCommutator_add_central_left`,
  `Papers.arxiv_1601_06336.kCommutator_add_central_right`,
  `Papers.arxiv_1601_06336.kCommutator_add_algebraMap_left`,
  `Papers.arxiv_1601_06336.kCommutator_add_algebraMap_right`,
  `Papers.arxiv_1601_06336.kCommutator_three_of_isIdempotentElem`,
  `Papers.arxiv_1601_06336.kCommutator_three_of_sq_eq_zero`.
* `Papers.arxiv_1601_06336.IsStrongKCommutativityPreserving`,
  `Papers.arxiv_1601_06336.isStrongKCommutativityPreserving_def`,
  `Papers.arxiv_1601_06336.isStrongKCommutativityPreserving_iff`,
  `Papers.arxiv_1601_06336.IsStrongThreeCommutativityPreserving`,
  `Papers.arxiv_1601_06336.isStrongThreeCommutativityPreserving_def`,
  `Papers.arxiv_1601_06336.isStrongThreeCommutativityPreserving_iff_kCommutator`,
  `Papers.arxiv_1601_06336.isStrongThreeCommutativityPreserving_of_smul_add_algebraMap`.
* `Papers.arxiv_1601_06336.squareZeroSet`,
  `Papers.arxiv_1601_06336.squareZeroSet_def`,
  `Papers.arxiv_1601_06336.mem_squareZeroSet_iff`.
* `Papers.arxiv_1601_06336.IsStandardOperatorAlgebra`,
  `Papers.arxiv_1601_06336.isStandardOperatorAlgebra_def`,
  `Papers.arxiv_1601_06336.isStandardOperatorAlgebra_iff`,
  `Papers.arxiv_1601_06336.IsStandardOperatorAlgebra.smulRight_mem`,
  `Papers.arxiv_1601_06336.isStandardOperatorAlgebra_iff_forall_smulRight`.
* `Papers.arxiv_1601_06336.IsRankOneIdempotent`,
  `Papers.arxiv_1601_06336.isRankOneIdempotent_def`,
  `Papers.arxiv_1601_06336.isRankOneIdempotent_iff`,
  `Papers.arxiv_1601_06336.IsRankOneIdempotent.isIdempotentElem`,
  `Papers.arxiv_1601_06336.IsRankOneIdempotent.hasFiniteRange`,
  `Papers.arxiv_1601_06336.IsRankOneIdempotent.ne_zero`,
  `Papers.arxiv_1601_06336.IsRankOneIdempotent.ne_one_of_two_le_rank`,
  `Papers.arxiv_1601_06336.isRankOneIdempotent_iff_isIdempotentElem_finrank_eq_one`.

## Source correspondence

* `main.tex` (`arXiv:1601.06336v1`):
  * Section 1 (iterated `k`-commutators and strong `k`-commutativity preservers) —
    `kCommutator`, `IsStrongKCommutativityPreserving`, `IsStrongThreeCommutativityPreserving`,
    `isStrongThreeCommutativityPreserving_of_smul_add_algebraMap`.
  * Section 1 (standard operator algebras) —
    `IsStandardOperatorAlgebra`, `IsStandardOperatorAlgebra.smulRight_mem`,
    `isStandardOperatorAlgebra_iff_forall_smulRight`.
  * Section 2 (rank-one operators, rank-one idempotents, and square-zero operators) —
    `squareZeroSet`, `IsRankOneIdempotent`, `IsRankOneIdempotent.isIdempotentElem`,
    `IsRankOneIdempotent.hasFiniteRange`, `IsRankOneIdempotent.ne_zero`,
    `IsRankOneIdempotent.ne_one_of_two_le_rank`,
    `isRankOneIdempotent_iff_isIdempotentElem_finrank_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_1601_06336

/-! ### 1. Iterated `k`-commutators -/

section KCommutator

/-- The iterated `k`-commutator `[A, B]_k` in a ring `R`, defined recursively by
`[A, B]_0 = A` and `[A, B]_{k+1} = [A, B]_k * B - B * [A, B]_k`. -/
def kCommutator {R : Type*} [Ring R] (A B : R) : ℕ → R
  | 0 => A
  | k + 1 => kCommutator A B k * B - B * kCommutator A B k

/-- Definitional unfolding of `kCommutator`. -/
theorem kCommutator_def {R : Type*} [Ring R] (A B : R) :
    kCommutator A B = fun
      | 0 => A
      | k + 1 => kCommutator A B k * B - B * kCommutator A B k := by
  funext k
  cases k <;> rfl

/-- The `0`-commutator `[A, B]_0` is `A`. -/
@[simp, grind =]
theorem kCommutator_zero {R : Type*} [Ring R] (A B : R) :
    kCommutator A B 0 = A := rfl

/-- Recursive step `[A, B]_{k+1} = [A, B]_k * B - B * [A, B]_k` for `kCommutator`. -/
@[simp, grind =]
theorem kCommutator_succ {R : Type*} [Ring R] (A B : R) (k : ℕ) :
    kCommutator A B (k + 1) = kCommutator A B k * B - B * kCommutator A B k := rfl

/-- Expansion of the `1`-commutator `[A, B]_1 = A * B - B * A`. -/
theorem kCommutator_one {R : Type*} [Ring R] (A B : R) :
    kCommutator A B 1 = A * B - B * A := rfl

/-- Expansion of the `2`-commutator `[A, B]_2 = A * B ^ 2 - 2 * B * A * B + B ^ 2 * A`. -/
theorem kCommutator_two {R : Type*} [Ring R] (A B : R) :
    kCommutator A B 2 = A * B ^ 2 - 2 * B * A * B + B ^ 2 * A := by
  simp only [kCommutator_succ, kCommutator_zero]
  noncomm_ring

/-- Expansion of the `3`-commutator
`[A, B]_3 = A * B ^ 3 - 3 * B * A * B ^ 2 + 3 * B ^ 2 * A * B - B ^ 3 * A`. -/
theorem kCommutator_three {R : Type*} [Ring R] (A B : R) :
    kCommutator A B 3 = A * B ^ 3 - 3 * B * A * B ^ 2 + 3 * B ^ 2 * A * B - B ^ 3 * A := by
  simp only [kCommutator_succ, kCommutator_zero]
  noncomm_ring

/-- Every `k`-commutator with `0` on the left vanishes. -/
@[simp]
theorem kCommutator_zero_left {R : Type*} [Ring R] (B : R) (k : ℕ) :
    kCommutator 0 B k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Every positive-order `k`-commutator with `0` on the right vanishes. -/
theorem kCommutator_zero_right {R : Type*} [Ring R] (A : R) {k : ℕ} (hk : k ≠ 0) :
    kCommutator A 0 k = 0 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ k => simp

/-- Every positive-order `k`-commutator with `1` on the right vanishes. -/
theorem kCommutator_one_right {R : Type*} [Ring R] (A : R) {k : ℕ} (hk : k ≠ 0) :
    kCommutator A 1 k = 0 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ k => simp

/-- Additivity of `kCommutator` in the first argument. -/
theorem kCommutator_add_left {R : Type*} [Ring R] (A₁ A₂ B : R) (k : ℕ) :
    kCommutator (A₁ + A₂) B k = kCommutator A₁ B k + kCommutator A₂ B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [kCommutator_succ, ih]
    noncomm_ring

/-- Subtractivity of `kCommutator` in the first argument. -/
theorem kCommutator_sub_left {R : Type*} [Ring R] (A₁ A₂ B : R) (k : ℕ) :
    kCommutator (A₁ - A₂) B k = kCommutator A₁ B k - kCommutator A₂ B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [kCommutator_succ, ih]
    noncomm_ring

/-- Negation in the first argument of `kCommutator`. -/
theorem kCommutator_neg_left {R : Type*} [Ring R] (A B : R) (k : ℕ) :
    kCommutator (-A) B k = -kCommutator A B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [kCommutator_succ, ih]
    noncomm_ring

/-- Scalar homogeneity of `kCommutator` in the first argument. -/
theorem kCommutator_smul_left {S R : Type*} [Semiring S] [Ring R] [Module S R]
    [SMulCommClass S R R] [IsScalarTower S R R] (c : S) (A B : R) (k : ℕ) :
    kCommutator (c • A) B k = c • kCommutator A B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [kCommutator_succ, ih, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Scalar homogeneity of `kCommutator` of degree `k` in the second argument. -/
theorem kCommutator_smul_right {S R : Type*} [Semiring S] [Ring R] [Module S R]
    [SMulCommClass S R R] [IsScalarTower S R R] (c : S) (A B : R) (k : ℕ) :
    kCommutator A (c • B) k = c ^ k • kCommutator A B k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [kCommutator_succ, ih, smul_mul_assoc, mul_smul_comm, smul_smul,
      (Commute.self_pow c k).eq, ← pow_succ, smul_sub]

/-- Adding a central element `Z` to the first argument leaves `[A, B]_k` unchanged for `k ≠ 0`. -/
theorem kCommutator_add_central_left {R : Type*} [Ring R] (A B : R)
    {Z : R} (hZ : Z ∈ Subring.center R) {k : ℕ} (hk : k ≠ 0) :
    kCommutator (A + Z) B k = kCommutator A B k := by
  rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
  clear hk
  have hZk : kCommutator Z B (m + 1) = 0 := by
    induction m with
    | zero => simp [Subring.mem_center_iff.mp hZ B]
    | succ m ih =>
      rw [kCommutator_succ, ih]
      simp
  rw [kCommutator_add_left, hZk, add_zero]

/-- Adding a central element `Z` to the second argument leaves `[A, B]_k` unchanged for all `k`. -/
theorem kCommutator_add_central_right {R : Type*} [Ring R] (A B : R)
    {Z : R} (hZ : Z ∈ Subring.center R) (k : ℕ) :
    kCommutator A (B + Z) k = kCommutator A B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [kCommutator_succ, ih, mul_add, add_mul]
    have hcomm : kCommutator A B k * Z = Z * kCommutator A B k :=
      Subring.mem_center_iff.mp hZ _
    rw [hcomm]
    abel

/-- Adding a scalar multiple `algebraMap 𝕜 R c` to the first argument leaves `[A, B]_k` unchanged
for `k ≠ 0`. -/
theorem kCommutator_add_algebraMap_left {𝕜 R : Type*} [CommSemiring 𝕜] [Ring R] [Algebra 𝕜 R]
    (A B : R) (c : 𝕜) {k : ℕ} (hk : k ≠ 0) :
    kCommutator (A + algebraMap 𝕜 R c) B k = kCommutator A B k :=
  kCommutator_add_central_left A B
    (Subring.mem_center_iff.mpr fun g ↦ (Algebra.commutes c g).symm) hk

/-- Adding a scalar multiple `algebraMap 𝕜 R c` to the second argument leaves `[A, B]_k` unchanged
for all `k`. -/
theorem kCommutator_add_algebraMap_right {𝕜 R : Type*} [CommSemiring 𝕜] [Ring R] [Algebra 𝕜 R]
    (A B : R) (c : 𝕜) (k : ℕ) :
    kCommutator A (B + algebraMap 𝕜 R c) k = kCommutator A B k :=
  kCommutator_add_central_right A B
    (Subring.mem_center_iff.mpr fun g ↦ (Algebra.commutes c g).symm) k

/-- For any idempotent `P` in a ring `R`, the `3`-commutator `[A, P]_3` collapses to
`A * P - P * A`. -/
theorem kCommutator_three_of_isIdempotentElem {R : Type*} [Ring R] (A : R)
    {P : R} (hP : IsIdempotentElem P) :
    kCommutator A P 3 = A * P - P * A := by
  have hP2 : P ^ 2 = P := by
    rw [sq, hP.eq]
  have hP3 : P ^ 3 = P := by
    rw [pow_succ, hP2, hP.eq]
  rw [kCommutator_three, hP2, hP3]
  noncomm_ring

/-- For any square-zero element `N` (`N ^ 2 = 0`), the `3`-commutator `[A, N]_3` vanishes. -/
theorem kCommutator_three_of_sq_eq_zero {R : Type*} [Ring R] (A : R)
    {N : R} (hN : N ^ 2 = 0) :
    kCommutator A N 3 = 0 := by
  have hN3 : N ^ 3 = 0 := by
    rw [pow_succ, hN, zero_mul]
  rw [kCommutator_three, hN, hN3]
  noncomm_ring

end KCommutator

/-! ### 2. Strong `k`- and `3`-commutativity preserving maps -/

section StrongCommutativityPreserving

/-- A self-map `Φ : R → R` on a ring `R` is strong `k`-commutativity preserving if
`[Φ A, Φ B]_k = [A, B]_k` for all `A, B : R`. -/
def IsStrongKCommutativityPreserving {R : Type*} [Ring R] (k : ℕ) (Φ : R → R) : Prop :=
  ∀ A B : R, kCommutator (Φ A) (Φ B) k = kCommutator A B k

/-- Definitional unfolding of `IsStrongKCommutativityPreserving`. -/
theorem isStrongKCommutativityPreserving_def {R : Type*} [Ring R] (k : ℕ) (Φ : R → R) :
    IsStrongKCommutativityPreserving k Φ =
      (∀ A B : R, kCommutator (Φ A) (Φ B) k = kCommutator A B k) := rfl

/-- Characterization of `IsStrongKCommutativityPreserving k Φ`. -/
@[simp, grind =]
theorem isStrongKCommutativityPreserving_iff {R : Type*} [Ring R] (k : ℕ) (Φ : R → R) :
    IsStrongKCommutativityPreserving k Φ ↔
      ∀ A B : R, kCommutator (Φ A) (Φ B) k = kCommutator A B k := Iff.rfl

/-- A self-map `Φ : R → R` on a ring `R` is strong `3`-commutativity preserving if
`[Φ A, Φ B]_3 = [A, B]_3` for all `A, B : R`. -/
def IsStrongThreeCommutativityPreserving {R : Type*} [Ring R] (Φ : R → R) : Prop :=
  IsStrongKCommutativityPreserving 3 Φ

/-- Definitional unfolding of `IsStrongThreeCommutativityPreserving`. -/
theorem isStrongThreeCommutativityPreserving_def {R : Type*} [Ring R] (Φ : R → R) :
    IsStrongThreeCommutativityPreserving Φ = IsStrongKCommutativityPreserving 3 Φ := rfl

/-- Characterization of `IsStrongThreeCommutativityPreserving Φ` via `kCommutator · · 3`. -/
@[simp, grind =]
theorem isStrongThreeCommutativityPreserving_iff_kCommutator {R : Type*} [Ring R] (Φ : R → R) :
    IsStrongThreeCommutativityPreserving Φ ↔
      ∀ A B : R, kCommutator (Φ A) (Φ B) 3 = kCommutator A B 3 := Iff.rfl

/-- Any map `Φ : R → R` on a `𝕜`-algebra of the form `Φ A = lam • A + algebraMap 𝕜 R (h A)`
with `lam ^ 4 = 1` is strong `3`-commutativity preserving. -/
theorem isStrongThreeCommutativityPreserving_of_smul_add_algebraMap
    {𝕜 R : Type*} [CommSemiring 𝕜] [Ring R] [Algebra 𝕜 R]
    {Φ : R → R} {lam : 𝕜} {h : R → 𝕜}
    (hlam : lam ^ 4 = 1) (hΦ : ∀ A : R, Φ A = lam • A + algebraMap 𝕜 R (h A)) :
    IsStrongThreeCommutativityPreserving Φ := by
  rw [isStrongThreeCommutativityPreserving_iff_kCommutator]
  intro A B
  rw [hΦ A, hΦ B,
    kCommutator_add_algebraMap_left _ _ _ (by decide),
    kCommutator_add_algebraMap_right _ _ _ 3,
    kCommutator_smul_left, kCommutator_smul_right,
    smul_smul, ← pow_succ', show 3 + 1 = 4 from rfl, hlam, one_smul]

end StrongCommutativityPreserving

/-! ### 3. Square-zero elements -/

section SquareZeroSet

/-- The set `{N : R | N ^ 2 = 0}` of square-zero elements in a monoid with zero `R`. -/
def squareZeroSet (R : Type*) [MonoidWithZero R] : Set R :=
  {N : R | N ^ 2 = 0}

/-- Definitional unfolding of `squareZeroSet`. -/
theorem squareZeroSet_def (R : Type*) [MonoidWithZero R] :
    squareZeroSet R = {N : R | N ^ 2 = 0} := rfl

/-- Membership in `squareZeroSet R` characterizes elements whose square is zero. -/
@[simp, grind =]
theorem mem_squareZeroSet_iff {R : Type*} [MonoidWithZero R] {N : R} :
    N ∈ squareZeroSet R ↔ N ^ 2 = 0 := Iff.rfl

/-- Zero belongs to `squareZeroSet R`. -/
theorem zero_mem_squareZeroSet (R : Type*) [MonoidWithZero R] :
    (0 : R) ∈ squareZeroSet R := by
  simp

end SquareZeroSet

/-! ### 4. Standard operator algebras -/

section StandardOperatorAlgebra

/-- A unital subalgebra `𝒜` of `X →L[𝕜] X` is a standard operator algebra if it contains the
two-sided ideal of continuous finite-rank endomorphisms on `X`. -/
def IsStandardOperatorAlgebra {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
    (𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)) : Prop :=
  (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 X : Set (X →L[𝕜] X)) ⊆
    (𝒜 : Set (X →L[𝕜] X))

/-- Definitional unfolding of `IsStandardOperatorAlgebra`. -/
theorem isStandardOperatorAlgebra_def {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
    (𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)) :
    IsStandardOperatorAlgebra 𝒜 =
      ((ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 X : Set (X →L[𝕜] X)) ⊆
        (𝒜 : Set (X →L[𝕜] X))) := rfl

/-- Characterization of `IsStandardOperatorAlgebra 𝒜` via inclusion of
`ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 X`. -/
@[simp, grind =]
theorem isStandardOperatorAlgebra_iff {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
    (𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)) :
    IsStandardOperatorAlgebra 𝒜 ↔
      (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 X : Set (X →L[𝕜] X)) ⊆
        (𝒜 : Set (X →L[𝕜] X)) := Iff.rfl

/-- Every continuous rank-one operator `f.smulRight x` belongs to any standard operator algebra
`𝒜`. -/
theorem IsStandardOperatorAlgebra.smulRight_mem {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (f : StrongDual 𝕜 X) (x : X) :
    f.smulRight x ∈ 𝒜 :=
  h𝒜 (ContinuousLinearMap.smulRight_mem_finiteRankTwoSidedIdeal f x)

/-- Over a complete nontrivially normed field and a Hausdorff topological vector space, a unital
subalgebra `𝒜` of `X →L[𝕜] X` is a standard operator algebra if and only if it contains every
continuous rank-one operator `f.smulRight x`. -/
theorem isStandardOperatorAlgebra_iff_forall_smulRight
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [T2Space X]
    (𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)) :
    IsStandardOperatorAlgebra 𝒜 ↔
      ∀ (f : StrongDual 𝕜 X) (x : X), f.smulRight x ∈ 𝒜 := by
  refine ⟨fun h𝒜 f x ↦ h𝒜.smulRight_mem f x, fun hsmul T hT ↦ ?_⟩
  obtain ⟨k, v, f, -, -, hsum⟩ :=
    ContinuousLinearMap.exists_eq_sum_smulRight_of_hasFiniteRange
      (ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff.mp hT)
  rw [SetLike.mem_coe, hsum]
  exact sum_mem fun i _ ↦ hsmul (f i) (v i)

/-- The full algebra `⊤` of continuous linear endomorphisms is a standard operator algebra. -/
theorem isStandardOperatorAlgebra_top {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] :
    IsStandardOperatorAlgebra (⊤ : Subalgebra 𝕜 (X →L[𝕜] X)) :=
  fun _ _ ↦ trivial

/-- On a nontrivial space with separating dual, every standard operator algebra is a prime
ring. -/
theorem IsStandardOperatorAlgebra.isPrimeRing {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X] [Nontrivial X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜) :
    IsPrimeRing 𝒜 :=
  𝒜.isPrimeRing_of_finiteRankTwoSidedIdeal_le h𝒜

/-- On a space with separating dual, every standard operator algebra is a central `𝕜`-algebra. -/
theorem IsStandardOperatorAlgebra.isCentral {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜) :
    Algebra.IsCentral 𝕜 𝒜 :=
  𝒜.isCentral_of_finiteRankTwoSidedIdeal_le h𝒜

end StandardOperatorAlgebra

/-! ### 5. Rank-one idempotents -/

section RankOneIdempotent

/-- A continuous linear endomorphism `P : X →L[𝕜] X` is a rank-one idempotent if it can be
written as `P = f.smulRight x` for some `f : StrongDual 𝕜 X` and `x : X` with `f x = 1`. -/
def IsRankOneIdempotent {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X]
    (P : X →L[𝕜] X) : Prop :=
  ∃ (f : StrongDual 𝕜 X) (x : X), f x = 1 ∧ (P : X →L[𝕜] X) = f.smulRight x

/-- Definitional unfolding of `IsRankOneIdempotent`. -/
theorem isRankOneIdempotent_def {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X]
    (P : X →L[𝕜] X) :
    IsRankOneIdempotent P =
      (∃ (f : StrongDual 𝕜 X) (x : X), f x = 1 ∧ (P : X →L[𝕜] X) = f.smulRight x) := rfl

/-- Characterization of `IsRankOneIdempotent P`. -/
@[simp, grind =]
theorem isRankOneIdempotent_iff {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X]
    (P : X →L[𝕜] X) :
    IsRankOneIdempotent P ↔
      ∃ (f : StrongDual 𝕜 X) (x : X), f x = 1 ∧ (P : X →L[𝕜] X) = f.smulRight x := Iff.rfl

/-- Every rank-one idempotent is an idempotent element of `X →L[𝕜] X`. -/
theorem IsRankOneIdempotent.isIdempotentElem {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X]
    {P : X →L[𝕜] X} (hP : IsRankOneIdempotent P) :
    IsIdempotentElem P := by
  obtain ⟨f, x, hfx, rfl⟩ := hP
  exact ContinuousLinearMap.isIdempotentElem_smulRight_of_apply_eq_one hfx

/-- Every rank-one idempotent has finite-dimensional range. -/
theorem IsRankOneIdempotent.hasFiniteRange {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X]
    {P : X →L[𝕜] X} (hP : IsRankOneIdempotent P) :
    (P : X →ₗ[𝕜] X).HasFiniteRange := by
  obtain ⟨f, x, -, rfl⟩ := hP
  exact ContinuousLinearMap.hasFiniteRange_smulRight f x

/-- Every rank-one idempotent is nonzero. -/
theorem IsRankOneIdempotent.ne_zero {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X]
    {P : X →L[𝕜] X} (hP : IsRankOneIdempotent P) :
    P ≠ 0 := by
  obtain ⟨f, x, hfx, rfl⟩ := hP
  intro h0
  have heval := congrArg (fun T : X →L[𝕜] X ↦ T x) h0
  simp only [ContinuousLinearMap.smulRight_apply, hfx, one_smul, zero_apply] at heval
  rw [heval, map_zero] at hfx
  exact zero_ne_one hfx

/-- On a space `X` of rank at least `2`, no rank-one idempotent equals the identity operator. -/
theorem IsRankOneIdempotent.ne_one_of_two_le_rank {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X]
    {P : X →L[𝕜] X} (hP : IsRankOneIdempotent P) (hrank : 2 ≤ Module.rank 𝕜 X) :
    P ≠ 1 := by
  obtain ⟨f, x, -, rfl⟩ := hP
  intro h1
  have hle : LinearMap.range ((f.smulRight x : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤
      Submodule.span 𝕜 {x} := by
    rintro _ ⟨y, rfl⟩
    exact Submodule.smul_mem _ (f y) (Submodule.subset_span rfl)
  have hrank_le : Module.rank 𝕜 (LinearMap.range ((f.smulRight x : X →L[𝕜] X) : X →ₗ[𝕜] X)) ≤ 1 :=
    (Submodule.rank_mono hle).trans ((rank_span_le _).trans (by simp))
  have hrange_top : LinearMap.range ((f.smulRight x : X →L[𝕜] X) : X →ₗ[𝕜] X) = ⊤ := by
    rw [h1, ContinuousLinearMap.toLinearMap_one, LinearMap.range_eq_top]
    exact Function.surjective_id
  rw [hrange_top, rank_top] at hrank_le
  have htwo : (2 : Cardinal) ≤ 1 := hrank.trans hrank_le
  norm_num at htwo

/-- Over a topological field with separating dual on `X`, a continuous linear endomorphism
`P : X →L[𝕜] X` is a rank-one idempotent if and only if it is idempotent and its range has
`Module.finrank` equal to `1`. -/
theorem isRankOneIdempotent_iff_isIdempotentElem_finrank_eq_one
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    (P : X →L[𝕜] X) :
    IsRankOneIdempotent P ↔
      IsIdempotentElem P ∧ Module.finrank 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) = 1 := by
  refine ⟨fun hP ↦ ⟨hP.isIdempotentElem, ?_⟩, fun ⟨hidem, hfin⟩ ↦ ?_⟩
  · obtain ⟨f, x, hfx, rfl⟩ := hP
    let R := LinearMap.range ((f.smulRight x : X →L[𝕜] X) : X →ₗ[𝕜] X)
    have hle : R ≤ Submodule.span 𝕜 {x} := by
      rintro _ ⟨y, rfl⟩
      exact Submodule.smul_mem _ (f y) (Submodule.subset_span rfl)
    have hfin_span : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({x} : Set X)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton x)
    have : FiniteDimensional 𝕜 R := Submodule.finiteDimensional_of_le hle
    have hle_one : Module.finrank 𝕜 R ≤ 1 :=
      (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, map_zero] at hfx
      exact zero_ne_one hfx
    have hx_mem : x ∈ R := ⟨x, by simp [hfx]⟩
    have : Nontrivial R := ⟨⟨⟨x, hx_mem⟩, 0, fun h ↦ hx_ne (congrArg Subtype.val h)⟩⟩
    have hpos : 0 < Module.finrank 𝕜 R := Module.finrank_pos
    exact Nat.le_antisymm hle_one hpos
  · let R := LinearMap.range (P : X →ₗ[𝕜] X)
    have hfinR : Module.finrank 𝕜 R = 1 := hfin
    have hpos : 0 < Module.finrank 𝕜 R := by rw [hfinR]; exact Nat.zero_lt_one
    have : FiniteDimensional 𝕜 R := Module.finite_of_finrank_pos hpos
    have : Nontrivial R := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v, hv⟩ := exists_ne (0 : R)
    let x : X := v.1
    have hx_ne : x ≠ 0 := fun h ↦ hv (Subtype.ext h)
    have hx_mem : x ∈ R := v.2
    have hPx : P x = x := by
      obtain ⟨y, hy⟩ := hx_mem
      have hid := congrArg (fun T : X →L[𝕜] X ↦ T y) hidem.eq
      change P (P y) = P y at hid
      change P x = x
      rw [← hy]
      exact hid
    have hspan_top : Submodule.span 𝕜 ({v} : Set R) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_singleton hv).trans hfin.symm)
    obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hx_ne
    refine ⟨g.comp P, x, ?_, ?_⟩
    · simp [hPx, hg]
    · ext z
      have hPz : (⟨P z, ⟨z, rfl⟩⟩ : R) ∈ Submodule.span 𝕜 ({v} : Set R) := by
        rw [hspan_top]
        trivial
      rw [Submodule.mem_span_singleton] at hPz
      obtain ⟨c, hc⟩ := hPz
      have hPz_eq : c • x = P z := congrArg Subtype.val hc
      simp [← hPz_eq, hg]

end RankOneIdempotent

end Papers.arxiv_1601_06336

end
