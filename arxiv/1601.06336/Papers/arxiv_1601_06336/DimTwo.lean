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

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_1601_06336.Idempotents

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases

/-!
# The Rank-Two Case: `2 × 2` Matrix Units and Claims 6.1–6.3 (Step 6)

This module proves Step 6 (Claims 6.1–6.3) of Meiyun Liu and Jinchuan Hou, *"Strong
$3$-Commutativity Preserving Maps on Standard Operator Algebras"* (`arXiv:1601.06336v1`),
covering standard operator algebras on spaces `X` of rank `2`:

1. **`2 × 2` matrix units (`matUnit`)**:
   Given a `Fin 2`-basis `b` of `X` and biorthogonal functionals `f : Fin 2 → StrongDual 𝕜 X`,
   `matUnit h𝒜 b f i j` defines the matrix unit `E_{ij} = (f j).smulRight (b i) : 𝒜`, together
   with coordinate decomposition and uniqueness lemmas.
2. **Off-diagonal matrix units (`claim_6_1`)**:
   Shows that the shared diagonal idempotent scalar `λ := idempScalar (E 0 0)` is nonzero and
   `Φ (a • E i j) = (λ ^ 3)⁻¹ • (a • E i j) + algebraMap 𝕜 𝒜 μ` for all `i ≠ j` and `a : 𝕜`.
3. **Fourth-root condition and diagonal matrix units (`claim_6_2`)**:
   Proves `λ ^ 4 = 1` and `Φ (a • E i i) = (λ * a) • E i i + algebraMap 𝕜 𝒜 μ` for all
   `i : Fin 2` and `a : 𝕜`.
4. **Global linear-plus-scalar representation (`claim_6_3`, `step_6`)**:
   Combines `claim_6_1`, `claim_6_2`, and `step_1` to deduce
   `Φ A = λ • A + algebraMap 𝕜 𝒜 (h A)` on `𝒜` (`claim_6_3`), and lifts this from an arbitrary
   basis and biorthogonal dual family to `Module.rank 𝕜 X = 2` (`step_6`).

## Main declarations

* `Papers.arxiv_1601_06336.matUnit`,
  `Papers.arxiv_1601_06336.matUnit_def`,
  `Papers.arxiv_1601_06336.coe_matUnit`,
  `Papers.arxiv_1601_06336.matUnit_apply`,
  `Papers.arxiv_1601_06336.matUnit_diag_idem`,
  `Papers.arxiv_1601_06336.matUnit_diag_ne_zero`,
  `Papers.arxiv_1601_06336.matUnit_diag_ne_one`.
* `Papers.arxiv_1601_06336.claim_6_1`,
  `Papers.arxiv_1601_06336.claim_6_2`,
  `Papers.arxiv_1601_06336.claim_6_3`,
  `Papers.arxiv_1601_06336.step_6`.

## Source correspondence

* `main.tex` (`arXiv:1601.06336v1`):
  * Step 6 setup and `2 × 2` matrix units (`main.tex:685-718`) — `matUnit`.
  * Claim 6.1 (`main.tex:722-772`) — `claim_6_1`.
  * Claim 6.2 (`main.tex:775-828`) — `claim_6_2`.
  * Claim 6.3 (`main.tex:831-851`) — `claim_6_3`.
  * Step 6 (`main.tex:680-683`) — `step_6`.
-/

public section

namespace Papers.arxiv_1601_06336

/-! ### 1. Matrix units in rank two -/

section MatrixUnits

/-- The `(i, j)` matrix unit `E_{ij} = (f j).smulRight (b i)` in a standard operator algebra `𝒜`
associated to a `Fin 2`-basis `b` of `X` and biorthogonal functionals `f`. -/
@[expose] noncomputable def matUnit {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X) (i j : Fin 2) : 𝒜 :=
  ⟨(f j).smulRight (b i), h𝒜.smulRight_mem (f j) (b i)⟩

/-- Definitional unfolding of `matUnit`. -/
theorem matUnit_def {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X) :
    matUnit h𝒜 b f =
      fun i j ↦ ⟨(f j).smulRight (b i), h𝒜.smulRight_mem (f j) (b i)⟩ := rfl

/-- Underlying continuous linear map of a `2 × 2` matrix unit `matUnit`. -/
@[simp, grind =]
theorem coe_matUnit {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X) (i j : Fin 2) :
    (matUnit h𝒜 b f i j : X →L[𝕜] X) = (f j).smulRight (b i) := rfl

/-- Pointwise evaluation of a `2 × 2` matrix unit `matUnit`. -/
theorem matUnit_apply {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X) (i j : Fin 2) (x : X) :
    (matUnit h𝒜 b f i j : X →L[𝕜] X) x = f j x • b i := rfl

private lemma basis_two_le_rank
    {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X] (b : Module.Basis (Fin 2) 𝕜 X) :
    2 ≤ Module.rank 𝕜 X := by
  have : Module.Finite 𝕜 X := Module.Finite.of_basis b
  have hfin : Module.finrank 𝕜 X = 2 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hr : Module.rank 𝕜 X = 2 := by
    rw [← Module.finrank_eq_rank 𝕜 X, hfin]
    norm_num
  exact hr.ge

private lemma matUnit_diag_rankOne
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X)
    (hbf : ∀ i j : Fin 2, f i (b j) = if i = j then 1 else 0) (i : Fin 2) :
    IsRankOneIdempotent (matUnit h𝒜 b f i i : X →L[𝕜] X) :=
  ⟨f i, b i, (hbf i i).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h),
    coe_matUnit h𝒜 b f i i⟩

/-- Diagonal `2 × 2` matrix units `matUnit h𝒜 b f i i` are idempotents. -/
theorem matUnit_diag_idem
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X)
    (hbf : ∀ i j : Fin 2, f i (b j) = if i = j then 1 else 0) (i : Fin 2) :
    IsIdempotentElem (matUnit h𝒜 b f i i) :=
  Subtype.ext (matUnit_diag_rankOne h𝒜 b f hbf i).isIdempotentElem.eq

/-- Diagonal `2 × 2` matrix units `matUnit h𝒜 b f i i` are nonzero. -/
theorem matUnit_diag_ne_zero
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X)
    (hbf : ∀ i j : Fin 2, f i (b j) = if i = j then 1 else 0) (i : Fin 2) :
    matUnit h𝒜 b f i i ≠ 0 :=
  fun h ↦ (matUnit_diag_rankOne h𝒜 b f hbf i).ne_zero (congrArg Subtype.val h)

/-- Diagonal `2 × 2` matrix units `matUnit h𝒜 b f i i` are not the identity operator. -/
theorem matUnit_diag_ne_one
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X)
    (hbf : ∀ i j : Fin 2, f i (b j) = if i = j then 1 else 0) (i : Fin 2) :
    matUnit h𝒜 b f i i ≠ 1 :=
  fun h ↦ (matUnit_diag_rankOne h𝒜 b f hbf i).ne_one_of_two_le_rank
    (basis_two_le_rank b) (congrArg Subtype.val h)

section Helpers

private lemma fin_two_eq_or_eq {i j : Fin 2} (hij : i ≠ j) (k : Fin 2) : k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma fin_two_sum_of_ne {M : Type*} [AddCommMonoid M]
    {i j : Fin 2} (hij : i ≠ j) (g : Fin 2 → M) : ∑ k : Fin 2, g k = g i + g j := by
  fin_cases i <;> fin_cases j <;> simp_all [add_comm]

private lemma strongDual_eq_basis_repr
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X)
    (hbf : ∀ i j : Fin 2, f i (b j) = if i = j then 1 else 0) (j : Fin 2) (x : X) :
    f j x = b.repr x j := by
  have hx : ∑ k : Fin 2, b.repr x k • b k = x := b.sum_repr x
  rw [← hx, Fin.sum_univ_two, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    hbf j 0, hbf j 1]
  fin_cases j <;> simp

section MatrixHelpers

variable {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [ContinuousSMul 𝕜 X]
  {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
  (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X)
  (hbf : ∀ i j : Fin 2, f i (b j) = if i = j then 1 else 0)
include hbf

private lemma matUnit_mul (i j k l : Fin 2) :
    matUnit h𝒜 b f i j * matUnit h𝒜 b f k l =
      if j = k then matUnit h𝒜 b f i l else 0 := by
  apply Subtype.ext; ext x
  rw [Subalgebra.coe_mul, mul_apply_eq_comp, matUnit_apply, matUnit_apply, map_smul, hbf j k]
  by_cases hjk : j = k <;> simp [hjk]

private lemma matUnit_sum_diag_of_ne {i j : Fin 2} (hij : i ≠ j) :
    matUnit h𝒜 b f i i + matUnit h𝒜 b f j j = 1 := by
  apply Subtype.ext; ext x
  change (matUnit h𝒜 b f i i : X →L[𝕜] X) x + (matUnit h𝒜 b f j j : X →L[𝕜] X) x = x
  rw [matUnit_apply, matUnit_apply,
    strongDual_eq_basis_repr b f hbf i x, strongDual_eq_basis_repr b f hbf j x,
    ← fin_two_sum_of_ne hij (fun k ↦ b.repr x k • b k)]
  exact b.sum_repr x

private lemma eq_sum_matUnit_of_ne {i j : Fin 2} (hij : i ≠ j) (A : 𝒜) :
    A = f i ((A : X →L[𝕜] X) (b i)) • matUnit h𝒜 b f i i +
      f i ((A : X →L[𝕜] X) (b j)) • matUnit h𝒜 b f i j +
      f j ((A : X →L[𝕜] X) (b i)) • matUnit h𝒜 b f j i +
      f j ((A : X →L[𝕜] X) (b j)) • matUnit h𝒜 b f j j := by
  apply Subtype.ext; apply ContinuousLinearMap.coe_injective; apply b.ext; intro k
  have hii : f i (b i) = 1 := by simp [hbf]
  have hij0 : f i (b j) = 0 := by simp [hbf, hij]
  have hji0 : f j (b i) = 0 := by simp [hbf, hij.symm]
  have hjj : f j (b j) = 1 := by simp [hbf]
  rcases fin_two_eq_or_eq hij k with hk | hk
  · rw [hk]
    simp only [ContinuousLinearMap.coe_coe, Subalgebra.coe_add, Subalgebra.coe_smul,
      add_apply, smul_apply, matUnit_apply, hii, hji0, one_smul, zero_smul, smul_zero,
      add_zero, strongDual_eq_basis_repr b f hbf]
    rw [← fin_two_sum_of_ne hij (fun m ↦ b.repr ((A : X →L[𝕜] X) (b i)) m • b m)]
    exact (b.sum_repr ((A : X →L[𝕜] X) (b i))).symm
  · rw [hk]
    simp only [ContinuousLinearMap.coe_coe, Subalgebra.coe_add, Subalgebra.coe_smul,
      add_apply, smul_apply, matUnit_apply, hij0, hjj, one_smul, zero_smul, smul_zero,
      zero_add, add_zero, strongDual_eq_basis_repr b f hbf]
    rw [← fin_two_sum_of_ne hij (fun m ↦ b.repr ((A : X →L[𝕜] X) (b j)) m • b m)]
    exact (b.sum_repr ((A : X →L[𝕜] X) (b j))).symm

private lemma matUnit_linComb_eq_iff_of_ne {i j : Fin 2} (hij : i ≠ j)
    {a₀₀ a₀₁ a₁₀ a₁₁ c₀₀ c₀₁ c₁₀ c₁₁ : 𝕜} :
    a₀₀ • matUnit h𝒜 b f i i + a₀₁ • matUnit h𝒜 b f i j +
        a₁₀ • matUnit h𝒜 b f j i + a₁₁ • matUnit h𝒜 b f j j =
      c₀₀ • matUnit h𝒜 b f i i + c₀₁ • matUnit h𝒜 b f i j +
        c₁₀ • matUnit h𝒜 b f j i + c₁₁ • matUnit h𝒜 b f j j ↔
      a₀₀ = c₀₀ ∧ a₀₁ = c₀₁ ∧ a₁₀ = c₁₀ ∧ a₁₁ = c₁₁ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ by rw [h1, h2, h3, h4]⟩
  have hcoord : ∀ s₀₀ s₀₁ s₁₀ s₁₁ : 𝕜,
      let S : 𝒜 := s₀₀ • matUnit h𝒜 b f i i + s₀₁ • matUnit h𝒜 b f i j +
        s₁₀ • matUnit h𝒜 b f j i + s₁₁ • matUnit h𝒜 b f j j
      f i ((S : X →L[𝕜] X) (b i)) = s₀₀ ∧ f i ((S : X →L[𝕜] X) (b j)) = s₀₁ ∧
        f j ((S : X →L[𝕜] X) (b i)) = s₁₀ ∧ f j ((S : X →L[𝕜] X) (b j)) = s₁₁ := by
    intro s₀₀ s₀₁ s₁₀ s₁₁ S
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [S, hbf, hij, hij.symm, map_add, map_smul, smul_eq_mul]
  have ha := hcoord a₀₀ a₀₁ a₁₀ a₁₁
  have hc := hcoord c₀₀ c₀₁ c₁₀ c₁₁
  exact ⟨ha.1.symm.trans (heq ▸ hc.1), ha.2.1.symm.trans (heq ▸ hc.2.1),
    ha.2.2.1.symm.trans (heq ▸ hc.2.2.1), ha.2.2.2.symm.trans (heq ▸ hc.2.2.2)⟩

private lemma matUnit_linComb_mul_of_ne {i j : Fin 2} (hij : i ≠ j)
    (a₀₀ a₀₁ a₁₀ a₁₁ c₀₀ c₀₁ c₁₀ c₁₁ : 𝕜) :
    (a₀₀ • matUnit h𝒜 b f i i + a₀₁ • matUnit h𝒜 b f i j +
        a₁₀ • matUnit h𝒜 b f j i + a₁₁ • matUnit h𝒜 b f j j) *
      (c₀₀ • matUnit h𝒜 b f i i + c₀₁ • matUnit h𝒜 b f i j +
        c₁₀ • matUnit h𝒜 b f j i + c₁₁ • matUnit h𝒜 b f j j) =
    (a₀₀ * c₀₀ + a₀₁ * c₁₀) • matUnit h𝒜 b f i i +
      (a₀₀ * c₀₁ + a₀₁ * c₁₁) • matUnit h𝒜 b f i j +
      (a₁₀ * c₀₀ + a₁₁ * c₁₀) • matUnit h𝒜 b f j i +
      (a₁₀ * c₀₁ + a₁₁ * c₁₁) • matUnit h𝒜 b f j j := by
  apply Subtype.ext; apply ContinuousLinearMap.coe_injective; apply b.ext; intro k
  have hii : f i (b i) = 1 := by simp [hbf]
  have hij0 : f i (b j) = 0 := by simp [hbf, hij]
  have hji0 : f j (b i) = 0 := by simp [hbf, hij.symm]
  have hjj : f j (b j) = 1 := by simp [hbf]
  rcases fin_two_eq_or_eq hij k with rfl | rfl
  · simp only [ContinuousLinearMap.coe_coe, Subalgebra.coe_mul, mul_apply_eq_comp,
      Subalgebra.coe_add, Subalgebra.coe_smul, add_apply, smul_apply, matUnit_apply, hii, hij0,
      hji0, hjj, one_smul, zero_smul, smul_zero, map_add, map_smul, add_zero, smul_add,
      smul_smul, add_smul]
    rw [mul_comm c₀₀ a₀₀, mul_comm c₀₀ a₁₀, mul_comm c₁₀ a₀₁, mul_comm c₁₀ a₁₁]; abel
  · simp only [ContinuousLinearMap.coe_coe, Subalgebra.coe_mul, mul_apply_eq_comp,
      Subalgebra.coe_add, Subalgebra.coe_smul, add_apply, smul_apply, matUnit_apply, hii, hij0,
      hji0, hjj, one_smul, zero_smul, smul_zero, map_add, map_smul, zero_add, add_zero, smul_add,
      smul_smul, add_smul]
    rw [mul_comm c₀₁ a₀₀, mul_comm c₀₁ a₁₀, mul_comm c₁₁ a₀₁, mul_comm c₁₁ a₁₁]; abel

private lemma matUnit_linComb_kCommutator_one_of_ne {i j : Fin 2} (hij : i ≠ j)
    (a₀₀ a₀₁ a₁₀ a₁₁ c₀₀ c₀₁ c₁₀ c₁₁ : 𝕜) :
    kCommutator
      (a₀₀ • matUnit h𝒜 b f i i + a₀₁ • matUnit h𝒜 b f i j +
        a₁₀ • matUnit h𝒜 b f j i + a₁₁ • matUnit h𝒜 b f j j)
      (c₀₀ • matUnit h𝒜 b f i i + c₀₁ • matUnit h𝒜 b f i j +
        c₁₀ • matUnit h𝒜 b f j i + c₁₁ • matUnit h𝒜 b f j j) 1 =
    (a₀₀ * c₀₀ + a₀₁ * c₁₀ - (c₀₀ * a₀₀ + c₀₁ * a₁₀)) • matUnit h𝒜 b f i i +
      (a₀₀ * c₀₁ + a₀₁ * c₁₁ - (c₀₀ * a₀₁ + c₀₁ * a₁₁)) • matUnit h𝒜 b f i j +
      (a₁₀ * c₀₀ + a₁₁ * c₁₀ - (c₁₀ * a₀₀ + c₁₁ * a₁₀)) • matUnit h𝒜 b f j i +
      (a₁₀ * c₀₁ + a₁₁ * c₁₁ - (c₁₀ * a₀₁ + c₁₁ * a₁₁)) • matUnit h𝒜 b f j j := by
  rw [kCommutator_one, matUnit_linComb_mul_of_ne h𝒜 b f hbf hij,
    matUnit_linComb_mul_of_ne h𝒜 b f hbf hij]
  simp only [sub_smul]; abel

private lemma sq_zero_tri_diag_eq_zero_of_ne {i j : Fin 2} (hij : i ≠ j)
    {r₀₀ r₀₁ r₁₀ r₁₁ : 𝕜}
    (hsq : (r₀₀ • matUnit h𝒜 b f i i + r₀₁ • matUnit h𝒜 b f i j +
      r₁₀ • matUnit h𝒜 b f j i + r₁₁ • matUnit h𝒜 b f j j) ^ 2 = 0)
    (hr₁₀ : r₁₀ = 0) : r₀₀ = 0 ∧ r₁₁ = 0 := by
  rw [sq, matUnit_linComb_mul_of_ne h𝒜 b f hbf hij] at hsq
  have h0 : (0 : 𝒜) = (0 : 𝕜) • matUnit h𝒜 b f i i + (0 : 𝕜) • matUnit h𝒜 b f i j +
      (0 : 𝕜) • matUnit h𝒜 b f j i + (0 : 𝕜) • matUnit h𝒜 b f j j := by simp
  rw [h0, matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf hij] at hsq
  exact ⟨mul_self_eq_zero.mp (by simpa [hr₁₀] using hsq.1),
    mul_self_eq_zero.mp (by simpa [hr₁₀] using hsq.2.2.2)⟩

private lemma kCommutator_three_diag_of_ne {i j : Fin 2} (hij : i ≠ j) (s₀₀ s₀₁ s₁₀ s₁₁ : 𝕜) :
    kCommutator (s₀₀ • matUnit h𝒜 b f i i + s₀₁ • matUnit h𝒜 b f i j +
        s₁₀ • matUnit h𝒜 b f j i + s₁₁ • matUnit h𝒜 b f j j) (matUnit h𝒜 b f i i) 3 =
      (0 : 𝕜) • matUnit h𝒜 b f i i + (-s₀₁) • matUnit h𝒜 b f i j +
        s₁₀ • matUnit h𝒜 b f j i + (0 : 𝕜) • matUnit h𝒜 b f j j := by
  rw [kCommutator_three_of_isIdempotentElem _ (matUnit_diag_idem h𝒜 b f hbf i), ← kCommutator_one]
  have hEi : matUnit h𝒜 b f i i = (1 : 𝕜) • matUnit h𝒜 b f i i + (0 : 𝕜) • matUnit h𝒜 b f i j +
      (0 : 𝕜) • matUnit h𝒜 b f j i + (0 : 𝕜) • matUnit h𝒜 b f j j := by simp
  have h1 : kCommutator (s₀₀ • matUnit h𝒜 b f i i + s₀₁ • matUnit h𝒜 b f i j +
        s₁₀ • matUnit h𝒜 b f j i + s₁₁ • matUnit h𝒜 b f j j)
      ((1 : 𝕜) • matUnit h𝒜 b f i i + (0 : 𝕜) • matUnit h𝒜 b f i j +
        (0 : 𝕜) • matUnit h𝒜 b f j i + (0 : 𝕜) • matUnit h𝒜 b f j j) 1 =
      (0 : 𝕜) • matUnit h𝒜 b f i i + (-s₀₁) • matUnit h𝒜 b f i j +
        s₁₀ • matUnit h𝒜 b f j i + (0 : 𝕜) • matUnit h𝒜 b f j j := by
    rw [matUnit_linComb_kCommutator_one_of_ne h𝒜 b f hbf hij,
      matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf hij]
    refine ⟨by ring, by ring, by ring, by ring⟩
  rwa [← hEi] at h1

private lemma kCommutator_add_smul_diag_three {i j : Fin 2} (hij : i ≠ j) {lam mu_i : 𝕜}
    {T P : 𝒜} (hP : P = lam • matUnit h𝒜 b f i i + algebraMap 𝕜 𝒜 mu_i) :
    kCommutator T P 3 =
      (0 : 𝕜) • matUnit h𝒜 b f i i +
        (-(lam ^ 3 * f i ((T : X →L[𝕜] X) (b j)))) • matUnit h𝒜 b f i j +
        (lam ^ 3 * f j ((T : X →L[𝕜] X) (b i))) • matUnit h𝒜 b f j i +
        (0 : 𝕜) • matUnit h𝒜 b f j j := by
  rw [hP, kCommutator_add_algebraMap_right, kCommutator_smul_right]
  nth_rw 1 [eq_sum_matUnit_of_ne h𝒜 b f hbf hij T]
  rw [kCommutator_three_diag_of_ne h𝒜 b f hbf hij]
  simp only [smul_add, smul_smul, mul_zero, mul_neg]

end MatrixHelpers

private lemma matUnit_diag_phi
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X)
    (hbf : ∀ i j : Fin 2, f i (b j) = if i = j then 1 else 0) :
    let lam : 𝕜 := idempScalar h𝒜 hsurj hΦ (matUnit_diag_idem h𝒜 b f hbf 0)
      (matUnit_diag_ne_zero h𝒜 b f hbf 0) (matUnit_diag_ne_one h𝒜 b f hbf 0)
    ∀ i : Fin 2, ∃ mu : 𝕜,
      Φ (matUnit h𝒜 b f i i) = lam • matUnit h𝒜 b f i i + algebraMap 𝕜 𝒜 mu := by
  intro lam i
  have hrank : 2 ≤ Module.rank 𝕜 X := basis_two_le_rank b
  have hN : ∀ k : Fin 2, idempNil h𝒜 hsurj hΦ (matUnit_diag_idem h𝒜 b f hbf k)
      (matUnit_diag_ne_zero h𝒜 b f hbf k) (matUnit_diag_ne_one h𝒜 b f hbf k) = 0 :=
    fun k ↦ step_4_rankOne hrank h𝒜 hsurj hΦ (matUnit_diag_rankOne h𝒜 b f hbf k)
  have h01 : matUnit h𝒜 b f 0 0 * matUnit h𝒜 b f 1 1 = 0 := by
    rw [matUnit_mul h𝒜 b f hbf]; simp
  have h10 : matUnit h𝒜 b f 1 1 * matUnit h𝒜 b f 0 0 = 0 := by
    rw [matUnit_mul h𝒜 b f hbf]; simp
  have hlam_eq : lam = idempScalar h𝒜 hsurj hΦ (matUnit_diag_idem h𝒜 b f hbf 1)
      (matUnit_diag_ne_zero h𝒜 b f hbf 1) (matUnit_diag_ne_one h𝒜 b f hbf 1) :=
    step_4_ortho hrank h𝒜 hsurj hΦ
      (matUnit_diag_rankOne h𝒜 b f hbf 0) (matUnit_diag_rankOne h𝒜 b f hbf 1) h01 h10
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · refine ⟨idempShift h𝒜 hsurj hΦ (matUnit_diag_idem h𝒜 b f hbf 0)
      (matUnit_diag_ne_zero h𝒜 b f hbf 0) (matUnit_diag_ne_one h𝒜 b f hbf 0), ?_⟩
    have h := idemp_eq h𝒜 hsurj hΦ (matUnit_diag_idem h𝒜 b f hbf 0)
      (matUnit_diag_ne_zero h𝒜 b f hbf 0) (matUnit_diag_ne_one h𝒜 b f hbf 0)
    rwa [hN 0, add_zero] at h
  · refine ⟨idempShift h𝒜 hsurj hΦ (matUnit_diag_idem h𝒜 b f hbf 1)
      (matUnit_diag_ne_zero h𝒜 b f hbf 1) (matUnit_diag_ne_one h𝒜 b f hbf 1), ?_⟩
    have h := idemp_eq h𝒜 hsurj hΦ (matUnit_diag_idem h𝒜 b f hbf 1)
      (matUnit_diag_ne_zero h𝒜 b f hbf 1) (matUnit_diag_ne_one h𝒜 b f hbf 1)
    rwa [hN 1, add_zero, ← hlam_eq] at h

end Helpers

end MatrixUnits

/-! ### 2. Claims 6.1–6.3 and Step 6 -/

section StepSix

/-- **Claim 6.1**: For a `2 × 2` matrix unit system `E = matUnit h𝒜 b f`, the shared diagonal
idempotent scalar `lam := idempScalar (E 0 0)` is nonzero and for every `i ≠ j : Fin 2` and
`a : 𝕜`, there exists `mu : 𝕜` with
`Φ (a • E i j) = (lam ^ 3)⁻¹ • (a • E i j) + algebraMap 𝕜 𝒜 mu`. -/
theorem claim_6_1
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X)
    (hbf : ∀ i j : Fin 2, f i (b j) = if i = j then 1 else 0) :
    let lam : 𝕜 := idempScalar h𝒜 hsurj hΦ (matUnit_diag_idem h𝒜 b f hbf 0)
      (matUnit_diag_ne_zero h𝒜 b f hbf 0) (matUnit_diag_ne_one h𝒜 b f hbf 0)
    lam ≠ 0 ∧ ∀ {i j : Fin 2}, i ≠ j → ∀ a : 𝕜,
      ∃ mu : 𝕜, Φ (a • matUnit h𝒜 b f i j) =
        (lam ^ 3)⁻¹ • (a • matUnit h𝒜 b f i j) + algebraMap 𝕜 𝒜 mu := by
  intro lam
  let E := matUnit h𝒜 b f
  have hPhiDiag := matUnit_diag_phi h𝒜 hsurj hΦ b f hbf
  have hcomm_off : ∀ {i j : Fin 2} (_ : i ≠ j) (a : 𝕜),
      kCommutator (a • E i j) (E i i) 3 =
        (0 : 𝕜) • E i i + (-a) • E i j + (0 : 𝕜) • E j i + (0 : 𝕜) • E j j :=
    fun {i j} hij a ↦ by
      have h1 := kCommutator_three_diag_of_ne h𝒜 b f hbf hij 0 a 0 0
      rwa [show (0 : 𝕜) • E i i + a • E i j + (0 : 𝕜) • E j i + (0 : 𝕜) • E j j =
        a • E i j by simp] at h1
  have hlam_ne : lam ≠ 0 := by
    obtain ⟨mu₀, hPhiE0⟩ := hPhiDiag 0
    have h01_ne : (0 : Fin 2) ≠ 1 := by decide
    have hcomm := hΦ (E 0 1) (E 0 0)
    have hlhs := hcomm_off h01_ne 1
    rw [one_smul] at hlhs
    have hrhs := kCommutator_add_smul_diag_three h𝒜 b f hbf h01_ne hPhiE0 (T := Φ (E 0 1))
    rw [hlhs, hrhs, matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf h01_ne] at hcomm
    have hprod : lam ^ 3 * f 0 ((Φ (E 0 1) : X →L[𝕜] X) (b 1)) = 1 := neg_inj.mp hcomm.2.1
    intro h0; rw [h0, zero_pow (by decide), zero_mul] at hprod; exact zero_ne_one hprod
  refine ⟨hlam_ne, fun {i j} hij a ↦ ?_⟩
  have hlam3_ne : lam ^ 3 ≠ 0 := pow_ne_zero 3 hlam_ne
  obtain ⟨mu_i, hPhiEi⟩ := hPhiDiag i
  have h_sq_zero : (a • E i j) ^ 2 = 0 := by
    rw [sq, smul_mul_assoc, mul_smul_comm, matUnit_mul h𝒜 b f hbf,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij), smul_zero, smul_zero]
  obtain ⟨mu, N, hN, hPhi_eq⟩ := (step_2_squareZero h𝒜 hsurj hΦ (a • E i j)).mpr
    ⟨0, a • E i j, mem_squareZeroSet_iff.mpr h_sq_zero, by simp⟩
  let r₀₀ := f i ((N : X →L[𝕜] X) (b i)); let r₀₁ := f i ((N : X →L[𝕜] X) (b j))
  let r₁₀ := f j ((N : X →L[𝕜] X) (b i)); let r₁₁ := f j ((N : X →L[𝕜] X) (b j))
  have hN_decomp : N = r₀₀ • E i i + r₀₁ • E i j + r₁₀ • E j i + r₁₁ • E j j :=
    eq_sum_matUnit_of_ne h𝒜 b f hbf hij N
  have hmu_decomp : algebraMap 𝕜 𝒜 mu =
      mu • E i i + (0 : 𝕜) • E i j + (0 : 𝕜) • E j i + mu • E j j := by
    rw [Algebra.algebraMap_eq_smul_one, ← matUnit_sum_diag_of_ne h𝒜 b f hbf hij, smul_add]
    simp only [zero_smul, add_zero]; abel
  let s₀₀ := f i ((Φ (a • E i j) : X →L[𝕜] X) (b i))
  let s₀₁ := f i ((Φ (a • E i j) : X →L[𝕜] X) (b j))
  let s₁₀ := f j ((Φ (a • E i j) : X →L[𝕜] X) (b i))
  let s₁₁ := f j ((Φ (a • E i j) : X →L[𝕜] X) (b j))
  have hS_decomp : Φ (a • E i j) =
      s₀₀ • E i i + s₀₁ • E i j + s₁₀ • E j i + s₁₁ • E j j :=
    eq_sum_matUnit_of_ne h𝒜 b f hbf hij (Φ (a • E i j))
  have hcoord : s₀₀ = mu + r₀₀ ∧ s₀₁ = r₀₁ ∧ s₁₀ = r₁₀ ∧ s₁₁ = mu + r₁₁ := by
    have heq : s₀₀ • E i i + s₀₁ • E i j + s₁₀ • E j i + s₁₁ • E j j =
        (mu + r₀₀) • E i i + r₀₁ • E i j + r₁₀ • E j i + (mu + r₁₁) • E j j := by
      rw [← hS_decomp, hPhi_eq, hmu_decomp, hN_decomp]
      simp only [zero_smul, add_zero, add_smul]; abel
    exact (matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf hij).mp heq
  have hcomm := hΦ (a • E i j) (E i i)
  have hrhs := kCommutator_add_smul_diag_three h𝒜 b f hbf hij hPhiEi (T := Φ (a • E i j))
  rw [hcomm_off hij a, hrhs, matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf hij] at hcomm
  have hs₁₀ : s₁₀ = 0 := (mul_eq_zero.mp hcomm.2.2.1).resolve_left hlam3_ne
  have hs₀₁ : s₀₁ = (lam ^ 3)⁻¹ * a :=
    (eq_inv_mul_iff_mul_eq₀ hlam3_ne).mpr (neg_inj.mp hcomm.2.1)
  have hdiag0 := sq_zero_tri_diag_eq_zero_of_ne h𝒜 b f hbf hij
    (hN_decomp ▸ mem_squareZeroSet_iff.mp hN) (hcoord.2.2.1.symm.trans hs₁₀)
  refine ⟨mu, ?_⟩
  rw [hS_decomp, hcoord.1, hcoord.2.2.2, hdiag0.1, hdiag0.2, hs₁₀, hs₀₁, add_zero, zero_smul,
    add_zero, hmu_decomp]
  simp only [zero_smul, add_zero, smul_smul]; dsimp only [E]; abel

/-- **Claim 6.2**: For a `2 × 2` matrix unit system `E = matUnit h𝒜 b f`, the shared diagonal
idempotent scalar `lam := idempScalar (E 0 0)` satisfies `lam ^ 4 = 1`, and for every
`i : Fin 2` and `a : 𝕜`, there exists `mu : 𝕜` with
`Φ (a • E i i) = (lam * a) • E i i + algebraMap 𝕜 𝒜 mu`. -/
theorem claim_6_2
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X)
    (hbf : ∀ i j : Fin 2, f i (b j) = if i = j then 1 else 0) :
    let lam : 𝕜 := idempScalar h𝒜 hsurj hΦ (matUnit_diag_idem h𝒜 b f hbf 0)
      (matUnit_diag_ne_zero h𝒜 b f hbf 0) (matUnit_diag_ne_one h𝒜 b f hbf 0)
    lam ^ 4 = 1 ∧ ∀ (i : Fin 2) (a : 𝕜),
      ∃ mu : 𝕜, Φ (a • matUnit h𝒜 b f i i) =
        (lam * a) • matUnit h𝒜 b f i i + algebraMap 𝕜 𝒜 mu := by
  intro lam
  let E := matUnit h𝒜 b f
  obtain ⟨hlam_ne, h61⟩ := claim_6_1 h𝒜 hsurj hΦ b f hbf
  have hlam3_ne : lam ^ 3 ≠ 0 := pow_ne_zero 3 hlam_ne
  have hPhiDiag := matUnit_diag_phi h𝒜 hsurj hΦ b f hbf
  have hmul := matUnit_mul h𝒜 b f hbf
  have hlam4 : lam ^ 4 = 1 := by
    have h01_ne : (0 : Fin 2) ≠ 1 := by decide
    obtain ⟨mu₀, hPhiE0⟩ := hPhiDiag 0
    obtain ⟨mu₁₀, hPhi10⟩ := h61 h01_ne.symm 1
    obtain ⟨mu₀₁, hPhi01⟩ := h61 h01_ne 1
    rw [one_smul] at hPhi10 hPhi01
    obtain ⟨c₀, hc₀⟩ := step_1 h𝒜 hsurj hΦ (E 0 0) (E 0 1)
    let c : 𝕜 := (lam ^ 3)⁻¹
    have hB_idem : IsIdempotentElem (E 0 0 + E 0 1) := by
      change (E 0 0 + E 0 1) * (E 0 0 + E 0 1) = E 0 0 + E 0 1
      dsimp only [E]; simp [add_mul, mul_add, hmul]
    have hlhs : kCommutator (E 1 0) (E 0 0 + E 0 1) 3 =
        (-1 : 𝕜) • E 0 0 + (0 : 𝕜) • E 0 1 + (1 : 𝕜) • E 1 0 + (1 : 𝕜) • E 1 1 := by
      have h1 : kCommutator ((0 : 𝕜) • E 0 0 + (0 : 𝕜) • E 0 1 +
            (1 : 𝕜) • E 1 0 + (0 : 𝕜) • E 1 1)
          ((1 : 𝕜) • E 0 0 + (1 : 𝕜) • E 0 1 +
            (0 : 𝕜) • E 1 0 + (0 : 𝕜) • E 1 1) 1 =
          (-1 : 𝕜) • E 0 0 + (0 : 𝕜) • E 0 1 + (1 : 𝕜) • E 1 0 + (1 : 𝕜) • E 1 1 := by
        rw [matUnit_linComb_kCommutator_one_of_ne h𝒜 b f hbf h01_ne,
          matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf h01_ne]
        refine ⟨by ring, by ring, by ring, by ring⟩
      rw [show (0 : 𝕜) • E 0 0 + (0 : 𝕜) • E 0 1 + (1 : 𝕜) • E 1 0 + (0 : 𝕜) • E 1 1 =
          E 1 0 by simp, show (1 : 𝕜) • E 0 0 + (1 : 𝕜) • E 0 1 + (0 : 𝕜) • E 1 0 +
          (0 : 𝕜) • E 1 1 = E 0 0 + E 0 1 by simp] at h1
      rwa [kCommutator_three_of_isIdempotentElem _ hB_idem]
    have hPhi_B : Φ (E 0 0 + E 0 1) =
        lam • E 0 0 + c • E 0 1 + algebraMap 𝕜 𝒜 (mu₀ + mu₀₁ + c₀) := by
      rw [hc₀, hPhiE0, hPhi01]; simp only [map_add, c]; abel
    have hcomm := hΦ (E 1 0) (E 0 0 + E 0 1)
    have hrhs_simp : kCommutator (Φ (E 1 0)) (Φ (E 0 0 + E 0 1)) 3 =
        kCommutator (c • E 1 0) (lam • E 0 0 + c • E 0 1) 3 := by
      rw [hPhi10, hPhi_B, kCommutator_add_algebraMap_left _ _ _ (by decide),
        kCommutator_add_algebraMap_right]
    have hcomm_upper : ∀ a' b' d' e' : 𝕜,
        kCommutator (a' • E 0 0 + b' • E 0 1 + d' • E 1 0 + e' • E 1 1)
          (lam • E 0 0 + c • E 0 1) 1 =
        (-(c * d')) • E 0 0 + (c * (a' - e') - lam * b') • E 0 1 +
          (lam * d') • E 1 0 + (c * d') • E 1 1 := fun a' b' d' e' ↦ by
      rw [show lam • E 0 0 + c • E 0 1 = lam • E 0 0 + c • E 0 1 +
          (0 : 𝕜) • E 1 0 + (0 : 𝕜) • E 1 1 by simp,
        matUnit_linComb_kCommutator_one_of_ne h𝒜 b f hbf h01_ne,
        matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf h01_ne]
      refine ⟨by ring, by ring, by ring, by ring⟩
    have hstep1 : kCommutator (c • E 1 0) (lam • E 0 0 + c • E 0 1) 1 =
        (-c ^ 2) • E 0 0 + (0 : 𝕜) • E 0 1 + (c * lam) • E 1 0 + c ^ 2 • E 1 1 := by
      rw [show c • E 1 0 = (0 : 𝕜) • E 0 0 + (0 : 𝕜) • E 0 1 + c • E 1 0 +
          (0 : 𝕜) • E 1 1 by simp, hcomm_upper, matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf h01_ne]
      refine ⟨by ring, by ring, by ring, by ring⟩
    have hstep2 : kCommutator (c • E 1 0) (lam • E 0 0 + c • E 0 1) 2 =
        (-(c ^ 2 * lam)) • E 0 0 + (-(2 * c ^ 3)) • E 0 1 +
          (c * lam ^ 2) • E 1 0 + (c ^ 2 * lam) • E 1 1 := by
      change kCommutator (c • E 1 0) (lam • E 0 0 + c • E 0 1) (1 + 1) = _
      rw [kCommutator_succ, hstep1, ← kCommutator_one, hcomm_upper,
        matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf h01_ne]
      refine ⟨by ring, by ring, by ring, by ring⟩
    have hstep3 : kCommutator (c • E 1 0) (lam • E 0 0 + c • E 0 1) 3 =
        (-(c ^ 2 * lam ^ 2)) • E 0 0 + (0 : 𝕜) • E 0 1 +
          (c * lam ^ 3) • E 1 0 + (c ^ 2 * lam ^ 2) • E 1 1 := by
      change kCommutator (c • E 1 0) (lam • E 0 0 + c • E 0 1) (2 + 1) = _
      rw [kCommutator_succ, hstep2, ← kCommutator_one, hcomm_upper,
        matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf h01_ne]
      refine ⟨by ring, by ring, by ring, by ring⟩
    rw [hlhs, hrhs_simp, hstep3, matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf h01_ne] at hcomm
    have hinv4 : c ^ 2 * lam ^ 2 = (lam ^ 4)⁻¹ := (inv_eq_of_mul_eq_one_right (by
      calc lam ^ 4 * (c ^ 2 * lam ^ 2) = ((lam ^ 3)⁻¹ * lam ^ 3) ^ 2 := by dsimp only [c]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hlam3_ne, one_pow])).symm
    exact inv_eq_one.mp (hinv4.symm.trans hcomm.2.2.2)
  have h9inv : ((lam ^ 3)⁻¹) ^ 3 = lam⁻¹ := by
    have hlam9 : lam ^ 9 = lam := by
      calc lam ^ 9 = (lam ^ 4) ^ 2 * lam := by ring
        _ = lam := by rw [hlam4]; ring
    rw [inv_pow, show (lam ^ 3) ^ 3 = lam ^ 9 by ring, hlam9]
  refine ⟨hlam4, fun i a ↦ ?_⟩
  let j : Fin 2 := 1 - i
  have hij : i ≠ j := by fin_cases i <;> decide
  obtain ⟨mu_i, hPhiEi⟩ := hPhiDiag i
  obtain ⟨mu_ij, hPhi_ij⟩ := h61 hij 1
  obtain ⟨mu_ji, hPhi_ji⟩ := h61 hij.symm 1
  rw [one_smul] at hPhi_ij hPhi_ji
  obtain ⟨c₁, hc₁⟩ := step_1 h𝒜 hsurj hΦ (E i j) (E j i)
  have hPhi_sum : Φ (E i j + E j i) =
      (lam ^ 3)⁻¹ • (E i j + E j i) + algebraMap 𝕜 𝒜 (mu_ij + mu_ji + c₁) := by
    rw [hc₁, hPhi_ij, hPhi_ji]; simp only [map_add, smul_add]; abel
  have h3_swap : kCommutator (E i i) (E i j + E j i) 3 = (4 : 𝕜) • (E i j - E j i) := by
    have hsum_lc : E i j + E j i = (0 : 𝕜) • E i i + (1 : 𝕜) • E i j +
        (1 : 𝕜) • E j i + (0 : 𝕜) • E j j := by simp
    have h1 : kCommutator (E i i) (E i j + E j i) 1 =
        (0 : 𝕜) • E i i + (1 : 𝕜) • E i j + (-1 : 𝕜) • E j i + (0 : 𝕜) • E j j := by
      have h1' : kCommutator ((1 : 𝕜) • E i i + (0 : 𝕜) • E i j +
            (0 : 𝕜) • E j i + (0 : 𝕜) • E j j) (E i j + E j i) 1 =
          (0 : 𝕜) • E i i + (1 : 𝕜) • E i j + (-1 : 𝕜) • E j i + (0 : 𝕜) • E j j := by
        rw [hsum_lc, matUnit_linComb_kCommutator_one_of_ne h𝒜 b f hbf hij,
          matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf hij]
        refine ⟨by ring, by ring, by ring, by ring⟩
      rwa [show (1 : 𝕜) • E i i + (0 : 𝕜) • E i j + (0 : 𝕜) • E j i + (0 : 𝕜) • E j j =
        E i i by simp] at h1'
    have h2 : kCommutator (E i i) (E i j + E j i) 2 =
        (2 : 𝕜) • E i i + (0 : 𝕜) • E i j + (0 : 𝕜) • E j i + (-2 : 𝕜) • E j j := by
      change kCommutator (E i i) (E i j + E j i) (1 + 1) = _
      rw [kCommutator_succ, h1, ← kCommutator_one, hsum_lc,
        matUnit_linComb_kCommutator_one_of_ne h𝒜 b f hbf hij,
        matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf hij]
      refine ⟨by ring, by ring, by ring, by ring⟩
    change kCommutator (E i i) (E i j + E j i) (2 + 1) = _
    rw [kCommutator_succ, h2, ← kCommutator_one, hsum_lc,
      matUnit_linComb_kCommutator_one_of_ne h𝒜 b f hbf hij]
    simp only [sub_zero, zero_mul, mul_zero, add_zero, zero_add, mul_one, zero_smul]
    rw [show (2 : 𝕜) - 1 * -2 = 4 by norm_num, show (-2 : 𝕜) - 1 * 2 = -4 by norm_num,
      smul_sub, sub_eq_add_neg, neg_smul]
  let s₀₀ := f i ((Φ (a • E i i) : X →L[𝕜] X) (b i))
  let s₀₁ := f i ((Φ (a • E i i) : X →L[𝕜] X) (b j))
  let s₁₀ := f j ((Φ (a • E i i) : X →L[𝕜] X) (b i))
  let s₁₁ := f j ((Φ (a • E i i) : X →L[𝕜] X) (b j))
  have hS_decomp : Φ (a • E i i) =
      s₀₀ • E i i + s₀₁ • E i j + s₁₀ • E j i + s₁₁ • E j j :=
    eq_sum_matUnit_of_ne h𝒜 b f hbf hij (Φ (a • E i i))
  have hcomm0 := hΦ (a • E i i) (E i i)
  have hlhs0 : kCommutator (a • E i i) (E i i) 3 =
      (0 : 𝕜) • E i i + (0 : 𝕜) • E i j + (0 : 𝕜) • E j i + (0 : 𝕜) • E j j := by
    rw [kCommutator_smul_left,
      kCommutator_three_of_isIdempotentElem _ (matUnit_diag_idem h𝒜 b f hbf i)]
    dsimp only [E]; simp [sub_self]
  have hrhs0 := kCommutator_add_smul_diag_three h𝒜 b f hbf hij hPhiEi (T := Φ (a • E i i))
  rw [hlhs0, hrhs0, matUnit_linComb_eq_iff_of_ne h𝒜 b f hbf hij] at hcomm0
  have hs₀₁ : s₀₁ = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hcomm0.2.1)).resolve_left hlam3_ne
  have hs₁₀ : s₁₀ = 0 := (mul_eq_zero.mp hcomm0.2.2.1).resolve_left hlam3_ne
  have hPhi_diag : Φ (a • E i i) = (s₀₀ - s₁₁) • E i i + algebraMap 𝕜 𝒜 s₁₁ := by
    rw [hS_decomp, hs₀₁, hs₁₀, zero_smul, add_zero, zero_smul, add_zero,
      Algebra.algebraMap_eq_smul_one, ← matUnit_sum_diag_of_ne h𝒜 b f hbf hij, smul_add, sub_smul]
    abel
  have hcomm_mix := hΦ (a • E i i) (E i j + E j i)
  rw [kCommutator_smul_left, h3_swap, hPhi_diag, hPhi_sum,
    kCommutator_add_algebraMap_left _ _ _ (by decide), kCommutator_add_algebraMap_right,
    kCommutator_smul_left, kCommutator_smul_right, h3_swap, h9inv] at hcomm_mix
  have heval := congrArg (fun T : 𝒜 ↦ f i ((T : X →L[𝕜] X) (b j))) hcomm_mix
  have hii : f i (b i) = 1 := by simp [hbf]
  have hij0 : f i (b j) = 0 := by simp [hbf, hij]
  have hjj : f j (b j) = 1 := by simp [hbf]
  simp only [E, Subalgebra.coe_smul, Subalgebra.coe_sub, smul_apply, sub_apply,
    matUnit_apply, hii, hij0, hjj, zero_smul, one_smul, sub_zero, map_smul, smul_eq_mul,
    mul_one] at heval
  have h2 : (s₀₀ - s₁₁) * lam⁻¹ = a := by
    rw [← mul_assoc] at heval; exact (mul_left_inj' (by norm_num : (4 : 𝕜) ≠ 0)).mp heval
  refine ⟨s₁₁, ?_⟩
  rw [hPhi_diag, show s₀₀ - s₁₁ = lam * a by
    calc s₀₀ - s₁₁
      _ = (s₀₀ - s₁₁) * lam⁻¹ * lam := by rw [mul_assoc, inv_mul_cancel₀ hlam_ne, mul_one]
      _ = lam * a := by rw [h2, mul_comm]]

/-- **Claim 6.3**: Using `lam ^ 4 = 1`, `claim_6_1`, `claim_6_2`, and `step_1`, there exists a
functional `h : 𝒜 → 𝕜` such that `Φ A = lam • A + algebraMap 𝕜 𝒜 (h A)` for all `A : 𝒜`. -/
theorem claim_6_3
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ)
    (b : Module.Basis (Fin 2) 𝕜 X) (f : Fin 2 → StrongDual 𝕜 X)
    (hbf : ∀ i j : Fin 2, f i (b j) = if i = j then 1 else 0) :
    let lam : 𝕜 := idempScalar h𝒜 hsurj hΦ (matUnit_diag_idem h𝒜 b f hbf 0)
      (matUnit_diag_ne_zero h𝒜 b f hbf 0) (matUnit_diag_ne_one h𝒜 b f hbf 0)
    ∃ h : 𝒜 → 𝕜, ∀ A : 𝒜, Φ A = lam • A + algebraMap 𝕜 𝒜 (h A) := by
  intro lam
  let E := matUnit h𝒜 b f
  obtain ⟨_, h61⟩ := claim_6_1 h𝒜 hsurj hΦ b f hbf
  obtain ⟨hlam4, h62⟩ := claim_6_2 h𝒜 hsurj hΦ b f hbf
  have hinv3 : (lam ^ 3)⁻¹ = lam :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hlam4])
  have h_entry : ∀ (i j : Fin 2) (a : 𝕜),
      ∃ mu : 𝕜, Φ (a • E i j) = (lam * a) • E i j + algebraMap 𝕜 𝒜 mu := fun i j a ↦ by
    by_cases hij : i = j
    · subst hij; exact h62 i a
    · obtain ⟨mu, hmu⟩ := h61 hij a
      exact ⟨mu, by rwa [hinv3, smul_smul] at hmu⟩
  have hex_A : ∀ A : 𝒜, ∃ mu : 𝕜, Φ A = lam • A + algebraMap 𝕜 𝒜 mu := fun A ↦ by
    let a₀₀ := f 0 ((A : X →L[𝕜] X) (b 0))
    let a₀₁ := f 0 ((A : X →L[𝕜] X) (b 1))
    let a₁₀ := f 1 ((A : X →L[𝕜] X) (b 0))
    let a₁₁ := f 1 ((A : X →L[𝕜] X) (b 1))
    have hA_eq : A = (a₀₀ • E 0 0 + a₀₁ • E 0 1) + (a₁₀ • E 1 0 + a₁₁ • E 1 1) := by
      rw [eq_sum_matUnit_of_ne h𝒜 b f hbf (by decide : (0 : Fin 2) ≠ 1) A]; abel
    obtain ⟨mu₀₀, h00⟩ := h_entry 0 0 a₀₀
    obtain ⟨mu₀₁, h01⟩ := h_entry 0 1 a₀₁
    obtain ⟨mu₁₀, h10⟩ := h_entry 1 0 a₁₀
    obtain ⟨mu₁₁, h11⟩ := h_entry 1 1 a₁₁
    obtain ⟨c₁, hc₁⟩ :=
      step_1 h𝒜 hsurj hΦ (a₀₀ • E 0 0 + a₀₁ • E 0 1) (a₁₀ • E 1 0 + a₁₁ • E 1 1)
    obtain ⟨c₂, hc₂⟩ := step_1 h𝒜 hsurj hΦ (a₀₀ • E 0 0) (a₀₁ • E 0 1)
    obtain ⟨c₃, hc₃⟩ := step_1 h𝒜 hsurj hΦ (a₁₀ • E 1 0) (a₁₁ • E 1 1)
    refine ⟨mu₀₀ + mu₀₁ + mu₁₀ + mu₁₁ + c₁ + c₂ + c₃, ?_⟩
    nth_rw 1 [hA_eq]
    rw [hc₁, hc₂, hc₃, h00, h01, h10, h11]
    have hlin : (lam * a₀₀) • E 0 0 + algebraMap 𝕜 𝒜 mu₀₀ +
          ((lam * a₀₁) • E 0 1 + algebraMap 𝕜 𝒜 mu₀₁) + algebraMap 𝕜 𝒜 c₂ +
          ((lam * a₁₀) • E 1 0 + algebraMap 𝕜 𝒜 mu₁₀ +
            ((lam * a₁₁) • E 1 1 + algebraMap 𝕜 𝒜 mu₁₁) + algebraMap 𝕜 𝒜 c₃) +
          algebraMap 𝕜 𝒜 c₁ =
        lam • ((a₀₀ • E 0 0 + a₀₁ • E 0 1) + (a₁₀ • E 1 0 + a₁₁ • E 1 1)) +
          algebraMap 𝕜 𝒜 (mu₀₀ + mu₀₁ + mu₁₀ + mu₁₁ + c₁ + c₂ + c₃) := by
      simp only [map_add, smul_add, smul_smul]; abel
    rw [hlin, ← hA_eq]
  choose h hh using hex_A
  exact ⟨h, hh⟩

/-- **Step 6**: When `Module.rank 𝕜 X = 2`, every surjective strong `3`-commutativity preserver
`Φ : 𝒜 → 𝒜` has the form `Φ A = lam • A + algebraMap 𝕜 𝒜 (h A)` for some `lam : 𝕜` with
`lam ^ 4 = 1` and some functional `h : 𝒜 → 𝕜`. -/
theorem step_6
    {𝕜 X : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [CharZero 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [SeparatingDual 𝕜 X]
    (hrank : Module.rank 𝕜 X = 2)
    {𝒜 : Subalgebra 𝕜 (X →L[𝕜] X)} (h𝒜 : IsStandardOperatorAlgebra 𝒜)
    {Φ : 𝒜 → 𝒜} (hsurj : Function.Surjective Φ)
    (hΦ : IsStrongThreeCommutativityPreserving Φ) :
    ∃ (lam : 𝕜) (h : 𝒜 → 𝕜), lam ^ 4 = 1 ∧
      ∀ A : 𝒜, Φ A = lam • A + algebraMap 𝕜 𝒜 (h A) := by
  have : Module.Finite 𝕜 X := Module.finite_of_rank_eq_nat hrank
  have hfin2 : Module.finrank 𝕜 X = 2 := by
    have h1 : ((Module.finrank 𝕜 X : ℕ) : Cardinal) = (2 : ℕ) := by
      rw [Module.finrank_eq_rank 𝕜 X, hrank]
      norm_num
    exact Nat.cast_injective h1
  let b : Module.Basis (Fin 2) 𝕜 X := Module.finBasisOfFinrankEq 𝕜 X hfin2
  have hb_li : LinearIndependent 𝕜 ((⊥ : Submodule 𝕜 X).mkQ ∘ b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hm : (⊥ : Submodule 𝕜 X).mkQ (∑ j : Fin 2, c j • b j) = 0 := by
      rw [map_sum]
      simpa only [Function.comp_apply, map_smul] using hc
    have hsum0 : ∑ j : Fin 2, c j • b j = 0 := (Submodule.Quotient.mk_eq_zero _).mp hm
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c hsum0 i
  obtain ⟨f, hbf, -⟩ :=
    SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero (⊥ : Submodule 𝕜 X) b hb_li
  obtain ⟨hlam4, -⟩ := claim_6_2 h𝒜 hsurj hΦ b f hbf
  obtain ⟨h, hh⟩ := claim_6_3 h𝒜 hsurj hΦ b f hbf
  exact ⟨_, h, hlam4, hh⟩

end StepSix

end Papers.arxiv_1601_06336

end
