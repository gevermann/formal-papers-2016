module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Chao, Ben W. Reichardt, Chris
   Sutherland, Thomas Vidick, "Test for a large amount of entanglement, using few measurements",
   arXiv:1610.00771, https://arxiv.org/abs/1610.00771, DOI:
   https://doi.org/10.22331/q-2018-09-03-92. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Algebra.AlgState
public import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliStoneVonNeumann
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Core Quantum Operators, States, and Pauli Representation Helpers

Shared finite-dimensional Hilbert space carriers (`EuclideanSpace ℂ ι`), matrix reflections,
state-vector tensor products, two-qubit entangled states `|ψ_θ⟩ = cos θ |00⟩ + sin θ |11⟩`,
single-register operator embeddings (`coordOp`, `qubitOp`, `pairQubitLeftOp`, `pairQubitRightOp`),
and the Stone–von Neumann bridge for `n` pairs of Pauli reflections used throughout the
formalization of `arXiv:1610.00771`.

## Main definitions

* `Papers.arxiv_1610_00771.IsReflection`: Hermitian involution `Mᴴ = M` and `M * M = 1`.
* `Papers.arxiv_1610_00771.commutator`, `Papers.arxiv_1610_00771.anticommutator`:
  `[A, B] = A * B - B * A` and `{A, B} = A * B + B * A`.
* `Papers.arxiv_1610_00771.applyOp`: matrix action on `EuclideanSpace ℂ ι`.
* `Papers.arxiv_1610_00771.tensorVec`: tensor product of two `EuclideanSpace ℂ` vectors.
* `Papers.arxiv_1610_00771.psiTheta`, `Papers.arxiv_1610_00771.psiThetaTensorPower`,
  `Papers.arxiv_1610_00771.ancillaState`: `|ψ_θ⟩`, `|ψ_θ⟩^{⊗ n}` across two parties, and
  `|ψ_θ⟩^{⊗ n}` on a single party's `2n`-qubit ancilla register.
* `Papers.arxiv_1610_00771.coordOp`, `Papers.arxiv_1610_00771.qubitOp`,
  `Papers.arxiv_1610_00771.pairQubitLeftOp`, `Papers.arxiv_1610_00771.pairQubitRightOp`:
  single-coordinate operator embeddings.

## Main results

* `Papers.arxiv_1610_00771.pauliX_mul_pauliZ`, `Papers.arxiv_1610_00771.pauliY_mul_pauliX`,
  `Papers.arxiv_1610_00771.pauliY_mul_pauliZ`: anticommutation identities for the Pauli matrices.
* `Papers.arxiv_1610_00771.exists_unitary_of_pauli_reflections`: Stone–von Neumann theorem
  for `n` pairwise commuting pairs of anticommuting reflections, derived from
  `Cslib.Quantum.PauliRep.exists_unitary_eq_pauli`.
-/

public section

namespace Papers.arxiv_1610_00771

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Reflections, commutators, and anticommutators -/

/-- A **reflection** (Hermitian `±1` observable) on a finite-dimensional Hilbert space `ℂ^ι`:
a Hermitian involution satisfying `Mᴴ = M` and `M * M = 1`. -/
def IsReflection {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : Prop :=
  M.IsHermitian ∧ M * M = 1

/-- The commutator `[A, B] = A * B - B * A`. -/
def commutator {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

/-- The anticommutator `{A, B} = A * B + B * A`. -/
def anticommutator {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B + B * A

theorem commutator_eq {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    commutator A B = A * B - B * A := by rfl

theorem anticommutator_eq {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    anticommutator A B = A * B + B * A := by rfl

theorem commutator_eq_zero_iff {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} :
    commutator A B = 0 ↔ A * B = B * A := by
  rw [commutator_eq, sub_eq_zero]

theorem anticommutator_eq_zero_iff {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} :
    anticommutator A B = 0 ↔ A * B = -(B * A) := by
  rw [anticommutator_eq, add_eq_zero_iff_eq_neg]

namespace IsReflection

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem of_parts {M : Matrix ι ι ℂ} (hH : M.IsHermitian) (hsq : M * M = 1) : IsReflection M :=
  ⟨hH, hsq⟩

theorem isHermitian {M : Matrix ι ι ℂ} (h : IsReflection M) : M.IsHermitian := h.1

theorem mul_self {M : Matrix ι ι ℂ} (h : IsReflection M) : M * M = 1 := h.2

theorem conjTranspose_eq {M : Matrix ι ι ℂ} (h : IsReflection M) : Mᴴ = M := h.1.eq

theorem isSelfAdjoint {M : Matrix ι ι ℂ} (h : IsReflection M) : IsSelfAdjoint M :=
  h.1.isSelfAdjoint

theorem conjTranspose_mul_self {M : Matrix ι ι ℂ} (h : IsReflection M) : Mᴴ * M = 1 := by
  rw [h.conjTranspose_eq, h.mul_self]

theorem mul_conjTranspose_self {M : Matrix ι ι ℂ} (h : IsReflection M) : M * Mᴴ = 1 := by
  rw [h.conjTranspose_eq, h.mul_self]

theorem star_mul_self_le_one {M : Matrix ι ι ℂ} (h : IsReflection M) : star M * M ≤ 1 := by
  rw [Matrix.star_eq_conjTranspose, h.conjTranspose_mul_self]

theorem one : IsReflection (1 : Matrix ι ι ℂ) :=
  ⟨isHermitian_one, Matrix.one_mul 1⟩

theorem neg {M : Matrix ι ι ℂ} (h : IsReflection M) : IsReflection (-M) :=
  ⟨h.1.neg, by simp [h.2]⟩

theorem transpose {M : Matrix ι ι ℂ} (h : IsReflection M) : IsReflection Mᵀ := by
  refine ⟨?_, by rw [← transpose_mul, h.2, transpose_one]⟩
  rw [IsHermitian, conjTranspose_transpose_eq_transpose_conjTranspose, h.1.eq]

theorem kronecker {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : IsReflection A) (hB : IsReflection B) : IsReflection (A ⊗ₖ B) := by
  refine ⟨?_, by rw [← mul_kronecker_mul, hA.2, hB.2, one_kronecker_one]⟩
  rw [IsHermitian, conjTranspose_kronecker, hA.1.eq, hB.1.eq]

theorem conj_unitary {U : Matrix κ ι ℂ} {M : Matrix ι ι ℂ}
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (hM : IsReflection M) :
    IsReflection (U * M * Uᴴ) := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hM.1.eq, Matrix.mul_assoc]
  · calc (U * M * Uᴴ) * (U * M * Uᴴ)
        = U * M * (Uᴴ * U) * M * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (M * M) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM.2, Matrix.mul_one, hU2]

theorem submatrix_equiv (e : κ ≃ ι) {M : Matrix ι ι ℂ} (hM : IsReflection M) :
    IsReflection (M.submatrix e e) := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, conjTranspose_submatrix, hM.1.eq]
  · rw [submatrix_mul_equiv M M e e e, hM.2, submatrix_one_equiv]

end IsReflection

theorem pauliX_isReflection : IsReflection pauliX :=
  ⟨pauliX_isHermitian, pauliX_mul_self⟩

theorem pauliZ_isReflection : IsReflection pauliZ :=
  ⟨pauliZ_isHermitian, pauliZ_mul_self⟩

theorem pauliY_isReflection : IsReflection pauliY :=
  ⟨pauliY_isHermitian, pauliY_mul_self⟩

theorem hadamardMatrix_isReflection : IsReflection Cslib.Quantum.Gate.hadamardMatrix := by
  refine ⟨?_, ?_⟩
  · exact Cslib.Quantum.Gate.star_hadamardMatrix
  · have hu := Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
    have h1 := Matrix.mem_unitaryGroup_iff.mp hu
    rw [Cslib.Quantum.Gate.star_hadamardMatrix] at h1
    exact h1

theorem pauliX_mul_pauliZ_eq_neg_I_pauliY :
    pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY]

theorem I_smul_pauliX_mul_pauliZ :
    Complex.I • (pauliX * pauliZ) = pauliY := by
  rw [pauliX_mul_pauliZ_eq_neg_I_pauliY, smul_smul]
  simp

theorem pauliY_mul_pauliX : pauliY * pauliX = -(pauliX * pauliY) := by
  rw [pauliX_mul_pauliY, neg_neg]

theorem pauliY_mul_pauliZ : pauliY * pauliZ = -(pauliZ * pauliY) := by
  rw [pauliZ_mul_pauliY, neg_neg]

theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
  rw [pauliZ_mul_pauliX, neg_neg]

/-! ### Operator action on `EuclideanSpace ℂ` and tensor products -/

/-- Apply a matrix `M : Matrix κ ι ℂ` to a vector `v : EuclideanSpace ℂ ι`. -/
noncomputable def applyOp {ι κ : Type*} [Fintype ι]
    (M : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

@[simp]
theorem applyOp_apply {ι κ : Type*} [Fintype ι]
    (M : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (i : κ) :
    (applyOp M v).ofLp i = (M *ᵥ v.ofLp) i := by rfl

@[simp]
theorem applyOp_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    applyOp (1 : Matrix ι ι ℂ) v = v := by
  ext i; simp [applyOp]

@[simp]
theorem applyOp_zero {ι κ : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    applyOp (0 : Matrix κ ι ℂ) v = 0 := by
  ext i; simp [applyOp]

theorem applyOp_add {ι κ : Type*} [Fintype ι]
    (M N : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    applyOp (M + N) v = applyOp M v + applyOp N v := by
  ext i; simp [applyOp, add_mulVec]

theorem applyOp_sub {ι κ : Type*} [Fintype ι]
    (M N : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    applyOp (M - N) v = applyOp M v - applyOp N v := by
  ext i; simp [applyOp, sub_mulVec]

theorem applyOp_neg {ι κ : Type*} [Fintype ι]
    (M : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    applyOp (-M) v = -applyOp M v := by
  ext i; simp [applyOp, neg_mulVec]

theorem applyOp_smul {ι κ : Type*} [Fintype ι]
    (c : ℂ) (M : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    applyOp (c • M) v = c • applyOp M v := by
  ext i; simp [applyOp, smul_mulVec]

theorem applyOp_map_add {ι κ : Type*} [Fintype ι]
    (M : Matrix κ ι ℂ) (u v : EuclideanSpace ℂ ι) :
    applyOp M (u + v) = applyOp M u + applyOp M v := by
  ext i; simp [applyOp, mulVec_add]

theorem applyOp_map_sub {ι κ : Type*} [Fintype ι]
    (M : Matrix κ ι ℂ) (u v : EuclideanSpace ℂ ι) :
    applyOp M (u - v) = applyOp M u - applyOp M v := by
  ext i; simp [applyOp, mulVec_sub]

theorem applyOp_map_smul {ι κ : Type*} [Fintype ι]
    (M : Matrix κ ι ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι) :
    applyOp M (c • v) = c • applyOp M v := by
  ext i; simp [applyOp, mulVec_smul]

theorem applyOp_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix μ κ ℂ) (N : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    applyOp (M * N) v = applyOp M (applyOp N v) := by
  ext i; simp [applyOp, mulVec_mulVec]

theorem norm_applyOp_sq_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖applyOp M v‖ ^ 2 = (star v.ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ v.ofLp)).re := by
  simpa [applyOp] using Matrix.norm_toLp_mulVec_sq_eq M v

theorem norm_applyOp_eq_algState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (M : Matrix ι ι ℂ) :
    ‖applyOp M ψ‖ = (AlgState.vector ψ hψ).norm M :=
  (AlgState.norm_vector ψ hψ M).symm

theorem norm_applyOp_of_isometry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {U : Matrix κ ι ℂ} (hU : Uᴴ * U = 1) (v : EuclideanSpace ℂ ι) :
    ‖applyOp U v‖ = ‖v‖ := by
  have hsq : ‖applyOp U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_applyOp_sq_eq, hU, one_mulVec, EuclideanSpace.star_dotProduct_self_eq_norm_sq,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_applyOp_reflection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℂ} (hR : IsReflection R) (v : EuclideanSpace ℂ ι) :
    ‖applyOp R v‖ = ‖v‖ :=
  norm_applyOp_of_isometry hR.conjTranspose_mul_self v

theorem norm_applyOp_sub_eq_of_isometry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {U : Matrix κ ι ℂ} (hU : Uᴴ * U = 1) (u v : EuclideanSpace ℂ ι) :
    ‖applyOp U u - applyOp U v‖ = ‖u - v‖ := by
  rw [← applyOp_map_sub, norm_applyOp_of_isometry hU]

theorem norm_applyOp_sub_reflection_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℂ} (hR : IsReflection R) (u v : EuclideanSpace ℂ ι) :
    ‖applyOp R u - v‖ = ‖u - applyOp R v‖ := by
  rw [← norm_applyOp_reflection hR (applyOp R u - v), applyOp_map_sub, ← applyOp_mul,
    hR.mul_self, applyOp_one]

theorem inner_eq_star_dotProduct {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℂ ι) :
    inner ℂ u v = star u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply, Complex.star_def]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem norm_sub_sq_unit {ι : Type*} [Fintype ι]
    {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 = 2 - 2 * (star u.ofLp ⬝ᵥ v.ofLp).re := by
  rw [norm_sub_sq (𝕜 := ℂ), hu, hv, inner_eq_star_dotProduct, RCLike.re_to_complex]
  ring

theorem norm_applyOp_le_of_conjTranspose_mul_le {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (h : Aᴴ * A ≤ Bᴴ * B) (v : EuclideanSpace ℂ ι) :
    ‖applyOp A v‖ ≤ ‖applyOp B v‖ := by
  have hsq : ‖applyOp A v‖ ^ 2 ≤ ‖applyOp B v‖ ^ 2 := by
    rw [norm_applyOp_sq_eq, norm_applyOp_sq_eq]
    have hpsd := Matrix.le_iff.mp h
    have hnn := hpsd.dotProduct_mulVec_nonneg v.ofLp
    have hre : 0 ≤ (star v.ofLp ⬝ᵥ ((Bᴴ * B - Aᴴ * A) *ᵥ v.ofLp)).re :=
      (Complex.nonneg_iff.mp hnn).1
    simp only [sub_mulVec, dotProduct_sub, Complex.sub_re] at hre
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The tensor product `u ⊗ v` of two state vectors in `EuclideanSpace ℂ (ι × κ)`. -/
noncomputable def tensorVec {ι κ : Type*} (u : EuclideanSpace ℂ ι)
    (v : EuclideanSpace ℂ κ) : EuclideanSpace ℂ (ι × κ) :=
  WithLp.toLp 2 fun p => u.ofLp p.1 * v.ofLp p.2

@[simp]
theorem tensorVec_apply {ι κ : Type*} (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ)
    (i : ι) (j : κ) :
    (tensorVec u v).ofLp (i, j) = u.ofLp i * v.ofLp j := by rfl

theorem norm_tensorVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) :
    ‖tensorVec u v‖ = ‖u‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_pow]

theorem tensorVec_sub_left {ι κ : Type*}
    (u₁ u₂ : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) :
    tensorVec (u₁ - u₂) v = tensorVec u₁ v - tensorVec u₂ v := by
  ext ⟨i, j⟩; simp [tensorVec, sub_mul]

theorem tensorVec_sub_right {ι κ : Type*}
    (u : EuclideanSpace ℂ ι) (v₁ v₂ : EuclideanSpace ℂ κ) :
    tensorVec u (v₁ - v₂) = tensorVec u v₁ - tensorVec u v₂ := by
  ext ⟨i, j⟩; simp [tensorVec, mul_sub]

theorem tensorVec_add_left {ι κ : Type*}
    (u₁ u₂ : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) :
    tensorVec (u₁ + u₂) v = tensorVec u₁ v + tensorVec u₂ v := by
  ext ⟨i, j⟩; simp [tensorVec, add_mul]

theorem tensorVec_add_right {ι κ : Type*}
    (u : EuclideanSpace ℂ ι) (v₁ v₂ : EuclideanSpace ℂ κ) :
    tensorVec u (v₁ + v₂) = tensorVec u v₁ + tensorVec u v₂ := by
  ext ⟨i, j⟩; simp [tensorVec, mul_add]

theorem tensorVec_smul_left {ι κ : Type*}
    (c : ℂ) (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) :
    tensorVec (c • u) v = c • tensorVec u v := by
  ext ⟨i, j⟩; simp [tensorVec, mul_assoc]

theorem tensorVec_smul_right {ι κ : Type*}
    (u : EuclideanSpace ℂ ι) (c : ℂ) (v : EuclideanSpace ℂ κ) :
    tensorVec u (c • v) = c • tensorVec u v := by
  ext ⟨i, j⟩; simp [tensorVec]; ring

theorem applyOp_kronecker_tensorVec {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix κ₁ ι₁ ℂ) (B : Matrix κ₂ ι₂ ℂ)
    (u : EuclideanSpace ℂ ι₁) (v : EuclideanSpace ℂ ι₂) :
    applyOp (A ⊗ₖ B) (tensorVec u v) = tensorVec (applyOp A u) (applyOp B v) := by
  ext ⟨a, b⟩
  rw [applyOp_apply, tensorVec_apply, applyOp_apply, applyOp_apply, mulVec, mulVec, mulVec,
    dotProduct, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [kroneckerMap_apply, tensorVec_apply]
  ring

/-- Reindexing a `EuclideanSpace ℂ` along an equivalence is a linear isometry. -/
noncomputable def reindexVec {ι κ : Type*} (e : ι ≃ κ)
    (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (fun k => v.ofLp (e.symm k))

@[simp]
theorem reindexVec_apply {ι κ : Type*} (e : ι ≃ κ)
    (v : EuclideanSpace ℂ ι) (k : κ) :
    (reindexVec e v).ofLp k = v.ofLp (e.symm k) := by rfl

theorem norm_reindexVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (v : EuclideanSpace ℂ ι) :
    ‖reindexVec e v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp e.symm (fun i => ‖v.ofLp i‖ ^ 2)

theorem reindexVec_sub {ι κ : Type*} (e : ι ≃ κ) (u v : EuclideanSpace ℂ ι) :
    reindexVec e (u - v) = reindexVec e u - reindexVec e v := by
  ext k; simp [reindexVec]

theorem reindexVec_add {ι κ : Type*} (e : ι ≃ κ) (u v : EuclideanSpace ℂ ι) :
    reindexVec e (u + v) = reindexVec e u + reindexVec e v := by
  ext k; simp [reindexVec]

theorem applyOp_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    applyOp (Matrix.reindex e e M) (reindexVec e v) = reindexVec e (applyOp M v) := by
  ext k
  simp only [applyOp_apply, reindexVec_apply, mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M (e.symm k) i * v.ofLp i)

/-! ### The two-qubit entangled state `|ψ_θ⟩` and tensor powers -/

/-- The two-qubit entangled state `|ψ_θ⟩ = cos θ |00⟩ + sin θ |11⟩`. -/
noncomputable def psiTheta (θ : ℝ) : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 fun p =>
    if p.1 = p.2 then (if p.1 then (Real.sin θ : ℂ) else (Real.cos θ : ℂ)) else 0

@[simp]
theorem psiTheta_apply (θ : ℝ) (a b : Bool) :
    (psiTheta θ).ofLp (a, b) =
      if a = b then (if a then (Real.sin θ : ℂ) else (Real.cos θ : ℂ)) else 0 := by rfl

theorem norm_psiTheta (θ : ℝ) : ‖psiTheta θ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, psiTheta_apply, ite_true, ite_false, Bool.false_eq_true,
    Bool.true_eq_false, norm_zero, zero_pow two_ne_zero, add_zero, zero_add,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Real.sin_sq_add_cos_sq, one_pow]

theorem psiTheta_pi_div_four : psiTheta (Real.pi / 4) = bell := by
  ext ⟨a, b⟩
  rw [psiTheta_apply, bell_apply]
  have hs : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sin_pi_div_four, div_eq_mul_inv]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linarith
  have hc : Real.cos (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.cos_pi_div_four, ← Real.sin_pi_div_four, hs]
  cases a <;> cases b <;> simp [hs, hc]

theorem applyOp_pauliX_kronecker_bell :
    applyOp (pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)) bell =
      applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliX) bell := by
  ext ⟨a, b⟩
  cases a <;> cases b <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, bell_apply]

theorem applyOp_pauliZ_kronecker_bell :
    applyOp (pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ)) bell =
      applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ) bell := by
  ext ⟨a, b⟩
  cases a <;> cases b <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, bell_apply]

theorem applyOp_pauliY_kronecker_bell :
    applyOp (pauliY ⊗ₖ (1 : Matrix Bool Bool ℂ)) bell =
      -applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliY) bell := by
  ext ⟨a, b⟩
  cases a <;> cases b <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, bell_apply, pauliY]

theorem applyOp_pauliZ_kronecker_psiTheta (θ : ℝ) :
    applyOp (pauliZ ⊗ₖ pauliZ) (psiTheta θ) = psiTheta θ := by
  ext ⟨a, b⟩
  cases a <;> cases b <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, psiTheta_apply]

/-- `|ψ_θ⟩^{⊗ n}` across Alice's `n` qubits and Bob's `n` qubits. -/
noncomputable def psiThetaTensorPower (θ : ℝ) (n : ℕ) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  WithLp.toLp 2 fun p => ∏ j : Fin n, (psiTheta θ).ofLp (p.1 j, p.2 j)

@[simp]
theorem psiThetaTensorPower_apply (θ : ℝ) (n : ℕ) (x y : Fin n → Bool) :
    (psiThetaTensorPower θ n).ofLp (x, y) = ∏ j : Fin n, (psiTheta θ).ofLp (x j, y j) := by rfl

theorem norm_psiThetaTensorPower (θ : ℝ) (n : ℕ) : ‖psiThetaTensorPower θ n‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  have hterm (p : (Fin n → Bool) × (Fin n → Bool)) :
      ‖(psiThetaTensorPower θ n).ofLp p‖ ^ 2 =
        ∏ j : Fin n, ‖(psiTheta θ).ofLp (p.1 j, p.2 j)‖ ^ 2 := by
    rw [psiThetaTensorPower_apply, norm_prod, Finset.prod_pow]
  simp_rw [hterm]
  let e : (Fin n → Bool × Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
    { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
      invFun := fun p j => (p.1 j, p.2 j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.sum_comp]
  change ∑ i : Fin n → Bool × Bool, ∏ x : Fin n, ‖(psiTheta θ).ofLp (i x)‖ ^ 2 = 1
  rw [← Fintype.prod_sum (fun (_ : Fin n) (p : Bool × Bool) => ‖(psiTheta θ).ofLp p‖ ^ 2)]
  have h1 : ∑ p : Bool × Bool, ‖(psiTheta θ).ofLp p‖ ^ 2 = 1 := by
    have := norm_psiTheta θ
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq] at this
    exact this
  simp [h1]

theorem psiThetaTensorPower_pi_div_four (n : ℕ) :
    psiThetaTensorPower (Real.pi / 4) n = maxEntangled (Fin n → Bool) := by
  ext ⟨x, y⟩
  rw [psiThetaTensorPower_apply, maxEntangled_apply]
  have h2 : Real.sqrt (Fintype.card (Fin n → Bool)) = (Real.sqrt 2) ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)).mp
    rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, psiTheta_pi_div_four, bell_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, h2]
    rw [← Complex.ofReal_pow, inv_pow]
  · simp only [hxy, ↓reduceIte]
    have hne : ∃ j : Fin n, x j ≠ y j := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [psiTheta_apply, hj])

/-- A single party's `2n`-qubit ancilla register holding `n` copies of `|ψ_θ⟩`. -/
noncomputable def ancillaState (n : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin n → Bool × Bool) :=
  WithLp.toLp 2 fun x => ∏ j : Fin n, (psiTheta θ).ofLp (x j)

@[simp]
theorem ancillaState_apply (n : ℕ) (θ : ℝ) (x : Fin n → Bool × Bool) :
    (ancillaState n θ).ofLp x = ∏ j : Fin n, (psiTheta θ).ofLp (x j) := by rfl

theorem norm_ancillaState (n : ℕ) (θ : ℝ) : ‖ancillaState n θ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  have hterm (x : Fin n → Bool × Bool) :
      ‖(ancillaState n θ).ofLp x‖ ^ 2 = ∏ j : Fin n, ‖(psiTheta θ).ofLp (x j)‖ ^ 2 := by
    rw [ancillaState_apply, norm_prod, Finset.prod_pow]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (p : Bool × Bool) => ‖(psiTheta θ).ofLp p‖ ^ 2)]
  have h1 : ∑ p : Bool × Bool, ‖(psiTheta θ).ofLp p‖ ^ 2 = 1 := by
    have := norm_psiTheta θ
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq] at this
    exact this
  simp [h1]

/-- The `|0⟩^{⊗ n}` product state on `n` qubits. -/
noncomputable def zeroQubitState (n : ℕ) : EuclideanSpace ℂ (Fin n → Bool) :=
  ket (fun _ : Fin n => false)

@[simp]
theorem zeroQubitState_apply (n : ℕ) (x : Fin n → Bool) :
    (zeroQubitState n).ofLp x = if x = fun _ => false then 1 else 0 := by
  simp [zeroQubitState, ket_apply]

theorem norm_zeroQubitState (n : ℕ) : ‖zeroQubitState n‖ = 1 := norm_ket _

/-! ### Single-coordinate operator embedding `coordOp` and qubit specializations -/

/-- Embed an operator `M : Matrix α α ℂ` on coordinate `j : ι` of the tensor power `ι → α`,
acting as the identity on all other coordinates `k ≠ j`. -/
def coordOp {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (j : ι) (M : Matrix α α ℂ) : Matrix (ι → α) (ι → α) ℂ :=
  fun x y => if ∀ k, k ≠ j → x k = y k then M (x j) (y j) else 0

theorem coordOp_apply {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (j : ι) (M : Matrix α α ℂ) (x y : ι → α) :
    coordOp j M x y = if ∀ k, k ≠ j → x k = y k then M (x j) (y j) else 0 := by rfl

theorem coordOp_one {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (j : ι) :
    coordOp j (1 : Matrix α α ℂ) = 1 := by
  ext x y
  rw [coordOp_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hrest : ∀ k, k ≠ j → x k = y k
    · have hj : x j ≠ y j := fun heq => hxy (funext fun k =>
        if hk : k = j then hk ▸ heq else hrest k hk)
      simp [hxy, hj]
    · simp [hxy, hrest]

theorem coordOp_conjTranspose {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (j : ι) (M : Matrix α α ℂ) :
    (coordOp j M)ᴴ = coordOp j Mᴴ := by
  ext x y
  simp only [conjTranspose_apply, coordOp_apply]
  have hiff : (∀ k, k ≠ j → y k = x k) ↔ (∀ k, k ≠ j → x k = y k) :=
    ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  by_cases h : ∀ k, k ≠ j → x k = y k
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, star_zero]

theorem coordOp_smul {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (j : ι) (c : ℂ) (M : Matrix α α ℂ) :
    coordOp j (c • M) = c • coordOp j M := by
  ext x y
  simp only [coordOp_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem coordOp_neg {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (j : ι) (M : Matrix α α ℂ) :
    coordOp j (-M) = -coordOp j M := by
  ext x y
  simp only [coordOp_apply, Matrix.neg_apply]
  split_ifs <;> simp

theorem coordOp_mul {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (j : ι) (M N : Matrix α α ℂ) :
    coordOp j M * coordOp j N = coordOp j (M * N) := by
  ext x y
  rw [Matrix.mul_apply, coordOp_apply]
  by_cases hrest : ∀ k, k ≠ j → x k = y k
  · rw [ite_eq_left hrest, Matrix.mul_apply]
    let f : α → (ι → α) := fun a => Function.update x j a
    have hfinj : Function.Injective f := fun a b hab => by
      have := congrFun hab j; simpa [f] using this
    have hsupp : ∀ z : ι → α, z ∉ Finset.univ.image f →
        coordOp j M x z * coordOp j N z y = 0 := by
      intro z hz
      have hne : ¬ (∀ k, k ≠ j → x k = z k) := by
        intro h1
        apply hz
        refine Finset.mem_image.mpr ⟨z j, Finset.mem_univ _, funext fun k => ?_⟩
        by_cases hk : k = j
        · subst hk; simp [f]
        · simp [f, Function.update_of_ne hk, h1 k hk]
      simp [coordOp_apply, hne]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)
      (fun z _ hz => hsupp z hz),
      Finset.sum_image (fun a _ b _ hab => hfinj hab)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∀ k, k ≠ j → x k = f a k := fun k hk => by simp [f, Function.update_of_ne hk]
    have h2 : ∀ k, k ≠ j → f a k = y k := fun k hk => by
      simp [f, Function.update_of_ne hk, hrest k hk]
    rw [coordOp_apply, coordOp_apply, ite_eq_left h1, ite_eq_left h2]
    simp [f]
  · simp only [hrest, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ k, k ≠ j → x k = z k
    · have h2 : ¬ (∀ k, k ≠ j → z k = y k) := fun h2 =>
        hrest fun k hk => (h1 k hk).trans (h2 k hk)
      simp [coordOp_apply, h2]
    · simp [coordOp_apply, h1]

theorem coordOp_isReflection {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (j : ι) {M : Matrix α α ℂ} (hM : IsReflection M) : IsReflection (coordOp j M) := by
  refine ⟨?_, by rw [coordOp_mul, hM.mul_self, coordOp_one]⟩
  rw [IsHermitian, coordOp_conjTranspose, hM.conjTranspose_eq]

theorem coordOp_commute {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    {i j : ι} (hij : i ≠ j) (M N : Matrix α α ℂ) :
    coordOp i M * coordOp j N = coordOp j N * coordOp i M := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hrest : ∀ k, k ≠ i → k ≠ j → x k = y k
  · have hL : ∑ z : ι → α, coordOp i M x z * coordOp j N z y = M (x i) (y i) * N (x j) (y j) := by
      rw [Finset.sum_eq_single (Function.update x i (y i))]
      · have h1 : ∀ k, k ≠ i → x k = Function.update x i (y i) k := fun k hk => by
          simp [Function.update_of_ne hk]
        have h2 : ∀ k, k ≠ j → Function.update x i (y i) k = y k := fun k hk => by
          by_cases hki : k = i
          · subst hki; simp
          · simp [Function.update_of_ne hki, hrest k hki hk]
        rw [coordOp_apply, coordOp_apply, ite_eq_left h1, ite_eq_left h2,
          Function.update_self, Function.update_of_ne hij.symm]
      · intro z _ hz
        by_cases h1 : ∀ k, k ≠ i → x k = z k
        · by_cases h2 : ∀ k, k ≠ j → z k = y k
          · exfalso; apply hz
            funext k
            by_cases hki : k = i
            · subst hki; simp [h2 k hij]
            · simp [Function.update_of_ne hki, (h1 k hki).symm]
          · simp [coordOp_apply, h2]
        · simp [coordOp_apply, h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ∑ z : ι → α, coordOp j N x z * coordOp i M z y = N (x j) (y j) * M (x i) (y i) := by
      rw [Finset.sum_eq_single (Function.update x j (y j))]
      · have h1 : ∀ k, k ≠ j → x k = Function.update x j (y j) k := fun k hk => by
          simp [Function.update_of_ne hk]
        have h2 : ∀ k, k ≠ i → Function.update x j (y j) k = y k := fun k hk => by
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [Function.update_of_ne hkj, hrest k hk hkj]
        rw [coordOp_apply, coordOp_apply, ite_eq_left h1, ite_eq_left h2,
          Function.update_self, Function.update_of_ne hij]
      · intro z _ hz
        by_cases h1 : ∀ k, k ≠ j → x k = z k
        · by_cases h2 : ∀ k, k ≠ i → z k = y k
          · exfalso; apply hz
            funext k
            by_cases hkj : k = j
            · subst hkj; simp [h2 k hij.symm]
            · simp [Function.update_of_ne hkj, (h1 k hkj).symm]
          · simp [coordOp_apply, h2]
        · simp [coordOp_apply, h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR, mul_comm]
  · have hL : ∑ z : ι → α, coordOp i M x z * coordOp j N z y = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ k, k ≠ i → x k = z k
      · by_cases h2 : ∀ k, k ≠ j → z k = y k
        · exfalso; exact hrest fun k hki hkj => (h1 k hki).trans (h2 k hkj)
        · simp [coordOp_apply, h2]
      · simp [coordOp_apply, h1]
    have hR : ∑ z : ι → α, coordOp j N x z * coordOp i M z y = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ k, k ≠ j → x k = z k
      · by_cases h2 : ∀ k, k ≠ i → z k = y k
        · exfalso; exact hrest fun k hki hkj => (h1 k hkj).trans (h2 k hki)
        · simp [coordOp_apply, h2]
      · simp [coordOp_apply, h1]
    rw [hL, hR]

theorem applyOp_coordOp_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (j : ι) (M : Matrix α α ℂ) (v : ι → EuclideanSpace ℂ α) (x : ι → α) :
    (applyOp (coordOp j M) (WithLp.toLp 2 fun y : ι → α => ∏ k : ι, (v k).ofLp (y k))).ofLp x =
      (applyOp M (v j)).ofLp (x j) * ∏ k ∈ Finset.univ.erase j, (v k).ofLp (x k) := by
  rw [applyOp_apply, mulVec, dotProduct]
  let f : α → (ι → α) := fun a => Function.update x j a
  have hfinj : Function.Injective f := fun a b hab => by
    have := congrFun hab j; simpa [f] using this
  have hsupp : ∀ z : ι → α, z ∉ Finset.univ.image f →
      coordOp j M x z * ∏ k : ι, (v k).ofLp (z k) = 0 := by
    intro z hz
    have hne : ¬ (∀ k, k ≠ j → x k = z k) := by
      intro h1
      apply hz
      refine Finset.mem_image.mpr ⟨z j, Finset.mem_univ _, funext fun k => ?_⟩
      by_cases hk : k = j
      · subst hk; simp [f]
      · simp [f, Function.update_of_ne hk, h1 k hk]
    simp [coordOp_apply, hne]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => hsupp z hz),
    Finset.sum_image (fun a _ b _ hab => hfinj hab), applyOp_apply, mulVec, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ k, k ≠ j → x k = f a k := fun k hk => by simp [f, Function.update_of_ne hk]
  have hprod : ∏ k : ι, (v k).ofLp (f a k) =
      (v j).ofLp a * ∏ k ∈ Finset.univ.erase j, (v k).ofLp (x k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [f, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [coordOp_apply, ite_eq_left h1, hprod]
  simp only [f, Function.update_self, mul_assoc]

/-- Single-qubit operator `M` on qubit `j` of an `n`-qubit register `Fin n → Bool`. -/
def qubitOp (n : ℕ) (j : Fin n) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  coordOp j M

/-- Single-qubit operator `M` on the first qubit (`2j-1`) of the `j`-th ancilla pair. -/
noncomputable def pairQubitLeftOp (n : ℕ) (j : Fin n) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ :=
  coordOp j (M ⊗ₖ (1 : Matrix Bool Bool ℂ))

/-- Single-qubit operator `M` on the second qubit (`2j`) of the `j`-th ancilla pair. -/
noncomputable def pairQubitRightOp (n : ℕ) (j : Fin n) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ :=
  coordOp j ((1 : Matrix Bool Bool ℂ) ⊗ₖ M)

theorem qubitOp_apply {n : ℕ} (j : Fin n) (M : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    qubitOp n j M x y = if ∀ k, k ≠ j → x k = y k then M (x j) (y j) else 0 := by
  rw [qubitOp, coordOp_apply]
  split_ifs <;> rfl

theorem qubitOp_one {n : ℕ} (j : Fin n) : qubitOp n j 1 = 1 := coordOp_one j
theorem qubitOp_mul {n : ℕ} (j : Fin n) (M N : Matrix Bool Bool ℂ) :
    qubitOp n j M * qubitOp n j N = qubitOp n j (M * N) := coordOp_mul j M N
theorem qubitOp_conjTranspose {n : ℕ} (j : Fin n) (M : Matrix Bool Bool ℂ) :
    (qubitOp n j M)ᴴ = qubitOp n j Mᴴ := coordOp_conjTranspose j M
theorem qubitOp_isReflection {n : ℕ} (j : Fin n) {M : Matrix Bool Bool ℂ}
    (hM : IsReflection M) : IsReflection (qubitOp n j M) := coordOp_isReflection j hM
theorem qubitOp_commute {n : ℕ} {i j : Fin n} (hij : i ≠ j) (M N : Matrix Bool Bool ℂ) :
    qubitOp n i M * qubitOp n j N = qubitOp n j N * qubitOp n i M := coordOp_commute hij M N

theorem qubitOp_pauliX_eq_pauliXPow {n : ℕ} (j : Fin n) :
    qubitOp n j pauliX = pauliXPow (Pi.single j true) := by
  ext x y
  rw [qubitOp, coordOp_apply, pauliXPow_apply, pauliX_apply]
  have hiff : (y = x + Pi.single j true) ↔ ((∀ k, k ≠ j → x k = y k) ∧ x j = !y j) := by
    constructor
    · intro h
      refine ⟨fun k hk => ?_, ?_⟩
      · have := congrFun h k
        simp only [Pi.add_apply, Pi.single_eq_of_ne hk] at this
        cases hx : x k <;> cases hy : y k <;> rw [hx, hy] at this <;>
          exact absurd this (by decide)
      · have := congrFun h j
        simp only [Pi.add_apply, Pi.single_eq_same] at this
        cases hx : x j <;> cases hy : y j <;> rw [hx, hy] at this <;>
          first | decide | exact absurd this (by decide)
    · rintro ⟨hrest, hj⟩
      funext k
      by_cases hk : k = j
      · subst hk
        simp only [Pi.add_apply, Pi.single_eq_same]
        cases hx : x k <;> cases hy : y k <;> rw [hx, hy] at hj <;>
          first | decide | exact absurd hj (by decide)
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hk]
        have hxy := hrest k hk
        cases hx : x k <;> cases hy : y k <;> rw [hx, hy] at hxy <;>
          first | decide | exact absurd hxy (by decide)
  by_cases h : y = x + Pi.single j true
  · obtain ⟨h1, h2⟩ := hiff.mp h
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h]
  · by_cases h1 : ∀ k, k ≠ j → x k = y k
    · have h2 : x j ≠ !y j := fun h2 => h (hiff.mpr ⟨h1, h2⟩)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h]
    · rw [ite_eq_right h1, ite_eq_right h]

theorem qubitOp_pauliZ_eq_pauliZPow {n : ℕ} (j : Fin n) :
    qubitOp n j pauliZ = pauliZPow (Pi.single j true) := by
  ext x y
  rw [qubitOp, coordOp_apply, pauliZPow_apply, pauliZ_apply]
  have hdot : Pi.single j true ⬝ᵥ y = y j := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
    simp only [Pi.single_eq_same]
    cases y j <;> decide
  rw [hdot]
  by_cases hxy : x = y
  · subst hxy
    cases x j <;> simp [signVal]
  · by_cases hrest : ∀ k, k ≠ j → x k = y k
    · have hj : x j ≠ y j := fun heq => hxy (funext fun k =>
        if hk : k = j then hk ▸ heq else hrest k hk)
      simp [hxy, hj]
    · simp [hxy, hrest]

theorem pairQubitLeftOp_one {n : ℕ} (j : Fin n) : pairQubitLeftOp n j 1 = 1 := by
  rw [pairQubitLeftOp, one_kronecker_one, coordOp_one]

theorem pairQubitRightOp_one {n : ℕ} (j : Fin n) : pairQubitRightOp n j 1 = 1 := by
  rw [pairQubitRightOp, one_kronecker_one, coordOp_one]

theorem pairQubitLeftOp_mul {n : ℕ} (j : Fin n) (M N : Matrix Bool Bool ℂ) :
    pairQubitLeftOp n j M * pairQubitLeftOp n j N = pairQubitLeftOp n j (M * N) := by
  rw [pairQubitLeftOp, pairQubitLeftOp, pairQubitLeftOp, coordOp_mul, ← mul_kronecker_mul,
    Matrix.mul_one]

theorem pairQubitRightOp_mul {n : ℕ} (j : Fin n) (M N : Matrix Bool Bool ℂ) :
    pairQubitRightOp n j M * pairQubitRightOp n j N = pairQubitRightOp n j (M * N) := by
  rw [pairQubitRightOp, pairQubitRightOp, pairQubitRightOp, coordOp_mul, ← mul_kronecker_mul,
    Matrix.mul_one]

theorem pairQubitLeftOp_conjTranspose {n : ℕ} (j : Fin n) (M : Matrix Bool Bool ℂ) :
    (pairQubitLeftOp n j M)ᴴ = pairQubitLeftOp n j Mᴴ := by
  rw [pairQubitLeftOp, pairQubitLeftOp, coordOp_conjTranspose, conjTranspose_kronecker,
    conjTranspose_one]

theorem pairQubitRightOp_conjTranspose {n : ℕ} (j : Fin n) (M : Matrix Bool Bool ℂ) :
    (pairQubitRightOp n j M)ᴴ = pairQubitRightOp n j Mᴴ := by
  rw [pairQubitRightOp, pairQubitRightOp, coordOp_conjTranspose, conjTranspose_kronecker,
    conjTranspose_one]

theorem pairQubitLeftOp_smul {n : ℕ} (j : Fin n) (c : ℂ) (M : Matrix Bool Bool ℂ) :
    pairQubitLeftOp n j (c • M) = c • pairQubitLeftOp n j M := by
  rw [pairQubitLeftOp, pairQubitLeftOp, Matrix.smul_kronecker, coordOp_smul]

theorem pairQubitLeftOp_neg {n : ℕ} (j : Fin n) (M : Matrix Bool Bool ℂ) :
    pairQubitLeftOp n j (-M) = -pairQubitLeftOp n j M := by
  rw [← neg_one_smul ℂ M, pairQubitLeftOp_smul, neg_one_smul]

theorem pairQubitRightOp_smul {n : ℕ} (j : Fin n) (c : ℂ) (M : Matrix Bool Bool ℂ) :
    pairQubitRightOp n j (c • M) = c • pairQubitRightOp n j M := by
  rw [pairQubitRightOp, pairQubitRightOp, Matrix.kronecker_smul, coordOp_smul]

theorem pairQubitRightOp_neg {n : ℕ} (j : Fin n) (M : Matrix Bool Bool ℂ) :
    pairQubitRightOp n j (-M) = -pairQubitRightOp n j M := by
  rw [← neg_one_smul ℂ M, pairQubitRightOp_smul, neg_one_smul]

theorem pairQubitRightOp_commute_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (M N : Matrix Bool Bool ℂ) :
    pairQubitRightOp n i M * pairQubitRightOp n j N =
      pairQubitRightOp n j N * pairQubitRightOp n i M :=
  coordOp_commute hij _ _

theorem pairQubitLeftOp_isReflection {n : ℕ} (j : Fin n) {M : Matrix Bool Bool ℂ}
    (hM : IsReflection M) : IsReflection (pairQubitLeftOp n j M) :=
  coordOp_isReflection j (hM.kronecker IsReflection.one)

theorem pairQubitRightOp_isReflection {n : ℕ} (j : Fin n) {M : Matrix Bool Bool ℂ}
    (hM : IsReflection M) : IsReflection (pairQubitRightOp n j M) :=
  coordOp_isReflection j (IsReflection.one.kronecker hM)

theorem pairQubitLeftOp_commute_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (M N : Matrix Bool Bool ℂ) :
    pairQubitLeftOp n i M * pairQubitLeftOp n j N =
      pairQubitLeftOp n j N * pairQubitLeftOp n i M :=
  coordOp_commute hij _ _

theorem pairQubitLeftOp_commute_right {n : ℕ} (i j : Fin n)
    (M N : Matrix Bool Bool ℂ) :
    pairQubitLeftOp n i M * pairQubitRightOp n j N =
      pairQubitRightOp n j N * pairQubitLeftOp n i M := by
  by_cases hij : i = j
  · subst hij
    rw [pairQubitLeftOp, pairQubitRightOp, coordOp_mul, coordOp_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  · exact coordOp_commute hij _ _

theorem applyOp_pairQubitLeft_ancillaState {n : ℕ} (j : Fin n) (θ : ℝ)
    (M : Matrix Bool Bool ℂ) (x : Fin n → Bool × Bool) :
    (applyOp (pairQubitLeftOp n j M) (ancillaState n θ)).ofLp x =
      (applyOp (M ⊗ₖ (1 : Matrix Bool Bool ℂ)) (psiTheta θ)).ofLp (x j) *
        ∏ k ∈ Finset.univ.erase j, (psiTheta θ).ofLp (x k) :=
  applyOp_coordOp_prod j (M ⊗ₖ 1) (fun _ => psiTheta θ) x

theorem applyOp_pairQubitRight_ancillaState {n : ℕ} (j : Fin n) (θ : ℝ)
    (M : Matrix Bool Bool ℂ) (x : Fin n → Bool × Bool) :
    (applyOp (pairQubitRightOp n j M) (ancillaState n θ)).ofLp x =
      (applyOp ((1 : Matrix Bool Bool ℂ) ⊗ₖ M) (psiTheta θ)).ofLp (x j) *
        ∏ k ∈ Finset.univ.erase j, (psiTheta θ).ofLp (x k) :=
  applyOp_coordOp_prod j (1 ⊗ₖ M) (fun _ => psiTheta θ) x

theorem applyOp_pairQubitLeft_eq_right_pauliX {n : ℕ} (j : Fin n) :
    applyOp (pairQubitLeftOp n j pauliX) (ancillaState n (Real.pi / 4)) =
      applyOp (pairQubitRightOp n j pauliX) (ancillaState n (Real.pi / 4)) := by
  ext x
  rw [applyOp_pairQubitLeft_ancillaState, applyOp_pairQubitRight_ancillaState,
    psiTheta_pi_div_four, applyOp_pauliX_kronecker_bell]

theorem applyOp_pairQubitLeft_eq_right_pauliZ {n : ℕ} (j : Fin n) :
    applyOp (pairQubitLeftOp n j pauliZ) (ancillaState n (Real.pi / 4)) =
      applyOp (pairQubitRightOp n j pauliZ) (ancillaState n (Real.pi / 4)) := by
  ext x
  rw [applyOp_pairQubitLeft_ancillaState, applyOp_pairQubitRight_ancillaState,
    psiTheta_pi_div_four, applyOp_pauliZ_kronecker_bell]

theorem applyOp_pairQubitLeft_eq_neg_right_pauliY {n : ℕ} (j : Fin n) :
    applyOp (pairQubitLeftOp n j pauliY) (ancillaState n (Real.pi / 4)) =
      -applyOp (pairQubitRightOp n j pauliY) (ancillaState n (Real.pi / 4)) := by
  ext x
  simp only [PiLp.neg_apply]
  rw [applyOp_pairQubitLeft_ancillaState, applyOp_pairQubitRight_ancillaState,
    psiTheta_pi_div_four, applyOp_pauliY_kronecker_bell]
  simp

/-! ### Stone–von Neumann theorem for `n` pairs of Pauli reflections -/

/-- Ordered product `∏_{j : Fin n} (if a j then R j else 1)` of pairwise commuting reflections. -/
private noncomputable def orderedProd {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (R : Fin n → Matrix κ κ ℂ) (a : Fin n → Bool) : Matrix κ κ ℂ :=
  (List.finRange n).foldl (fun acc j => if a j then acc * R j else acc) 1

private theorem orderedProd_step {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (R : Fin n → Matrix κ κ ℂ) (a : Fin n → Bool) (l : List (Fin n)) (init : Matrix κ κ ℂ) :
    l.foldl (fun acc j => if a j then acc * R j else acc) init =
      init * l.foldl (fun acc j => if a j then acc * R j else acc) 1 := by
  induction l generalizing init with
  | nil => simp
  | cons j tl ih =>
    simp only [List.foldl_cons]
    by_cases h : a j = true
    · simp only [h, ↓reduceIte, Matrix.one_mul]
      rw [ih (init * R j), ih (R j), Matrix.mul_assoc]
    · simp only [h]
      exact ih init

private theorem foldl_commute_of_forall {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (R : Fin n → Matrix κ κ ℂ) (a : Fin n → Bool) (l : List (Fin n)) (M : Matrix κ κ ℂ)
    (hM : ∀ j ∈ l, a j = true → R j * M = M * R j) :
    l.foldl (fun acc j => if a j then acc * R j else acc) 1 * M =
      M * l.foldl (fun acc j => if a j then acc * R j else acc) 1 := by
  induction l with
  | nil => simp
  | cons j tl ih =>
    simp only [List.foldl_cons]
    have htl := ih fun k hk => hM k (List.mem_cons_of_mem j hk)
    by_cases h : a j = true
    · simp only [h, ↓reduceIte, Matrix.one_mul]
      rw [orderedProd_step R a tl (R j), Matrix.mul_assoc, htl, ← Matrix.mul_assoc,
        hM j List.mem_cons_self h, Matrix.mul_assoc]
    · simp only [h]
      exact htl

private theorem foldl_isHermitian {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {R : Fin n → Matrix κ κ ℂ} (hR : ∀ j, IsReflection (R j))
    (hcomm : ∀ i j, R i * R j = R j * R i) (a : Fin n → Bool) (l : List (Fin n)) :
    (l.foldl (fun acc j => if a j then acc * R j else acc) 1).IsHermitian := by
  induction l with
  | nil => exact isHermitian_one
  | cons j tl ih =>
    simp only [List.foldl_cons]
    by_cases h : a j = true
    · simp only [h, ↓reduceIte, Matrix.one_mul]
      rw [orderedProd_step R a tl (R j), IsHermitian, conjTranspose_mul, ih.eq,
        (hR j).conjTranspose_eq]
      exact foldl_commute_of_forall R a tl (R j) fun k _ _ => hcomm k j
    · simp only [h]
      exact ih

private theorem foldl_mul_foldl {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {R : Fin n → Matrix κ κ ℂ} (hR : ∀ j, IsReflection (R j))
    (hcomm : ∀ i j, R i * R j = R j * R i) (a b : Fin n → Bool) (l : List (Fin n)) :
    l.foldl (fun acc j => if a j then acc * R j else acc) 1 *
      l.foldl (fun acc j => if b j then acc * R j else acc) 1 =
      l.foldl (fun acc j => if (a + b) j then acc * R j else acc) 1 := by
  induction l with
  | nil => simp
  | cons j tl ih =>
    simp only [List.foldl_cons]
    by_cases ha : a j = true <;> by_cases hb : b j = true
    · have hab : (a + b) j = false := by
        simp only [Pi.add_apply, ha, hb]; decide
      rw [ite_eq_left ha, ite_eq_left hb, ite_eq_right (by simp [hab]),
        Matrix.one_mul,
        orderedProd_step R a tl (R j), orderedProd_step R b tl (R j)]
      calc R j * tl.foldl (fun acc k => if a k then acc * R k else acc) 1 *
              (R j * tl.foldl (fun acc k => if b k then acc * R k else acc) 1)
          = R j * (tl.foldl (fun acc k => if a k then acc * R k else acc) 1 * R j) *
              tl.foldl (fun acc k => if b k then acc * R k else acc) 1 := by
            simp only [Matrix.mul_assoc]
        _ = (R j * R j) * (tl.foldl (fun acc k => if a k then acc * R k else acc) 1 *
              tl.foldl (fun acc k => if b k then acc * R k else acc) 1) := by
            rw [foldl_commute_of_forall R a tl (R j) (fun k _ _ => hcomm k j)]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [(hR j).mul_self, Matrix.one_mul, ih]
    · have hb' : b j = false := Bool.eq_false_iff.mpr hb
      have hab : (a + b) j = true := by
        simp only [Pi.add_apply, ha, hb']; decide
      rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left hab, Matrix.one_mul,
        orderedProd_step R a tl (R j), orderedProd_step R (a + b) tl (R j),
        Matrix.mul_assoc, ih]
    · have ha' : a j = false := Bool.eq_false_iff.mpr ha
      have hab : (a + b) j = true := by
        simp only [Pi.add_apply, ha', hb]; decide
      rw [ite_eq_right ha, ite_eq_left hb, ite_eq_left hab, Matrix.one_mul,
        orderedProd_step R b tl (R j), orderedProd_step R (a + b) tl (R j),
        ← Matrix.mul_assoc,
        foldl_commute_of_forall R a tl (R j) (fun k _ _ => hcomm k j),
        Matrix.mul_assoc, ih]
    · have ha' : a j = false := Bool.eq_false_iff.mpr ha
      have hb' : b j = false := Bool.eq_false_iff.mpr hb
      have hab : (a + b) j = false := by
        simp only [Pi.add_apply, ha', hb']; decide
      rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right (by simp [hab])]
      exact ih

private theorem foldl_zero {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (R : Fin n → Matrix κ κ ℂ) (l : List (Fin n)) :
    l.foldl (fun acc j => if (0 : Fin n → Bool) j then acc * R j else acc) 1 = 1 := by
  induction l with
  | nil => rfl
  | cons j tl ih => simp only [List.foldl_cons, Pi.zero_apply]; exact ih

private theorem foldl_single {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (R : Fin n → Matrix κ κ ℂ) (i : Fin n) (l : List (Fin n)) (hl : l.Nodup) :
    l.foldl (fun acc j => if (Pi.single i true : Fin n → Bool) j then acc * R j else acc) 1 =
      if i ∈ l then R i else 1 := by
  induction l with
  | nil => simp
  | cons j tl ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same, ↓reduceIte, Matrix.one_mul, true_or]
      rw [orderedProd_step _ _ tl (R j), ih hl.2, ite_eq_right hl.1, Matrix.mul_one]
    · rw [ite_eq_right (by simp [Pi.single_eq_of_ne hji])]
      have hmem : (i = j ∨ i ∈ tl) ↔ i ∈ tl := by simp [Ne.symm hji]
      rw [ite_congr (propext hmem) (fun _ => rfl) (fun _ => rfl)]
      exact ih hl.2

private theorem foldl_anticomm_single {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X Z : Fin n → Matrix κ κ ℂ}
    (hanti : ∀ j, Z j * X j = -(X j * Z j))
    (hcommXZ : ∀ i j, i ≠ j → Z i * X j = X j * Z i)
    (a : Fin n → Bool) (i : Fin n) (l : List (Fin n)) (hl : l.Nodup) :
    Z i * l.foldl (fun acc j => if a j then acc * X j else acc) 1 =
      (if i ∈ l ∧ a i = true then (-1 : ℂ) else 1) •
        (l.foldl (fun acc j => if a j then acc * X j else acc) 1 * Z i) := by
  induction l with
  | nil => simp
  | cons j tl ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons, List.mem_cons]
    by_cases ha : a j = true
    · simp only [ha, ↓reduceIte, Matrix.one_mul]
      rw [orderedProd_step X a tl (X j)]
      by_cases hij : i = j
      · subst hij
        simp only [true_or, ha, and_self, ↓reduceIte]
        have htl := ih hl.2
        simp only [hl.1, false_and, ↓reduceIte, one_smul] at htl
        calc Z i * (X i * tl.foldl (fun acc k => if a k then acc * X k else acc) 1)
            = (Z i * X i) * tl.foldl (fun acc k => if a k then acc * X k else acc) 1 := by
              rw [Matrix.mul_assoc]
          _ = -(X i * (Z i * tl.foldl (fun acc k => if a k then acc * X k else acc) 1)) := by
              rw [hanti i, Matrix.neg_mul, Matrix.mul_assoc]
          _ = (-1 : ℂ) •
                (X i * tl.foldl (fun acc k => if a k then acc * X k else acc) 1 * Z i) := by
              rw [htl, ← Matrix.mul_assoc]; simp
      · have htl := ih hl.2
        simp only [hij, false_or]
        calc Z i * (X j * tl.foldl (fun acc k => if a k then acc * X k else acc) 1)
            = (Z i * X j) * tl.foldl (fun acc k => if a k then acc * X k else acc) 1 := by
              rw [Matrix.mul_assoc]
          _ = X j * (Z i * tl.foldl (fun acc k => if a k then acc * X k else acc) 1) := by
              rw [hcommXZ i j hij, Matrix.mul_assoc]
          _ = _ := by rw [htl, Matrix.mul_smul, Matrix.mul_assoc]
    · simp only [ha]
      have htl := ih hl.2
      by_cases hij : i = j
      · subst hij
        have h1 : ¬ ((i = i ∨ i ∈ tl) ∧ a i = true) := fun h => ha h.2
        have h2 : ¬ (i ∈ tl ∧ a i = true) := fun h => ha h.2
        rw [ite_eq_right h1]
        rw [ite_eq_right h2] at htl
        exact htl
      · simpa [hij] using htl

private theorem foldl_Z_mul_X {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X Z : Fin n → Matrix κ κ ℂ}
    (hanti : ∀ j, Z j * X j = -(X j * Z j))
    (hcommXZ : ∀ i j, i ≠ j → Z i * X j = X j * Z i)
    (a b : Fin n → Bool) (l : List (Fin n)) (hl : l.Nodup) :
    l.foldl (fun acc j => if b j then acc * Z j else acc) 1 * orderedProd X a =
      (∏ j ∈ l.toFinset, if b j && a j then (-1 : ℂ) else 1) •
        (orderedProd X a * l.foldl (fun acc j => if b j then acc * Z j else acc) 1) := by
  induction l with
  | nil => simp
  | cons j tl ih =>
    rw [List.nodup_cons] at hl
    have hj_not : j ∉ tl.toFinset := by simpa using hl.1
    simp only [List.foldl_cons]
    rw [List.toFinset_cons, Finset.prod_insert hj_not]
    by_cases hb : b j = true
    · simp only [hb, ↓reduceIte, Matrix.one_mul, Bool.true_and]
      rw [orderedProd_step Z b tl (Z j)]
      have htl := ih hl.2
      have h1 : Z j * orderedProd X a =
          (if a j = true then (-1 : ℂ) else 1) • (orderedProd X a * Z j) := by
        simpa [orderedProd, List.mem_finRange] using
          foldl_anticomm_single hanti hcommXZ a j (List.finRange n) (List.nodup_finRange n)
      calc Z j * tl.foldl (fun acc k => if b k then acc * Z k else acc) 1 * orderedProd X a
          = Z j * (tl.foldl (fun acc k => if b k then acc * Z k else acc) 1 * orderedProd X a) := by
            rw [Matrix.mul_assoc]
        _ = Z j * ((∏ k ∈ tl.toFinset, if b k && a k then (-1 : ℂ) else 1) •
              (orderedProd X a * tl.foldl (fun acc k => if b k then acc * Z k else acc) 1)) := by
            rw [htl]
        _ = (∏ k ∈ tl.toFinset, if b k && a k then (-1 : ℂ) else 1) •
              ((Z j * orderedProd X a) *
                tl.foldl (fun acc k => if b k then acc * Z k else acc) 1) := by
            rw [Matrix.mul_smul, Matrix.mul_assoc]
        _ = _ := by
            rw [h1, Matrix.smul_mul, smul_smul, mul_comm, Matrix.mul_assoc]
    · have hb' : b j = false := Bool.eq_false_iff.mpr hb
      rw [ite_eq_right hb, hb']
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact ih hl.2

private theorem prod_sign_eq_signVal_dot {n : ℕ} (a b : Fin n → Bool) :
    (∏ j : Fin n, if b j && a j then (-1 : ℂ) else 1) = (signVal (a ⬝ᵥ b) : ℂ) := by
  have h1 : ∀ j : Fin n,
      (if b j && a j then (-1 : ℂ) else 1) = (signVal (a j && b j) : ℂ) := fun j => by
    cases a j <;> cases b j <;> simp [signVal]
  simp_rw [h1, ← Complex.ofReal_prod]
  congr 1
  have hdot : a ⬝ᵥ b = ∑ j : Fin n, (a j && b j) := rfl
  rw [hdot]
  clear h1 hdot
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [signVal]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    change signVal (a j && b j) * ∏ x ∈ s, signVal (a x && b x) =
      signVal ((a j && b j) ^^ ∑ x ∈ s, (a x && b x))
    rw [ih, signVal_xor]

/-- Build a `Cslib.Quantum.PauliRep (Fin n) κ` from `n` pairs of anticommuting reflections
that pairwise commute across distinct qubits. -/
noncomputable def pauliRepOfReflections {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X Z : Fin n → Matrix κ κ ℂ)
    (hX : ∀ j, IsReflection (X j)) (hZ : ∀ j, IsReflection (Z j))
    (hanti : ∀ j, anticommutator (X j) (Z j) = 0)
    (hcommXX : ∀ i j, i ≠ j → commutator (X i) (X j) = 0)
    (hcommZZ : ∀ i j, i ≠ j → commutator (Z i) (Z j) = 0)
    (hcommXZ : ∀ i j, i ≠ j → commutator (X i) (Z j) = 0) :
    PauliRep (Fin n) κ where
  X := orderedProd X
  Z := orderedProd Z
  isHermitian_X a := foldl_isHermitian hX (fun i j => by
    by_cases h : i = j
    · subst h; rfl
    · exact commutator_eq_zero_iff.mp (hcommXX i j h)) a _
  isHermitian_Z b := foldl_isHermitian hZ (fun i j => by
    by_cases h : i = j
    · subst h; rfl
    · exact commutator_eq_zero_iff.mp (hcommZZ i j h)) b _
  X_mul a a' := foldl_mul_foldl hX (fun i j => by
    by_cases h : i = j
    · subst h; rfl
    · exact commutator_eq_zero_iff.mp (hcommXX i j h)) a a' _
  Z_mul b b' := foldl_mul_foldl hZ (fun i j => by
    by_cases h : i = j
    · subst h; rfl
    · exact commutator_eq_zero_iff.mp (hcommZZ i j h)) b b' _
  X_zero := foldl_zero X _
  Z_zero := foldl_zero Z _
  Z_mul_X a b := by
    have hanti' : ∀ j, Z j * X j = -(X j * Z j) := fun j => by
      have h := anticommutator_eq_zero_iff.mp (hanti j)
      simpa [neg_neg] using congrArg Neg.neg h.symm
    have hcommZX : ∀ i j, i ≠ j → Z i * X j = X j * Z i := fun i j hij =>
      (commutator_eq_zero_iff.mp (hcommXZ j i hij.symm)).symm
    have h := foldl_Z_mul_X hanti' hcommZX a b (List.finRange n) (List.nodup_finRange n)
    have hfin : (List.finRange n).toFinset = Finset.univ := by
      ext j; simp
    rw [hfin, prod_sign_eq_signVal_dot] at h
    exact h

/-- **Stone–von Neumann for `n` pairs of Pauli reflections** ([CRSV16, Theorem 2.3]):
any `n` pairs of reflections `(X_j, Z_j)` with `{X_j, Z_j} = 0` and `[P_i, Q_j] = 0` (`i ≠ j`)
are unitarily equivalent to `(σ^x_j ⊗ 1, σ^z_j ⊗ 1)` on `(ℂ^2)^{⊗ n} ⊗ ℂ^L`. -/
theorem exists_unitary_of_pauli_reflections {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X Z : Fin n → Matrix κ κ ℂ)
    (hX : ∀ j, IsReflection (X j)) (hZ : ∀ j, IsReflection (Z j))
    (hanti : ∀ j, anticommutator (X j) (Z j) = 0)
    (hcommXX : ∀ i j, i ≠ j → commutator (X i) (X j) = 0)
    (hcommZZ : ∀ i j, i ≠ j → commutator (Z i) (Z j) = 0)
    (hcommXZ : ∀ i j, i ≠ j → commutator (X i) (Z j) = 0) :
    ∃ (L : Finset κ) (U : Matrix ((Fin n → Bool) × L) κ ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ j, U * X j * Uᴴ = qubitOp n j pauliX ⊗ₖ (1 : Matrix L L ℂ)) ∧
      (∀ j, U * Z j * Uᴴ = qubitOp n j pauliZ ⊗ₖ (1 : Matrix L L ℂ)) := by
  let R := pauliRepOfReflections X Z hX hZ hanti hcommXX hcommZZ hcommXZ
  obtain ⟨L, Φ, hΦ1, hΦ2, hΦX, hΦZ⟩ := R.exists_unitary_eq_pauli
  refine ⟨L, Φᴴ, ?_, ?_, ?_, ?_⟩
  · rwa [conjTranspose_conjTranspose]
  · rwa [conjTranspose_conjTranspose]
  · intro j
    have hXj : R.X (Pi.single j true) = X j := by
      change orderedProd X (Pi.single j true) = X j
      rw [orderedProd, foldl_single X j _ (List.nodup_finRange n),
        ite_eq_left (List.mem_finRange j)]
    have h := hΦX (Pi.single j true)
    rw [hXj, ← qubitOp_pauliX_eq_pauliXPow] at h
    rw [h, conjTranspose_conjTranspose]
    calc Φᴴ * (Φ * (qubitOp n j pauliX ⊗ₖ (1 : Matrix L L ℂ)) * Φᴴ) * Φ
        = (Φᴴ * Φ) * (qubitOp n j pauliX ⊗ₖ (1 : Matrix L L ℂ)) * (Φᴴ * Φ) := by
          simp only [Matrix.mul_assoc]
      _ = qubitOp n j pauliX ⊗ₖ (1 : Matrix L L ℂ) := by
          rw [hΦ1, Matrix.one_mul, Matrix.mul_one]
  · intro j
    have hZj : R.Z (Pi.single j true) = Z j := by
      change orderedProd Z (Pi.single j true) = Z j
      rw [orderedProd, foldl_single Z j _ (List.nodup_finRange n),
        ite_eq_left (List.mem_finRange j)]
    have h := hΦZ (Pi.single j true)
    rw [hZj, ← qubitOp_pauliZ_eq_pauliZPow] at h
    rw [h, conjTranspose_conjTranspose]
    calc Φᴴ * (Φ * (qubitOp n j pauliZ ⊗ₖ (1 : Matrix L L ℂ)) * Φᴴ) * Φ
        = (Φᴴ * Φ) * (qubitOp n j pauliZ ⊗ₖ (1 : Matrix L L ℂ)) * (Φᴴ * Φ) := by
          simp only [Matrix.mul_assoc]
      _ = qubitOp n j pauliZ ⊗ₖ (1 : Matrix L L ℂ) := by
          rw [hΦ1, Matrix.one_mul, Matrix.mul_one]

end Papers.arxiv_1610_00771
