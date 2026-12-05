module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Isaac L. Chuang,
   "Hamiltonian Simulation by Qubitization", arXiv:1610.06546, https://arxiv.org/abs/1610.06546,
   DOI: https://doi.org/10.22331/q-2019-07-12-163. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Core Definitions for Hamiltonian Simulation by Qubitization

Canonical definitions and basic algebraic/spectral API for Guang Hao Low and Isaac L. Chuang,
*"Hamiltonian Simulation by Qubitization"* (`arXiv:1610.06546`), built on `Mathlib` matrices,
spectral theory, and operator norms, `TauCeti.pauli`, and `CslibFrontier`'s quantum state and
density-matrix foundations.

## Main definitions

* `signalOp`: block-encoded signal operator `⟨G | U | G⟩` extracted from a unitary `U` on
  `α × σ` and ancilla state `G : EuclideanSpace ℂ α` (Sec. 2, Eq. 1).
* `hermitianPart`: Hermitian component `(C + Cᴴ) / 2` of a complex operator (Thm. 1 & Thm. 3).
* `signalProj`, `signalReflection`, `walkIterate`: projection `|G⟩⟨G| ⊗ I`, reflection
  `2|G⟩⟨G| - I`, and qubitization iterate `W = (2|G⟩⟨G| - I) S U` (Sec. 3, Eq. 6).
* `phaseReflection`, `phasedIterate`: partial reflection `Z_φ` and phased iterate `W_φ`
  (Sec. 4, Eq. 11 & Lemma 1), alongside `phaseReflectionLit` for the literal sign-typo witness.
* `hermitianFunc`: spectral functional calculus `f[H]` for a Hermitian matrix `H` (Sec. 2, Eq. 2).
* `pauliPhi`, `su2Rot`, `su2Seq`, `su2RotTheta`, `su2SeqTheta`: single-qubit `SU(2)` rotations and
  products (Sec. 4.1–4.2, Eq. 13 & Eq. 15).
* `ketPlus`, `ketMinus`, `qspCtrl`, `qspZRot`, `qspStep`, `qspPair`, `qspSeq`, `qspProject`:
  quantum signal processing circuit `V_{φ⃗}` and `⟨+|_b V_{φ⃗} |+⟩_b` projection (Sec. 4.2, Eq. 17).
* `optQueryComplexity`, `claimedQueryComplexity`: sharp optimal query complexity
  `t + log(1/ε) / log(e + log(1/ε)/t)` and the literal expression `t + log(1/ε) / log(log(1/ε))`.

## Main results

* `toEuclideanCLM_adjoint`, `isHermitian_hermitianPart`, `norm_toEuclideanCLM_signalOp_le_one`,
  `signalProj_mul_self`, `walkIterate_mem_unitaryGroup`, `phaseReflection_mem_unitaryGroup`,
  `qspSeq_mem_unitaryGroup`: foundational algebraic, unitarity, and norm API reused across all
  downstream sections.
-/

public section

open scoped ComplexOrder Kronecker Matrix ComplexConjugate
open Cslib.Quantum

namespace Papers.arxiv_1610_06546

section SignalOperators

variable {α σ : Type*}

/-- The signal operator `⟨G | U | G⟩` encoded in the top-left block of a matrix `U` on
`α × σ` flagged by an ancilla state `G : EuclideanSpace ℂ α` (`arXiv:1610.06546`, Sec. 2). -/
noncomputable def signalOp [Fintype α] (G : EuclideanSpace ℂ α) (U : Matrix (α × σ) (α × σ) ℂ) :
    Matrix σ σ ℂ :=
  Matrix.of fun i j => ∑ a : α, ∑ b : α, star (G.ofLp a) * U (a, i) (b, j) * G.ofLp b

@[simp]
theorem signalOp_apply [Fintype α] (G : EuclideanSpace ℂ α) (U : Matrix (α × σ) (α × σ) ℂ)
    (i j : σ) :
    signalOp G U i j = ∑ a : α, ∑ b : α, star (G.ofLp a) * U (a, i) (b, j) * G.ofLp b := by
  rfl

/-- Linearity of `signalOp` in the matrix argument (addition). -/
@[simp]
theorem signalOp_add [Fintype α] (G : EuclideanSpace ℂ α) (U V : Matrix (α × σ) (α × σ) ℂ) :
    signalOp G (U + V) = signalOp G U + signalOp G V := by
  ext i j
  simp only [signalOp_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Linearity of `signalOp` in the matrix argument (scalar multiplication). -/
@[simp]
theorem signalOp_smul [Fintype α] (G : EuclideanSpace ℂ α) (c : ℂ)
    (U : Matrix (α × σ) (α × σ) ℂ) :
    signalOp G (c • U) = c • signalOp G U := by
  ext i j
  simp only [signalOp_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The conjugate transpose of `signalOp G U` is `signalOp G Uᴴ`. -/
@[simp]
theorem signalOp_conjTranspose [Fintype α] (G : EuclideanSpace ℂ α)
    (U : Matrix (α × σ) (α × σ) ℂ) :
    (signalOp G U)ᴴ = signalOp G Uᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, signalOp_apply, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The signal operator of the identity is `‖G‖² • 1`. -/
theorem signalOp_one [Fintype α] [DecidableEq α] [DecidableEq σ] (G : EuclideanSpace ℂ α) :
    signalOp G (1 : Matrix (α × σ) (α × σ) ℂ) = ((‖G‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix σ σ ℂ) := by
  ext i j
  simp only [signalOp_apply, Matrix.one_apply, Prod.mk.injEq, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [and_true, ↓reduceIte, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ]
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj']
  · simp [hij]

/-- For a unit ancilla state `‖G‖ = 1`, `signalOp G 1 = 1`. -/
theorem signalOp_one_of_norm_eq_one [Fintype α] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) :
    signalOp G (1 : Matrix (α × σ) (α × σ) ℂ) = 1 := by
  rw [signalOp_one, hG]
  simp

/-- The signal operator of a Kronecker product `A ⊗ₖ B` is `⟨G | A | G⟩ • B`. -/
theorem signalOp_kronecker [Fintype α] (G : EuclideanSpace ℂ α) (A : Matrix α α ℂ)
    (B : Matrix σ σ ℂ) :
    signalOp G (A ⊗ₖ B) =
      (∑ a : α, ∑ b : α, star (G.ofLp a) * A a b * G.ofLp b) • B := by
  ext i j
  simp only [signalOp_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Inner product characterization: `⟨ψ, signalOp G U φ⟩ = ⟨G ⊗ ψ, U (G ⊗ φ)⟩`. -/
theorem inner_signalOp [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) (U : Matrix (α × σ) (α × σ) ℂ)
    (ψ φ : EuclideanSpace ℂ σ) :
    inner ℂ ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U) φ) =
      inner ℂ (prodState G ψ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U (prodState G φ)) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
    dotProduct, Matrix.mulVec, Pi.star_apply, signalOp_apply, prodState_apply,
    Fintype.sum_prod_type, star_mul']
  calc ∑ i : σ,
        (∑ j : σ, (∑ a : α, ∑ b : α, star (G.ofLp a) * U (a, i) (b, j) * G.ofLp b) * φ.ofLp j) *
          star (ψ.ofLp i)
      = ∑ i : σ, ∑ j : σ, ∑ a : α, ∑ b : α,
          star (G.ofLp a) * U (a, i) (b, j) * G.ofLp b * φ.ofLp j * star (ψ.ofLp i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ a : α, ∑ i : σ, ∑ b : α, ∑ j : σ,
          U (a, i) (b, j) * (G.ofLp b * φ.ofLp j) * (star (G.ofLp a) * star (ψ.ofLp i)) := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext j
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ a : α, ∑ i : σ,
          (∑ b : α, ∑ j : σ, U (a, i) (b, j) * (G.ofLp b * φ.ofLp j)) *
            (star (G.ofLp a) * star (ψ.ofLp i)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]

/-- Spectral (L2 operator) norm of `signalOp G U` is bounded by `‖G‖² * ‖U‖`. -/
theorem norm_toEuclideanCLM_signalOp_le [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) (U : Matrix (α × σ) (α × σ) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U)‖ ≤
      ‖G‖ ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_
  set v := Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U) φ
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    positivity
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hsq : ‖v‖ ^ 2 ≤ (‖G‖ ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * ‖φ‖) * ‖v‖ := by
      have h1 : (‖v‖ ^ 2 : ℝ) = ‖inner ℂ v v‖ := by
        rw [inner_self_eq_norm_sq_to_K]
        simp
      rw [h1]
      dsimp only [v]
      rw [inner_signalOp]
      calc ‖inner ℂ (prodState G v) (Matrix.toEuclideanCLM (𝕜 := ℂ) U (prodState G φ))‖
          ≤ ‖prodState G v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U (prodState G φ)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖prodState G v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * ‖prodState G φ‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = (‖G‖ * ‖v‖) * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * (‖G‖ * ‖φ‖)) := by
            rw [norm_prodState, norm_prodState]
        _ = (‖G‖ ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * ‖φ‖) * ‖v‖ := by ring
    nlinarith

/-- Spectral norm of a unitary matrix is at most `1`. -/
theorem norm_toEuclideanCLM_unitary_le_one [Fintype σ] [DecidableEq σ] {U : Matrix σ σ ℂ}
    (hU : U ∈ Matrix.unitaryGroup σ ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact ((Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v).le

/-- Spectral norm of `signalOp G U` is at most `1` for unit `G` and unitary `U` (Sec. 2). -/
theorem norm_toEuclideanCLM_signalOp_le_one [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) {U : Matrix (α × σ) (α × σ) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U)‖ ≤ 1 := by
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U)‖
      ≤ ‖G‖ ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ := norm_toEuclideanCLM_signalOp_le G U
    _ ≤ 1 ^ 2 * 1 := by
        rw [hG]
        gcongr
        exact norm_toEuclideanCLM_unitary_le_one hU
    _ = 1 := by ring

/-- The Hermitian part `(C + Cᴴ) / 2` of a complex matrix `C` (`arXiv:1610.06546`, Thm. 1). -/
noncomputable def hermitianPart (C : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  (2⁻¹ : ℂ) • (C + Cᴴ)

/-- `hermitianPart C` entrywise formula. -/
theorem hermitianPart_apply (C : Matrix σ σ ℂ) (i j : σ) :
    hermitianPart C i j = (2⁻¹ : ℂ) * (C i j + Cᴴ i j) := by
  rfl

/-- `Matrix.toEuclideanCLM` respects adjoints: `(toEuclideanCLM A).adjoint = toEuclideanCLM Aᴴ`. -/
theorem toEuclideanCLM_adjoint [Fintype σ] [DecidableEq σ] (A : Matrix σ σ ℂ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) A).adjoint = Matrix.toEuclideanCLM (𝕜 := ℂ) Aᴴ := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose]

/-- `hermitianPart C` is always Hermitian. -/
theorem isHermitian_hermitianPart (C : Matrix σ σ ℂ) : (hermitianPart C).IsHermitian := by
  unfold hermitianPart Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  simp [add_comm]

/-- For a Hermitian matrix `H`, `hermitianPart H = H`. -/
theorem hermitianPart_eq_self {H : Matrix σ σ ℂ} (hH : H.IsHermitian) :
    hermitianPart H = H := by
  unfold hermitianPart
  rw [hH.eq, ← two_smul ℂ H, smul_smul]
  norm_num

/-- Spectral norm of `hermitianPart C` is bounded by the spectral norm of `C`. -/
theorem norm_toEuclideanCLM_hermitianPart_le [Fintype σ] [DecidableEq σ] (C : Matrix σ σ ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (hermitianPart C)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) C‖ := by
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (hermitianPart C) =
      (2⁻¹ : ℂ) • (Matrix.toEuclideanCLM (𝕜 := ℂ) C +
        Matrix.toEuclideanCLM (𝕜 := ℂ) Cᴴ) := by
    simp [hermitianPart, map_smul, map_add]
  rw [h1, norm_smul]
  have hhalf : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ := by norm_num
  have hadj : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Cᴴ‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) C‖ := by
    let _ : NormedAddCommGroup (Matrix σ σ ℂ) := Matrix.instL2OpNormedAddCommGroup
    rw [← Matrix.cstar_norm_def, ← Matrix.cstar_norm_def, Matrix.l2_opNorm_conjTranspose]
  rw [hhalf]
  calc (2 : ℝ)⁻¹ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) C + Matrix.toEuclideanCLM (𝕜 := ℂ) Cᴴ‖
      ≤ (2 : ℝ)⁻¹ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) C‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Cᴴ‖) := by
        gcongr
        exact norm_add_le _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) C‖ := by rw [hadj]; ring

/-- Orthogonal projection `|G⟩⟨G| ⊗ I_s` onto the signal subspace `H_G`. -/
noncomputable def signalProj (σ : Type*) [DecidableEq σ] (G : EuclideanSpace ℂ α) :
    Matrix (α × σ) (α × σ) ℂ :=
  pureState G ⊗ₖ (1 : Matrix σ σ ℂ)

/-- Entrywise formula for `signalProj σ G`. -/
theorem signalProj_apply [DecidableEq σ] (G : EuclideanSpace ℂ α) (p q : α × σ) :
    signalProj σ G p q = G.ofLp p.1 * star (G.ofLp q.1) * (if p.2 = q.2 then 1 else 0) := by
  simp [signalProj, pureState_apply, Matrix.one_apply]

/-- `signalProj σ G` is Hermitian. -/
theorem isHermitian_signalProj (σ : Type*) [DecidableEq σ] (G : EuclideanSpace ℂ α) :
    (signalProj σ G).IsHermitian := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.conjTranspose_apply, signalProj_apply, star_mul', star_star]
  by_cases h : i = j
  · subst h
    simp [mul_comm]
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/-- `signalProj σ G` is idempotent when `‖G‖ = 1`. -/
theorem signalProj_mul_self [Fintype α] [Fintype σ] [DecidableEq σ] {G : EuclideanSpace ℂ α}
    (hG : ‖G‖ = 1) : signalProj σ G * signalProj σ G = signalProj σ G := by
  unfold signalProj
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, pureState_apply]
  calc ∑ k : α, G.ofLp a * star (G.ofLp k) * (G.ofLp k * star (G.ofLp b))
      = G.ofLp a * star (G.ofLp b) * ∑ k : α, star (G.ofLp k) * G.ofLp k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = G.ofLp a * star (G.ofLp b) * ((‖G‖ ^ 2 : ℝ) : ℂ) := by
        congr 1
        rw [EuclideanSpace.norm_sq_eq]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj']
    _ = G.ofLp a * star (G.ofLp b) := by rw [hG]; simp

/-- Action of `signalProj σ G` on `prodState G ψ`: fixes `|G⟩ ⊗ |ψ⟩` when `‖G‖ = 1`. -/
theorem signalProj_mulVec_prodState [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) (ψ : EuclideanSpace ℂ σ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) (prodState G ψ) = prodState G ψ := by
  ext ⟨a, i⟩
  rw [Matrix.ofLp_toEuclideanCLM, signalProj, kronecker_mulVec_prodState, Matrix.one_mulVec,
    prodState_apply]
  dsimp only
  congr 1
  simp only [Matrix.mulVec, dotProduct, pureState_apply]
  calc ∑ b : α, G.ofLp a * star (G.ofLp b) * G.ofLp b
      = G.ofLp a * ∑ b : α, star (G.ofLp b) * G.ofLp b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = G.ofLp a * ((‖G‖ ^ 2 : ℝ) : ℂ) := by
        congr 1
        rw [EuclideanSpace.norm_sq_eq]
        push_cast
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj']
    _ = G.ofLp a := by rw [hG]; simp

/-- Action of `signalProj σ G` on `U (G ⊗ ψ)` yields `G ⊗ (signalOp G U) ψ`. -/
theorem signalProj_mulVec_apply_prodState [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) (U : Matrix (α × σ) (α × σ) ℂ) (ψ : EuclideanSpace ℂ σ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U (prodState G ψ)) =
      prodState G (Matrix.toEuclideanCLM (𝕜 := ℂ) (signalOp G U) ψ) := by
  ext ⟨a, i⟩
  simp only [Matrix.ofLp_toEuclideanCLM, prodState_apply, Matrix.mulVec, dotProduct,
    signalProj_apply, signalOp_apply, Fintype.sum_prod_type]
  calc ∑ c : α, ∑ k : σ,
        G.ofLp a * star (G.ofLp c) * (if i = k then 1 else 0) *
          ∑ d : α, ∑ j : σ, U (c, k) (d, j) * (G.ofLp d * ψ.ofLp j)
      = ∑ c : α, G.ofLp a * star (G.ofLp c) *
          ∑ d : α, ∑ j : σ, U (c, i) (d, j) * (G.ofLp d * ψ.ofLp j) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [Ne.symm hki]
        · simp
    _ = ∑ c : α, ∑ d : α, ∑ j : σ,
          G.ofLp a * star (G.ofLp c) * U (c, i) (d, j) * G.ofLp d * ψ.ofLp j := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = G.ofLp a * ∑ j : σ,
          (∑ c : α, ∑ d : α, star (G.ofLp c) * U (c, i) (d, j) * G.ofLp d) * ψ.ofLp j := by
        rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext c
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring

/-- `signalProj σ G * U * signalProj σ G = pureState G ⊗ₖ signalOp G U`. -/
theorem signalProj_mul_mul_signalProj [Fintype α] [Fintype σ] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) (U : Matrix (α × σ) (α × σ) ℂ) :
    signalProj σ G * U * signalProj σ G = pureState G ⊗ₖ signalOp G U := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, signalProj_apply, pureState_apply, signalOp_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  calc ∑ d : α, ∑ l : σ,
        (∑ c : α, ∑ k : σ,
          G.ofLp a * star (G.ofLp c) * (if i = k then 1 else 0) * U (c, k) (d, l)) *
          (G.ofLp d * star (G.ofLp b) * (if l = j then 1 else 0))
      = ∑ d : α,
          (∑ c : α, G.ofLp a * star (G.ofLp c) * U (c, i) (d, j)) *
            (G.ofLp d * star (G.ofLp b)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [Ne.symm hki]
          · simp
        · intro l _ hlj; simp [hlj]
        · simp
    _ = G.ofLp a * star (G.ofLp b) *
          ∑ c : α, ∑ d : α, star (G.ofLp c) * U (c, i) (d, j) * G.ofLp d := by
        rw [Finset.mul_sum]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring

/-- The reflection `2 |G⟩⟨G| ⊗ I - I` about the signal subspace `H_G` (Sec. 3, Eq. 6). -/
noncomputable def signalReflection (σ : Type*) [DecidableEq α] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) : Matrix (α × σ) (α × σ) ℂ :=
  (2 : ℂ) • signalProj σ G - 1

/-- `signalReflection σ G` is Hermitian. -/
theorem isHermitian_signalReflection (σ : Type*) [DecidableEq α] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) : (signalReflection σ G).IsHermitian := by
  unfold signalReflection Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    (isHermitian_signalProj σ G).eq]
  simp

/-- `signalReflection σ G` is involutive when `‖G‖ = 1`. -/
theorem signalReflection_mul_self [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) :
    signalReflection σ G * signalReflection σ G = 1 := by
  unfold signalReflection
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    signalProj_mul_self hG, smul_smul]
  norm_num
  have h4 : (4 : ℂ) • signalProj σ G - (2 : ℂ) • signalProj σ G - (2 : ℂ) • signalProj σ G = 0 := by
    rw [← sub_smul, ← sub_smul]
    norm_num
  calc (4 : ℂ) • signalProj σ G - (2 : ℂ) • signalProj σ G - ((2 : ℂ) • signalProj σ G - 1)
      = ((4 : ℂ) • signalProj σ G - (2 : ℂ) • signalProj σ G -
          (2 : ℂ) • signalProj σ G) + 1 := by abel
    _ = 1 := by rw [h4, zero_add]

/-- `signalReflection σ G` is unitary when `‖G‖ = 1`. -/
theorem signalReflection_mem_unitaryGroup [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) :
    signalReflection σ G ∈ Matrix.unitaryGroup (α × σ) ℂ :=
  (isHermitian_signalReflection σ G).mem_unitaryGroup_of_mul_self (signalReflection_mul_self hG)

/-- `signalReflection σ G` fixes `prodState G ψ` when `‖G‖ = 1`. -/
theorem signalReflection_mulVec_prodState [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) (ψ : EuclideanSpace ℂ σ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G) (prodState G ψ) = prodState G ψ := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G) (prodState G ψ) =
      (2 : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) (prodState G ψ) -
        prodState G ψ := by
    simp [signalReflection, map_sub, map_smul]
  rw [h, signalProj_mulVec_prodState hG, two_smul, add_sub_cancel_right]

/-- `signalReflection σ G` negates vectors annihilated by `signalProj σ G`. -/
theorem signalReflection_mulVec_of_proj_eq_zero [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (G : EuclideanSpace ℂ α) {v : EuclideanSpace ℂ (α × σ)}
    (hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v = 0) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G) v = -v := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalReflection σ G) v =
      (2 : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v - v := by
    simp [signalReflection, map_sub, map_smul]
  rw [h, hv, smul_zero, zero_sub]

/-- `signalOp G (signalReflection σ G * V) = signalOp G V` when `‖G‖ = 1`. -/
theorem signalOp_signalReflection_mul [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) (V : Matrix (α × σ) (α × σ) ℂ) :
    signalOp G (signalReflection σ G * V) = signalOp G V := by
  have hproj : signalProj σ G * signalReflection σ G = signalProj σ G := by
    unfold signalReflection
    rw [mul_sub, mul_smul_comm, signalProj_mul_self hG, Matrix.mul_one, two_smul,
      add_sub_cancel_right]
  have h1 : pureState G ⊗ₖ signalOp G (signalReflection σ G * V) =
      pureState G ⊗ₖ signalOp G V := by
    rw [← signalProj_mul_mul_signalProj, ← signalProj_mul_mul_signalProj,
      ← Matrix.mul_assoc (signalProj σ G), hproj]
  have hGne : ∃ a : α, G.ofLp a ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : G = 0 := by ext a; exact h a
    rw [h0, norm_zero] at hG
    norm_num at hG
  obtain ⟨a, ha⟩ := hGne
  have hpa : pureState G a a ≠ 0 := by
    rw [pureState_apply]
    exact mul_ne_zero ha (star_ne_zero.mpr ha)
  ext i j
  have hij := congr_fun (congr_fun h1 (a, i)) (a, j)
  simp only [Matrix.kroneckerMap_apply] at hij
  exact mul_left_cancel₀ hpa hij

/-- The qubitization iterate `W = (2|G⟩⟨G| - I) S U` (`arXiv:1610.06546`, Sec. 3, Eq. 6). -/
noncomputable def walkIterate [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) (S U : Matrix (α × σ) (α × σ) ℂ) :
    Matrix (α × σ) (α × σ) ℂ :=
  signalReflection σ G * S * U

/-- Factorization formula for `walkIterate G S U`. -/
theorem walkIterate_eq [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) (S U : Matrix (α × σ) (α × σ) ℂ) :
    walkIterate G S U = signalReflection σ G * S * U := by
  rfl

/-- `walkIterate G S U` is unitary whenever `‖G‖ = 1` and `S, U` are unitary. -/
theorem walkIterate_mem_unitaryGroup [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1)
    {S U : Matrix (α × σ) (α × σ) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (α × σ) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (α × σ) ℂ) :
    walkIterate G S U ∈ Matrix.unitaryGroup (α × σ) ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (signalReflection_mem_unitaryGroup hG) hS) hU

/-- Partial reflection `Z_φ = (e^{-iφ} - 1) |G⟩⟨G| ⊗ I + I` about `|G⟩` by angle `φ`
(`arXiv:1610.06546`, Sec. 4, Lemma 1 / Eq. 12; see `README.md` Formalization Notes for the
sign correction relative to the literal expression in `main.tex:466`). -/
noncomputable def phaseReflection (σ : Type*) [DecidableEq α] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) (φ : ℝ) : Matrix (α × σ) (α × σ) ℂ :=
  (Complex.exp (-Complex.I * φ) - 1) • signalProj σ G + 1

/-- Literal formula `Z_φ^{lit} = (1 + e^{-iφ}) |G⟩⟨G| ⊗ I - I` printed in `main.tex:466`,
retained explicitly for the sign-discrepancy witness theorem. -/
noncomputable def phaseReflectionLit (σ : Type*) [DecidableEq α] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) (φ : ℝ) : Matrix (α × σ) (α × σ) ℂ :=
  (1 + Complex.exp (-Complex.I * φ)) • signalProj σ G - 1

/-- Entrywise formula for `phaseReflectionLit`. -/
theorem phaseReflectionLit_apply [DecidableEq α] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) (φ : ℝ) (p q : α × σ) :
    phaseReflectionLit σ G φ p q =
      (1 + Complex.exp (-Complex.I * φ)) * signalProj σ G p q -
        (1 : Matrix (α × σ) (α × σ) ℂ) p q := by
  rfl

/-- Action of `phaseReflectionLit` on vectors annihilated by `signalProj`: multiplies by `-1`. -/
theorem phaseReflectionLit_mulVec_of_proj_eq_zero [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (G : EuclideanSpace ℂ α) (φ : ℝ)
    {v : EuclideanSpace ℂ (α × σ)}
    (hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v = 0) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflectionLit σ G φ) v = -v := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflectionLit σ G φ) v =
      (1 + Complex.exp (-Complex.I * φ)) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v - v := by
    simp [phaseReflectionLit, map_sub, map_smul]
  rw [h, hv, smul_zero, zero_sub]

/-- `phaseReflection σ G φ` is unitary when `‖G‖ = 1`. -/
theorem phaseReflection_mem_unitaryGroup [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) (φ : ℝ) :
    phaseReflection σ G φ ∈ Matrix.unitaryGroup (α × σ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold phaseReflection
  have hstar : star (Complex.exp (-Complex.I * φ)) = Complex.exp (Complex.I * φ) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [mul_comm]
  have hmul : Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * φ) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (isHermitian_signalProj σ G).eq, star_sub, star_one, hstar]
  rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    smul_mul_assoc, mul_smul_comm, signalProj_mul_self hG, smul_smul]
  have hcoeff :
      (Complex.exp (-Complex.I * φ) - 1) * (Complex.exp (Complex.I * φ) - 1) +
        (Complex.exp (-Complex.I * φ) - 1) + (Complex.exp (Complex.I * φ) - 1) = 0 := by
    linear_combination hmul
  calc ((Complex.exp (-Complex.I * φ) - 1) * (Complex.exp (Complex.I * φ) - 1)) • signalProj σ G +
        (Complex.exp (-Complex.I * φ) - 1) • signalProj σ G +
        ((Complex.exp (Complex.I * φ) - 1) • signalProj σ G + 1)
      = (((Complex.exp (-Complex.I * φ) - 1) * (Complex.exp (Complex.I * φ) - 1) +
          (Complex.exp (-Complex.I * φ) - 1) + (Complex.exp (Complex.I * φ) - 1)) •
          signalProj σ G) + 1 := by
        rw [add_smul, add_smul]
        abel
    _ = 1 := by rw [hcoeff, zero_smul, zero_add]

/-- Action of `phaseReflection σ G φ` on `|G⟩ ⊗ |ψ⟩`: multiplies by `e^{-iφ}`. -/
theorem phaseReflection_mulVec_prodState [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) (φ : ℝ) (ψ : EuclideanSpace ℂ σ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G φ) (prodState G ψ) =
      Complex.exp (-Complex.I * φ) • prodState G ψ := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G φ) (prodState G ψ) =
      (Complex.exp (-Complex.I * φ) - 1) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) (prodState G ψ) + prodState G ψ := by
    simp [phaseReflection, map_add, map_smul]
  rw [h, signalProj_mulVec_prodState hG, sub_smul, one_smul, sub_add_cancel]

/-- Action of `phaseReflection σ G φ` on vectors orthogonal to `H_G`: acts as identity. -/
theorem phaseReflection_mulVec_of_proj_eq_zero [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (G : EuclideanSpace ℂ α) (φ : ℝ)
    {v : EuclideanSpace ℂ (α × σ)}
    (hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v = 0) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G φ) v = v := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) (phaseReflection σ G φ) v =
      (Complex.exp (-Complex.I * φ) - 1) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (signalProj σ G) v + v := by
    simp [phaseReflection, map_add, map_smul]
  rw [h, hv, smul_zero, zero_add]

/-- The phased iterate `W_φ = Z_{φ - π/2} W Z_{-φ + π/2}` (`arXiv:1610.06546`, Sec. 4, Lemma 1). -/
noncomputable def phasedIterate [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) (W : Matrix (α × σ) (α × σ) ℂ) (φ : ℝ) :
    Matrix (α × σ) (α × σ) ℂ :=
  phaseReflection σ G (φ - Real.pi / 2) * W * phaseReflection σ G (-φ + Real.pi / 2)

/-- Factorization formula for `phasedIterate`. -/
theorem phasedIterate_eq [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    (G : EuclideanSpace ℂ α) (W : Matrix (α × σ) (α × σ) ℂ) (φ : ℝ) :
    phasedIterate G W φ =
      phaseReflection σ G (φ - Real.pi / 2) * W * phaseReflection σ G (-φ + Real.pi / 2) := by
  rfl

/-- `phasedIterate G W φ` is unitary whenever `‖G‖ = 1` and `W` is unitary. -/
theorem phasedIterate_mem_unitaryGroup [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
    {G : EuclideanSpace ℂ α} (hG : ‖G‖ = 1) {W : Matrix (α × σ) (α × σ) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (α × σ) ℂ) (φ : ℝ) :
    phasedIterate G W φ ∈ Matrix.unitaryGroup (α × σ) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (phaseReflection_mem_unitaryGroup hG _) hW)
    (phaseReflection_mem_unitaryGroup hG _)

end SignalOperators

section SpectralCalculus

variable {α σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Operator function `f[H]` of a Hermitian matrix `H`, defined via its spectral decomposition
`H = U diag(λ) Uᴴ` (`arXiv:1610.06546`, Sec. 2, Eq. 2). -/
noncomputable def hermitianFunc {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (f : ℝ → ℂ) :
    Matrix σ σ ℂ :=
  (hH.eigenvectorUnitary : Matrix σ σ ℂ) *
    Matrix.diagonal (fun j => f (hH.eigenvalues j)) *
    star (hH.eigenvectorUnitary : Matrix σ σ ℂ)

/-- Action of `hermitianFunc hH f` on the `j`-th eigenvector of `H`. -/
theorem hermitianFunc_mulVec_eigenvectorBasis {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    (f : ℝ → ℂ) (j : σ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (hermitianFunc hH f) (hH.eigenvectorBasis j) =
      f (hH.eigenvalues j) • hH.eigenvectorBasis j := by
  ext i
  rw [Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply, smul_eq_mul, hermitianFunc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hH.star_eigenvectorUnitary_mulVec]
  have hdiag : Matrix.diagonal (fun k => f (hH.eigenvalues k)) *ᵥ Pi.single j (1 : ℂ) =
      f (hH.eigenvalues j) • Pi.single j (1 : ℂ) := by
    ext k
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  rw [hdiag, Matrix.mulVec_smul, hH.eigenvectorUnitary_mulVec, Pi.smul_apply, smul_eq_mul]

/-- `hermitianFunc hH` preserves addition. -/
theorem hermitianFunc_add {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (f g : ℝ → ℂ) :
    hermitianFunc hH (fun x => f x + g x) = hermitianFunc hH f + hermitianFunc hH g := by
  unfold hermitianFunc
  have hd : Matrix.diagonal (fun j => f (hH.eigenvalues j) + g (hH.eigenvalues j)) =
      Matrix.diagonal (fun j => f (hH.eigenvalues j)) +
        Matrix.diagonal (fun j => g (hH.eigenvalues j)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hd, Matrix.mul_add, Matrix.add_mul]

/-- `hermitianFunc hH` preserves multiplication. -/
theorem hermitianFunc_mul {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (f g : ℝ → ℂ) :
    hermitianFunc hH (fun x => f x * g x) = hermitianFunc hH f * hermitianFunc hH g := by
  unfold hermitianFunc
  have hU : star (hH.eigenvectorUnitary : Matrix σ σ ℂ) *
      (hH.eigenvectorUnitary : Matrix σ σ ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  calc (hH.eigenvectorUnitary : Matrix σ σ ℂ) *
        Matrix.diagonal (fun j => f (hH.eigenvalues j) * g (hH.eigenvalues j)) *
        star (hH.eigenvectorUnitary : Matrix σ σ ℂ)
      = (hH.eigenvectorUnitary : Matrix σ σ ℂ) *
          (Matrix.diagonal (fun j => f (hH.eigenvalues j)) *
            Matrix.diagonal (fun j => g (hH.eigenvalues j))) *
          star (hH.eigenvectorUnitary : Matrix σ σ ℂ) := by
        rw [Matrix.diagonal_mul_diagonal]
    _ = (hH.eigenvectorUnitary : Matrix σ σ ℂ) *
          Matrix.diagonal (fun j => f (hH.eigenvalues j)) *
          (star (hH.eigenvectorUnitary : Matrix σ σ ℂ) *
            (hH.eigenvectorUnitary : Matrix σ σ ℂ)) *
          Matrix.diagonal (fun j => g (hH.eigenvalues j)) *
          star (hH.eigenvectorUnitary : Matrix σ σ ℂ) := by
        rw [hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `hermitianFunc hH (fun _ => 1) = 1`. -/
theorem hermitianFunc_one {H : Matrix σ σ ℂ} (hH : H.IsHermitian) :
    hermitianFunc hH (fun _ => 1) = 1 := by
  unfold hermitianFunc
  rw [Matrix.diagonal_one, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop

/-- `hermitianFunc hH (fun x => x) = H`. -/
theorem hermitianFunc_id {H : Matrix σ σ ℂ} (hH : H.IsHermitian) :
    hermitianFunc hH (fun x => (x : ℂ)) = H := by
  conv_rhs => rw [hH.spectral_theorem]
  rfl

/-- Spectral characterization of `Matrix.exp ((-I * t) • H)` as `hermitianFunc hH`. -/
theorem hermitianFunc_exp {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (t : ℝ) :
    hermitianFunc hH (fun lam => Complex.exp (-Complex.I * lam * t)) =
      NormedSpace.exp ((-Complex.I * t) • H) := by
  have h1 : (hH.eigenvectorUnitary : Matrix σ σ ℂ) *
      star (hH.eigenvectorUnitary : Matrix σ σ ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  have h2 : star (hH.eigenvectorUnitary : Matrix σ σ ℂ) *
      (hH.eigenvectorUnitary : Matrix σ σ ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hU_unit : IsUnit (hH.eigenvectorUnitary : Matrix σ σ ℂ) :=
    ⟨⟨_, _, h1, h2⟩, rfl⟩
  have hinv : (hH.eigenvectorUnitary : Matrix σ σ ℂ)⁻¹ =
      star (hH.eigenvectorUnitary : Matrix σ σ ℂ) :=
    Matrix.inv_eq_right_inv h1
  have hH_eq : (-Complex.I * t) • H =
      (hH.eigenvectorUnitary : Matrix σ σ ℂ) *
        Matrix.diagonal (fun j => -Complex.I * (hH.eigenvalues j : ℂ) * t) *
        (hH.eigenvectorUnitary : Matrix σ σ ℂ)⁻¹ := by
    rw [hinv]
    conv_lhs => rw [hH.spectral_theorem]
    change (-Complex.I * t) • ((hH.eigenvectorUnitary : Matrix σ σ ℂ) *
      Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix σ σ ℂ)) = _
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]; ring
    · simp [h]
  rw [hH_eq, Matrix.exp_conj _ _ hU_unit, hinv, Matrix.exp_diagonal]
  unfold hermitianFunc
  congr 2
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Pi.exp_def]
    exact congr_fun Complex.exp_eq_exp_ℂ _
  · simp [h]

/-- `NormedSpace.exp ((-I * t) • H)` is unitary for Hermitian `H` and real `t`. -/
theorem exp_neg_I_smul_mem_unitaryGroup {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * t) • H) ∈ Matrix.unitaryGroup σ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← hermitianFunc_exp hH t]
  have hconj : (hermitianFunc hH (fun lam => Complex.exp (-Complex.I * lam * t)))ᴴ =
      hermitianFunc hH (fun lam => Complex.exp (Complex.I * lam * t)) := by
    unfold hermitianFunc
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    · simp [h]
  rw [hconj, ← hermitianFunc_mul]
  have h1 : (fun lam : ℝ => Complex.exp (-Complex.I * lam * t) *
      Complex.exp (Complex.I * lam * t)) = fun _ => 1 := by
    funext lam
    rw [← Complex.exp_add]
    have h0 : -Complex.I * (lam : ℂ) * t + Complex.I * (lam : ℂ) * t = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [h1, hermitianFunc_one]

/-- Eigenvalues of a Hermitian contraction lie in `[-1, 1]`. -/
theorem abs_eigenvalues_le_one {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    (hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ ≤ 1) (j : σ) :
    |hH.eigenvalues j| ≤ 1 := by
  have hv := hH.mulVec_eigenvectorBasis j
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis j) =
      (hH.eigenvalues j : ℂ) • hH.eigenvectorBasis j := by
    ext i
    rw [Matrix.ofLp_toEuclideanCLM, hv, PiLp.smul_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul]
  have h2 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) H)
    (hH.eigenvectorBasis j)
  rw [h1, norm_smul, hH.eigenvectorBasis.orthonormal.1 j, mul_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs] at h2
  exact h2.trans hnorm

/-- `hermitianFunc hH (fun _ => 0) = 0`. -/
theorem hermitianFunc_zero {H : Matrix σ σ ℂ} (hH : H.IsHermitian) :
    hermitianFunc hH (fun _ => 0) = 0 := by
  unfold hermitianFunc
  simp

/-- `hermitianFunc hH` depends only on the values of `f` at the eigenvalues of `H`. -/
theorem hermitianFunc_congr_eigenvalues {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    {f g : ℝ → ℂ} (hfg : ∀ j : σ, f (hH.eigenvalues j) = g (hH.eigenvalues j)) :
    hermitianFunc hH f = hermitianFunc hH g := by
  unfold hermitianFunc
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp [hfg]
  · simp [h]

/-- Conjugate transpose of `hermitianFunc hH f` conjugates `f`. -/
theorem hermitianFunc_conjTranspose {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (f : ℝ → ℂ) :
    (hermitianFunc hH f)ᴴ = hermitianFunc hH (fun x => star (f x)) := by
  unfold hermitianFunc
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  rfl

/-- `hermitianFunc hH f` is Hermitian whenever `f` is real-valued on the eigenvalues of `H`. -/
theorem isHermitian_hermitianFunc_of_star_eq {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    {f : ℝ → ℂ} (hf : ∀ j : σ, star (f (hH.eigenvalues j)) = f (hH.eigenvalues j)) :
    (hermitianFunc hH f).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianFunc_conjTranspose]
  exact hermitianFunc_congr_eigenvalues hH hf

/-- `hermitianFunc hH` of a nonnegative real function is positive semidefinite. -/
theorem posSemidef_hermitianFunc_of_nonneg {H : Matrix σ σ ℂ} (hH : H.IsHermitian)
    {f : ℝ → ℝ} (hf : ∀ j : σ, 0 ≤ f (hH.eigenvalues j)) :
    (hermitianFunc hH (fun x => (f x : ℂ))).PosSemidef := by
  have hHerm : (hermitianFunc hH (fun x => (f x : ℂ))).IsHermitian :=
    isHermitian_hermitianFunc_of_star_eq hH fun _ => by simp
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x => ?_⟩
  set v := (WithLp.equiv 2 (σ → ℂ)).symm x
  have hv_eq : star x ⬝ᵥ hermitianFunc hH (fun t => (f t : ℂ)) *ᵥ x =
      inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (hermitianFunc hH (fun t => (f t : ℂ))) v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
    simp only [dotProduct, Pi.star_apply, v]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hv_eq]
  have hv_exp := (hH.eigenvectorBasis.sum_repr' v).symm
  conv_rhs => rw [hv_exp]
  rw [map_sum, sum_inner]
  have hsum : ∑ j : σ, inner ℂ (inner ℂ (hH.eigenvectorBasis j) v • hH.eigenvectorBasis j)
        (∑ k : σ, Matrix.toEuclideanCLM (𝕜 := ℂ) (hermitianFunc hH (fun t => (f t : ℂ)))
          (inner ℂ (hH.eigenvectorBasis k) v • hH.eigenvectorBasis k)) =
      ∑ j : σ, (f (hH.eigenvalues j) : ℂ) *
        ((‖inner ℂ (hH.eigenvectorBasis j) v‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    rw [Finset.sum_eq_single j]
    · rw [map_smul, hermitianFunc_mulVec_eigenvectorBasis, smul_smul, inner_smul_left,
        inner_smul_right, (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) j j]
      simp only [↓reduceIte, mul_one]
      rw [← mul_assoc, Complex.conj_mul', mul_comm, ← Complex.ofReal_pow]
    · intro k _ hkj
      rw [map_smul, hermitianFunc_mulVec_eigenvectorBasis, smul_smul, inner_smul_left,
        inner_smul_right, hH.eigenvectorBasis.orthonormal.2 hkj.symm]
      ring
    · simp
  rw [hsum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [← Complex.ofReal_mul, Complex.le_def]
  simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im]
  exact ⟨mul_nonneg (hf j) (sq_nonneg _), trivial⟩

/-- The signal-subspace eigenstate `|G_{λ_j}⟩ = |G⟩ ⊗ |λ_j⟩` (Sec. 2, Eq. 2 & Sec. 3, Eq. 6). -/
noncomputable def eigenSubspaceVec (G : EuclideanSpace ℂ α) {H : Matrix σ σ ℂ}
    (hH : H.IsHermitian) (j : σ) : EuclideanSpace ℂ (α × σ) :=
  prodState G (hH.eigenvectorBasis j)

/-- Characterization of `eigenSubspaceVec`. -/
theorem eigenSubspaceVec_eq (G : EuclideanSpace ℂ α) {H : Matrix σ σ ℂ}
    (hH : H.IsHermitian) (j : σ) :
    eigenSubspaceVec G hH j = prodState G (hH.eigenvectorBasis j) := by
  rfl

/-- Unnormalized orthogonal partner `λ_j |G_{λ_j}⟩ - (S U) |G_{λ_j}⟩` (Sec. 3, Eq. 6). -/
noncomputable def eigenSubspacePerpRaw [Fintype α] [DecidableEq α] (G : EuclideanSpace ℂ α)
    (S U : Matrix (α × σ) (α × σ) ℂ) {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (j : σ) :
    EuclideanSpace ℂ (α × σ) :=
  (hH.eigenvalues j : ℂ) • eigenSubspaceVec G hH j -
    Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH j)

/-- Characterization of `eigenSubspacePerpRaw`. -/
theorem eigenSubspacePerpRaw_eq [Fintype α] [DecidableEq α] (G : EuclideanSpace ℂ α)
    (S U : Matrix (α × σ) (α × σ) ℂ) {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (j : σ) :
    eigenSubspacePerpRaw G S U hH j =
      (hH.eigenvalues j : ℂ) • eigenSubspaceVec G hH j -
        Matrix.toEuclideanCLM (𝕜 := ℂ) (S * U) (eigenSubspaceVec G hH j) := by
  rfl

/-- Normalized orthogonal partner `|G_{λ_j}^⊥⟩` for `|λ_j| < 1` (Sec. 3, Eq. 6). -/
noncomputable def eigenSubspacePerp [Fintype α] [DecidableEq α] (G : EuclideanSpace ℂ α)
    (S U : Matrix (α × σ) (α × σ) ℂ) {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (j : σ) :
    EuclideanSpace ℂ (α × σ) :=
  ((Real.sqrt (1 - hH.eigenvalues j ^ 2))⁻¹ : ℂ) • eigenSubspacePerpRaw G S U hH j

/-- Characterization of `eigenSubspacePerp`. -/
theorem eigenSubspacePerp_eq [Fintype α] [DecidableEq α] (G : EuclideanSpace ℂ α)
    (S U : Matrix (α × σ) (α × σ) ℂ) {H : Matrix σ σ ℂ} (hH : H.IsHermitian) (j : σ) :
    eigenSubspacePerp G S U hH j =
      ((Real.sqrt (1 - hH.eigenvalues j ^ 2))⁻¹ : ℂ) • eigenSubspacePerpRaw G S U hH j := by
  rfl

end SpectralCalculus

section SU2AndQSP

/-- Pauli-X matrix on `Fin 2`, built from `TauCeti.pauli`. -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Pauli-Y matrix on `Fin 2`, built from `TauCeti.pauli`. -/
noncomputable def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- Pauli-Z matrix on `Fin 2`, built from `TauCeti.pauli`. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Rotated Pauli matrix `σ_φ = cos(φ) σ_x + sin(φ) σ_y` (`arXiv:1610.06546`, Sec. 4, Eq. 15). -/
noncomputable def pauliPhi (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![Real.cos φ, Real.sin φ, 0]

/-- Explicit entries of `pauliX`. -/
theorem pauliX_apply (i j : Fin 2) :
    pauliX i j = if i = j then 0 else 1 := by
  unfold pauliX
  rw [TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit entries of `pauliY`. -/
theorem pauliY_apply (i j : Fin 2) :
    pauliY i j = if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0 := by
  unfold pauliY
  rw [TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit entries of `pauliZ`. -/
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  unfold pauliZ
  rw [TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

private theorem exp_neg_I_mul_real (φ : ℝ) :
    Complex.exp (-(Complex.I * (φ : ℂ))) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
  have h := Complex.exp_mul_I (-(φ : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg] at h
  have heq : -(φ : ℂ) * Complex.I = -(Complex.I * (φ : ℂ)) := by ring
  rw [heq] at h
  rw [h, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

private theorem exp_I_mul_real (φ : ℝ) :
    Complex.exp (Complex.I * φ) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
  have h := Complex.exp_mul_I (φ : ℂ)
  rw [mul_comm] at h
  rw [h, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Explicit entries of `pauliPhi φ`: `0` on diagonal, `e^{-iφ}` at `(0,1)`, `e^{iφ}` at `(1,0)`. -/
theorem pauliPhi_apply (φ : ℝ) (i j : Fin 2) :
    pauliPhi φ i j =
      if i = 0 ∧ j = 1 then Complex.exp (-Complex.I * φ)
      else if i = 1 ∧ j = 0 then Complex.exp (Complex.I * φ)
      else 0 := by
  unfold pauliPhi
  rw [TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp [exp_neg_I_mul_real, exp_I_mul_real]

/-- `pauliPhi φ = cos(φ) • pauliX + sin(φ) • pauliY`. -/
theorem pauliPhi_eq_cos_sin (φ : ℝ) :
    pauliPhi φ = (Real.cos φ : ℂ) • pauliX + (Real.sin φ : ℂ) • pauliY := by
  ext i j
  rw [pauliPhi_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    pauliX_apply, pauliY_apply]
  fin_cases i <;> fin_cases j <;> simp [exp_neg_I_mul_real, exp_I_mul_real]
  ring

/-- `pauliPhi φ` squares to the identity matrix. -/
theorem pauliPhi_mul_self (φ : ℝ) : pauliPhi φ * pauliPhi φ = 1 := by
  unfold pauliPhi
  rw [TauCeti.pauli_mul_self]
  have h1 : (![Real.cos φ, Real.sin φ, 0] ⬝ᵥ ![Real.cos φ, Real.sin φ, 0] : ℝ) = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [Real.cos_sq_add_sin_sq φ]
  rw [h1]
  simp

/-- `pauliPhi φ` is Hermitian for every `φ : ℝ`. -/
theorem pauliPhi_isHermitian (φ : ℝ) : (pauliPhi φ).IsHermitian :=
  TauCeti.isHermitian_pauli ![Real.cos φ, Real.sin φ, 0]

/-- `pauliPhi (φ + π) = -pauliPhi φ`. -/
theorem pauliPhi_add_pi (φ : ℝ) : pauliPhi (φ + Real.pi) = -pauliPhi φ := by
  rw [pauliPhi_eq_cos_sin, pauliPhi_eq_cos_sin, Real.cos_add_pi, Real.sin_add_pi]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Complex.ofReal_neg,
    smul_eq_mul]
  ring

/-- Single `SU(2)` phased-iterate rotation in the `x ∈ [-1, 1]` parameterization
(`arXiv:1610.06546`, Sec. 4.1, Eq. 11 & Eq. 13). -/
noncomputable def su2Rot (φ x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (x : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) • pauliPhi φ

/-- Formula for `su2Rot`. -/
theorem su2Rot_eq (φ x : ℝ) :
    su2Rot φ x = (x : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) • pauliPhi φ := by
  rfl

/-- Single `SU(2)` rotation `e^{-i (θ/2) σ_φ}` in the angle `θ` parameterization
(`arXiv:1610.06546`, Sec. 4.2, Eq. 17). -/
noncomputable def su2RotTheta (φ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliPhi φ

/-- Formula for `su2RotTheta`. -/
theorem su2RotTheta_eq (φ θ : ℝ) :
    su2RotTheta φ θ = (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliPhi φ := by
  rfl

/-- `su2RotTheta φ θ` is unitary for all `φ, θ : ℝ`. -/
theorem su2RotTheta_mem_unitaryGroup (φ θ : ℝ) :
    su2RotTheta φ θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold su2RotTheta
  have hH : (pauliPhi φ).IsHermitian := TauCeti.isHermitian_pauli _
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq]
  simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul,
    sub_neg_eq_add]
  rw [sub_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  simp only [Matrix.one_mul, Matrix.mul_one, pauliPhi_mul_self, smul_smul]
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · simp only [hij, ↓reduceIte, mul_zero]
    ring

/-- Matrix exponential formula `NormedSpace.exp ((-I * (θ/2)) • pauliPhi φ) = su2RotTheta φ θ`. -/
theorem exp_pauliPhi_eq_su2RotTheta (φ θ : ℝ) :
    NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliPhi φ) = su2RotTheta φ θ := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let eP : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  let eM : ℂ := Complex.exp (-(Complex.I * (φ : ℂ)))
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j =>
      if i = 0 then s else if j = 0 then s * eP else -(s * eP)
  have hs2 : s * s = (2⁻¹ : ℂ) := by
    dsimp only [s]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstar_s : star s = s := by simp [s]
  have hstar_e : star eP = eM := by
    dsimp only [eP, eM]
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  have hemul : eP * eM = 1 := by
    dsimp only [eP, eM]
    rw [← Complex.exp_add]; simp
  have hemul' : eM * eP = 1 := by
    dsimp only [eP, eM]
    rw [← Complex.exp_add]; simp
  have hU1 : U * Uᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
      U, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [hstar_s, hstar_e]
    · linear_combination 2 * hs2
    · linear_combination (2 * eP * eM) * hs2 + hemul
  have hU2 : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
      U, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [hstar_s, hstar_e]
    · linear_combination (1 + eM * eP) * hs2 + (2⁻¹ : ℂ) * hemul'
    · linear_combination (1 - eM * eP) * hs2 - (2⁻¹ : ℂ) * hemul'
    · linear_combination (1 - eM * eP) * hs2 - (2⁻¹ : ℂ) * hemul'
    · linear_combination (1 + eM * eP) * hs2 + (2⁻¹ : ℂ) * hemul'
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hU1, hU2⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU1
  let a : ℂ := Complex.I * ((θ / 2 : ℝ) : ℂ)
  have hdiag : (-a) • pauliPhi φ = U * Matrix.diagonal ![-a, a] * U⁻¹ := by
    rw [hU_inv]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, pauliPhi_apply, Fin.sum_univ_two, U, Matrix.of_apply,
      smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [hstar_s, hstar_e]
    · linear_combination (2 * a * eM) * hs2
    · linear_combination (2 * a * eP) * hs2
  have ha_eq : (-Complex.I * ((θ / 2 : ℝ) : ℂ)) = -a := by dsimp only [a]; ring
  rw [ha_eq, hdiag, Matrix.exp_conj _ _ hU_unit, hU_inv, Matrix.exp_diagonal]
  have hce : (Real.cos (θ / 2) : ℂ) = (Complex.exp (-a) + Complex.exp a) / 2 := by
    dsimp only [a]; rw [exp_neg_I_mul_real, exp_I_mul_real]; ring
  have hse : Complex.I * Complex.sin ((θ : ℂ) / 2) = (Complex.exp a - Complex.exp (-a)) / 2 := by
    have h1 : Complex.sin ((θ : ℂ) / 2) = (Real.sin (θ / 2) : ℂ) := by
      rw [Complex.ofReal_sin]; push_cast; rfl
    rw [h1]
    dsimp only [a]; rw [exp_neg_I_mul_real, exp_I_mul_real]; ring
  have hexp0 : NormedSpace.exp (-a) = Complex.exp (-a) :=
    (congr_fun Complex.exp_eq_exp_ℂ (-a)).symm
  have hexp1 : NormedSpace.exp a = Complex.exp a :=
    (congr_fun Complex.exp_eq_exp_ℂ a).symm
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Pi.exp_def,
    Fin.sum_univ_two, U, Matrix.of_apply, su2RotTheta, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, pauliPhi_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · simp [hstar_s, hexp0, hexp1, hce]
    linear_combination (Complex.exp (-a) + Complex.exp a) * hs2
  · simp [hstar_s, hstar_e, hexp0, hexp1]
    linear_combination (Complex.exp (-a) - Complex.exp a) * eM * hs2 + eM * hse
  · simp [hstar_s, hexp0, hexp1]
    linear_combination (Complex.exp (-a) - Complex.exp a) * eP * hs2 + eP * hse
  · simp [hstar_s, hstar_e, hexp0, hexp1, hce]
    linear_combination (Complex.exp (-a) + Complex.exp a) * (eP * eM) * hs2 +
      ((Complex.exp (-a) + Complex.exp a) / 2) * hemul

/-- Product `W_{φ_L} ⋯ W_{φ_2} W_{φ_1}` of `SU(2)` rotations parameterized by `x ∈ [-1, 1]`
(`arXiv:1610.06546`, Sec. 4.1, Eq. 13). Lists are ordered `[φ₁, φ₂, ..., φ_L]` so that
`su2Seq (phis ++ [φ]) x = su2Rot φ x * su2Seq phis x`. -/
noncomputable def su2Seq : List ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | [], _ => 1
  | φ :: rest, x => su2Seq rest x * su2Rot φ x

@[simp]
theorem su2Seq_nil (x : ℝ) : su2Seq [] x = 1 := by rfl

@[simp]
theorem su2Seq_cons (φ : ℝ) (rest : List ℝ) (x : ℝ) :
    su2Seq (φ :: rest) x = su2Seq rest x * su2Rot φ x := by rfl

/-- `su2Seq` reverses order under list append: `su2Seq (a ++ b) x = su2Seq b x * su2Seq a x`. -/
theorem su2Seq_append (a b : List ℝ) (x : ℝ) :
    su2Seq (a ++ b) x = su2Seq b x * su2Seq a x := by
  induction a with
  | nil => simp
  | cons φ rest ih => simp [ih, Matrix.mul_assoc]

/-- Product of `SU(2)` angle rotations `e^{-i(θ/2)σ_{φ_N}} ⋯ e^{-i(θ/2)σ_{φ_1}}`. -/
noncomputable def su2SeqTheta : List ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | [], _ => 1
  | φ :: rest, θ => su2SeqTheta rest θ * su2RotTheta φ θ

@[simp]
theorem su2SeqTheta_nil (θ : ℝ) : su2SeqTheta [] θ = 1 := by rfl

@[simp]
theorem su2SeqTheta_cons (φ : ℝ) (rest : List ℝ) (θ : ℝ) :
    su2SeqTheta (φ :: rest) θ = su2SeqTheta rest θ * su2RotTheta φ θ := by rfl

/-- `su2SeqTheta` reverses order under list append. -/
theorem su2SeqTheta_append (a b : List ℝ) (θ : ℝ) :
    su2SeqTheta (a ++ b) θ = su2SeqTheta b θ * su2SeqTheta a θ := by
  induction a with
  | nil => simp
  | cons φ rest ih => simp [ih, Matrix.mul_assoc]

/-- `su2SeqTheta phis θ` is unitary for all `phis : List ℝ` and `θ : ℝ`. -/
theorem su2SeqTheta_mem_unitaryGroup (phis : List ℝ) (θ : ℝ) :
    su2SeqTheta phis θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  induction phis with
  | nil => exact Submonoid.one_mem _
  | cons φ rest ih => exact Submonoid.mul_mem _ ih (su2RotTheta_mem_unitaryGroup φ θ)

/-- At `θ = 0`, `su2SeqTheta phis 0 = 1`. -/
theorem su2SeqTheta_zero (phis : List ℝ) : su2SeqTheta phis 0 = 1 := by
  induction phis with
  | nil => rfl
  | cons φ rest ih =>
    simp [su2SeqTheta_cons, ih, su2RotTheta]

/-- The single-qubit Hadamard `+` eigenstate `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def ketPlus : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun _ => ((Real.sqrt 2)⁻¹ : ℂ)

/-- Coordinate formula for `ketPlus`. -/
theorem ketPlus_apply (i : Fin 2) : ketPlus.ofLp i = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rfl

/-- The single-qubit Hadamard `-` eigenstate `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
noncomputable def ketMinus : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i => if i = 0 then ((Real.sqrt 2)⁻¹ : ℂ) else -((Real.sqrt 2)⁻¹ : ℂ)

/-- Coordinate formula for `ketMinus`. -/
theorem ketMinus_apply (i : Fin 2) :
    ketMinus.ofLp i =
      if i = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rfl

/-- `ketPlus` has unit norm. -/
theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  have hsq : ‖ketPlus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ketPlus, Fin.sum_univ_two, PiLp.toLp_apply, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  nlinarith [norm_nonneg ketPlus]

/-- `ketMinus` has unit norm. -/
theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  have hsq : ‖ketMinus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ketMinus, Fin.sum_univ_two, PiLp.toLp_apply, ↓reduceIte, Fin.one_eq_zero_iff,
      norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  nlinarith [norm_nonneg ketMinus]

/-- `ketPlus` and `ketMinus` are orthogonal. -/
theorem inner_ketPlus_ketMinus : inner ℂ ketPlus ketMinus = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, ketPlus, ketMinus]

/-- `pureState ketPlus + pureState ketMinus = 1`. -/
theorem pureState_ketPlus_add_ketMinus :
    pureState ketPlus + pureState ketMinus = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  simp only [Matrix.add_apply, pureState_apply, ketPlus, ketMinus, Matrix.one_apply]
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  fin_cases i <;> fin_cases j <;> simp [hstar, h2]
  all_goals ring

/-- Controlled iterate `V_0 = |+⟩⟨+| ⊗ I + |-⟩⟨-| ⊗ (e^{iΦ} W)` (`arXiv:1610.06546`, Sec. 4.2). -/
noncomputable def qspCtrl {τ : Type*} [DecidableEq τ]
    (W : Matrix τ τ ℂ) (Φ : ℝ) : Matrix (Fin 2 × τ) (Fin 2 × τ) ℂ :=
  pureState ketPlus ⊗ₖ (1 : Matrix τ τ ℂ) +
    pureState ketMinus ⊗ₖ (Complex.exp (Complex.I * Φ) • W)

/-- Formula for `qspCtrl`. -/
theorem qspCtrl_eq {τ : Type*} [DecidableEq τ] (W : Matrix τ τ ℂ) (Φ : ℝ) :
    qspCtrl W Φ =
      pureState ketPlus ⊗ₖ (1 : Matrix τ τ ℂ) +
        pureState ketMinus ⊗ₖ (Complex.exp (Complex.I * Φ) • W) := by
  rfl

/-- Single-qubit Z-rotation `e^{-i (φ/2) σ_z}` (`arXiv:1610.06546`, Sec. 4.2, Eq. 17). -/
noncomputable def qspZRot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (-Complex.I * φ / 2), Complex.exp (Complex.I * φ / 2)]

/-- Formula for `qspZRot`. -/
theorem qspZRot_eq (φ : ℝ) :
    qspZRot φ =
      Matrix.diagonal ![Complex.exp (-Complex.I * φ / 2), Complex.exp (Complex.I * φ / 2)] := by
  rfl

/-- `qspZRot φ` is unitary. -/
theorem qspZRot_mem_unitaryGroup (φ : ℝ) : qspZRot φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hm : Complex.exp (-(Complex.I * (φ : ℂ)) / 2) *
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * (φ : ℂ)) / 2)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have h0 : -(Complex.I * (φ : ℂ)) / 2 + (starRingEnd ℂ) (-(Complex.I * (φ : ℂ)) / 2) = 0 := by
      simp only [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    rw [h0, Complex.exp_zero]
  have hp : Complex.exp (Complex.I * (φ : ℂ) / 2) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ) / 2)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have h0 : Complex.I * (φ : ℂ) / 2 + (starRingEnd ℂ) (Complex.I * (φ : ℂ) / 2) = 0 := by
      simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    rw [h0, Complex.exp_zero]
  ext i j
  simp only [Matrix.mul_apply, qspZRot, Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_two,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def]
  fin_cases i <;> fin_cases j <;> simp [hm, hp]

/-- Phased controlled-iterate step `V_φ = (e^{-iφσ_z/2} ⊗ I) V_0 (e^{iφσ_z/2} ⊗ I)`
(`arXiv:1610.06546`, Sec. 4.2, Eq. 17). -/
noncomputable def qspStep {τ : Type*} [Fintype τ] [DecidableEq τ]
    (W : Matrix τ τ ℂ) (Φ φ : ℝ) : Matrix (Fin 2 × τ) (Fin 2 × τ) ℂ :=
  (qspZRot φ ⊗ₖ (1 : Matrix τ τ ℂ)) * qspCtrl W Φ * (qspZRot (-φ) ⊗ₖ (1 : Matrix τ τ ℂ))

/-- Formula for `qspStep`. -/
theorem qspStep_eq {τ : Type*} [Fintype τ] [DecidableEq τ] (W : Matrix τ τ ℂ) (Φ φ : ℝ) :
    qspStep W Φ φ =
      (qspZRot φ ⊗ₖ (1 : Matrix τ τ ℂ)) * qspCtrl W Φ *
        (qspZRot (-φ) ⊗ₖ (1 : Matrix τ τ ℂ)) := by
  rfl

/-- Single QSP pair `V_{φ₂ + π}ᴴ V_{φ₁}` using `2` controlled-iterate queries
(`arXiv:1610.06546`, Sec. 4.2, Eq. 17). -/
noncomputable def qspPair {τ : Type*} [Fintype τ] [DecidableEq τ]
    (W : Matrix τ τ ℂ) (Φ φ₁ φ₂ : ℝ) : Matrix (Fin 2 × τ) (Fin 2 × τ) ℂ :=
  (qspStep W Φ (φ₂ + Real.pi))ᴴ * qspStep W Φ φ₁

/-- Formula for `qspPair`. -/
theorem qspPair_eq {τ : Type*} [Fintype τ] [DecidableEq τ] (W : Matrix τ τ ℂ) (Φ φ₁ φ₂ : ℝ) :
    qspPair W Φ φ₁ φ₂ = (qspStep W Φ (φ₂ + Real.pi))ᴴ * qspStep W Φ φ₁ := by
  rfl

/-- QSP sequence `V_{φ⃗} = V†_{φ_N + π} ⋯ V_{φ_3} V†_{φ_2 + π} V_{φ_1}` for `N = 2 * pairs.length`
(`arXiv:1610.06546`, Sec. 4.2, Eq. 17). -/
noncomputable def qspSeq {τ : Type*} [Fintype τ] [DecidableEq τ]
    (W : Matrix τ τ ℂ) (Φ : ℝ) : List (ℝ × ℝ) → Matrix (Fin 2 × τ) (Fin 2 × τ) ℂ
  | [] => 1
  | (φ₁, φ₂) :: rest => qspSeq W Φ rest * qspPair W Φ φ₁ φ₂

@[simp]
theorem qspSeq_nil {τ : Type*} [Fintype τ] [DecidableEq τ] (W : Matrix τ τ ℂ) (Φ : ℝ) :
    qspSeq W Φ [] = 1 := by rfl

@[simp]
theorem qspSeq_cons {τ : Type*} [Fintype τ] [DecidableEq τ] (W : Matrix τ τ ℂ) (Φ : ℝ)
    (φ₁ φ₂ : ℝ) (rest : List (ℝ × ℝ)) :
    qspSeq W Φ ((φ₁, φ₂) :: rest) = qspSeq W Φ rest * qspPair W Φ φ₁ φ₂ := by rfl

/-- Projection `⟨+|_b V |+⟩_b` onto the `|+⟩` ancilla state (`arXiv:1610.06546`, Sec. 4.2). -/
noncomputable def qspProject {τ : Type*}
    (V : Matrix (Fin 2 × τ) (Fin 2 × τ) ℂ) : Matrix τ τ ℂ :=
  signalOp ketPlus V

/-- Formula for `qspProject`. -/
theorem qspProject_eq {τ : Type*} (V : Matrix (Fin 2 × τ) (Fin 2 × τ) ℂ) :
    qspProject V = signalOp ketPlus V := by
  rfl

/-- Flatten a list of QSP phase pairs `[(φ₁, φ₂), ...]` to `[φ₁, φ₂, ...]`. -/
def flattenPairs : List (ℝ × ℝ) → List ℝ
  | [] => []
  | (φ₁, φ₂) :: rest => φ₁ :: φ₂ :: flattenPairs rest

@[simp]
theorem flattenPairs_nil : flattenPairs [] = [] := by rfl

@[simp]
theorem flattenPairs_cons (φ₁ φ₂ : ℝ) (rest : List (ℝ × ℝ)) :
    flattenPairs ((φ₁, φ₂) :: rest) = φ₁ :: φ₂ :: flattenPairs rest := by rfl

@[simp]
theorem length_flattenPairs (pairs : List (ℝ × ℝ)) :
    (flattenPairs pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => simp [flattenPairs]
  | cons p rest ih =>
    rcases p with ⟨φ₁, φ₂⟩
    simp [flattenPairs, ih]
    omega

end SU2AndQSP

section ComplexityFunctions

/-- Sharp optimal Hamiltonian simulation query complexity for all `t > 0, ε ∈ (0, 1)`:
`t + log(1/ε) / log(e + log(1/ε) / t)` (matches both the Jacobi–Anger upper bound and the
2-sparse PARITY lower bound uniformly in `(t, ε)`; see `README.md` Formalization Notes). -/
noncomputable def optQueryComplexity (t ε : ℝ) : ℝ :=
  t + Real.log (1 / ε) / Real.log (Real.exp 1 + Real.log (1 / ε) / t)

/-- Formula for `optQueryComplexity`. -/
theorem optQueryComplexity_eq (t ε : ℝ) :
    optQueryComplexity t ε =
      t + Real.log (1 / ε) / Real.log (Real.exp 1 + Real.log (1 / ε) / t) := by
  rfl

/-- The expression `t + log(1/ε) / log(log(1/ε))` written in `arXiv:1610.06546` Thm. 1 / Eq. 18,
which agrees with `optQueryComplexity t ε` in the fixed-`ε` and fixed-`t` regimes but differs by an
unbounded `log log(1/ε) / log log log(1/ε)` factor along `t = log(1/ε) / log log(1/ε)`. -/
noncomputable def claimedQueryComplexity (t ε : ℝ) : ℝ :=
  t + Real.log (1 / ε) / Real.log (Real.log (1 / ε))

/-- Formula for `claimedQueryComplexity`. -/
theorem claimedQueryComplexity_eq (t ε : ℝ) :
    claimedQueryComplexity t ε = t + Real.log (1 / ε) / Real.log (Real.log (1 / ε)) := by
  rfl

/-- `optQueryComplexity t ε > 0` for `t > 0` and `0 < ε ≤ 1`. -/
theorem optQueryComplexity_pos {t ε : ℝ} (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < optQueryComplexity t ε := by
  unfold optQueryComplexity
  have hlog_nonneg : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((one_le_div hε0).mpr hε1)
  have hge : 1 ≤ Real.log (Real.exp 1 + Real.log (1 / ε) / t) := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log (Real.exp 1 + Real.log (1 / ε) / t) :=
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (div_nonneg hlog_nonneg ht.le))
    rwa [Real.log_exp] at h1
  have hden_pos : 0 < Real.log (Real.exp 1 + Real.log (1 / ε) / t) := by linarith
  linarith [div_nonneg hlog_nonneg hden_pos.le]

end ComplexityFunctions

end Papers.arxiv_1610_06546
