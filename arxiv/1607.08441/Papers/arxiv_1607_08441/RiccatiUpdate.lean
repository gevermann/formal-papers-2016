/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Benner, Jan Heiland, "Exponential
   Stability and Stabilization of Extended Linearizations via Continuous Updates of Riccati
   Based Feedback", arXiv:1607.08441 (v1), https://arxiv.org/abs/1607.08441, DOI:
   https://doi.org/10.1002/rnc.3949. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_1607_08441.Defs

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Stabilization by Updating Riccati-Based Feedback

This module formalizes the Riccati feedback update scheme, block invariant-subspace
characterizations, and Sylvester update solvability equations for State-Dependent Coefficient
(SDC) systems:

1. **Continuous-time SDRE residual (`sdreResidual`, `IsSDRE`)**: the algebraic Riccati operator
   $P A + A^\top P - P B R^{-1} B^\top P + Q$ and its zero-residual predicate.
2. **Block invariant-subspace relations (`IsRiccatiInvariantSubspace`,
   `IsHamiltonianInvariantSubspace`)**: both the literal block system with $(2,2)$ block $A^\top$
   and the canonical Hamiltonian system with $(2,2)$ block $-A^\top$, together with block-row
   decompositions and the implication from symmetric SDRE solutions to Hamiltonian invariant
   subspaces (`isHamiltonianInvariantSubspace_of_isSDRE`).
3. **Exponential stability under Riccati updates (`isInClassSKO_updated_of_updRic`,
   `isInClassSKO_updated_of_hamiltonian`)**: when $\|E\| < 1$ in the Euclidean $\ell^2$ operator
   norm, $I + E$ is invertible and the updated closed-loop matrix belongs to
   $\mathcal{S}_{\tilde{K}, \omega}$ with $\tilde{K} = \frac{1 + \|E\|}{1 - \|E\|} K$.
4. **Sylvester update characterization and spectral solvability (`IsRiccatiUpdateSolution`,
   `IsHamiltonianRiccatiUpdateSolution`, `riccatiUpdate_iff_sylvester_repaired`,
   `hamiltonianRiccatiUpdate_iff_sylvester`, `sylvesterMap_bijective_iff_disjoint_spectrum`,
   `existsUnique_perturbed_sylvester_of_isInClassSKO`)**: equivalence between the updated
   invariant-subspace problem and the Sylvester equation
   $(A(x) + A_\Delta) E - E Z = -A_\Delta + B R_\Delta B^\top P$ coupled with the $Q_\Delta$ update
   equation, explicit existence of $Q_\Delta$ when $\|E\| < c < 1$, spectral characterization of
   Sylvester bijectivity via disjoint complex spectra, and unique solvability of the perturbed
   Sylvester equation $(Z + A_\Delta) E + E Z = C$ for $\|A_\Delta\| < \omega / K$.

## Source correspondence

- Compiled source: `arXiv:1607.08441v1` (`chapters/introduction.tex` Section 1,
  `chapters/stabsdrefb.tex` Section 4):
  - SDRE residual (Eq. (4)): `sdreResidual`, `IsSDRE`.
  - Block invariant subspaces (Eqs. (22)–(25)): `IsRiccatiInvariantSubspace`,
    `IsHamiltonianInvariantSubspace`, `isHamiltonianInvariantSubspace_of_isSDRE`.
  - Theorem 4.2 (Eq. (23)): `isInClassSKO_updated_of_updRic`,
    `isInClassSKO_updated_of_hamiltonian`.
  - Problem 4.3, Lemma 4.4 (Eqs. (24)–(27)), and Eqs. (28)–(29): `IsRiccatiUpdateSolution`,
    `IsHamiltonianRiccatiUpdateSolution`, `riccatiUpdate_iff_sylvester_repaired`,
    `exists_riccatiUpdateSolution_of_sylvester_repaired`,
    `hamiltonianRiccatiUpdate_iff_sylvester`,
    `exists_hamiltonianRiccatiUpdateSolution_of_sylvester`,
    `sylvesterMap_bijective_iff_disjoint_spectrum`,
    `existsUnique_perturbed_sylvester_of_isInClassSKO`.

## Formalization notes

- In Section 4 (Eqs. (22)–(25)), the $(2,2)$ block is printed with $+A(x)^\top$ and
  $+A(x)^\top + A_\Delta^\top$ rather than the canonical Hamiltonian $-A(x)^\top$ and
  $-(A(x)^\top + A_\Delta^\top)$. For the literal $+A^\top$ system, subtracting the nominal
  second block row $-Q + A(x)^\top P = P Z$ from the updated second block row yields
  $-Q E - Q_\Delta (I + E) + A_\Delta^\top P = 0$ (with $+A_\Delta^\top P$, formalized in
  `riccatiUpdate_iff_sylvester_repaired`), whereas the canonical Hamiltonian $-A^\top$ system
  matches both SDRE Eq. (4) (`isHamiltonianInvariantSubspace_of_isSDRE`) and verbatim Eq. (27)
  $-Q E - Q_\Delta (I + E) - A_\Delta^\top P = 0$ (`hamiltonianRiccatiUpdate_iff_sylvester`).
-/

@[expose] public section

namespace Papers.arxiv_1607_08441

open scoped Matrix

/-! ### 1. Continuous-Time State-Dependent Riccati Equation -/

section SDRE

variable {n p : ℕ}

/-- Continuous-time State-Dependent Riccati Equation (SDRE) residual
`P * A + Aᵀ * P - P * B * R⁻¹ * Bᵀ * P + Q`. -/
noncomputable def sdreResidual (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P * A + Aᵀ * P - P * B * R⁻¹ * Bᵀ * P + Q

/-- Unfolding lemma for `sdreResidual`. -/
theorem sdreResidual_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    sdreResidual A B Q R P = P * A + Aᵀ * P - P * B * R⁻¹ * Bᵀ * P + Q :=
  rfl

/-- Predicate expressing that `P` satisfies the continuous-time SDRE
`P * A + Aᵀ * P - P * B * R⁻¹ * Bᵀ * P + Q = 0`. -/
def IsSDRE (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  sdreResidual A B Q R P = 0

/-- Unfolding lemma for `IsSDRE` in terms of `sdreResidual`. -/
theorem isSDRE_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    IsSDRE A B Q R P ↔ sdreResidual A B Q R P = 0 :=
  Iff.rfl

/-- Expanded matrix equation characterization of `IsSDRE`. -/
theorem isSDRE_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    IsSDRE A B Q R P ↔ P * A + Aᵀ * P - P * B * R⁻¹ * Bᵀ * P + Q = 0 :=
  Iff.rfl

end SDRE

/-! ### 2. Block Invariant-Subspace Relations -/

section InvariantSubspace

variable {n p : ℕ}

/-- Literal block invariant-subspace relation from the Riccati update formulation:
`Matrix.fromBlocks A (-B * S * Bᵀ) (-Q) Aᵀ * Matrix.fromRows (1 + E) P =
  Matrix.fromRows (1 + E) P * Z`. -/
def IsRiccatiInvariantSubspace (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (E P Z : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.fromBlocks A (-B * S * Bᵀ) (-Q) Aᵀ * Matrix.fromRows (1 + E) P =
    Matrix.fromRows (1 + E) P * Z

/-- Unfolding lemma for `IsRiccatiInvariantSubspace`. -/
theorem isRiccatiInvariantSubspace_def (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (E P Z : Matrix (Fin n) (Fin n) ℝ) :
    IsRiccatiInvariantSubspace A B Q S E P Z ↔
      Matrix.fromBlocks A (-B * S * Bᵀ) (-Q) Aᵀ * Matrix.fromRows (1 + E) P =
        Matrix.fromRows (1 + E) P * Z :=
  Iff.rfl

/-- Block-row decomposition of `IsRiccatiInvariantSubspace`. -/
@[simp]
theorem isRiccatiInvariantSubspace_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (E P Z : Matrix (Fin n) (Fin n) ℝ) :
    IsRiccatiInvariantSubspace A B Q S E P Z ↔
      A * (1 + E) - B * S * Bᵀ * P = (1 + E) * Z ∧
        -(Q * (1 + E)) + Aᵀ * P = P * Z := by
  rw [IsRiccatiInvariantSubspace, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul,
    Matrix.fromRows_ext_iff]
  simp only [Matrix.neg_mul, sub_eq_add_neg]

/-- Canonical Hamiltonian block invariant-subspace relation with `-Aᵀ` in the `(2,2)` block:
`Matrix.fromBlocks A (-B * S * Bᵀ) (-Q) (-Aᵀ) * Matrix.fromRows (1 + E) P =
  Matrix.fromRows (1 + E) P * Z`. -/
def IsHamiltonianInvariantSubspace (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (E P Z : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.fromBlocks A (-B * S * Bᵀ) (-Q) (-Aᵀ) * Matrix.fromRows (1 + E) P =
    Matrix.fromRows (1 + E) P * Z

/-- Unfolding lemma for `IsHamiltonianInvariantSubspace`. -/
theorem isHamiltonianInvariantSubspace_def (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (E P Z : Matrix (Fin n) (Fin n) ℝ) :
    IsHamiltonianInvariantSubspace A B Q S E P Z ↔
      Matrix.fromBlocks A (-B * S * Bᵀ) (-Q) (-Aᵀ) * Matrix.fromRows (1 + E) P =
        Matrix.fromRows (1 + E) P * Z :=
  Iff.rfl

/-- Block-row decomposition of `IsHamiltonianInvariantSubspace`. -/
@[simp]
theorem isHamiltonianInvariantSubspace_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) (E P Z : Matrix (Fin n) (Fin n) ℝ) :
    IsHamiltonianInvariantSubspace A B Q S E P Z ↔
      A * (1 + E) - B * S * Bᵀ * P = (1 + E) * Z ∧
        -(Q * (1 + E)) + -(Aᵀ * P) = P * Z := by
  rw [IsHamiltonianInvariantSubspace, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul,
    Matrix.fromRows_ext_iff]
  simp only [Matrix.neg_mul, sub_eq_add_neg]

/-- Every symmetric solution `P` of the continuous-time SDRE satisfies the canonical Hamiltonian
invariant-subspace relation at `E = 0`, `S = R⁻¹`, and closed-loop matrix
`Z = A - B * R⁻¹ * Bᵀ * P`. -/
theorem isHamiltonianInvariantSubspace_of_isSDRE
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hSDRE : IsSDRE A B Q R P) (_hP : P.IsSymm) :
    IsHamiltonianInvariantSubspace A B Q R⁻¹ 0 P (A - B * R⁻¹ * Bᵀ * P) := by
  rw [isHamiltonianInvariantSubspace_iff]
  refine ⟨?_, ?_⟩
  · simp only [add_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  · have hres : P * A + Aᵀ * P - P * B * R⁻¹ * Bᵀ * P + Q = 0 := (isSDRE_iff _ _ _ _ _).1 hSDRE
    have hrow2 : -(Q * (1 + 0)) + -(Aᵀ * P) = P * A - P * B * R⁻¹ * Bᵀ * P := by
      rw [add_zero, Matrix.mul_one]
      calc -Q + -(Aᵀ * P)
          = -Q + -(Aᵀ * P) + (P * A + Aᵀ * P - P * B * R⁻¹ * Bᵀ * P + Q) := by
            rw [hres, add_zero]
        _ = P * A - P * B * R⁻¹ * Bᵀ * P := by abel
    rw [hrow2, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]

end InvariantSubspace

/-! ### 3. Exponential Stability Under Riccati Updates -/

section RiccatiStabilization

open scoped Matrix.Norms.L2Operator

private lemma exp_conj_of_mul_inv {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (u v x : 𝔸) (huv : u * v = 1) (hvu : v * u = 1) :
    NormedSpace.exp (u * x * v) = u * NormedSpace.exp x * v := by
  let φ : 𝔸 →L[ℝ] 𝔸 := ContinuousLinearMap.mulLeftRight ℝ 𝔸 u v
  have hexp_def (y : 𝔸) : NormedSpace.exp y = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • y ^ k := by
    rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) y]
  have hpow : ∀ k : ℕ, (u * x * v) ^ k = φ (x ^ k) := by
    intro k
    induction k with
    | zero => simp [φ, huv]
    | succ k ih =>
        simp only [φ, ContinuousLinearMap.mulLeftRight_apply] at ih ⊢
        rw [pow_succ, ih]
        calc (u * x ^ k * v) * (u * x * v)
            = u * x ^ k * (v * u) * x * v := by simp only [mul_assoc]
          _ = u * (x ^ k * x) * v := by rw [hvu, mul_one]; simp only [mul_assoc]
          _ = u * x ^ (k + 1) * v := by rw [← pow_succ]
  have hsum :
      HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (u * x * v) ^ k)
        (φ (NormedSpace.exp x)) := by
    have hs := (NormedSpace.expSeries_summable (𝕂 := ℝ) x).hasSum.mapL φ
    have hs' :
        HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (u * x * v) ^ k)
          (φ (∑' k : ℕ, NormedSpace.expSeries ℝ 𝔸 k (fun _ ↦ x))) := by
      refine hs.congr_fun fun k ↦ ?_
      rw [NormedSpace.expSeries_apply_eq (𝕂 := ℝ), hpow k, map_smul]
    convert hs' using 2
    rw [hexp_def x]
    refine tsum_congr fun k ↦ ?_
    rw [NormedSpace.expSeries_apply_eq (𝕂 := ℝ)]
  rw [hexp_def (u * x * v), hsum.tsum_eq]
  simp only [φ, ContinuousLinearMap.mulLeftRight_apply]

private lemma exp_conj_matrix {n : ℕ} (U V M : Matrix (Fin n) (Fin n) ℝ)
    (hUV : U * V = 1) (hVU : V * U = 1) :
    let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
    NormedSpace.exp (U * M * V) = U * NormedSpace.exp M * V := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
  have hcomp : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstance
  exact @exp_conj_of_mul_inv (Matrix (Fin n) (Fin n) ℝ) _ _ hcomp U V M hUV hVU

private lemma isInClassSKO_conj {n : ℕ} {U V Z : Matrix (Fin n) (Fin n) ℝ} {K ω : ℝ}
    (hZ : IsInClassSKO Z K ω) (hUV : U * V = 1) (hVU : V * U = 1) :
    IsInClassSKO (U * Z * V) (‖U‖ * K * ‖V‖) ω := by
  rw [isInClassSKO_def] at hZ ⊢
  intro _ τ hτ
  have hexp :
      NormedSpace.exp (τ • (U * Z * V)) =
        U * NormedSpace.exp (τ • Z) * V := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    exact exp_conj_matrix U V (τ • Z) hUV hVU
  have hZτ : ‖NormedSpace.exp (τ • Z)‖ ≤ K * Real.exp (-ω * τ) := hZ τ hτ
  have h1 : ‖U * NormedSpace.exp (τ • Z) * V‖ ≤
      ‖U * NormedSpace.exp (τ • Z)‖ * ‖V‖ :=
    norm_mul_le _ _
  have h2 : ‖U * NormedSpace.exp (τ • Z)‖ ≤
      ‖U‖ * ‖NormedSpace.exp (τ • Z)‖ :=
    norm_mul_le _ _
  calc ‖NormedSpace.exp (τ • (U * Z * V))‖
      = ‖U * NormedSpace.exp (τ • Z) * V‖ := by rw [hexp]
    _ ≤ ‖U * NormedSpace.exp (τ • Z)‖ * ‖V‖ := h1
    _ ≤ (‖U‖ * ‖NormedSpace.exp (τ • Z)‖) * ‖V‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ (‖U‖ * (K * Real.exp (-ω * τ))) * ‖V‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hZτ (norm_nonneg _)) (norm_nonneg _)
    _ = (‖U‖ * K * ‖V‖) * Real.exp (-ω * τ) := by ring

private lemma isInClassSKO_mono_K {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {K₁ K₂ ω : ℝ}
    (hM : IsInClassSKO M K₁ ω) (hK : K₁ ≤ K₂) : IsInClassSKO M K₂ ω := by
  rw [isInClassSKO_def] at hM ⊢
  intro _ τ hτ
  exact (hM τ hτ).trans (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)

private lemma isUnit_one_add_of_l2_opNorm_lt_one {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : ‖E‖ < 1) : IsUnit (1 + E) := by
  have hE_sub : ‖(1 + E) - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    exact hE
  exact Matrix.isUnit_of_l2_opNorm_sub_one_lt_one hE_sub

private lemma mul_nonsing_inv_one_add {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hunit : IsUnit (1 + E)) : (1 + E) * (1 + E)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (1 + E) ((Matrix.isUnit_iff_isUnit_det (1 + E)).mp hunit)

private lemma nonsing_inv_mul_one_add {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hunit : IsUnit (1 + E)) : (1 + E)⁻¹ * (1 + E) = 1 :=
  Matrix.nonsing_inv_mul (1 + E) ((Matrix.isUnit_iff_isUnit_det (1 + E)).mp hunit)

private lemma l2_opNorm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM A,
    ← Matrix.l2_opNorm_toEuclideanCLM B, map_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

private lemma l2_opNorm_one_add_inv_le {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : ‖E‖ < 1)
    (hmul_inv : (1 + E) * (1 + E)⁻¹ = 1) :
    ‖1 + E‖ ≤ 1 + ‖E‖ ∧ ‖(1 + E)⁻¹‖ ≤ (1 - ‖E‖)⁻¹ := by
  have h1_le : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  refine ⟨(norm_add_le (1 : Matrix (Fin n) (Fin n) ℝ) E).trans
      (add_le_add_left h1_le _), ?_⟩
  have hV_eq : (1 + E)⁻¹ = 1 - E * (1 + E)⁻¹ := by
    rw [Matrix.add_mul, Matrix.one_mul] at hmul_inv
    exact eq_sub_of_add_eq hmul_inv
  have hV_le : ‖(1 + E)⁻¹‖ ≤ 1 + ‖E‖ * ‖(1 + E)⁻¹‖ := by
    calc ‖(1 + E)⁻¹‖ = ‖1 - E * (1 + E)⁻¹‖ := congrArg Norm.norm hV_eq
      _ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + ‖E * (1 + E)⁻¹‖ := norm_sub_le _ _
      _ ≤ 1 + ‖E‖ * ‖(1 + E)⁻¹‖ :=
          add_le_add h1_le (l2_opNorm_mul_le E (1 + E)⁻¹)
  have hpos : 0 < 1 - ‖E‖ := sub_pos.mpr hE
  have hprod : (1 - ‖E‖) * ‖(1 + E)⁻¹‖ ≤ 1 := by
    have hlin : (1 - ‖E‖) * ‖(1 + E)⁻¹‖ = ‖(1 + E)⁻¹‖ - ‖E‖ * ‖(1 + E)⁻¹‖ := by ring
    linarith
  have hdiv : ‖(1 + E)⁻¹‖ ≤ 1 / (1 - ‖E‖) := (le_div_iff₀' hpos).mpr hprod
  rwa [one_div] at hdiv

private lemma isInClassSKO_updated_of_blockRow {n p : ℕ}
    {A_x : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} {Z A_Δ : Matrix (Fin n) (Fin n) ℝ}
    {R_Δ : Matrix (Fin p) (Fin p) ℝ} {E P : Matrix (Fin n) (Fin n) ℝ} {K ω : ℝ}
    (hZ : IsInClassSKO Z K ω)
    (hrow1 : (A_x + A_Δ) * (1 + E) - B * (R⁻¹ + R_Δ) * Bᵀ * P = (1 + E) * Z)
    (hE : ‖E‖ < 1) :
    IsUnit (1 + E) ∧
      IsInClassSKO (A_x + A_Δ - B * (R⁻¹ + R_Δ) * Bᵀ * (P * (1 + E)⁻¹))
        ((1 + ‖E‖) / (1 - ‖E‖) * K) ω := by
  have hunit : IsUnit (1 + E) := isUnit_one_add_of_l2_opNorm_lt_one hE
  have hmul_inv : (1 + E) * (1 + E)⁻¹ = 1 := mul_nonsing_inv_one_add hunit
  have hinv_mul : (1 + E)⁻¹ * (1 + E) = 1 := nonsing_inv_mul_one_add hunit
  obtain ⟨hnorm_one_add, hnorm_inv⟩ := l2_opNorm_one_add_inv_le hE hmul_inv
  refine ⟨hunit, ?_⟩
  generalize (1 + E)⁻¹ = V at hmul_inv hinv_mul hnorm_inv ⊢
  generalize hU : 1 + E = U at hmul_inv hinv_mul hnorm_one_add hrow1 ⊢
  have hA_conj :
      A_x + A_Δ - B * (R⁻¹ + R_Δ) * Bᵀ * (P * V) = U * Z * V := by
    calc A_x + A_Δ - B * (R⁻¹ + R_Δ) * Bᵀ * (P * V)
        = (A_x + A_Δ) * (U * V) - B * (R⁻¹ + R_Δ) * Bᵀ * P * V := by
            rw [hmul_inv, Matrix.mul_one, Matrix.mul_assoc (B * (R⁻¹ + R_Δ) * Bᵀ) P]
      _ = ((A_x + A_Δ) * U - B * (R⁻¹ + R_Δ) * Bᵀ * P) * V := by
            rw [← Matrix.mul_assoc (A_x + A_Δ), Matrix.sub_mul]
      _ = U * Z * V := by rw [hrow1]
  have hK_nn : 0 ≤ K := by
    rw [isInClassSKO_def] at hZ
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) (hZ 1 zero_lt_one)) (Real.exp_pos _)
  have h1E_nn : 0 ≤ 1 + ‖E‖ := add_nonneg zero_le_one (norm_nonneg _)
  have hcoeff : ‖U‖ * K * ‖V‖ ≤ (1 + ‖E‖) / (1 - ‖E‖) * K := by
    calc ‖U‖ * K * ‖V‖
        ≤ ((1 + ‖E‖) * K) * (1 - ‖E‖)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hnorm_one_add hK_nn) hnorm_inv
            (norm_nonneg _) (mul_nonneg h1E_nn hK_nn)
      _ = (1 + ‖E‖) / (1 - ‖E‖) * K := by rw [div_eq_mul_inv]; ring
  have hconj :
      IsInClassSKO (A_x + A_Δ - B * (R⁻¹ + R_Δ) * Bᵀ * (P * V))
        (‖U‖ * K * ‖V‖) ω :=
    (congrArg (fun M ↦ IsInClassSKO M (‖U‖ * K * ‖V‖) ω) hA_conj).mpr
      (isInClassSKO_conj hZ hmul_inv hinv_mul)
  exact isInClassSKO_mono_K hconj hcoeff

private lemma row1_of_nom_and_upd {n p : ℕ}
    {A_x : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} {Z A_Δ : Matrix (Fin n) (Fin n) ℝ}
    {R_Δ : Matrix (Fin p) (Fin p) ℝ} {E P : Matrix (Fin n) (Fin n) ℝ}
    (hnom1 : A_x * (1 + 0) - B * R⁻¹ * Bᵀ * P = (1 + 0) * Z)
    (hupd1 : (A_x + A_Δ) * (1 + E) - B * (R⁻¹ + R_Δ) * Bᵀ * P = (1 + E) * Z) :
    (A_x + A_Δ) * (1 + E) - B * (R⁻¹ + R_Δ) * Bᵀ * P = (1 + E) * Z := by
  have hZeq : A_x - B * R⁻¹ * Bᵀ * P = Z := by
    simpa only [add_zero, Matrix.mul_one, Matrix.one_mul] using hnom1
  have hsylv : (A_x + A_Δ) * E - E * Z = -A_Δ + B * R_Δ * Bᵀ * P := by
    rw [← sub_eq_zero]
    calc ((A_x + A_Δ) * E - E * Z) - (-A_Δ + B * R_Δ * Bᵀ * P)
        = ((A_x + A_Δ) * (1 + E) - B * (R⁻¹ + R_Δ) * Bᵀ * P) - (1 + E) * Z -
            ((A_x - B * R⁻¹ * Bᵀ * P) - Z) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
              Matrix.mul_assoc]
            abel
      _ = 0 := by rw [hupd1, hZeq, sub_self, sub_self, sub_zero]
  calc (A_x + A_Δ) * (1 + E) - B * (R⁻¹ + R_Δ) * Bᵀ * P
      = (A_x - B * R⁻¹ * Bᵀ * P) + ((A_x + A_Δ) * E + A_Δ - B * R_Δ * Bᵀ * P) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
          abel
    _ = Z + E * Z := by
          rw [hZeq, ← sub_eq_zero]
          calc Z + ((A_x + A_Δ) * E + A_Δ - B * R_Δ * Bᵀ * P) - (Z + E * Z)
              = ((A_x + A_Δ) * E - E * Z) - (-A_Δ + B * R_Δ * Bᵀ * P) := by abel
            _ = 0 := sub_eq_zero.mpr hsylv
    _ = (1 + E) * Z := by rw [Matrix.add_mul, Matrix.one_mul]

/-- Stabilization by Riccati feedback update (literal block system): if `Z ∈ IsInClassSKO Z K ω`,
`(A_x, B, Q, R, P, Z)` satisfies the nominal invariant-subspace relation, `(Q_Δ, R_Δ, E)` satisfies
the updated invariant-subspace relation, and `‖E‖ < 1` in the `ℓ²` operator norm, then `1 + E` is
invertible and the updated closed-loop matrix belongs to
`IsInClassSKO _ ((1 + ‖E‖) / (1 - ‖E‖) * K) ω`. -/
theorem isInClassSKO_updated_of_updRic {n p : ℕ}
    {A_x : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {P Z A_Δ Q_Δ : Matrix (Fin n) (Fin n) ℝ} {R_Δ : Matrix (Fin p) (Fin p) ℝ}
    {E : Matrix (Fin n) (Fin n) ℝ} {K ω : ℝ}
    (hZ : IsInClassSKO Z K ω)
    (hric : IsRiccatiInvariantSubspace A_x B Q R⁻¹ 0 P Z)
    (hupd : IsRiccatiInvariantSubspace (A_x + A_Δ) B (Q + Q_Δ) (R⁻¹ + R_Δ) E P Z)
    (hE : ‖E‖ < 1) :
    IsUnit (1 + E) ∧
      IsInClassSKO (A_x + A_Δ - B * (R⁻¹ + R_Δ) * Bᵀ * (P * (1 + E)⁻¹))
        ((1 + ‖E‖) / (1 - ‖E‖) * K) ω := by
  rw [isRiccatiInvariantSubspace_iff] at hric hupd
  exact isInClassSKO_updated_of_blockRow hZ (row1_of_nom_and_upd hric.1 hupd.1) hE

/-- Stabilization by Riccati feedback update (canonical Hamiltonian block system): if
`Z ∈ IsInClassSKO Z K ω`, `(A_x, B, Q, R, P, Z)` satisfies the nominal Hamiltonian
invariant-subspace relation, `(Q_Δ, R_Δ, E)` satisfies the updated Hamiltonian invariant-subspace
relation, and `‖E‖ < 1` in the `ℓ²` operator norm, then `1 + E` is invertible and the updated
closed-loop matrix belongs to `IsInClassSKO _ ((1 + ‖E‖) / (1 - ‖E‖) * K) ω`. -/
theorem isInClassSKO_updated_of_hamiltonian {n p : ℕ}
    {A_x : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {P Z A_Δ Q_Δ : Matrix (Fin n) (Fin n) ℝ} {R_Δ : Matrix (Fin p) (Fin p) ℝ}
    {E : Matrix (Fin n) (Fin n) ℝ} {K ω : ℝ}
    (hZ : IsInClassSKO Z K ω)
    (hham : IsHamiltonianInvariantSubspace A_x B Q R⁻¹ 0 P Z)
    (hupd : IsHamiltonianInvariantSubspace (A_x + A_Δ) B (Q + Q_Δ) (R⁻¹ + R_Δ) E P Z)
    (hE : ‖E‖ < 1) :
    IsUnit (1 + E) ∧
      IsInClassSKO (A_x + A_Δ - B * (R⁻¹ + R_Δ) * Bᵀ * (P * (1 + E)⁻¹))
        ((1 + ‖E‖) / (1 - ‖E‖) * K) ω := by
  rw [isHamiltonianInvariantSubspace_iff] at hham hupd
  exact isInClassSKO_updated_of_blockRow hZ (row1_of_nom_and_upd hham.1 hupd.1) hE

end RiccatiStabilization

/-! ### 4. Riccati Update Problem and Sylvester Equivalence -/

section SylvesterReduction

open scoped Kronecker Matrix.Norms.L2Operator

variable {n p : ℕ}

/-- Solution predicate for the literal Riccati feedback update problem: `(Q_Δ, R_Δ, E)` satisfies
the updated block invariant-subspace relation and `‖E‖ < c` in the `ℓ²` operator norm. -/
def IsRiccatiUpdateSolution (A_x : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P Z A_Δ : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (Q_Δ : Matrix (Fin n) (Fin n) ℝ) (R_Δ : Matrix (Fin p) (Fin p) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsRiccatiInvariantSubspace (A_x + A_Δ) B (Q + Q_Δ) (R⁻¹ + R_Δ) E P Z ∧ ‖E‖ < c

/-- Unfolding lemma for `IsRiccatiUpdateSolution`. -/
theorem isRiccatiUpdateSolution_def (A_x : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (P Z A_Δ : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (Q_Δ : Matrix (Fin n) (Fin n) ℝ) (R_Δ : Matrix (Fin p) (Fin p) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) :
    IsRiccatiUpdateSolution A_x B Q R P Z A_Δ c Q_Δ R_Δ E ↔
      IsRiccatiInvariantSubspace (A_x + A_Δ) B (Q + Q_Δ) (R⁻¹ + R_Δ) E P Z ∧ ‖E‖ < c :=
  Iff.rfl

/-- Expanded block-row characterization of `IsRiccatiUpdateSolution`. -/
@[simp]
theorem isRiccatiUpdateSolution_iff (A_x : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (P Z A_Δ : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (Q_Δ : Matrix (Fin n) (Fin n) ℝ) (R_Δ : Matrix (Fin p) (Fin p) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) :
    IsRiccatiUpdateSolution A_x B Q R P Z A_Δ c Q_Δ R_Δ E ↔
      ((A_x + A_Δ) * (1 + E) - B * (R⁻¹ + R_Δ) * Bᵀ * P = (1 + E) * Z ∧
        -((Q + Q_Δ) * (1 + E)) + (A_x + A_Δ)ᵀ * P = P * Z) ∧ ‖E‖ < c := by
  rw [IsRiccatiUpdateSolution, isRiccatiInvariantSubspace_iff]

/-- Solution predicate for the canonical Hamiltonian Riccati feedback update problem:
`(Q_Δ, R_Δ, E)` satisfies the updated Hamiltonian invariant-subspace relation and `‖E‖ < c` in
the `ℓ²` operator norm. -/
def IsHamiltonianRiccatiUpdateSolution (A_x : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (P Z A_Δ : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (Q_Δ : Matrix (Fin n) (Fin n) ℝ) (R_Δ : Matrix (Fin p) (Fin p) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsHamiltonianInvariantSubspace (A_x + A_Δ) B (Q + Q_Δ) (R⁻¹ + R_Δ) E P Z ∧ ‖E‖ < c

/-- Unfolding lemma for `IsHamiltonianRiccatiUpdateSolution`. -/
theorem isHamiltonianRiccatiUpdateSolution_def (A_x : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (P Z A_Δ : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (Q_Δ : Matrix (Fin n) (Fin n) ℝ) (R_Δ : Matrix (Fin p) (Fin p) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) :
    IsHamiltonianRiccatiUpdateSolution A_x B Q R P Z A_Δ c Q_Δ R_Δ E ↔
      IsHamiltonianInvariantSubspace (A_x + A_Δ) B (Q + Q_Δ) (R⁻¹ + R_Δ) E P Z ∧ ‖E‖ < c :=
  Iff.rfl

/-- Expanded block-row characterization of `IsHamiltonianRiccatiUpdateSolution`. -/
@[simp]
theorem isHamiltonianRiccatiUpdateSolution_iff (A_x : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (P Z A_Δ : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (Q_Δ : Matrix (Fin n) (Fin n) ℝ) (R_Δ : Matrix (Fin p) (Fin p) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) :
    IsHamiltonianRiccatiUpdateSolution A_x B Q R P Z A_Δ c Q_Δ R_Δ E ↔
      ((A_x + A_Δ) * (1 + E) - B * (R⁻¹ + R_Δ) * Bᵀ * P = (1 + E) * Z ∧
        -((Q + Q_Δ) * (1 + E)) + -((A_x + A_Δ)ᵀ * P) = P * Z) ∧ ‖E‖ < c := by
  rw [IsHamiltonianRiccatiUpdateSolution, isHamiltonianInvariantSubspace_iff]

private lemma row1_iff_sylvester
    {A_x : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} {P Z A_Δ : Matrix (Fin n) (Fin n) ℝ}
    {R_Δ : Matrix (Fin p) (Fin p) ℝ} {E : Matrix (Fin n) (Fin n) ℝ}
    (h1 : A_x * (1 + 0) - B * R⁻¹ * Bᵀ * P = (1 + 0) * Z) :
    (A_x + A_Δ) * (1 + E) - B * (R⁻¹ + R_Δ) * Bᵀ * P = (1 + E) * Z ↔
      (A_x + A_Δ) * E - E * Z = -A_Δ + B * R_Δ * Bᵀ * P := by
  have hZ : A_x - B * R⁻¹ * Bᵀ * P = Z := by
    simpa only [add_zero, Matrix.mul_one, Matrix.one_mul] using h1
  rw [← sub_eq_zero, ← sub_eq_zero (a := (A_x + A_Δ) * E - E * Z)]
  have hid :
      ((A_x + A_Δ) * (1 + E) - B * (R⁻¹ + R_Δ) * Bᵀ * P) - (1 + E) * Z =
        ((A_x + A_Δ) * E - E * Z) - (-A_Δ + B * R_Δ * Bᵀ * P) := by
    rw [← hZ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [hid]

private lemma riccati_row2_iff_repaired
    {A_x Q P Z A_Δ Q_Δ E : Matrix (Fin n) (Fin n) ℝ}
    (h2 : -(Q * (1 + 0)) + A_xᵀ * P = P * Z) :
    -((Q + Q_Δ) * (1 + E)) + (A_x + A_Δ)ᵀ * P = P * Z ↔
      -Q * E - Q_Δ * (1 + E) + A_Δᵀ * P = 0 := by
  have hPZ : -Q + A_xᵀ * P = P * Z := by
    simpa only [add_zero, Matrix.mul_one] using h2
  rw [← sub_eq_zero]
  have hid :
      (-((Q + Q_Δ) * (1 + E)) + (A_x + A_Δ)ᵀ * P) - P * Z =
        -Q * E - Q_Δ * (1 + E) + A_Δᵀ * P := by
    rw [← hPZ]
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.neg_mul]
    abel
  rw [hid]

private lemma hamiltonian_row2_iff
    {A_x Q P Z A_Δ Q_Δ E : Matrix (Fin n) (Fin n) ℝ}
    (h2 : -(Q * (1 + 0)) + -(A_xᵀ * P) = P * Z) :
    -((Q + Q_Δ) * (1 + E)) + -((A_x + A_Δ)ᵀ * P) = P * Z ↔
      -Q * E - Q_Δ * (1 + E) - A_Δᵀ * P = 0 := by
  have hPZ : -Q - A_xᵀ * P = P * Z := by
    simpa only [add_zero, Matrix.mul_one, sub_eq_add_neg] using h2
  rw [← sub_eq_zero]
  have hid :
      (-((Q + Q_Δ) * (1 + E)) + -((A_x + A_Δ)ᵀ * P)) - P * Z =
        -Q * E - Q_Δ * (1 + E) - A_Δᵀ * P := by
    rw [← hPZ, Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one]
    simp only [Matrix.neg_mul]
    abel
  rw [hid]

/-- Equivalence between the literal Riccati update problem and the Sylvester equation coupled with
`-Q * E - Q_Δ * (1 + E) + A_Δᵀ * P = 0` (with repaired sign `+A_Δᵀ * P` matching the literal
`+Aᵀ` block system). -/
theorem riccatiUpdate_iff_sylvester_repaired
    {A_x : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {P Z A_Δ : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    {Q_Δ : Matrix (Fin n) (Fin n) ℝ} {R_Δ : Matrix (Fin p) (Fin p) ℝ}
    {E : Matrix (Fin n) (Fin n) ℝ}
    (hric : IsRiccatiInvariantSubspace A_x B Q R⁻¹ 0 P Z) :
    IsRiccatiUpdateSolution A_x B Q R P Z A_Δ c Q_Δ R_Δ E ↔
      ((A_x + A_Δ) * E - E * Z = -A_Δ + B * R_Δ * Bᵀ * P ∧
        -Q * E - Q_Δ * (1 + E) + A_Δᵀ * P = 0) ∧ ‖E‖ < c := by
  rw [isRiccatiInvariantSubspace_iff] at hric
  rw [isRiccatiUpdateSolution_iff]
  exact and_congr (and_congr (row1_iff_sylvester hric.1) (riccati_row2_iff_repaired hric.2))
    Iff.rfl

/-- Converse existence for the literal Riccati update problem: when `‖E‖ < c < 1` (which
automatically gives `0 < c < 1`) and `(R_Δ, E)` satisfies the Sylvester equation,
`Q_Δ = (-Q * E + A_Δᵀ * P) * (1 + E)⁻¹` solves `-Q * E - Q_Δ * (1 + E) + A_Δᵀ * P = 0` and
yields a solution to `IsRiccatiUpdateSolution`. -/
theorem exists_riccatiUpdateSolution_of_sylvester_repaired
    {A_x : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {P Z A_Δ : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    {R_Δ : Matrix (Fin p) (Fin p) ℝ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hric : IsRiccatiInvariantSubspace A_x B Q R⁻¹ 0 P Z)
    (hc1 : c < 1) (hE : ‖E‖ < c)
    (hsylv : (A_x + A_Δ) * E - E * Z = -A_Δ + B * R_Δ * Bᵀ * P) :
    ∃ Q_Δ : Matrix (Fin n) (Fin n) ℝ,
      (-Q * E - Q_Δ * (1 + E) + A_Δᵀ * P = 0) ∧
        IsRiccatiUpdateSolution A_x B Q R P Z A_Δ c Q_Δ R_Δ E := by
  have hE1 : ‖(1 + E) - 1‖ < 1 := by simpa using hE.trans hc1
  have hunit : IsUnit (1 + E) := Matrix.isUnit_of_l2_opNorm_sub_one_lt_one hE1
  have hdet : IsUnit (1 + E).det := (Matrix.isUnit_iff_isUnit_det (1 + E)).mp hunit
  have hinv_mul : (1 + E)⁻¹ * (1 + E) = 1 := Matrix.nonsing_inv_mul (1 + E) hdet
  refine ⟨(-Q * E + A_Δᵀ * P) * (1 + E)⁻¹, ?_⟩
  have hq : -Q * E - ((-Q * E + A_Δᵀ * P) * (1 + E)⁻¹) * (1 + E) + A_Δᵀ * P = 0 := by
    rw [Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
    abel
  refine ⟨hq, ?_⟩
  rw [riccatiUpdate_iff_sylvester_repaired hric]
  exact ⟨⟨hsylv, hq⟩, hE⟩

/-- Equivalence between the canonical Hamiltonian Riccati update problem and the Sylvester equation
coupled with the exact printed equation `-Q * E - Q_Δ * (1 + E) - A_Δᵀ * P = 0`. -/
theorem hamiltonianRiccatiUpdate_iff_sylvester
    {A_x : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {P Z A_Δ : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    {Q_Δ : Matrix (Fin n) (Fin n) ℝ} {R_Δ : Matrix (Fin p) (Fin p) ℝ}
    {E : Matrix (Fin n) (Fin n) ℝ}
    (hham : IsHamiltonianInvariantSubspace A_x B Q R⁻¹ 0 P Z) :
    IsHamiltonianRiccatiUpdateSolution A_x B Q R P Z A_Δ c Q_Δ R_Δ E ↔
      ((A_x + A_Δ) * E - E * Z = -A_Δ + B * R_Δ * Bᵀ * P ∧
        -Q * E - Q_Δ * (1 + E) - A_Δᵀ * P = 0) ∧ ‖E‖ < c := by
  rw [isHamiltonianInvariantSubspace_iff] at hham
  rw [isHamiltonianRiccatiUpdateSolution_iff]
  exact and_congr (and_congr (row1_iff_sylvester hham.1) (hamiltonian_row2_iff hham.2)) Iff.rfl

/-- Converse existence for the canonical Hamiltonian Riccati update problem: when `‖E‖ < c < 1`
(which automatically gives `0 < c < 1`) and `(R_Δ, E)` satisfies the Sylvester equation,
`Q_Δ = (-Q * E - A_Δᵀ * P) * (1 + E)⁻¹` solves `-Q * E - Q_Δ * (1 + E) - A_Δᵀ * P = 0` and
yields a solution to `IsHamiltonianRiccatiUpdateSolution`. -/
theorem exists_hamiltonianRiccatiUpdateSolution_of_sylvester
    {A_x : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {P Z A_Δ : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    {R_Δ : Matrix (Fin p) (Fin p) ℝ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hham : IsHamiltonianInvariantSubspace A_x B Q R⁻¹ 0 P Z)
    (hc1 : c < 1) (hE : ‖E‖ < c)
    (hsylv : (A_x + A_Δ) * E - E * Z = -A_Δ + B * R_Δ * Bᵀ * P) :
    ∃ Q_Δ : Matrix (Fin n) (Fin n) ℝ,
      (-Q * E - Q_Δ * (1 + E) - A_Δᵀ * P = 0) ∧
        IsHamiltonianRiccatiUpdateSolution A_x B Q R P Z A_Δ c Q_Δ R_Δ E := by
  have hE1 : ‖(1 + E) - 1‖ < 1 := by simpa using hE.trans hc1
  have hunit : IsUnit (1 + E) := Matrix.isUnit_of_l2_opNorm_sub_one_lt_one hE1
  have hdet : IsUnit (1 + E).det := (Matrix.isUnit_iff_isUnit_det (1 + E)).mp hunit
  have hinv_mul : (1 + E)⁻¹ * (1 + E) = 1 := Matrix.nonsing_inv_mul (1 + E) hdet
  refine ⟨(-Q * E - A_Δᵀ * P) * (1 + E)⁻¹, ?_⟩
  have hq : -Q * E - ((-Q * E - A_Δᵀ * P) * (1 + E)⁻¹) * (1 + E) - A_Δᵀ * P = 0 := by
    rw [Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
    abel
  refine ⟨hq, ?_⟩
  rw [hamiltonianRiccatiUpdate_iff_sylvester hham]
  exact ⟨⟨hsylv, hq⟩, hE⟩

private lemma isCoprime_of_forall_root_ne_zero {p q : Polynomial ℂ}
    (hdisj : ∀ μ : ℂ, p.eval μ = 0 → q.eval μ ≠ 0) : IsCoprime p q := by
  by_cases hunit : IsUnit (EuclideanDomain.gcd p q)
  · obtain ⟨u, hu⟩ := hunit
    refine ⟨(u⁻¹ : (Polynomial ℂ)ˣ) * EuclideanDomain.gcdA p q,
      (u⁻¹ : (Polynomial ℂ)ˣ) * EuclideanDomain.gcdB p q, ?_⟩
    have hbez : (u : Polynomial ℂ) = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      hu.trans (EuclideanDomain.gcd_eq_gcd_ab p q)
    calc ((u⁻¹ : (Polynomial ℂ)ˣ) * EuclideanDomain.gcdA p q) * p +
            ((u⁻¹ : (Polynomial ℂ)ˣ) * EuclideanDomain.gcdB p q) * q
        = (u⁻¹ : (Polynomial ℂ)ˣ) *
            (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) := by ring
      _ = (u⁻¹ : (Polynomial ℂ)ˣ) * (u : Polynomial ℂ) := by rw [← hbez]
      _ = 1 := Units.inv_mul u
  · exfalso
    have hdeg : (EuclideanDomain.gcd p q).degree ≠ 0 :=
      Polynomial.isUnit_iff_degree_eq_zero.not.mp hunit
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd p q) hdeg
    obtain ⟨c₁, hc₁⟩ := EuclideanDomain.gcd_dvd_left p q
    obtain ⟨c₂, hc₂⟩ := EuclideanDomain.gcd_dvd_right p q
    exact hdisj μ (by rw [hc₁, Polynomial.eval_mul, hμ.eq_zero, zero_mul])
      (by rw [hc₂, Polynomial.eval_mul, hμ.eq_zero, zero_mul])

private lemma exists_mulVec_of_charpoly_eval_eq_zero {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (hμ : M.charpoly.eval μ = 0) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  have hdet : (Matrix.scalar (Fin n) μ - M).det = 0 := by
    simpa [Matrix.eval_charpoly] using hμ
  obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv_ne, ?_⟩
  ext i
  have hi := congrFun hv_eig i
  simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
    Pi.zero_apply, sub_eq_zero] at hi
  exact hi.symm

/-- Sylvester operator bijectivity criterion (Section 4, Eq. (28)): for
`A₁, A₂ : Matrix (Fin n) (Fin n) ℝ`, `Matrix.sylvesterMap A₁ A₂` is bijective if and only if the
complex characteristic polynomials of `A₁` and `A₂` have no common root. -/
theorem sylvesterMap_bijective_iff_disjoint_spectrum (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    Function.Bijective (Matrix.sylvesterMap A₁ A₂) ↔
      ∀ μ : ℂ, (A₁.map Complex.ofReal).charpoly.eval μ = 0 →
        (A₂.map Complex.ofReal).charpoly.eval μ ≠ 0 := by
  let A₁ℂ : Matrix (Fin n) (Fin n) ℂ := A₁.map Complex.ofReal
  let A₂ℂ : Matrix (Fin n) (Fin n) ℂ := A₂.map Complex.ofReal
  constructor
  · intro hbij μ hμ₁ hμ₂
    obtain ⟨u, hu_ne, hu⟩ := exists_mulVec_of_charpoly_eval_eq_zero hμ₁
    have hμ₂T : A₂ℂᵀ.charpoly.eval μ = 0 := by rwa [Matrix.charpoly_transpose]
    obtain ⟨w, hw_ne, hw₀⟩ := exists_mulVec_of_charpoly_eval_eq_zero hμ₂T
    have hw : (-A₂ℂᵀ) *ᵥ w = (-μ) • w := by rw [Matrix.neg_mulVec, hw₀, neg_smul]
    let Xℂ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ u i * w j
    have hvec : (Matrix.sylvesterMap A₁ℂ A₂ℂ Xℂ).vec = 0 := by
      rw [Matrix.vec_sylvesterMap]
      have hk :
          (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ A₁ℂ - A₂ℂᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
            Matrix.kroneckerSum (-A₂ℂᵀ) A₁ℂ := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp only [Matrix.sub_apply, Matrix.kronecker_apply, Matrix.kroneckerSum_apply,
          Matrix.neg_apply, Matrix.one_apply]
        split_ifs <;> ring
      have hXvec : Xℂ.vec = fun ij : Fin n × Fin n ↦ w ij.1 * u ij.2 := by
        ext ⟨j, i⟩; simp [Xℂ, mul_comm]
      rw [hk, hXvec, Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul hw hu, neg_add_cancel,
        zero_smul]
    have hXℂ_sylv : Matrix.sylvesterMap A₁ℂ A₂ℂ Xℂ = 0 := Matrix.vec_inj.mp hvec
    let X_re : Matrix (Fin n) (Fin n) ℝ := Xℂ.map Complex.re
    let X_im : Matrix (Fin n) (Fin n) ℝ := Xℂ.map Complex.im
    have hre_zero : Matrix.sylvesterMap A₁ A₂ X_re = 0 := by
      ext i j
      simpa [X_re, A₁ℂ, A₂ℂ, Matrix.sylvesterMap_apply, Matrix.sub_apply, Matrix.mul_apply,
        Complex.ofReal_re, Complex.ofReal_im] using
        congr_arg Complex.re (congr_fun₂ hXℂ_sylv i j)
    have him_zero : Matrix.sylvesterMap A₁ A₂ X_im = 0 := by
      ext i j
      simpa [X_im, A₁ℂ, A₂ℂ, Matrix.sylvesterMap_apply, Matrix.sub_apply, Matrix.mul_apply,
        Complex.ofReal_re, Complex.ofReal_im] using
        congr_arg Complex.im (congr_fun₂ hXℂ_sylv i j)
    have hX_re : X_re = 0 := hbij.1 (hre_zero.trans (map_zero (Matrix.sylvesterMap A₁ A₂)).symm)
    have hX_im : X_im = 0 := hbij.1 (him_zero.trans (map_zero (Matrix.sylvesterMap A₁ A₂)).symm)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw_ne
    have hX0 : Xℂ i₀ j₀ = 0 :=
      Complex.ext (congr_fun₂ hX_re i₀ j₀) (congr_fun₂ hX_im i₀ j₀)
    exact mul_ne_zero hi₀ hj₀ hX0
  · intro hdisj
    have hbijℂ : Function.Bijective (Matrix.sylvesterMap A₁ℂ A₂ℂ) :=
      Matrix.bijective_sylvesterMap_of_isCoprime_charpoly A₁ℂ A₂ℂ
        (isCoprime_of_forall_root_ne_zero hdisj)
    have hinj : Function.Injective (Matrix.sylvesterMap A₁ A₂) := by
      intro X Y hXY
      have hdiff : Matrix.sylvesterMap A₁ A₂ (X - Y) = 0 := by rw [map_sub, hXY, sub_self]
      have hdiffℂ : Matrix.sylvesterMap A₁ℂ A₂ℂ ((X - Y).map Complex.ofReal) = 0 := by
        ext i j
        have hcast : ((Matrix.sylvesterMap A₁ A₂ (X - Y) i j : ℝ) : ℂ) = 0 := by
          rw [hdiff, Matrix.zero_apply, Complex.ofReal_zero]
        simpa [A₁ℂ, A₂ℂ, Matrix.sylvesterMap_apply, Matrix.sub_apply, Matrix.mul_apply] using hcast
      have hmap0 : (X - Y).map Complex.ofReal = 0 :=
        hbijℂ.1 (hdiffℂ.trans (map_zero (Matrix.sylvesterMap A₁ℂ A₂ℂ)).symm)
      ext i j
      exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (congr_fun₂ hmap0 i j))
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma l2_opNorm_map_ofReal_mulVec (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℂ (Fin n)) :
    ‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((A.map Complex.ofReal) *ᵥ v.ofLp)‖ ≤
      ‖A‖ * ‖v‖ := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (v.ofLp i).re
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (v.ofLp i).im
  have hv_sq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, u, w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hre_im (i : Fin n) :
      ((A.map Complex.ofReal) *ᵥ v.ofLp) i =
        ((A *ᵥ u.ofLp) i : ℂ) + ((A *ᵥ w.ofLp) i : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [u, w, Matrix.mulVec, dotProduct, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im]
  have hAv_sq :
      ‖(EuclideanSpace.equiv (Fin n) ℂ).symm ((A.map Complex.ofReal) *ᵥ v.ofLp)‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ u.ofLp)‖ ^ 2 +
          ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ w.ofLp)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖((A.map Complex.ofReal) *ᵥ v.ofLp) i‖ ^ 2 =
      ((A *ᵥ u.ofLp) i) ^ 2 + ((A *ᵥ w.ofLp) i) ^ 2
    rw [hre_im i, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  have hu_le : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ u.ofLp)‖ ^ 2 ≤
      (‖A‖ * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A u) 2
  have hw_le : ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ w.ofLp)‖ ^ 2 ≤
      (‖A‖ * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A w) 2
  rw [hAv_sq, mul_pow, hv_sq]
  nlinarith

private lemma re_lt_zero_of_isInClassSKO {M : Matrix (Fin n) (Fin n) ℝ} {K ω : ℝ}
    (hM : IsInClassSKO M K ω) (_hK : 0 < K) (hω : 0 < ω) {μ : ℂ} {v : Fin n → ℂ}
    (hv : v ≠ 0) (heig : (M.map Complex.ofReal) *ᵥ v = μ • v) :
    μ.re < 0 := by
  let Mℂ : Matrix (Fin n) (Fin n) ℂ := M.map Complex.ofReal
  have hexp_eig (t : ℝ) :
      (NormedSpace.exp (t • M)).map Complex.ofReal *ᵥ v =
        Complex.exp ((t : ℂ) * μ) • v := by
    have hexp_map :
        (NormedSpace.exp (t • M)).map Complex.ofReal = NormedSpace.exp ((t : ℂ) • Mℂ) := by
      have hsmul : (t • M).map (algebraMap ℝ ℂ) = (t : ℂ) • Mℂ := by ext i j; simp [Mℂ]
      change (NormedSpace.exp (t • M)).map (algebraMap ℝ ℂ) = NormedSpace.exp ((t : ℂ) • Mℂ)
      rw [Matrix.exp_map_ofReal (t • M), hsmul]
    rw [hexp_map]
    have hpow : ∀ k : ℕ, ((t : ℂ) • Mℂ) ^ k *ᵥ v = ((t : ℂ) * μ) ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec,
          heig, smul_smul, smul_smul]
        congr 1; ring
    let ev : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) :=
      { toLinearMap :=
          { toFun := fun X ↦ X *ᵥ v
            map_add' := fun X Y ↦ Matrix.add_mulVec X Y v
            map_smul' := fun c X ↦ Matrix.smul_mulVec c X v }
        cont := by
          refine continuous_pi fun i ↦ ?_
          change Continuous fun X : Matrix (Fin n) (Fin n) ℂ ↦ ∑ j : Fin n, X i j * v j
          fun_prop }
    have hsum1 :
        HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • ((t : ℂ) • Mℂ) ^ k) *ᵥ v)
          (NormedSpace.exp ((t : ℂ) • Mℂ) *ᵥ v) := by
      have hs := (NormedSpace.expSeries_summable (𝕂 := ℂ) ((t : ℂ) • Mℂ)).hasSum.mapL ev
      have hs' :
          HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • ((t : ℂ) • Mℂ) ^ k) *ᵥ v)
            (ev (∑' k : ℕ, NormedSpace.expSeries ℂ (Matrix (Fin n) (Fin n) ℂ) k
              (fun _ ↦ (t : ℂ) • Mℂ))) := by
        refine hs.congr_fun fun k ↦ ?_
        rw [NormedSpace.expSeries_apply_eq (𝕂 := ℂ)]
        rfl
      have heq1 :
          ev (∑' k : ℕ, NormedSpace.expSeries ℂ (Matrix (Fin n) (Fin n) ℂ) k
            (fun _ ↦ (t : ℂ) • Mℂ)) =
            NormedSpace.exp ((t : ℂ) • Mℂ) *ᵥ v := by
        change (∑' k : ℕ, NormedSpace.expSeries ℂ (Matrix (Fin n) (Fin n) ℂ) k
          (fun _ ↦ (t : ℂ) • Mℂ)) *ᵥ v = NormedSpace.exp ((t : ℂ) • Mℂ) *ᵥ v
        rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) ((t : ℂ) • Mℂ)]
        refine congrArg (· *ᵥ v) (tsum_congr fun k ↦ ?_)
        rw [NormedSpace.expSeries_apply_eq (𝕂 := ℂ)]
      exact heq1 ▸ hs'
    have hsum2 :
        HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • ((t : ℂ) • Mℂ) ^ k) *ᵥ v)
          (Complex.exp ((t : ℂ) * μ) • v) := by
      have hs :=
        ((NormedSpace.expSeries_summable (𝕂 := ℂ) ((t : ℂ) * μ)).hasSum).smul_const v
      have hs' :
          HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • ((t : ℂ) • Mℂ) ^ k) *ᵥ v)
            ((∑' k : ℕ, NormedSpace.expSeries ℂ ℂ k (fun _ ↦ (t : ℂ) * μ)) • v) := by
        refine hs.congr_fun fun k ↦ ?_
        rw [NormedSpace.expSeries_apply_eq (𝕂 := ℂ), Matrix.smul_mulVec, hpow k, smul_smul,
          smul_eq_mul]
      have heq2 :
          (∑' k : ℕ, NormedSpace.expSeries ℂ ℂ k (fun _ ↦ (t : ℂ) * μ)) • v =
            Complex.exp ((t : ℂ) * μ) • v := by
        rw [Complex.exp_eq_exp_ℂ, congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) ((t : ℂ) * μ)]
        refine congrArg (· • v) (tsum_congr fun k ↦ ?_)
        rw [NormedSpace.expSeries_apply_eq (𝕂 := ℂ)]
      exact heq2 ▸ hs'
    exact hsum1.unique hsum2
  let ve : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hve_pos : 0 < ‖ve‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hv; ext i; exact congrFun (congrArg WithLp.ofLp h0) i
  have hgrowth (t : ℝ) (ht : 0 < t) : Real.exp ((μ.re + ω) * t) ≤ K := by
    have hnorm_lhs :
        ‖(EuclideanSpace.equiv (Fin n) ℂ).symm
            ((NormedSpace.exp (t • M)).map Complex.ofReal *ᵥ ve.ofLp)‖ =
          Real.exp (t * μ.re) * ‖ve‖ := by
      have heq :
          (EuclideanSpace.equiv (Fin n) ℂ).symm
              ((NormedSpace.exp (t • M)).map Complex.ofReal *ᵥ ve.ofLp) =
            Complex.exp ((t : ℂ) * μ) • ve := by
        ext i; exact congrFun (hexp_eig t) i
      rw [heq, norm_smul, Complex.norm_exp]; simp
    rw [isInClassSKO_def] at hM
    have hnorm_rhs :
        ‖(EuclideanSpace.equiv (Fin n) ℂ).symm
            ((NormedSpace.exp (t • M)).map Complex.ofReal *ᵥ ve.ofLp)‖ ≤
          (K * Real.exp (-ω * t)) * ‖ve‖ :=
      (l2_opNorm_map_ofReal_mulVec (NormedSpace.exp (t • M)) ve).trans
        (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
    rw [hnorm_lhs] at hnorm_rhs
    have hexp_le : Real.exp (t * μ.re) ≤ K * Real.exp (-ω * t) :=
      le_of_mul_le_mul_right hnorm_rhs hve_pos
    calc Real.exp ((μ.re + ω) * t)
        = Real.exp (t * μ.re) * Real.exp (ω * t) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (K * Real.exp (-ω * t)) * Real.exp (ω * t) :=
          mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
      _ = K := by
          rw [mul_assoc, ← Real.exp_add]
          have : -ω * t + ω * t = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
  by_contra hge
  have hpos : 0 < μ.re + ω := by linarith [not_lt.mp hge]
  let t₀ : ℝ := (max K 1) / (μ.re + ω)
  have ht₀ : 0 < t₀ := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right K 1)) hpos
  have hbound := hgrowth t₀ ht₀
  rw [mul_div_cancel₀ _ hpos.ne'] at hbound
  linarith [Real.add_one_le_exp (max K 1), le_max_left K 1]

private lemma toEuclideanCLM_exp_smul_nonneg (M : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (τ • M)) =
      NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  let z : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • M)) v
  let eval : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap :=
        { toFun := fun X ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) X v
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      cont := Matrix.continuous_toEuclideanCLM.clm_apply continuous_const }
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (B (z s)) s := by
    intro s
    have hcomp := eval.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' M s)
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) (M * NormedSpace.exp (s • M)) v = B (z s) := by
      rw [map_mul]; rfl
    exact hmul ▸ hcomp
  have hz_cont : ContinuousOn z (Set.Ici 0) :=
    (continuous_iff_continuousAt.2 fun s ↦ (hz_deriv s).continuousAt).continuousOn
  simpa [z, B] using ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hz_cont
    (fun s _ ↦ (hz_deriv s).hasDerivWithinAt) hτ

private lemma isInClassSKO_add_of_isInClassSKO {Z A_Δ : Matrix (Fin n) (Fin n) ℝ} {K ω : ℝ}
    (hZ : IsInClassSKO Z K ω) (hK : 0 < K) :
    IsInClassSKO (Z + A_Δ) K (ω - K * ‖A_Δ‖) := by
  rw [isInClassSKO_def]
  intro _ t ht
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let B_Z := Matrix.toEuclideanCLM (𝕜 := ℝ) Z
  let B_Δ := Matrix.toEuclideanCLM (𝕜 := ℝ) A_Δ
  let ξ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • (Z + A_Δ))) v
  let eval : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap :=
        { toFun := fun X ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) X v
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      cont := Matrix.continuous_toEuclideanCLM.clm_apply continuous_const }
  have hξ_deriv : ∀ s : ℝ, HasDerivAt ξ ((B_Z + B_Δ) (ξ s)) s := by
    intro s
    have hcomp := eval.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (Z + A_Δ) s)
    have hmul :
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((Z + A_Δ) * NormedSpace.exp (s • (Z + A_Δ))) v =
          (B_Z + B_Δ) (ξ s) := by
      rw [map_mul, map_add]; rfl
    exact hmul ▸ hcomp
  have hξ_cont : Continuous ξ :=
    continuous_iff_continuousAt.2 fun s ↦ (hξ_deriv s).continuousAt
  let w : ℝ → ℝ := fun s ↦ Real.exp (ω * s) * ‖ξ s‖
  have hw_cont : Continuous w := by fun_prop
  have hw_bound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      w s ≤ K * ‖v‖ + (K * ‖A_Δ‖) * ∫ u in (0 : ℝ)..s, w u := by
    intro s hs
    let g : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ NormedSpace.exp ((s - u) • B_Z) (ξ u)
    let rhs : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun u ↦ NormedSpace.exp ((s - u) • B_Z) (B_Δ (ξ u))
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (rhs u) u := by
      intro u
      have hcomm : Commute (NormedSpace.exp ((s - u) • B_Z)) B_Z :=
        Commute.exp_left ((Commute.refl B_Z).smul_left (s - u))
      have hexp0 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • B_Z))
          (NormedSpace.exp ((s - u) • B_Z) * B_Z) (s - u) := by
        convert hasDerivAt_exp_smul_const' B_Z (s - u) using 1
        exact hcomm.eq
      have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((s - r) • B_Z))
          (-(NormedSpace.exp ((s - u) • B_Z) * B_Z)) u := by
        refine (hexp0.scomp u (by simpa using (hasDerivAt_id u).const_sub s)).congr_deriv ?_
        simp
      have hprod := hexp.clm_apply (hξ_deriv u)
      have heq :
          (-(NormedSpace.exp ((s - u) • B_Z) * B_Z)) (ξ u) +
            NormedSpace.exp ((s - u) • B_Z) ((B_Z + B_Δ) (ξ u)) = rhs u := by
        change -(NormedSpace.exp ((s - u) • B_Z) (B_Z (ξ u))) +
            NormedSpace.exp ((s - u) • B_Z) (B_Z (ξ u) + B_Δ (ξ u)) = rhs u
        rw [map_add, neg_add_cancel_left]
      simpa only [g, heq] using hprod
    have hrhs_cont : Continuous rhs := by
      have hexp_c : Continuous fun u : ℝ ↦ NormedSpace.exp ((s - u) • B_Z) :=
        (differentiable_exp_smul_const ℝ B_Z).continuous.comp (continuous_const.sub continuous_id)
      exact hexp_c.clm_apply (B_Δ.continuous.comp hξ_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg_deriv u)
      (hrhs_cont.intervalIntegrable 0 s)
    have hrep : ξ s = NormedSpace.exp (s • B_Z) v + ∫ u in (0 : ℝ)..s, rhs u := by
      have hgs : g s = ξ s := by simp [g]
      have hg0 : g 0 = NormedSpace.exp (s • B_Z) v := by simp [g, ξ]
      rw [← hgs, ← hg0]; exact eq_add_of_sub_eq' hftc.symm
    have hB_Z_norm : ∀ τ ≥ (0 : ℝ), ‖NormedSpace.exp (τ • B_Z)‖ ≤ K * Real.exp (-ω * τ) := by
      intro τ hτ
      rw [← toEuclideanCLM_exp_smul_nonneg Z hτ, Matrix.l2_opNorm_toEuclideanCLM]
      exact hZ.exp_norm_le_of_nonneg hτ
    have hnorm0 : ‖NormedSpace.exp (s • B_Z) v‖ ≤ K * Real.exp (-ω * s) * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hB_Z_norm s hs.1) (norm_nonneg _))
    have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) s,
        ‖rhs u‖ ≤ (K * ‖A_Δ‖ * Real.exp (-ω * s)) * w u := by
      intro u hu
      have hexp_split : Real.exp (-ω * (s - u)) * Real.exp (-ω * u) = Real.exp (-ω * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have hxu : ‖ξ u‖ = Real.exp (-ω * u) * w u := by
        dsimp only [w]
        rw [← mul_assoc, ← Real.exp_add]
        have h0 : -ω * u + ω * u = 0 := by ring
        rw [h0, Real.exp_zero, one_mul]
      calc ‖rhs u‖
          ≤ ‖NormedSpace.exp ((s - u) • B_Z)‖ * ‖B_Δ (ξ u)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖NormedSpace.exp ((s - u) • B_Z)‖ * (‖B_Δ‖ * ‖ξ u‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (-ω * (s - u))) * (‖A_Δ‖ * ‖ξ u‖) := by
            rw [Matrix.l2_opNorm_toEuclideanCLM]
            gcongr
            exact hB_Z_norm (s - u) (sub_nonneg.2 hu.2)
        _ = (K * ‖A_Δ‖ * Real.exp (-ω * s)) * w u := by
            rw [hxu, ← hexp_split]; ring
    have hint_norm : ‖∫ u in (0 : ℝ)..s, rhs u‖ ≤
        (K * ‖A_Δ‖ * Real.exp (-ω * s)) * ∫ u in (0 : ℝ)..s, w u := by
      have hpt_ae :
          ∀ᵐ u ∂MeasureTheory.volume,
            u ∈ Set.Ioc (0 : ℝ) s →
              ‖rhs u‖ ≤ (K * ‖A_Δ‖ * Real.exp (-ω * s)) * w u :=
        Filter.Eventually.of_forall hpt
      have hbound_int := intervalIntegral.norm_integral_le_of_norm_le hs.1 hpt_ae
        ((hw_cont.intervalIntegrable 0 s).const_mul (K * ‖A_Δ‖ * Real.exp (-ω * s)))
      rwa [intervalIntegral.integral_const_mul] at hbound_int
    have hξs : ‖ξ s‖ ≤ K * Real.exp (-ω * s) * ‖v‖ +
        (K * ‖A_Δ‖ * Real.exp (-ω * s)) * ∫ u in (0 : ℝ)..s, w u :=
      hrep ▸ (norm_add_le _ _).trans (add_le_add hnorm0 hint_norm)
    have hexp_cancel : Real.exp (ω * s) * Real.exp (-ω * s) = 1 := by
      rw [← Real.exp_add]
      have h0 : ω * s + -ω * s = 0 := by ring
      rw [h0, Real.exp_zero]
    calc w s = Real.exp (ω * s) * ‖ξ s‖ := rfl
      _ ≤ Real.exp (ω * s) * (K * Real.exp (-ω * s) * ‖v‖ +
            (K * ‖A_Δ‖ * Real.exp (-ω * s)) * ∫ u in (0 : ℝ)..s, w u) := by gcongr
      _ = K * ‖v‖ + (K * ‖A_Δ‖) * ∫ u in (0 : ℝ)..s, w u := by
          have h1 : Real.exp (ω * s) * (K * Real.exp (-ω * s) * ‖v‖) =
              (Real.exp (ω * s) * Real.exp (-ω * s)) * (K * ‖v‖) := by ring
          have h2 : Real.exp (ω * s) *
              ((K * ‖A_Δ‖ * Real.exp (-ω * s)) * ∫ u in (0 : ℝ)..s, w u) =
              (Real.exp (ω * s) * Real.exp (-ω * s)) *
                ((K * ‖A_Δ‖) * ∫ u in (0 : ℝ)..s, w u) := by ring
          rw [mul_add, h1, h2, hexp_cancel, one_mul, one_mul]
  let c : ℝ := K * ‖A_Δ‖
  let W : ℝ → ℝ := fun s ↦ K * ‖v‖ + c * ∫ u in (0 : ℝ)..s, w u
  have hW_deriv : ∀ s : ℝ, HasDerivAt W (c * w s) s := by
    intro s
    have hint_d := intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 s)
      (hw_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hw_cont.continuousAt
    exact (hint_d.const_mul c).const_add (K * ‖v‖)
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * W s
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (Real.exp (-c * s) * (c * (w s - W s))) s := by
    intro s
    have hexp := ((hasDerivAt_id s).const_mul (-c)).exp
    refine (hexp.mul (hW_deriv s)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hφ_anti : AntitoneOn φ (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (continuous_iff_continuousAt.2 fun s ↦ (hφ_deriv s).continuousAt).continuousOn
      (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hφ_deriv s).deriv]
    have hss : s ∈ Set.Icc (0 : ℝ) t := interior_subset hs
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (hw_bound s hss)))
  have hφt : φ t ≤ φ 0 := hφ_anti ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
  simp only [φ, W, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
    add_zero] at hφt
  have hwt : w t ≤ K * ‖v‖ * Real.exp (c * t) := by
    calc w t ≤ W t := hw_bound t ⟨ht.le, le_rfl⟩
      _ = Real.exp (c * t) * (Real.exp (-c * t) * W t) := by
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : c * t + -c * t = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
      _ ≤ Real.exp (c * t) * (K * ‖v‖) := by gcongr
      _ = K * ‖v‖ * Real.exp (c * t) := by ring
  have hexp_inv : Real.exp (-ω * t) * Real.exp (ω * t) = 1 := by
    rw [← Real.exp_add]
    have h0 : -ω * t + ω * t = 0 := by ring
    rw [h0, Real.exp_zero]
  have hexp_prod : Real.exp (-ω * t) * Real.exp (c * t) = Real.exp (-(ω - c) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖ξ t‖ = Real.exp (-ω * t) * w t := by dsimp only [w]; rw [← mul_assoc, hexp_inv, one_mul]
    _ ≤ Real.exp (-ω * t) * (K * ‖v‖ * Real.exp (c * t)) := by gcongr
    _ = K * Real.exp (-(ω - c) * t) * ‖v‖ := by
        calc Real.exp (-ω * t) * (K * ‖v‖ * Real.exp (c * t))
            = K * (Real.exp (-ω * t) * Real.exp (c * t)) * ‖v‖ := by ring
          _ = K * Real.exp (-(ω - c) * t) * ‖v‖ := by rw [hexp_prod]

/-- Unique solvability of the perturbed Sylvester equation (Section 4, Eq. (29)): if
`Z ∈ IsInClassSKO Z K ω` with `0 < K`, `0 < ω`, and `‖A_Δ‖ < ω / K` in the `ℓ²` operator norm,
then for every `C : Matrix (Fin n) (Fin n) ℝ` there exists a unique `E : Matrix (Fin n) (Fin n) ℝ`
such that `(Z + A_Δ) * E + E * Z = C`. -/
theorem existsUnique_perturbed_sylvester_of_isInClassSKO
    {Z A_Δ : Matrix (Fin n) (Fin n) ℝ} {K ω : ℝ}
    (hZ : IsInClassSKO Z K ω) (hK : 0 < K) (hω : 0 < ω)
    (hA : ‖A_Δ‖ < ω / K) (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃! E : Matrix (Fin n) (Fin n) ℝ, (Z + A_Δ) * E + E * Z = C := by
  have hω_pert : 0 < ω - K * ‖A_Δ‖ := by
    have hmul : K * ‖A_Δ‖ < ω := by linarith [(lt_div_iff₀' hK).mp hA]
    linarith
  have hZ_pert : IsInClassSKO (Z + A_Δ) K (ω - K * ‖A_Δ‖) :=
    isInClassSKO_add_of_isInClassSKO hZ hK
  have hbij : Function.Bijective (Matrix.sylvesterMap (Z + A_Δ) (-Z)) := by
    rw [sylvesterMap_bijective_iff_disjoint_spectrum]
    intro μ hμ₁ hμ₂
    obtain ⟨u, hu_ne, hu⟩ := exists_mulVec_of_charpoly_eval_eq_zero hμ₁
    obtain ⟨w, hw_ne, hw₀⟩ := exists_mulVec_of_charpoly_eval_eq_zero hμ₂
    have hw : (Z.map Complex.ofReal) *ᵥ w = (-μ) • w := by
      have hneg : ((-Z).map Complex.ofReal) = -(Z.map Complex.ofReal) := by ext a b; simp
      rw [hneg, Matrix.neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at hw₀
      exact hw₀
    have hre₁ : μ.re < 0 := re_lt_zero_of_isInClassSKO hZ_pert hK hω_pert hu_ne hu
    have hre₂ : (-μ).re < 0 := re_lt_zero_of_isInClassSKO hZ hK hω hw_ne hw
    simp only [Complex.neg_re] at hre₂
    linarith
  simpa only [Matrix.sylvesterMap_apply, Matrix.mul_neg, sub_neg_eq_add] using
    hbij.existsUnique C

end SylvesterReduction

end Papers.arxiv_1607_08441
