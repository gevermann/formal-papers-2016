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

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Optimization.Control.Controllability.Hautus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1607_08441.Defs
public import Papers.arxiv_1607_08441.RiccatiUpdate
public import TauCeti.Analysis.InnerProductSpace.Sylvester

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Sylvester Operator Separation Constant and Benchmark Witnesses

This module formalizes the Frobenius-norm Sylvester operator, separation constant, perturbation
bounds, non-degenerate $2 \times 2$ Riccati update witness, and five-dimensional benchmark
matrices for State-Dependent Coefficient (SDC) systems:

1. **Sylvester operator, separation constant, and Frobenius perturbation estimate
   (`sylvesterMatCLM`, `frobenius_norm_le_opNorm_inv_mul_frobenius`, `sylvesterSep`,
   `sylvesterSep_eq_inv_opNorm_inverse`)**: the matrix Sylvester continuous linear operator
   $E \mapsto A_1 E - E A_2$, the norm bound $\|E\|_F \le \|\mathcal{P}^{-1}\| \|C\|_F$, and the
   identity $\mathrm{sep}(A_1, A_2) = \|\mathcal{P}^{-1}\|^{-1}$.
2. **Non-degenerate $2 \times 2$ witness and 5D benchmark matrices
   (`exists_riccatiUpdate_witness_fin_two`, `fiveDimSDC`, `fiveDimB`, `fiveDimC`, `fiveDimR`,
   `fiveDimQ`, `fiveDimX₀`, `posDef_fiveDimR`, `posSemidef_fiveDimQ`,
   `isControllable_fiveDimSDC_of_ne_zero`, `not_isObservable_fiveDimSDC`,
   `not_isControllable_fiveDimSDC_of_zero_and_ne_zero`,
   `not_isHurwitzStable_fiveDimSDC_sub_mul_of_zero_and_ne_zero`)**.

## Source correspondence

- Compiled source: `arXiv:1607.08441v1` (`chapters/stabsdrefb.tex` Section 4,
  `chapters/numexa.tex` Section 5):
  - Sylvester operator, separation, and norm estimate (Section 4, Eq. (30)): `sylvesterMatCLM`,
    `frobenius_norm_le_opNorm_inv_mul_frobenius`, `sylvesterSep`,
    `sylvesterSep_eq_inv_opNorm_inverse`.
  - Five-dimensional SDC benchmark (Section 5, Eq. (31)): `fiveDimSDC`, `fiveDimB`, `fiveDimC`,
    `fiveDimR`, `fiveDimQ`, `fiveDimX₀`, `posDef_fiveDimR`, `posSemidef_fiveDimQ`,
    `isControllable_fiveDimSDC_of_ne_zero`, `not_isObservable_fiveDimSDC`,
    `not_isControllable_fiveDimSDC_of_zero_and_ne_zero`,
    `not_isHurwitzStable_fiveDimSDC_sub_mul_of_zero_and_ne_zero`.

## Formalization notes

- In Section 5 (`chapters/numexa.tex`, Eq. (31)), the prose states that the 5D benchmark system
  is controllable and observable independent of the state $\xi(t)$. In fact, the fifth column
  (0-based index 4) of both $A(x)$ and $C$ is identically zero so $(A(x), C)$ is unobservable for
  every $x$, and when $x_1 = 0$ with $x_4 \neq 0$, $(A(x), B)$ is uncontrollable and $A(x) - B F$
  has the positive eigenvalue $x_4^2 > 0$ for every feedback matrix $F$
  (`not_isObservable_fiveDimSDC`, `not_isControllable_fiveDimSDC_of_zero_and_ne_zero`,
  `not_isHurwitzStable_fiveDimSDC_sub_mul_of_zero_and_ne_zero`).
-/

@[expose] public section

namespace Papers.arxiv_1607_08441

open scoped Matrix

/-! ### 1. Sylvester Operator and Frobenius Perturbation Estimate -/

section SylvesterOperator

open scoped Matrix.Norms.Frobenius

/-- Local Frobenius uniform space structure on `Matrix (Fin n) (Fin n) ℝ` overriding the
product uniform structure inside `section SylvesterOperator`. -/
noncomputable local instance instFrobeniusUniformSpace {n : ℕ} :
    UniformSpace (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.frobeniusNormedAddCommGroup.toUniformSpace

/-- Local Frobenius topological space structure on `Matrix (Fin n) (Fin n) ℝ` overriding the
product topology inside `section SylvesterOperator`. -/
noncomputable local instance instFrobeniusTopologicalSpace {n : ℕ} :
    TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace

/-- The matrix Sylvester continuous linear operator `E ↦ A₁ * E - E * A₂` on
`Matrix (Fin n) (Fin n) ℝ` equipped with the Frobenius inner product and norm. -/
noncomputable def sylvesterMatCLM {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) A₁ -
    (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip A₂

/-- Pointwise evaluation of `sylvesterMatCLM`. -/
@[simp]
theorem sylvesterMatCLM_apply {n : ℕ} (A₁ A₂ E : Matrix (Fin n) (Fin n) ℝ) :
    sylvesterMatCLM A₁ A₂ E = A₁ * E - E * A₂ :=
  rfl

/-- Compatibility between `sylvesterMatCLM` and `ContinuousLinearMap.sylvester` under
`Matrix.toEuclideanCLM`. -/
theorem toEuclideanCLM_sylvesterMatCLM {n : ℕ} (A₁ A₂ E : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (sylvesterMatCLM A₁ A₂ E) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A₁).sylvester
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A₂) (Matrix.toEuclideanCLM (𝕜 := ℝ) E) := by
  simp only [sylvesterMatCLM_apply, map_sub, map_mul, ContinuousLinearMap.sylvester_apply,
    ContinuousLinearMap.mul_def]

/-- Column-stacking (`vec`) linear isometry equivalence between `Matrix (Fin n) (Fin n) ℝ`
(with the Frobenius norm) and `EuclideanSpace ℝ (Fin n × Fin n)`. -/
def vecLinearIsometryEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) where
  toFun E := WithLp.toLp 2 (Function.uncurry E)
  invFun v := Matrix.of (Function.curry v.ofLp)
  left_inv E := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' E₁ E₂ := by ext ⟨i, j⟩; rfl
  map_smul' r E := by ext ⟨i, j⟩; rfl
  norm_map' E := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Function.uncurry, Real.norm_eq_abs, sq_abs]

/-- Perturbation norm estimate for an invertible continuous linear equivalence `P` on
`Matrix (Fin n) (Fin n) ℝ` (equipped with the Frobenius norm): if `P E = C`, then
`‖E‖_F ≤ ‖P⁻¹‖_op * ‖C‖_F`. -/
theorem frobenius_norm_le_opNorm_inv_mul_frobenius {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (E C : Matrix (Fin n) (Fin n) ℝ) (hPE : P E = C) :
    ‖E‖ ≤ ‖(P.symm : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ)‖ * ‖C‖ := by
  have hE : E = P.symm C := (P.symm_apply_eq.mpr hPE.symm).symm
  rw [hE]
  exact (P.symm : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ).le_opNorm C

/-- Perturbation norm estimate for any invertible continuous linear operator `P` on
`Matrix (Fin n) (Fin n) ℝ` (in particular `sylvesterMatCLM A₁ A₂`): if `P.IsInvertible` and
`P E = C`, then `‖E‖_F ≤ ‖P.inverse‖_op * ‖C‖_F`. -/
theorem frobenius_norm_le_opNorm_inverse_mul_frobenius {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hP : P.IsInvertible) (E C : Matrix (Fin n) (Fin n) ℝ) (hPE : P E = C) :
    ‖E‖ ≤ ‖P.inverse‖ * ‖C‖ := by
  have hE : E = P.inverse C := by rw [← hPE, hP.inverse_apply_self]
  rw [hE]
  exact P.inverse.le_opNorm C

/-- Frobenius perturbation bound for matrix left-multiplication: for any invertible matrix
`P : Matrix (Fin n) (Fin n) ℝ` with `P * E = C`, `‖E‖_F ≤ ‖P⁻¹‖_op * ‖C‖_F`. -/
theorem frobenius_norm_le_l2_opNorm_inv_mul_frobenius {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P)
    (E C : Matrix (Fin n) (Fin n) ℝ) (hPE : P * E = C) :
    ‖E‖ ≤ @Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm P⁻¹ *
      ‖C‖ := by
  let opN : ℝ :=
    @Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm P⁻¹
  have hop_nn : 0 ≤ opN := by
    dsimp only [opN]
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact norm_nonneg _
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hE : E = P⁻¹ * C := by
    calc E = (P⁻¹ * P) * E := by rw [Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]
      _ = P⁻¹ * C := by rw [Matrix.mul_assoc, hPE]
  rw [hE]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hop_nn (norm_nonneg _))).mp ?_
  have hsq (M : Matrix (Fin n) (Fin n) ℝ) : ‖M‖ ^ 2 = ∑ j : Fin n, ∑ i : Fin n, (M i j) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [mul_pow, hsq (P⁻¹ * C), hsq C, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ C i j)
  have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin n, (C i j) ^ 2 := by
    rw [EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v, Real.norm_eq_abs, sq_abs]
  have hcol :
      ∑ i : Fin n, ((P⁻¹ * C) i j) ^ 2 =
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (P⁻¹ *ᵥ v.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  rw [hcol, ← hv_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec P⁻¹ v) 2

/-- Separation constant `\mathrm{sep}(A_1, A_2) = \inf_{E \neq 0} \|A_1 E - E A_2\|_F / \|E\|_F`
of two square matrices `A₁, A₂ : Matrix (Fin n) (Fin n) ℝ` under the Frobenius norm. -/
noncomputable def sylvesterSep {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { r : ℝ | ∃ E : Matrix (Fin n) (Fin n) ℝ, E ≠ 0 ∧ r = ‖A₁ * E - E * A₂‖ / ‖E‖ }

/-- Unfolding lemma for `sylvesterSep`. -/
theorem sylvesterSep_def {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) :
    sylvesterSep A₁ A₂ =
      sInf { r : ℝ | ∃ E : Matrix (Fin n) (Fin n) ℝ, E ≠ 0 ∧ r = ‖A₁ * E - E * A₂‖ / ‖E‖ } :=
  rfl

/-- When `0 < n` and the matrix Sylvester operator `P = sylvesterMatCLM A₁ A₂` is invertible, the
separation constant equals the reciprocal operator norm of `P.inverse`:
`\mathrm{sep}(A_1, A_2) = \|P^{-1}\|^{-1}`. -/
theorem sylvesterSep_eq_inv_opNorm_inverse {n : ℕ} (hn : 0 < n)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ)
    (hinv : (sylvesterMatCLM A₁ A₂).IsInvertible) :
    sylvesterSep A₁ A₂ = ‖(sylvesterMatCLM A₁ A₂).inverse‖⁻¹ := by
  let P : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ := sylvesterMatCLM A₁ A₂
  let S : Set ℝ :=
    { r : ℝ | ∃ E : Matrix (Fin n) (Fin n) ℝ, E ≠ 0 ∧ r = ‖A₁ * E - E * A₂‖ / ‖E‖ }
  have h1_ne : (1 : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
    intro h0
    have hval := congr_fun₂ h0 ⟨0, hn⟩ ⟨0, hn⟩
    simp at hval
  have hS_ne : S.Nonempty := ⟨‖A₁ * 1 - 1 * A₂‖ / ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖, 1, h1_ne, rfl⟩
  have hinv_pos : 0 < ‖P.inverse‖ := by
    by_contra hle
    have heq0 : ‖P.inverse‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have h1_norm : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ ‖P.inverse‖ * ‖P 1‖ := by
      calc ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
          = ‖P.inverse (P 1)‖ := by rw [hinv.inverse_apply_self]
        _ ≤ ‖P.inverse‖ * ‖P 1‖ := P.inverse.le_opNorm (P 1)
    rw [heq0, zero_mul] at h1_norm
    exact (norm_pos_iff.mpr h1_ne).not_ge h1_norm
  have hlow : ∀ r ∈ S, ‖P.inverse‖⁻¹ ≤ r := by
    rintro r ⟨E, hE, rfl⟩
    have hE_pos : 0 < ‖E‖ := norm_pos_iff.mpr hE
    have hbound : ‖E‖ ≤ ‖P.inverse‖ * ‖P E‖ :=
      frobenius_norm_le_opNorm_inverse_mul_frobenius P hinv E (P E) rfl
    have hPE_eq : ‖P E‖ = ‖A₁ * E - E * A₂‖ := rfl
    rw [← hPE_eq, le_div_iff₀ hE_pos, inv_mul_le_iff₀ hinv_pos]
    exact hbound
  have hge : ‖P.inverse‖⁻¹ ≤ sInf S := le_csInf hS_ne hlow
  have hsInf_pos : 0 < sInf S := lt_of_lt_of_le (inv_pos.mpr hinv_pos) hge
  have hbdd : BddBelow S := ⟨‖P.inverse‖⁻¹, hlow⟩
  have hop_le : ‖P.inverse‖ ≤ (sInf S)⁻¹ := by
    obtain ⟨Pe, hPe⟩ := hinv
    have hPinv :
        P.inverse = (Pe.symm : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ) := by
      change (sylvesterMatCLM A₁ A₂).inverse = _
      rw [← hPe, ContinuousLinearMap.inverse_equiv]
    refine ContinuousLinearMap.opNorm_le_bound P.inverse (inv_nonneg.mpr hsInf_pos.le) fun C ↦ ?_
    by_cases hC : C = 0
    · subst hC
      simp
    · let E : Matrix (Fin n) (Fin n) ℝ := P.inverse C
      have hPE : P E = C := by
        change sylvesterMatCLM A₁ A₂ (P.inverse C) = C
        rw [← hPe, hPinv]
        exact Pe.apply_symm_apply C
      have hE : E ≠ 0 := by
        intro hE0
        apply hC
        rw [← hPE, hE0, map_zero]
      have hmem : ‖C‖ / ‖E‖ ∈ S := ⟨E, hE, by rw [← hPE]; rfl⟩
      have hcs : sInf S ≤ ‖C‖ / ‖E‖ := csInf_le hbdd hmem
      by_cases hE_norm : ‖E‖ = 0
      · simp [E, hE_norm, mul_nonneg (inv_nonneg.mpr hsInf_pos.le) (norm_nonneg C)]
      · have hE_pos : 0 < ‖E‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hE_norm)
        have hmul : sInf S * ‖E‖ ≤ ‖C‖ := (le_div_iff₀ hE_pos).mp hcs
        exact (le_inv_mul_iff₀ hsInf_pos).mpr hmul
  have hle : sInf S ≤ ‖P.inverse‖⁻¹ := (le_inv_comm₀ hsInf_pos hinv_pos).mpr hop_le
  exact le_antisymm hle hge

end SylvesterOperator

/-! ### 2. Joint-Satisfiability Witness and 5D Benchmark Matrices -/

section WitnessesAndExamples

open scoped ComplexOrder Matrix.Norms.L2Operator

/-- Non-degenerate `2 × 2` joint-satisfiability witness demonstrating that all hypotheses of
Problem 4.3 and Theorem 4.2 (`R.PosDef`, `Q.PosSemidef`,
`P.IsSymm`, `IsSDRE`, `IsInClassSKO`, `IsRiccatiInvariantSubspace`,
`IsHamiltonianInvariantSubspace`, `0 < c < 1`, `‖E‖ < c`, and both literal and Hamiltonian
Riccati update solutions) hold simultaneously on a non-diagonal system. -/
theorem exists_riccatiUpdate_witness_fin_two :
    ∃ (A_x B Q R P Z A_Δ Q_Δ Q_ΔH R_Δ E : Matrix (Fin 2) (Fin 2) ℝ) (c K ω : ℝ),
      A_x 0 1 ≠ 0 ∧ P 0 1 ≠ 0 ∧ A_Δ 0 1 ≠ 0 ∧ E 0 1 ≠ 0 ∧
      R.PosDef ∧ Q.PosSemidef ∧ P.IsSymm ∧
      IsSDRE A_x B Q R P ∧ Z = A_x - B * R⁻¹ * Bᵀ * P ∧
      0 < K ∧ 0 < ω ∧ IsInClassSKO Z K ω ∧
      IsRiccatiInvariantSubspace A_x B Q R⁻¹ 0 P Z ∧
      IsHamiltonianInvariantSubspace A_x B Q R⁻¹ 0 P Z ∧
      0 < c ∧ c < 1 ∧ ‖E‖ < c ∧
      IsRiccatiUpdateSolution A_x B Q R P Z A_Δ c Q_Δ R_Δ E ∧
      IsHamiltonianRiccatiUpdateSolution A_x B Q R P Z A_Δ c Q_ΔH R_Δ E := by
  let A_x : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![2, 2; 2, 2]
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  let Z : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 0; 0, -2]
  let A_Δ : Matrix (Fin 2) (Fin 2) ℝ := !![-(1 / 5), -(1 / 5); -(1 / 5), -(1 / 5)]
  let Q_Δ : Matrix (Fin 2) (Fin 2) ℝ := !![-(18 / 25), -(18 / 25); -(18 / 25), -(18 / 25)]
  let Q_ΔH : Matrix (Fin 2) (Fin 2) ℝ := !![-(2 / 25), -(2 / 25); -(2 / 25), -(2 / 25)]
  let R_Δ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 4; 1 / 4, 0]
  refine ⟨A_x, B, Q, R, P, Z, A_Δ, Q_Δ, Q_ΔH, R_Δ, E, 1 / 2, 1, 2, ?_⟩
  have hQ_eq : Q = Pᴴ * P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.isValue,
        star_trivial, Q, P] <;> norm_num
  have hQ_psd : Q.PosSemidef := by
    rw [hQ_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  have hP_symm : P.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hSDRE : IsSDRE A_x B Q R P := by
    rw [isSDRE_iff]
    dsimp only [R]
    rw [inv_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, A_x, B, Q, P] <;>
      norm_num
  have hZ_eq : Z = A_x - B * R⁻¹ * Bᵀ * P := by
    dsimp only [R]
    rw [inv_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Z, A_x, B, P] <;>
      norm_num
  have hZ_sko : IsInClassSKO Z 1 2 := by
    rw [isInClassSKO_def]
    intro _ τ _
    let _ := Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℝ)
    have hZ_smul : τ • Z = (-2 * τ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Z, Matrix.smul_apply] <;> ring
    rw [hZ_smul, one_mul]
    exact TauCeti.norm_exp_smul_one_le Matrix.l2_opNorm_one_le (-2 * τ)
  have hric : IsRiccatiInvariantSubspace A_x B Q R⁻¹ 0 P Z := by
    rw [isRiccatiInvariantSubspace_iff]
    dsimp only [R]
    rw [inv_one]
    refine ⟨?_, ?_⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two,
            Fin.isValue, A_x, B, Q, P, Z] <;>
          norm_num
  have hham : IsHamiltonianInvariantSubspace A_x B Q R⁻¹ 0 P Z := by
    rw [hZ_eq]
    exact isHamiltonianInvariantSubspace_of_isSDRE hSDRE hP_symm
  have hE_norm : ‖E‖ < (1 / 2 : ℝ) := by
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    have hU_mem : U ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fin.sum_univ_two,
          Fin.isValue, star_trivial, U] <;>
        norm_num
    have hEU : E = (1 / 4 : ℝ) • U := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E, U]
    have hU_le : ‖U‖ ≤ 1 := Matrix.l2_opNorm_unitary_le_one ⟨U, hU_mem⟩
    rw [hEU, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hupd_lit : IsRiccatiUpdateSolution A_x B Q R P Z A_Δ (1 / 2) Q_Δ R_Δ E := by
    rw [riccatiUpdate_iff_sylvester_repaired hric]
    refine ⟨⟨?_, ?_⟩, hE_norm⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_two,
            Fin.isValue, A_x, B, Q, P, Z, A_Δ, Q_Δ, R_Δ, E] <;> norm_num
  have hupd_ham : IsHamiltonianRiccatiUpdateSolution A_x B Q R P Z A_Δ (1 / 2) Q_ΔH R_Δ E := by
    rw [hamiltonianRiccatiUpdate_iff_sylvester hham]
    refine ⟨⟨?_, ?_⟩, hE_norm⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_two,
            Fin.isValue, A_x, B, Q, P, Z, A_Δ, Q_ΔH, R_Δ, E] <;> norm_num
  refine ⟨by norm_num [A_x], by norm_num [P], by norm_num [A_Δ], by norm_num [E],
    Matrix.PosDef.one, hQ_psd, hP_symm, hSDRE, hZ_eq, zero_lt_one, zero_lt_two, hZ_sko,
    hric, hham, by norm_num, by norm_num, hE_norm, hupd_lit, hupd_ham⟩

/-- Five-dimensional benchmark SDC state matrix `A(x)` from Section 5 (Eq. (31)):
row 2 has `(x 3)^2` in column 3 and row 3 has `-x 0` in column 0 and `(x 3)^2` in column 3
(corresponding to 1-based `\xi_4^2` and `-\xi_1`). -/
def fiveDimSDC (x : EuclideanSpace ℝ (Fin 5)) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, (x 3) ^ 2, 0;
     -(x 0), 0, 0, (x 3) ^ 2, 0;
     0, 0, 0, 0, 0]

/-- Five-dimensional benchmark input matrix `B ∈ ℝ^{5 × 2}`. -/
def fiveDimB : Matrix (Fin 5) (Fin 2) ℝ :=
  !![0, 0;
     0, 0;
     1, 0;
     0, 0;
     0, 1]

/-- Five-dimensional benchmark output observation matrix `C ∈ ℝ^{2 × 5}`. -/
def fiveDimC : Matrix (Fin 2) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0;
     0, 0, 0, 1, 0]

/-- Five-dimensional benchmark control weight matrix `R = 10^{-3} I_{2 × 2}`. -/
noncomputable def fiveDimR : Matrix (Fin 2) (Fin 2) ℝ :=
  ((10 : ℝ) ^ (-3 : ℤ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Five-dimensional benchmark state weight matrix `Q = Cᵀ * C`. -/
def fiveDimQ : Matrix (Fin 5) (Fin 5) ℝ :=
  fiveDimCᵀ * fiveDimC

/-- Five-dimensional benchmark initial state `x₀ = [-1.3, -1.4, -1.1, -2.0, 0.3]ᵀ`. -/
noncomputable def fiveDimX₀ : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![-(13 / 10), -(7 / 5), -(11 / 10), -2, 3 / 10]

/-- `fiveDimR` is positive definite. -/
theorem posDef_fiveDimR : fiveDimR.PosDef := by
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (-3 : ℤ) := by norm_num
  exact Matrix.PosDef.one.smul hpos

/-- `fiveDimQ = fiveDimCᵀ * fiveDimC` is positive semidefinite. -/
theorem posSemidef_fiveDimQ : fiveDimQ.PosSemidef := by
  simpa [fiveDimQ] using Matrix.posSemidef_conjTranspose_mul_self fiveDimC

/-- For every state `x : EuclideanSpace ℝ (Fin 5)` with `x 0 ≠ 0`, the five-dimensional SDC pair
`(fiveDimSDC x, fiveDimB)` is controllable (`Matrix.IsControllable`). -/
theorem isControllable_fiveDimSDC_of_ne_zero (x : EuclideanSpace ℝ (Fin 5)) (hx0 : x 0 ≠ 0) :
    Matrix.IsControllable (fiveDimSDC x) fiveDimB := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv hAv hBv
  have hv2 : v 2 = 0 := by
    simpa [fiveDimB, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hBv 0
  have hv4 : v 4 = 0 := by
    simpa [fiveDimB, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hBv 1
  have hv1 : v 1 = 0 := by
    simpa [fiveDimSDC, hv2, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hAv 2
  have hv0 : v 0 = 0 := by
    simpa [fiveDimSDC, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hAv 1
  have hv3 : v 3 = 0 := by
    have hmul : -((x 0 : ℂ)) * v 3 = 0 := by
      simpa [fiveDimSDC, hv0, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hAv 0
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hx0))
  apply hv
  ext i
  fin_cases i <;> assumption

/-- For every state `x : EuclideanSpace ℝ (Fin 5)`, the five-dimensional SDC pair
`(fiveDimSDC x, fiveDimC)` is not observable (`¬ Matrix.IsObservable`), because the fifth column
(index `4`) is identically zero in both `fiveDimSDC x` and `fiveDimC`. -/
theorem not_isObservable_fiveDimSDC (x : EuclideanSpace ℝ (Fin 5)) :
    ¬ Matrix.IsObservable (fiveDimSDC x) fiveDimC := by
  intro hobs
  let v : Fin 5 → ℂ := Pi.single 4 1
  have hv : v ≠ 0 := fun h0 ↦ by simpa [v] using congrFun h0 4
  have hAv : ((fiveDimSDC x).map (algebraMap ℝ ℂ)) *ᵥ v = (0 : ℂ) • v := by
    ext i
    simp only [v, Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [fiveDimSDC]
  have hCv : (fiveDimC.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
    ext i
    simp only [v, Matrix.mulVec_single, Pi.zero_apply]
    fin_cases i <;> simp [fiveDimC]
  exact Matrix.isObservable_real_iff_pbh.mp hobs 0 v hv hAv hCv

/-- When `x 0 = 0` and `x 3 ≠ 0`, the five-dimensional SDC pair `(fiveDimSDC x, fiveDimB)` is not
controllable (`¬ Matrix.IsControllable`), since `(x 3) ^ 2` is an uncontrollable left eigenvalue
with left eigenvector `Pi.single 3 1`. -/
theorem not_isControllable_fiveDimSDC_of_zero_and_ne_zero (x : EuclideanSpace ℝ (Fin 5))
    (hx0 : x 0 = 0) (_hx3 : x 3 ≠ 0) :
    ¬ Matrix.IsControllable (fiveDimSDC x) fiveDimB := by
  intro hctrl
  let lam : ℂ := (((x 3) ^ 2 : ℝ) : ℂ)
  let v : Fin 5 → ℂ := Pi.single 3 1
  have hv : v ≠ 0 := fun h0 ↦ by simpa [v] using congrFun h0 3
  have hAv : ((fiveDimSDC x)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v := by
    ext i
    simp only [v, Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [lam, hx0, fiveDimSDC]
  have hBv : (fiveDimBᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
    ext i
    simp only [v, Matrix.mulVec_single, Pi.zero_apply]
    fin_cases i <;> simp [fiveDimB]
  exact Matrix.isControllable_real_iff_pbh.mp hctrl lam v hv hAv hBv

/-- When `x 0 = 0` and `x 3 ≠ 0`, no static state feedback `F : Matrix (Fin 2) (Fin 5) ℝ` can
Hurwitz-stabilize `fiveDimSDC x - fiveDimB * F`, because `(x 3) ^ 2 > 0` remains a left eigenvalue
with left eigenvector `Pi.single 3 1`. -/
theorem not_isHurwitzStable_fiveDimSDC_sub_mul_of_zero_and_ne_zero (x : EuclideanSpace ℝ (Fin 5))
    (hx0 : x 0 = 0) (hx3 : x 3 ≠ 0) (F : Matrix (Fin 2) (Fin 5) ℝ) :
    ¬ Matrix.IsHurwitzStable (fiveDimSDC x - fiveDimB * F) := by
  intro hH
  have hHt : Matrix.IsHurwitzStable (fiveDimSDC x - fiveDimB * F)ᵀ :=
    (Matrix.isHurwitzStable_transpose_iff (fiveDimSDC x - fiveDimB * F)).mpr hH
  let lam : ℂ := (((x 3) ^ 2 : ℝ) : ℂ)
  let v : Fin 5 → ℂ := Pi.single 3 1
  have hv : v ≠ 0 := fun h0 ↦ by simpa [v] using congrFun h0 3
  have hAv : ((fiveDimSDC x - fiveDimB * F)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v := by
    have hzero : (![0, 0] : Fin 2 → ℝ) = 0 := by ext j; fin_cases j <;> rfl
    ext i
    simp only [v, Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;>
      simp [lam, hx0, fiveDimSDC, fiveDimB, hzero]
  have hre : lam.re < 0 :=
    (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hHt lam v hv hAv
  have hpos : (0 : ℝ) < lam.re := by
    rw [show lam.re = x 3 ^ 2 from Complex.ofReal_re (x 3 ^ 2)]
    exact sq_pos_iff.mpr hx3
  linarith

end WitnessesAndExamples

end Papers.arxiv_1607_08441
