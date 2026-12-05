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
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_1607_08441.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.ODE.PlanarStability
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Parametrized Nonlinear Oscillator SDC Example (`arXiv:1607.08441v1`)

This module formalizes Example 3.5 (Eq. (20)) from Section 3 (`chapters/stabexlin.tex`)
of Benner and Heiland (`arXiv:1607.08441v1`), concerning the parametrized State-Dependent
Coefficient (SDC) system
$$\dot{\xi}(t) =
  \begin{bmatrix} -1 & -(1 + \xi_1(t)^2) \\ 1 + \xi_1(t)^2 & \alpha \end{bmatrix} \xi(t),
  \qquad \xi(0) = x_0 \in X_0.$$

## Main declarations

1. **SDC matrix and coordinate action (`oscillatorSDC`)**:
   - `oscillatorSDC`, `oscillatorSDC_def`, `oscillatorSDC_apply`, `oscillatorSDC_eq_matrix`.
2. **Trace, determinant, and characteristic polynomial**:
   - `oscillatorSDC_trace`, `oscillatorSDC_det`, `oscillatorSDC_charpoly`,
     `oscillatorSDC_map_charpoly`.
3. **Spectrum, Hurwitz stability, and complex diagonalizability**:
   - Explicit conjugate complex eigenvalues $\lambda_{1,2} = \frac{-1 + \alpha}{2} \pm i
     \sqrt{(1 + x_1^2)^2 - \frac{(\alpha + 1)^2}{4}}$ for $\alpha \in [-1, 1)$, proving
     $\Re(\lambda_1) = \Re(\lambda_2) = \frac{-1 + \alpha}{2} < 0$,
     $\Im(\lambda_1) = -\Im(\lambda_2)$ with $0 < |\Im(\lambda_1)|$,
     `Matrix.IsHurwitzStable (oscillatorSDC α x)` via `ODE.forall_re_neg_of_charpoly_finTwo_iff`,
     complex diagonalizability `oscillatorSDC_map_isDiagonalizable`, and the explicit eigenvector
     matrix condition-number bound `oscillatorSDC_isInClassSKO_of_eigVec` showing
     `IsInClassSKO (oscillatorSDC α x) (‖V‖ * ‖V⁻¹‖) ((1 - α) / 2)`.
4. **Local Lipschitz continuity (`oscillatorSDC_lipschitzOn_closedBall`)**:
   - Exact operator-norm identity `‖oscillatorSDC α x - oscillatorSDC α y‖ =
     |(x 0) ^ 2 - (y 0) ^ 2|` and explicit local Lipschitz constant $L(R) = 2 R$ on
     `Metric.closedBall 0 R`.
5. **Benchmark stability and well-posedness (`oscillatorSDC_uniformlyExpStableOn_benchmark`)**:
   - Exact derivative of `‖ξ t‖ ^ 2` along SDC trajectories, monotonic Euclidean decay for
     $\alpha \in [-1, 0]$, transient norm growth at $(0, 1/4)$ for the benchmark $\alpha = 2 / 5$
     ($0.4$, pointwise decay rate $\omega = 3 / 10 = 0.3$), quadratic Lyapunov exponential decay,
     `IsUniformlyExpStableOn (oscillatorSDC (2 / 5)) (Metric.closedBall 0 (1 / 4))`, and global
     solution existence and uniqueness via `existsUnique_sdcSol_of_isLipInvariantOn`.
-/

@[expose] public section

namespace Matrix
export PaperLib.Matrix (IsDiagonalizable)
end Matrix

namespace Papers.arxiv_1607_08441

open Filter Metric Polynomial Real Set
open scoped Matrix.Norms.L2Operator Topology

section OscillatorSystem

/-- Parametrized nonlinear oscillator state-dependent coefficient (SDC) matrix
$$A(x) = \begin{bmatrix} -1 & -(1 + x_1^2) \\ 1 + x_1^2 & \alpha \end{bmatrix}$$
from Example 3.5 (Eq. (20)) of `arXiv:1607.08441v1`. -/
def oscillatorSDC (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (Fin.cases (Fin.cases (-1) (fun _ ↦ -(1 + (x 0) ^ 2)))
    (fun _ ↦ Fin.cases (1 + (x 0) ^ 2) (fun _ ↦ α)))

/-- Defining matrix formula for `oscillatorSDC`. -/
theorem oscillatorSDC_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    oscillatorSDC α x =
      Matrix.of (Fin.cases (Fin.cases (-1) (fun _ ↦ -(1 + (x 0) ^ 2)))
        (fun _ ↦ Fin.cases (1 + (x 0) ^ 2) (fun _ ↦ α))) :=
  rfl

/-- Entrywise evaluation lemma for `oscillatorSDC`. -/
@[simp]
theorem oscillatorSDC_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    oscillatorSDC α x i j =
      Fin.cases (Fin.cases (-1) (fun _ ↦ -(1 + (x 0) ^ 2)))
        (fun _ ↦ Fin.cases (1 + (x 0) ^ 2) (fun _ ↦ α)) i j :=
  rfl

private lemma fin_cases_two_one {β : Type*} (a : β) (b : Fin 1 → β) :
    Fin.cases a b 1 = b 0 :=
  rfl

/-- Explicit `2 × 2` matrix notation representation of `oscillatorSDC`. -/
theorem oscillatorSDC_eq_matrix (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    oscillatorSDC α x = !![-1, -(1 + (x 0) ^ 2); 1 + (x 0) ^ 2, α] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fin_cases_two_one]

private lemma toEuclideanCLM_oscillatorSDC_zero (α : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (oscillatorSDC α x) v) 0 =
      -v 0 - (1 + (x 0) ^ 2) * v 1 := by
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  simp [fin_cases_two_one]
  ring

private lemma toEuclideanCLM_oscillatorSDC_one (α : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (oscillatorSDC α x) v) 1 =
      (1 + (x 0) ^ 2) * v 0 + α * v 1 := by
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  simp [fin_cases_two_one]

end OscillatorSystem

section CharacteristicPolynomial

/-- Trace of `oscillatorSDC α x`: `\mathrm{tr}(A(x)) = \alpha - 1`. -/
theorem oscillatorSDC_trace (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (oscillatorSDC α x).trace = α - 1 := by
  rw [Matrix.trace_fin_two]
  simp [fin_cases_two_one]
  ring

/-- Determinant of `oscillatorSDC α x`: `\det(A(x)) = (1 + x_1^2)^2 - \alpha`. -/
theorem oscillatorSDC_det (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (oscillatorSDC α x).det = (1 + (x 0) ^ 2) ^ 2 - α := by
  rw [Matrix.det_fin_two]
  simp [fin_cases_two_one]
  ring

/-- Real characteristic polynomial of `oscillatorSDC α x`:
`X ^ 2 - C (α - 1) * X + C ((1 + (x 0) ^ 2) ^ 2 - α)`. -/
theorem oscillatorSDC_charpoly (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (oscillatorSDC α x).charpoly =
      X ^ 2 - C (α - 1) * X + C ((1 + (x 0) ^ 2) ^ 2 - α) := by
  rw [Matrix.charpoly_fin_two, oscillatorSDC_trace, oscillatorSDC_det]

/-- Complex characteristic polynomial of `(oscillatorSDC α x).map Complex.ofReal`. -/
theorem oscillatorSDC_map_charpoly (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ((oscillatorSDC α x).map Complex.ofReal).charpoly =
      X ^ 2 - C ((α - 1 : ℝ) : ℂ) * X + C (((1 + (x 0) ^ 2) ^ 2 - α : ℝ) : ℂ) := by
  have hmap : (oscillatorSDC α x).map Complex.ofReal =
      (oscillatorSDC α x).map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map, oscillatorSDC_charpoly]
  simp

end CharacteristicPolynomial

section SpectrumAndHurwitz

/-- All complex eigenvalues of `oscillatorSDC α x` have strictly negative real part whenever
`α ∈ [-1, 1)`, proved via `ODE.forall_re_neg_of_charpoly_finTwo_iff`. -/
theorem oscillatorSDC_forall_eig_re_neg {α : ℝ} (hα : α ∈ Ico (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∀ μ : ℂ, ((oscillatorSDC α x).map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0 := by
  rw [ODE.forall_re_neg_of_charpoly_finTwo_iff, oscillatorSDC_trace, oscillatorSDC_det]
  have hx0 : 1 ≤ (1 + (x 0) ^ 2) ^ 2 := by nlinarith [sq_nonneg (x 0)]
  exact ⟨by linarith [hα.2], by linarith [hα.2]⟩

/-- For `α ∈ [-1, 1)` and any state `x : EuclideanSpace ℝ (Fin 2)`, `oscillatorSDC α x` is
Hurwitz stable (`Matrix.IsHurwitzStable`). -/
theorem oscillatorSDC_isHurwitzStable {α : ℝ} (hα : α ∈ Ico (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.IsHurwitzStable (oscillatorSDC α x) := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  have heval : ((oscillatorSDC α x).map Complex.ofReal).charpoly.eval z = 0 := by
    have hmap : (oscillatorSDC α x).map Complex.ofReal =
        (oscillatorSDC α x).map (algebraMap ℝ ℂ) := rfl
    rwa [hmap, Matrix.charpoly_map, eval_map_algebraMap]
  exact oscillatorSDC_forall_eig_re_neg hα x z heval

private lemma oscillatorSDC_eval_charpoly_mk (α : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    {y : ℝ} (hy : y ^ 2 = (1 + (x 0) ^ 2) ^ 2 - ((α + 1) / 2) ^ 2) :
    ((oscillatorSDC α x).map Complex.ofReal).charpoly.eval (⟨(-1 + α) / 2, y⟩ : ℂ) = 0 := by
  rw [oscillatorSDC_map_charpoly, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
    eval_X, eval_C]
  have hy_mul : y * y = (1 + (x 0) ^ 2) ^ 2 - ((α + 1) / 2) ^ 2 := by simpa [sq] using hy
  apply Complex.ext
  · simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero]
    rw [hy_mul]
    ring
  · simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero]
    ring

/-- Explicit complex eigenvalue characterization for `oscillatorSDC α x` when `α ∈ [-1, 1)`
(Example 3.5, Eq. (20)): the characteristic polynomial admits two distinct conjugate roots
`mu₁, mu₂ : ℂ` with `mu₁.re = (-1 + α) / 2 < 0`, `mu₂.re = (-1 + α) / 2 < 0`,
`mu₁.im = -mu₂.im`, `0 < |mu₁.im|`, `mu₁.im ≠ mu₂.im`, and
`Matrix.IsHurwitzStable (oscillatorSDC α x)`. -/
theorem oscillatorSDC_eigenvalues {α : ℝ} (hα : α ∈ Ico (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ mu₁ mu₂ : ℂ,
      ((oscillatorSDC α x).map Complex.ofReal).charpoly.eval mu₁ = 0 ∧
      ((oscillatorSDC α x).map Complex.ofReal).charpoly.eval mu₂ = 0 ∧
      mu₁.re = (-1 + α) / 2 ∧
      mu₂.re = (-1 + α) / 2 ∧
      mu₁.re < 0 ∧
      mu₂.re < 0 ∧
      mu₁.im = -mu₂.im ∧
      0 < |mu₁.im| ∧
      mu₁.im ≠ mu₂.im ∧
      mu₁ ≠ mu₂ ∧
      Matrix.IsHurwitzStable (oscillatorSDC α x) := by
  rcases hα with ⟨hα_lo, hα_hi⟩
  let Δ : ℝ := 4 * (1 + (x 0) ^ 2) ^ 2 - (α + 1) ^ 2
  have hΔ_pos : 0 < Δ := by
    have h1 : (α + 1) ^ 2 < 4 := by nlinarith
    have h2 : 4 ≤ 4 * (1 + (x 0) ^ 2) ^ 2 := by nlinarith [sq_nonneg (x 0)]
    dsimp only [Δ]
    linarith
  let ωd : ℝ := Real.sqrt Δ / 2
  have hωd_pos : 0 < ωd := div_pos (Real.sqrt_pos.2 hΔ_pos) zero_lt_two
  have hωd_sq : ωd ^ 2 = (1 + (x 0) ^ 2) ^ 2 - ((α + 1) / 2) ^ 2 := by
    dsimp only [ωd]
    rw [div_pow, Real.sq_sqrt hΔ_pos.le]
    dsimp only [Δ]
    ring
  let mu₁ : ℂ := ⟨(-1 + α) / 2, ωd⟩
  let mu₂ : ℂ := ⟨(-1 + α) / 2, -ωd⟩
  have hre_neg : (-1 + α) / 2 < 0 := by linarith
  have him_ne : mu₁.im ≠ mu₂.im := fun h ↦ by
    have h0 : ωd = -ωd := by simpa [mu₁, mu₂] using h
    linarith
  exact ⟨mu₁, mu₂, oscillatorSDC_eval_charpoly_mk α x hωd_sq,
    oscillatorSDC_eval_charpoly_mk α x (by simpa using hωd_sq),
    rfl, rfl, hre_neg, hre_neg, by simp [mu₁, mu₂],
    by simpa [mu₁, abs_of_pos hωd_pos] using hωd_pos, him_ne,
    fun h ↦ him_ne (congrArg Complex.im h),
    oscillatorSDC_isHurwitzStable ⟨hα_lo, hα_hi⟩ x⟩

/-- For `α ∈ [-1, 1)` and any `x : EuclideanSpace ℝ (Fin 2)`, the complexified oscillator SDC
matrix `(oscillatorSDC α x).map Complex.ofReal` has distinct conjugate eigenvalues and is
therefore diagonalizable over `ℂ` (Example 3.5, Eq. (20)). -/
theorem oscillatorSDC_map_isDiagonalizable {α : ℝ} (hα : α ∈ Ico (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ((oscillatorSDC α x).map Complex.ofReal).IsDiagonalizable := by
  rcases hα with ⟨hα_lo, hα_hi⟩
  have h10 : ((oscillatorSDC α x).map Complex.ofReal) 1 0 ≠ 0 := by
    simp only [Matrix.map_apply, oscillatorSDC_apply, fin_cases_two_one, Fin.cases_zero]
    exact Complex.ofReal_ne_zero.2 (by positivity)
  rw [PaperLib.Matrix.isDiagonalizable_fin_two_of_offDiag_ne_zero (by norm_num) (Or.inr h10)]
  have hdisc :
      (((oscillatorSDC α x).map Complex.ofReal) 0 0 -
          ((oscillatorSDC α x).map Complex.ofReal) 1 1) ^ 2 +
        4 * ((oscillatorSDC α x).map Complex.ofReal) 0 1 *
          ((oscillatorSDC α x).map Complex.ofReal) 1 0 =
      (((α + 1) ^ 2 - 4 * (1 + (x 0) ^ 2) ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.map_apply, oscillatorSDC_apply, Fin.cases_zero, fin_cases_two_one]
    push_cast
    ring
  rw [hdisc, ne_eq, Complex.ofReal_eq_zero]
  have h1 : (α + 1) ^ 2 < 4 := by nlinarith
  have h2 : 4 ≤ 4 * (1 + (x 0) ^ 2) ^ 2 := by nlinarith [sq_nonneg (x 0)]
  linarith

private lemma l2_opNorm_map_ofReal_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ≤ ‖M.map Complex.ofReal‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let vℂ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i ↦ (v i : ℂ)
  have hv_norm : ‖vℂ‖ = ‖v‖ := by
    have hsq : ‖vℂ‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, vℂ, Complex.norm_real]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  have hw_norm :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M v‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M.map Complex.ofReal) vℂ‖ := by
    have hsq :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M v‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M.map Complex.ofReal) vℂ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanCLM_apply_apply,
        Matrix.map_apply, vℂ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord :
          (∑ j : Fin n, (M i j : ℂ) * (v j : ℂ)) = ((∑ j : Fin n, M i j * v j : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcoord, Complex.norm_real]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M v‖
      = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M.map Complex.ofReal) vℂ‖ := hw_norm
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M.map Complex.ofReal)‖ * ‖vℂ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖M.map Complex.ofReal‖ * ‖v‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, hv_norm]

private lemma isInClassSKO_of_complex_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ} {ω : ℝ}
    (hV : IsUnit V.det)
    (hdiag : V⁻¹ * A.map Complex.ofReal * V = Matrix.diagonal d)
    (hre : ∀ i, (d i).re ≤ -ω) :
    IsInClassSKO A (‖V‖ * ‖V⁻¹‖) ω := by
  rw [isInClassSKO_def]
  intro _ τ hτ
  have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hV
  have hmap_smul : (τ • A).map (algebraMap ℝ ℂ) = (τ : ℂ) • A.map Complex.ofReal := by
    ext i j
    simp [Matrix.smul_apply, Matrix.map_apply]
  have hconj_arg :
      (τ : ℂ) • A.map Complex.ofReal = V * Matrix.diagonal ((τ : ℂ) • d) * V⁻¹ := by
    have h1 : V⁻¹ * ((τ : ℂ) • A.map Complex.ofReal) * V = Matrix.diagonal ((τ : ℂ) • d) := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hdiag, ← Matrix.diagonal_smul]
    calc (τ : ℂ) • A.map Complex.ofReal
        = (V * V⁻¹) * ((τ : ℂ) • A.map Complex.ofReal) * (V * V⁻¹) := by
            rw [Matrix.mul_nonsing_inv V hV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (V⁻¹ * ((τ : ℂ) • A.map Complex.ofReal) * V) * V⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal ((τ : ℂ) • d) * V⁻¹ := by rw [h1]
  have hexp_eq :
      (NormedSpace.exp (τ • A)).map Complex.ofReal =
        V * Matrix.diagonal (NormedSpace.exp ((τ : ℂ) • d)) * V⁻¹ := by
    change (NormedSpace.exp (τ • A)).map (algebraMap ℝ ℂ) = _
    rw [Matrix.exp_map_ofReal, hmap_smul, hconj_arg, Matrix.exp_conj V _ hV_unit,
      Matrix.exp_diagonal]
  have hdiag_norm : ‖Matrix.diagonal (NormedSpace.exp ((τ : ℂ) • d))‖ ≤ Real.exp (-ω * τ) := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos (-ω * τ)).le).mpr fun i ↦ ?_
    have hi : (NormedSpace.exp ((τ : ℂ) • d)) i = Complex.exp ((τ : ℂ) * d i) := by
      simp [Pi.smul_apply, Complex.exp_eq_exp_ℂ]
    rw [hi, Complex.norm_exp, Real.exp_le_exp]
    have hre_mul : ((τ : ℂ) * d i).re = τ * (d i).re := by simp
    rw [hre_mul]
    nlinarith [hre i]
  calc ‖NormedSpace.exp (τ • A)‖
      ≤ ‖(NormedSpace.exp (τ • A)).map Complex.ofReal‖ := l2_opNorm_map_ofReal_le _
    _ = ‖V * Matrix.diagonal (NormedSpace.exp ((τ : ℂ) • d)) * V⁻¹‖ := by rw [hexp_eq]
    _ ≤ ‖V * Matrix.diagonal (NormedSpace.exp ((τ : ℂ) • d))‖ * ‖V⁻¹‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖V‖ * ‖Matrix.diagonal (NormedSpace.exp ((τ : ℂ) • d))‖) * ‖V⁻¹‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (‖V‖ * Real.exp (-ω * τ)) * ‖V⁻¹‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiag_norm (norm_nonneg _)) (norm_nonneg _)
    _ = (‖V‖ * ‖V⁻¹‖) * Real.exp (-ω * τ) := by ring

/-- Explicit complex eigenvector matrix `V : Matrix (Fin 2) (Fin 2) ℂ` for `oscillatorSDC α x`
when `α ∈ [-1, 1)` (Example 3.5, Eq. (20)): `V` is invertible (`IsUnit V.det`), diagonalizes
`(oscillatorSDC α x).map Complex.ofReal` to `Matrix.diagonal ![mu₁, mu₂]` with
`mu₁.re = mu₂.re = (-1 + α) / 2`, and yields `IsInClassSKO (oscillatorSDC α x) (‖V‖ * ‖V⁻¹‖)
((1 - α) / 2)` where `‖V‖ * ‖V⁻¹‖` is the `ℓ²` condition number of `V`. -/
theorem oscillatorSDC_isInClassSKO_of_eigVec {α : ℝ} (hα : α ∈ Ico (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ (V : Matrix (Fin 2) (Fin 2) ℂ) (mu₁ mu₂ : ℂ),
      IsUnit V.det ∧
      mu₁.re = (-1 + α) / 2 ∧
      mu₂.re = (-1 + α) / 2 ∧
      V⁻¹ * (oscillatorSDC α x).map Complex.ofReal * V = Matrix.diagonal ![mu₁, mu₂] ∧
      IsInClassSKO (oscillatorSDC α x) (‖V‖ * ‖V⁻¹‖) ((1 - α) / 2) := by
  rcases hα with ⟨hα_lo, hα_hi⟩
  let b : ℝ := 1 + (x 0) ^ 2
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let Δ : ℝ := 4 * b ^ 2 - (α + 1) ^ 2
  have hΔ_pos : 0 < Δ := by
    have h1 : (α + 1) ^ 2 < 4 := by nlinarith
    have h2 : 4 ≤ 4 * b ^ 2 := by
      have hb1 : 1 ≤ b := by dsimp [b]; linarith [sq_nonneg (x 0)]
      nlinarith
    dsimp only [Δ]
    linarith
  let ωd : ℝ := Real.sqrt Δ / 2
  have hωd_pos : 0 < ωd := div_pos (Real.sqrt_pos.2 hΔ_pos) zero_lt_two
  have hωd_sq : ωd ^ 2 = (1 + (x 0) ^ 2) ^ 2 - ((α + 1) / 2) ^ 2 := by
    dsimp only [ωd, Δ, b]
    rw [div_pow, Real.sq_sqrt hΔ_pos.le]
    ring
  let mu₁ : ℂ := ⟨(-1 + α) / 2, ωd⟩
  let mu₂ : ℂ := ⟨(-1 + α) / 2, -ωd⟩
  let V : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![-(b : ℂ), -(b : ℂ)], ![mu₁ + 1, mu₂ + 1]]
  have hmu_ne : mu₁ ≠ mu₂ := fun h ↦ by
    have him : ωd = -ωd := by simpa [mu₁, mu₂] using congrArg Complex.im h
    linarith
  have hV_det : IsUnit V.det := by
    refine IsUnit.mk0 V.det ?_
    rw [Matrix.det_fin_two]
    have hdet_eq : V 0 0 * V 1 1 - V 0 1 * V 1 0 = (b : ℂ) * (mu₁ - mu₂) := by
      simp only [V, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [hdet_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hb_pos.ne') (sub_ne_zero.2 hmu_ne)
  have hroot₁ : mu₁ ^ 2 + mu₁ = -(b : ℂ) ^ 2 + (α : ℂ) * (mu₁ + 1) := by
    have hev := oscillatorSDC_eval_charpoly_mk α x hωd_sq
    rw [oscillatorSDC_map_charpoly, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
      eval_X, eval_C] at hev
    change mu₁ ^ 2 - (((α - 1 : ℝ) : ℂ)) * mu₁ +
        (((1 + (x 0) ^ 2) ^ 2 - α : ℝ) : ℂ) = 0 at hev
    have hcast :
        (((α - 1 : ℝ) : ℂ)) = (α : ℂ) - 1 ∧
          (((1 + (x 0) ^ 2) ^ 2 - α : ℝ) : ℂ) = (b : ℂ) ^ 2 - (α : ℂ) := by
      dsimp only [b]
      constructor <;> push_cast <;> ring
    rw [hcast.1, hcast.2] at hev
    linear_combination hev
  have hroot₂ : mu₂ ^ 2 + mu₂ = -(b : ℂ) ^ 2 + (α : ℂ) * (mu₂ + 1) := by
    have hev := oscillatorSDC_eval_charpoly_mk α x (y := -ωd) (by simpa [neg_sq] using hωd_sq)
    rw [oscillatorSDC_map_charpoly, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
      eval_X, eval_C] at hev
    change mu₂ ^ 2 - (((α - 1 : ℝ) : ℂ)) * mu₂ +
        (((1 + (x 0) ^ 2) ^ 2 - α : ℝ) : ℂ) = 0 at hev
    have hcast :
        (((α - 1 : ℝ) : ℂ)) = (α : ℂ) - 1 ∧
          (((1 + (x 0) ^ 2) ^ 2 - α : ℝ) : ℂ) = (b : ℂ) ^ 2 - (α : ℂ) := by
      dsimp only [b]
      constructor <;> push_cast <;> ring
    rw [hcast.1, hcast.2] at hev
    linear_combination hev
  have hAV : (oscillatorSDC α x).map Complex.ofReal * V = V * Matrix.diagonal ![mu₁, mu₂] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp only [V, Matrix.of_apply, Matrix.map_apply, oscillatorSDC_apply, Fin.cases_zero,
        fin_cases_two_one, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.isValue, Fin.mk_one]
    · change (((-1 : ℝ) : ℂ)) * -(b : ℂ) + (((-b : ℝ) : ℂ)) * (mu₁ + 1) = -(b : ℂ) * mu₁
      push_cast
      ring
    · change (((-1 : ℝ) : ℂ)) * -(b : ℂ) + (((-b : ℝ) : ℂ)) * (mu₂ + 1) = -(b : ℂ) * mu₂
      push_cast
      ring
    · change (b : ℂ) * -(b : ℂ) + (α : ℂ) * (mu₁ + 1) = (mu₁ + 1) * mu₁
      linear_combination -hroot₁
    · change (b : ℂ) * -(b : ℂ) + (α : ℂ) * (mu₂ + 1) = (mu₂ + 1) * mu₂
      linear_combination -hroot₂
  have hdiag :
      V⁻¹ * (oscillatorSDC α x).map Complex.ofReal * V = Matrix.diagonal ![mu₁, mu₂] := by
    calc V⁻¹ * (oscillatorSDC α x).map Complex.ofReal * V
        = V⁻¹ * ((oscillatorSDC α x).map Complex.ofReal * V) := by rw [Matrix.mul_assoc]
      _ = V⁻¹ * (V * Matrix.diagonal ![mu₁, mu₂]) := by rw [hAV]
      _ = (V⁻¹ * V) * Matrix.diagonal ![mu₁, mu₂] := by rw [← Matrix.mul_assoc]
      _ = Matrix.diagonal ![mu₁, mu₂] := by rw [Matrix.nonsing_inv_mul V hV_det, Matrix.one_mul]
  have hsko : IsInClassSKO (oscillatorSDC α x) (‖V‖ * ‖V⁻¹‖) ((1 - α) / 2) := by
    refine isInClassSKO_of_complex_diag hV_det hdiag fun i ↦ ?_
    fin_cases i <;> simp [mu₁, mu₂] <;> linarith
  exact ⟨V, mu₁, mu₂, hV_det, rfl, rfl, hdiag, hsko⟩

end SpectrumAndHurwitz

section LocalLipschitz

/-- Exact `Matrix.Norms.L2Operator` operator norm of `oscillatorSDC α x - oscillatorSDC α y`:
`‖oscillatorSDC α x - oscillatorSDC α y‖ = |(x 0) ^ 2 - (y 0) ^ 2|`. -/
theorem oscillatorSDC_norm_sub_eq (α : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖oscillatorSDC α x - oscillatorSDC α y‖ = |(x 0) ^ 2 - (y 0) ^ 2| := by
  refine le_antisymm ?_ ?_
  · rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
    let w : EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) (oscillatorSDC α x - oscillatorSDC α y) v
    have hw0 : w 0 = -((x 0) ^ 2 - (y 0) ^ 2) * v 1 := by
      rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
      simp only [Matrix.sub_apply, oscillatorSDC_apply, Fin.cases_zero, fin_cases_two_one]
      ring
    have hw1 : w 1 = ((x 0) ^ 2 - (y 0) ^ 2) * v 0 := by
      rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
      simp only [Matrix.sub_apply, oscillatorSDC_apply, Fin.cases_zero, fin_cases_two_one]
      ring
    have hsq : ‖w‖ ^ 2 ≤ (|(x 0) ^ 2 - (y 0) ^ 2| * ‖v‖) ^ 2 := by
      rw [mul_pow, sq_abs]
      simp_rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rw [hw0, hw1]
      ring_nf
      exact le_rfl
    exact le_of_sq_le_sq hsq (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  · have h := Matrix.norm_apply_le_l2_opNorm (oscillatorSDC α x - oscillatorSDC α y) 1 0
    simpa [Matrix.sub_apply, Real.norm_eq_abs, fin_cases_two_one] using h

/-- Explicit `Matrix.Norms.L2Operator` increment bound on `Metric.closedBall 0 R`:
`‖oscillatorSDC α x - oscillatorSDC α y‖ ≤ (2 * R) * ‖x - y‖`. -/
theorem oscillatorSDC_norm_sub_le_of_mem_closedBall (α : ℝ) {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :
    ‖oscillatorSDC α x - oscillatorSDC α y‖ ≤ (2 * R) * ‖x - y‖ := by
  have hx0 : |x 0| ≤ R := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans (mem_closedBall_zero_iff.1 hx)
  have hy0 : |y 0| ≤ R := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le y 0).trans (mem_closedBall_zero_iff.1 hy)
  have hdiff : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  calc ‖oscillatorSDC α x - oscillatorSDC α y‖
      = |(x 0) ^ 2 - (y 0) ^ 2| := oscillatorSDC_norm_sub_eq α x y
    _ = |x 0 - y 0| * |x 0 + y 0| := by
        rw [← abs_mul]
        ring_nf
    _ ≤ ‖x - y‖ * (|x 0| + |y 0|) :=
        mul_le_mul hdiff (abs_add_le (x 0) (y 0)) (abs_nonneg _) (norm_nonneg _)
    _ ≤ ‖x - y‖ * (R + R) := by gcongr
    _ = (2 * R) * ‖x - y‖ := by ring

/-- Explicit local Lipschitz continuity of `oscillatorSDC α` on `Metric.closedBall 0 R` in the
`Matrix.Norms.L2Operator` norm, with explicit Lipschitz constant `L(R) = 2 * R`. -/
theorem oscillatorSDC_lipschitzOn_closedBall (α : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (NNReal.mk (2 * R) (mul_nonneg zero_le_two hR))
      (oscillatorSDC α) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
  refine lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ ?_
  simpa [dist_eq_norm] using oscillatorSDC_norm_sub_le_of_mem_closedBall α hx hy

end LocalLipschitz

section BenchmarkStability

private lemma antitoneOn_Icc_of_hasDerivWithinAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ s ∈ Ioo a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (hf'₀ : ∀ s ∈ Ioo a b, f' s ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf
    (fun s hs ↦ (hf' s (interior_Icc (a := a) (b := b) ▸ hs)).mono
      (interior_Icc (a := a) (b := b) ▸ Ioo_subset_Icc_self))
    (fun s hs ↦ hf'₀ s (interior_Icc (a := a) (b := b) ▸ hs))

private lemma exp_mul_le_of_hasDerivWithinAt_Icc {V V' : ℝ → ℝ} {T μ : ℝ}
    (hV_cont : ContinuousOn V (Icc 0 T))
    (hV_deriv : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivWithinAt V (V' s) (Icc 0 T) s)
    (hV_le : ∀ s ∈ Ioo (0 : ℝ) T, V' s ≤ -μ * V s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    V t ≤ Real.exp (-μ * t) * V 0 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (μ * u) * V u
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).mul (hV_cont.mono (Icc_subset_Icc_right ht.2))
  have hg_anti : AntitoneOn g (Icc 0 t) := by
    refine antitoneOn_Icc_of_hasDerivWithinAt
      (f' := fun u ↦ (μ * Real.exp (μ * u)) * V u + Real.exp (μ * u) * V' u)
      hg_cont (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hexp : HasDerivWithinAt (fun s ↦ Real.exp (μ * s))
          (μ * Real.exp (μ * u)) (Icc 0 t) u :=
        ((hasDerivWithinAt_id u (Icc 0 t)).const_mul μ).exp.congr_deriv (by simp [mul_comm])
      exact hexp.mul ((hV_deriv u ⟨hu.1, hu.2.trans_le ht.2⟩).mono (Icc_subset_Icc_right ht.2))
    · have hexp_pos : 0 < Real.exp (μ * u) := Real.exp_pos _
      have hle := hV_le u ⟨hu.1, hu.2.trans_le ht.2⟩
      calc (μ * Real.exp (μ * u)) * V u + Real.exp (μ * u) * V' u
          = Real.exp (μ * u) * (V' u + μ * V u) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (by linarith)
  have hg_le : Real.exp (μ * t) * V t ≤ V 0 := by
    simpa [g] using hg_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  calc V t = Real.exp (-μ * t) * (Real.exp (μ * t) * V t) := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf
        simp
    _ ≤ Real.exp (-μ * t) * V 0 := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos _).le

private lemma hasDerivWithinAt_norm_sq_of_hasDerivWithinAt {ξ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ} (hξ : HasDerivWithinAt ξ v s t) :
    HasDerivWithinAt (fun u ↦ ‖ξ u‖ ^ 2) (2 * (ξ t 0 * v 0 + ξ t 1 * v 1)) s t := by
  have h0 : HasDerivWithinAt (fun u ↦ ξ u 0) (v 0) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hξ
  have h1 : HasDerivWithinAt (fun u ↦ ξ u 1) (v 1) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hξ
  have hsum : (fun u ↦ ‖ξ u‖ ^ 2) = fun u ↦ (ξ u 0) ^ 2 + (ξ u 1) ^ 2 := by
    ext u
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [hsum]
  exact ((h0.pow 2).add (h1.pow 2)).congr_deriv (by ring)

/-- Exact derivative of the squared Euclidean norm `‖ξ t‖ ^ 2` along any finite-horizon SDC
trajectory `IsSDCSolIcc (oscillatorSDC α) T ξ`. -/
theorem hasDerivWithinAt_norm_sq_oscillatorSDC_Icc {α T : ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : IsSDCSolIcc (oscillatorSDC α) T ξ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun u ↦ ‖ξ u‖ ^ 2)
      (2 * (-(ξ t 0) ^ 2 + α * (ξ t 1) ^ 2)) (Icc 0 T) t := by
  have hd := hasDerivWithinAt_norm_sq_of_hasDerivWithinAt (((isSDCSolIcc_def _ _ _).1 hξ).2 t ht)
  refine hd.congr_deriv ?_
  rw [toEuclideanCLM_oscillatorSDC_zero, toEuclideanCLM_oscillatorSDC_one]
  ring

/-- Exact derivative of the squared Euclidean norm `‖ξ t‖ ^ 2` along any global forward SDC
trajectory `IsSDCSolOn (oscillatorSDC α) ξ`. -/
theorem hasDerivWithinAt_norm_sq_oscillatorSDC {α : ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : IsSDCSolOn (oscillatorSDC α) ξ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun u ↦ ‖ξ u‖ ^ 2)
      (2 * (-(ξ t 0) ^ 2 + α * (ξ t 1) ^ 2)) (Ici 0) t := by
  have hd := hasDerivWithinAt_norm_sq_of_hasDerivWithinAt (((isSDCSolOn_def _ _).1 hξ).2 t ht)
  refine hd.congr_deriv ?_
  rw [toEuclideanCLM_oscillatorSDC_zero, toEuclideanCLM_oscillatorSDC_one]
  ring

/-- In the dissipative parameter regime `α ∈ [-1, 0]`, differentiating the integrating factor
`Real.exp (-2 * α * t) * ‖ξ t‖ ^ 2` yields monotonic Euclidean norm decay
`‖ξ t‖ ≤ Real.exp (α * t) * ‖ξ 0‖` for all `t ≥ 0`. -/
theorem oscillatorSDC_norm_le_exp_of_nonpos {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 0)
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : IsSDCSolOn (oscillatorSDC α) ξ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖ξ t‖ ≤ Real.exp (α * t) * ‖ξ 0‖ := by
  have hξ_cont := ((isSDCSolOn_def _ _).1 hξ).1
  have hV_cont : ContinuousOn (fun u ↦ ‖ξ u‖ ^ 2) (Icc 0 t) :=
    (hξ_cont.mono Icc_subset_Ici_self).norm.pow 2
  have hle : ‖ξ t‖ ^ 2 ≤ Real.exp (-(-2 * α) * t) * ‖ξ 0‖ ^ 2 := by
    refine exp_mul_le_of_hasDerivWithinAt_Icc hV_cont
      (fun u hu ↦ (hasDerivWithinAt_norm_sq_oscillatorSDC hξ hu.1.le).mono Icc_subset_Ici_self)
      (fun u _ ↦ ?_) ⟨ht, le_rfl⟩
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [hα.1, sq_nonneg (ξ u 0)]
  have hsq : ‖ξ t‖ ^ 2 ≤ (Real.exp (α * t) * ‖ξ 0‖) ^ 2 := by
    refine hle.trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

private noncomputable def oscillatorLyapunov (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + (6 / 5) * (x 0) * (x 1) + (x 1) ^ 2

private lemma oscillatorLyapunov_lower (x : EuclideanSpace ℝ (Fin 2)) :
    (2 / 5 : ℝ) * ‖x‖ ^ 2 ≤ oscillatorLyapunov x := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  dsimp only [oscillatorLyapunov]
  nlinarith [sq_nonneg (x 0 + x 1)]

private lemma oscillatorLyapunov_upper (x : EuclideanSpace ℝ (Fin 2)) :
    oscillatorLyapunov x ≤ (8 / 5 : ℝ) * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  dsimp only [oscillatorLyapunov]
  nlinarith [sq_nonneg (x 0 - x 1)]

private lemma oscillatorLyapunov_le_of_mem_closedBall {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) :
    oscillatorLyapunov x ≤ 1 / 10 := by
  have hx_norm : ‖x‖ ≤ 1 / 4 := mem_closedBall_zero_iff.1 hx
  have hsq : ‖x‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg x]) hx_norm
  linarith [oscillatorLyapunov_upper x]

private lemma hasDerivWithinAt_oscillatorLyapunov {ξ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ} (hξ : HasDerivWithinAt ξ v s t) :
    HasDerivWithinAt (fun u ↦ oscillatorLyapunov (ξ u))
      ((2 * ξ t 0 + (6 / 5) * ξ t 1) * v 0 + ((6 / 5) * ξ t 0 + 2 * ξ t 1) * v 1) s t := by
  have h0 : HasDerivWithinAt (fun u ↦ ξ u 0) (v 0) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hξ
  have h1 : HasDerivWithinAt (fun u ↦ ξ u 1) (v 1) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hξ
  have hsum : (fun u ↦ oscillatorLyapunov (ξ u)) =
      fun u ↦ (ξ u 0) ^ 2 + (6 / 5) * (ξ u 0) * (ξ u 1) + (ξ u 1) ^ 2 := rfl
  rw [hsum]
  exact (((h0.pow 2).add ((h0.const_mul (6 / 5)).mul h1)).add (h1.pow 2)).congr_deriv (by ring)

private lemma oscillatorLyapunov_deriv_bound {x : EuclideanSpace ℝ (Fin 2)}
    (hx : oscillatorLyapunov x ≤ 1 / 9) :
    (2 * x 0 + (6 / 5) * x 1) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (oscillatorSDC (2 / 5) x) x) 0 +
      ((6 / 5) * x 0 + 2 * x 1) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (oscillatorSDC (2 / 5) x) x) 1 ≤
      -(1 / 32 : ℝ) * oscillatorLyapunov x := by
  rw [toEuclideanCLM_oscillatorSDC_zero, toEuclideanCLM_oscillatorSDC_one]
  have hx0_sq : (x 0) ^ 2 ≤ 5 / 18 := by
    have h1 : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      linarith [sq_nonneg (x 1)]
    linarith [oscillatorLyapunov_lower x]
  set a : ℝ := x 0
  set b : ℝ := x 1
  have hid :
      (2 * a + (6 / 5) * b) * (-a - (1 + a ^ 2) * b) +
          ((6 / 5) * a + 2 * b) * ((1 + a ^ 2) * a + (2 / 5 : ℝ) * b) +
        (1 / 32 : ℝ) * (a ^ 2 + (6 / 5) * a * b + b ^ 2) =
      (6 / 5 : ℝ) * (a ^ 2 - 5 / 18) * a ^ 2 - (6 / 5 : ℝ) * a ^ 2 * b ^ 2 -
        (17 / 480 : ℝ) * a ^ 2 - (2 / 5 : ℝ) * (a + (273 / 320 : ℝ) * b) ^ 2 -
        (19871 / 256000 : ℝ) * b ^ 2 := by
    ring
  have hnonpos :
      (6 / 5 : ℝ) * (a ^ 2 - 5 / 18) * a ^ 2 - (6 / 5 : ℝ) * a ^ 2 * b ^ 2 -
        (17 / 480 : ℝ) * a ^ 2 - (2 / 5 : ℝ) * (a + (273 / 320 : ℝ) * b) ^ 2 -
        (19871 / 256000 : ℝ) * b ^ 2 ≤ 0 := by
    have t1 : (6 / 5 : ℝ) * (a ^ 2 - 5 / 18) * a ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.2 hx0_sq)) (sq_nonneg a)
    have t2 : 0 ≤ (6 / 5 : ℝ) * a ^ 2 * b ^ 2 := by positivity
    have t3 : 0 ≤ (17 / 480 : ℝ) * a ^ 2 := by positivity
    have t4 : 0 ≤ (2 / 5 : ℝ) * (a + (273 / 320 : ℝ) * b) ^ 2 := by positivity
    have t5 : 0 ≤ (19871 / 256000 : ℝ) * b ^ 2 := by positivity
    linarith
  dsimp only [oscillatorLyapunov]
  linarith [hid, hnonpos]

private lemma oscillatorLyapunov_decay_Icc_of_eqOn
    {A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ x, oscillatorLyapunov x ≤ 1 / 9 → A x = oscillatorSDC (2 / 5) x)
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hξ : IsSDCSolIcc A T ξ)
    (h0 : oscillatorLyapunov (ξ 0) ≤ 1 / 10) :
    ∀ t ∈ Icc (0 : ℝ) T,
      oscillatorLyapunov (ξ t) ≤ Real.exp (-(1 / 32) * t) * oscillatorLyapunov (ξ 0) ∧
        oscillatorLyapunov (ξ t) ≤ 1 / 10 := by
  obtain ⟨hξ_cont, hξ_deriv⟩ := (isSDCSolIcc_def _ _ _).1 hξ
  have hV_cont : ContinuousOn (fun u ↦ oscillatorLyapunov (ξ u)) (Icc 0 T) := by
    have h0c : ContinuousOn (fun u ↦ ξ u 0) (Icc 0 T) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hξ_cont
    have h1c : ContinuousOn (fun u ↦ ξ u 1) (Icc 0 T) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hξ_cont
    exact ((h0c.pow 2).add ((continuousOn_const.mul h0c).mul h1c)).add (h1c.pow 2)
  have hV_le : ∀ t ∈ Icc (0 : ℝ) T, oscillatorLyapunov (ξ t) ≤ 1 / 9 := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := { s ∈ Icc (0 : ℝ) T | 1 / 9 ≤ oscillatorLyapunov (ξ s) }
    have hS_closed : IsClosed S :=
      hV_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨t_bad, ht_bad_icc, ht_bad_gt⟩ := hnot
    let t₁ : ℝ := sInf S
    have hS_ne : S.Nonempty := ⟨t_bad, ht_bad_icc, ht_bad_gt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hV_anti : AntitoneOn (fun u ↦ oscillatorLyapunov (ξ u)) (Icc 0 t₁) := by
      refine antitoneOn_Icc_of_hasDerivWithinAt
        (hV_cont.mono (Icc_subset_Icc_right ht₁_mem.1.2))
        (fun s hs ↦ (hasDerivWithinAt_oscillatorLyapunov
          (hξ_deriv s ⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩)).mono
          (Icc_subset_Icc_right ht₁_mem.1.2))
        (fun s hs ↦ ?_)
      have hs_lt : oscillatorLyapunov (ξ s) < 1 / 9 := by
        by_contra hge
        rw [not_lt] at hge
        exact (not_le_of_gt hs.2)
          (csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩, hge⟩)
      rw [hA (ξ s) hs_lt.le]
      have hnonneg : 0 ≤ oscillatorLyapunov (ξ s) :=
        le_trans (mul_nonneg (by norm_num) (sq_nonneg _)) (oscillatorLyapunov_lower (ξ s))
      exact (oscillatorLyapunov_deriv_bound hs_lt.le).trans
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hnonneg)
    have ht₁_le : oscillatorLyapunov (ξ t₁) ≤ oscillatorLyapunov (ξ 0) :=
      hV_anti ⟨le_rfl, ht₁_mem.1.1⟩ ⟨ht₁_mem.1.1, le_rfl⟩ ht₁_mem.1.1
    linarith [ht₁_mem.2]
  intro t ht
  have hdec : oscillatorLyapunov (ξ t) ≤
      Real.exp (-(1 / 32) * t) * oscillatorLyapunov (ξ 0) := by
    refine exp_mul_le_of_hasDerivWithinAt_Icc hV_cont
      (fun u hu ↦ hasDerivWithinAt_oscillatorLyapunov (hξ_deriv u ⟨hu.1.le, hu.2.le⟩))
      (fun u hu ↦ ?_) ht
    have hu_icc : u ∈ Icc (0 : ℝ) T := ⟨hu.1.le, hu.2.le⟩
    rw [hA (ξ u) (hV_le u hu_icc)]
    exact oscillatorLyapunov_deriv_bound (hV_le u hu_icc)
  refine ⟨hdec, ?_⟩
  have hexp_le : Real.exp (-(1 / 32 : ℝ) * t) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht.1)
  have h0_nn : 0 ≤ oscillatorLyapunov (ξ 0) :=
    le_trans (mul_nonneg (by norm_num) (sq_nonneg _)) (oscillatorLyapunov_lower (ξ 0))
  exact hdec.trans ((mul_le_mul hexp_le h0 h0_nn zero_le_one).trans_eq (one_mul _))

/-- Quantitative exponential decay bound for the benchmark parameter `α = 2 / 5` (`0.4`, where
pointwise eigenvalues have real part `-3 / 10 = -0.3`) and `X₀ = Metric.closedBall 0 (1 / 4)`:
every global forward solution `ξ` starting in `X₀` satisfies
`‖ξ t‖ ≤ 2 * Real.exp (-(1 / 64) * t) * ‖ξ 0‖` for all `t ≥ 0`. -/
theorem oscillatorSDC_benchmark_norm_le
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : IsSDCSolOn (oscillatorSDC (2 / 5)) ξ)
    (hx₀ : ξ 0 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖ξ t‖ ≤ 2 * Real.exp (-(1 / 64) * t) * ‖ξ 0‖ := by
  have hV_decay := (oscillatorLyapunov_decay_Icc_of_eqOn (fun _ _ ↦ rfl)
    (IsSDCSolOn.toIcc (T := t) hξ) (oscillatorLyapunov_le_of_mem_closedBall hx₀) t ⟨ht, le_rfl⟩).1
  have hsq : ‖ξ t‖ ^ 2 ≤ (2 * Real.exp (-(1 / 64) * t) * ‖ξ 0‖) ^ 2 := by
    have hlow := oscillatorLyapunov_lower (ξ t)
    have hup := oscillatorLyapunov_upper (ξ 0)
    have hexp_pos : 0 < Real.exp (-(1 / 32 : ℝ) * t) := Real.exp_pos _
    have h1 : (2 / 5 : ℝ) * ‖ξ t‖ ^ 2 ≤ Real.exp (-(1 / 32) * t) * ((8 / 5 : ℝ) * ‖ξ 0‖ ^ 2) :=
      hlow.trans (hV_decay.trans (mul_le_mul_of_nonneg_left hup hexp_pos.le))
    have h2 : ‖ξ t‖ ^ 2 ≤ 4 * Real.exp (-(1 / 32) * t) * ‖ξ 0‖ ^ 2 := by linarith
    refine h2.trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) (norm_nonneg _))

/-- Uniform exponential stability of the benchmark oscillator SDC system (`α = 2 / 5`, `0.4`) on
`X₀ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)` (Example 3.5, Eq. (20)). -/
theorem oscillatorSDC_uniformlyExpStableOn_benchmark :
    IsUniformlyExpStableOn (oscillatorSDC (2 / 5))
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) := by
  rw [isUniformlyExpStableOn_def]
  exact ⟨2, zero_lt_two, 1 / 64, by norm_num, fun ξ hξ hx₀ t ht ↦
    oscillatorSDC_benchmark_norm_le hξ hx₀ ht⟩

private noncomputable def oscillatorSDCCut (R α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  oscillatorSDC α (TauCeti.radialRetraction R x)

private lemma oscillatorSDCCut_isLipInvariantOn_benchmark :
    IsLipInvariantOn (oscillatorSDCCut 1 (2 / 5))
      { x : EuclideanSpace ℝ (Fin 2) | oscillatorLyapunov x ≤ 1 / 10 } := by
  have hsub_half :
      { x : EuclideanSpace ℝ (Fin 2) | oscillatorLyapunov x ≤ 1 / 10 } ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      linarith [oscillatorLyapunov_lower x, show oscillatorLyapunov x ≤ 1 / 10 from hx]
    exact le_of_sq_le_sq hsq (by norm_num)
  have hcut_eq : ∀ x, oscillatorLyapunov x ≤ 1 / 9 →
      oscillatorSDCCut 1 (2 / 5) x = oscillatorSDC (2 / 5) x := by
    intro x hx
    have hnorm_le_one : ‖x‖ ≤ 1 := by
      have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by linarith [oscillatorLyapunov_lower x]
      exact le_of_sq_le_sq hsq zero_le_one
    dsimp only [oscillatorSDCCut]
    rw [TauCeti.radialRetraction_of_norm_le hnorm_le_one]
  refine ⟨⟨_, (oscillatorSDC_lipschitzOn_closedBall (2 / 5) zero_le_one).comp_radialRetraction
    zero_le_one⟩, isBounded_closedBall.subset hsub_half, fun T _ ξ hξ hx₀ t ht ↦ ?_⟩
  exact (oscillatorLyapunov_decay_Icc_of_eqOn hcut_eq hξ hx₀ t ht).2

/-- Global existence and uniqueness of forward solutions `IsSDCSolOn (oscillatorSDC (2 / 5)) ξ`
for every initial condition `x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)`,
proved via `existsUnique_sdcSol_of_isLipInvariantOn` on a radial-retraction cut-off. -/
theorem oscillatorSDC_existsUnique_sol_benchmark
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) :
    (∃ ξ : ℝ → EuclideanSpace ℝ (Fin 2), IsSDCSolOn (oscillatorSDC (2 / 5)) ξ ∧ ξ 0 = x₀) ∧
      (∀ ξ₁ ξ₂ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsSDCSolOn (oscillatorSDC (2 / 5)) ξ₁ → ξ₁ 0 = x₀ →
        IsSDCSolOn (oscillatorSDC (2 / 5)) ξ₂ → ξ₂ 0 = x₀ →
        EqOn ξ₁ ξ₂ (Ici 0)) := by
  have hinv := oscillatorSDCCut_isLipInvariantOn_benchmark
  have hx₀_inv : x₀ ∈ { x : EuclideanSpace ℝ (Fin 2) | oscillatorLyapunov x ≤ 1 / 10 } :=
    oscillatorLyapunov_le_of_mem_closedBall hx₀
  obtain ⟨⟨ξ, hξ_cut, hξ0⟩, huniq⟩ := existsUnique_sdcSol_of_isLipInvariantOn hinv hx₀_inv
  have hmem_inv : ∀ t ≥ (0 : ℝ), oscillatorLyapunov (ξ t) ≤ 1 / 10 :=
    fun t ht ↦ hinv.mem_of_isSDCSolOn hξ_cut (hξ0 ▸ hx₀_inv) ht
  have hto_cut : ∀ η : ℝ → EuclideanSpace ℝ (Fin 2),
      IsSDCSolOn (oscillatorSDC (2 / 5)) η → η 0 = x₀ →
      IsSDCSolOn (oscillatorSDCCut 1 (2 / 5)) η := by
    intro η hη hη0
    obtain ⟨hη_cont, hη_deriv⟩ := (isSDCSolOn_def _ _).1 hη
    refine (isSDCSolOn_def _ _).2 ⟨hη_cont, fun t ht ↦ ?_⟩
    have hnorm_le_one : ‖η t‖ ≤ 1 := by
      have hdecay := oscillatorSDC_benchmark_norm_le hη (hη0 ▸ hx₀) ht
      have hexp_le : Real.exp (-(1 / 64 : ℝ) * t) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht)
      have hx0_le : ‖η 0‖ ≤ 1 / 4 := mem_closedBall_zero_iff.1 (hη0 ▸ hx₀)
      calc ‖η t‖ ≤ 2 * Real.exp (-(1 / 64) * t) * ‖η 0‖ := hdecay
        _ ≤ 2 * 1 * (1 / 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le zero_le_two) hx0_le (norm_nonneg _)
              (by norm_num)
        _ ≤ 1 := by norm_num
    have hcut_eq : oscillatorSDCCut 1 (2 / 5) (η t) = oscillatorSDC (2 / 5) (η t) := by
      dsimp only [oscillatorSDCCut]
      rw [TauCeti.radialRetraction_of_norm_le hnorm_le_one]
    have hd := hη_deriv t ht
    rwa [← hcut_eq] at hd
  obtain ⟨hξ_cut_cont, hξ_cut_deriv⟩ := (isSDCSolOn_def _ _).1 hξ_cut
  refine ⟨⟨ξ, (isSDCSolOn_def _ _).2 ⟨hξ_cut_cont, fun t ht ↦ ?_⟩, hξ0⟩,
    fun ξ₁ ξ₂ h1 h10 h2 h20 ↦
      huniq ξ₁ ξ₂ (hto_cut ξ₁ h1 h10) h10 (hto_cut ξ₂ h2 h20) h20⟩
  have hnorm_le_one : ‖ξ t‖ ≤ 1 := by
    have ht_inv : oscillatorLyapunov (ξ t) ≤ 1 / 10 := hmem_inv t ht
    have hsq : ‖ξ t‖ ^ 2 ≤ 1 ^ 2 := by linarith [oscillatorLyapunov_lower (ξ t)]
    exact le_of_sq_le_sq hsq zero_le_one
  have hcut_eq : oscillatorSDCCut 1 (2 / 5) (ξ t) = oscillatorSDC (2 / 5) (ξ t) := by
    dsimp only [oscillatorSDCCut]
    rw [TauCeti.radialRetraction_of_norm_le hnorm_le_one]
  have hd := hξ_cut_deriv t ht
  rwa [hcut_eq] at hd

/-- Transient norm growth witness at `x₀ = (0, 1 / 4) ∈ Metric.closedBall 0 (1 / 4)` for
`α = 2 / 5`: along the global forward solution starting at `x₀`, the right derivative of
`‖ξ t‖ ^ 2` at `t = 0` is `1 / 20 > 0` (reflecting the transient bound `K > 1` in
`arXiv:1607.08441`, Fig. 1(a)). -/
theorem oscillatorSDC_benchmark_transient_norm_deriv_pos :
    ∃ x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
      ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsSDCSolOn (oscillatorSDC (2 / 5)) ξ ∧ ξ 0 = x₀ ∧
          HasDerivWithinAt (fun t ↦ ‖ξ t‖ ^ 2) (1 / 20 : ℝ) (Ici 0) 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (1 / 4 : ℝ)]
  have hx₀0 : x₀ 0 = 0 := rfl
  have hx₀1 : x₀ 1 = 1 / 4 := rfl
  have hx₀_mem : x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x₀‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hx₀0, hx₀1]
      norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  obtain ⟨⟨ξ, hξ, hξ0⟩, _⟩ := oscillatorSDC_existsUnique_sol_benchmark hx₀_mem
  refine ⟨x₀, hx₀_mem, ξ, hξ, hξ0, ?_⟩
  have hd := hasDerivWithinAt_norm_sq_oscillatorSDC hξ (le_rfl : (0 : ℝ) ≤ 0)
  refine hd.congr_deriv ?_
  rw [hξ0, hx₀0, hx₀1]
  norm_num

end BenchmarkStability

end Papers.arxiv_1607_08441
