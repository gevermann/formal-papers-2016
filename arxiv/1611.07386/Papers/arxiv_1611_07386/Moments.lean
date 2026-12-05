module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr Vasilievich Bobyl, Andrei Georgievich Zabrodskii, Mikhail Evgenievich Kompan,
Vladislav Gennadievich Malyshkin, Olga Valentinovna Novikova, Ekaterina Evgenievna Terukova, and
Dmitry Valentinovich Agafonov, "Generalized Radon--Nikodym Spectral Approach. Application to
Relaxation Dynamics Study", arXiv:1611.07386v5 (2018-07-18), https://arxiv.org/abs/1611.07386.
Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Time-Series, Pixel, and Continuous Moment Matrices, Basis Multiplication, and Runge Moments

This module formalizes the moment functionals, moment matrices, basis multiplication operator,
continuous Runge-function moments, and integration-by-parts identities from
Bobyl--Zabrodskii--Kompan--Malyshkin--Novikova--Terukova--Agafonov (`arXiv:1611.07386v5`,
2018-07-18):

1. **Discrete time-series moments and matrices**: weighted step-difference moments
   `timeSeriesMoment`, observable moments `timeSeriesObsMoment`, derivative-difference moments
   `timeSeriesDiffMoment`, logarithmic-derivative moments `timeSeriesLogDiffMoment`, and
   value-basis moments `timeSeriesValBasisDiffMoment`, together with symmetric moment matrices
   `timeSeriesGramMatrix`, `timeSeriesObsMatrix`, `timeSeriesDiffMatrix`, and
   `timeSeriesLogDiffMatrix`. We establish symmetry, positive semidefiniteness, positive
   definiteness under linear independence on positively weighted intervals, and exact scalar-pencil
   reductions for constant-slope linear stages and discrete-exponential relaxation stages.
2. **Basis multiplication operator**: `HasBasisMulCoeff`, reduction of all bilinear moments
   `L (Q_j * Q_k)` to the first `2n - 1` linear moments `L (Q_l)` (`0 ≤ l ≤ 2n - 2`) for any
   linear functional `L`, with explicit instantiations on the monomial basis `x^k` and the
   first-kind Chebyshev basis `T_k(x)` (using `2 T_j T_k = T_{j+k} + T_{|j-k|}`).
3. **2D pixel tensor-product moments**: `pixelMoment2D`, `pixelGramMatrix2D`, and
   `pixelObsMatrix2D` for 2D grayscale image interpolation, with symmetry and positive
   semidefiniteness for nonnegative pixel intensities.
4. **Continuous 1D moments, Runge function, and integration by parts**: `rungeFun`, its positivity,
   upper bound, and exact derivative; continuous weighted 1D moment matrices on `[a, b]` with
   positive definiteness on degree-graded polynomial bases; and exact first- and second-order
   integration-by-parts identities for constant weight `ω = 1`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1611_07386`:

* `timeSeriesMoment`, `timeSeriesObsMoment`, `timeSeriesDiffMoment`, `timeSeriesLogDiffMoment`,
  `timeSeriesValBasisDiffMoment`, `timeSeriesGramMatrix`, `timeSeriesObsMatrix`,
  `timeSeriesDiffMatrix`, `timeSeriesLogDiffMatrix`.
* `isHermitian_timeSeriesGramMatrix`, `posSemidef_timeSeriesGramMatrix`,
  `posDef_timeSeriesGramMatrix`, `isHermitian_timeSeriesObsMatrix`,
  `posSemidef_timeSeriesObsMatrix`, `posDef_timeSeriesObsMatrix`,
  `isHermitian_timeSeriesDiffMatrix`, `isHermitian_timeSeriesLogDiffMatrix`,
  `timeSeriesDiffMatrix_eq_smul_gram_of_const_slope`,
  `timeSeriesDiffMatrix_eq_smul_obs_of_const_rate`,
  `timeSeriesLogDiffMatrix_eq_smul_gram_of_const_log_rate`.
* `HasBasisMulCoeff`, `map_mul_basis_eq_sum_of_hasBasisMulCoeff`, `monomialMulCoeff`,
  `hasBasisMulCoeff_monomial`, `chebyshevMulCoeff`, `hasBasisMulCoeff_chebyshev`.
* `pixelMoment2D`, `pixelGramMatrix2D`, `pixelObsMatrix2D`, `posSemidef_pixelGramMatrix2D`,
  `posSemidef_pixelObsMatrix2D`.
* `rungeFun`, `rungeFun_pos`, `rungeFun_le_one`, `hasDerivAt_rungeFun`,
  `intervalIntegrable_rungeFun_mul_poly`, `intervalIntegrable_deriv_rungeFun_mul_poly`,
  `contMomentMatrix`, `isHermitian_contMomentMatrix`, `posSemidef_contMomentMatrix`,
  `posDef_contGramMatrix_of_poly`, `integral_deriv_mul_poly_eq_by_parts`,
  `integral_deriv_deriv_mul_poly_eq_by_parts`.

## Source correspondence

`arXiv:1611.07386v5` (2018-07-18):
* Sec. II, Eqs. (1)--(4): `timeSeriesMoment`, `timeSeriesObsMoment`, `timeSeriesDiffMoment`,
  `timeSeriesGramMatrix`, `timeSeriesObsMatrix`, `timeSeriesDiffMatrix`.
* Sec. II, Eq. (5) & App. A: `HasBasisMulCoeff`, `map_mul_basis_eq_sum_of_hasBasisMulCoeff`,
  `hasBasisMulCoeff_monomial`, `hasBasisMulCoeff_chebyshev`.
* Sec. II.A, Eqs. (10)--(13): `rungeFun`, `hasDerivAt_rungeFun`, `contMomentMatrix`,
  `pixelMoment2D`, `pixelGramMatrix2D`, `pixelObsMatrix2D`.
* Sec. IV.B, Eqs. (36)--(39) and value-basis moment: `timeSeriesLogDiffMoment`,
  `timeSeriesLogDiffMatrix`, `timeSeriesValBasisDiffMoment`,
  `timeSeriesDiffMatrix_eq_smul_gram_of_const_slope`,
  `timeSeriesDiffMatrix_eq_smul_obs_of_const_rate`,
  `timeSeriesLogDiffMatrix_eq_smul_gram_of_const_log_rate`.
* Sec. V & App. A (integration by parts): `integral_deriv_mul_poly_eq_by_parts`,
  `integral_deriv_deriv_mul_poly_eq_by_parts`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1611_07386

section MomentFunctionals

open MeasureTheory

/-! ### 1. Discrete Time-Series Moments and Moment Matrices -/

section TimeSeriesMoments

variable {M n : ℕ}

/-- Discrete time-series step-weighted moment `⟨φ⟩ = ∑_{l=1}^M φ(x_l) (x_l - x_{l-1}) ω(x_l)`
for a sample sequence `x : Fin (M + 1) → ℝ`. -/
@[expose] def timeSeriesMoment (x : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ l : Fin M, φ (x l.succ) * (x l.succ - x l.castSucc) * ω (x l.succ)

/-- Definitional unfolding of `timeSeriesMoment`. -/
theorem timeSeriesMoment_def (x : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (φ : ℝ → ℝ) :
    timeSeriesMoment x ω φ =
      ∑ l : Fin M, φ (x l.succ) * (x l.succ - x l.castSucc) * ω (x l.succ) := rfl

/-- Discrete time-series observable moment `⟨f φ⟩ = ∑_{l=1}^M φ(x_l) (x_l - x_{l-1}) f_l ω(x_l)`. -/
@[expose] def timeSeriesObsMoment (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ l : Fin M, φ (x l.succ) * (x l.succ - x l.castSucc) * f l.succ * ω (x l.succ)

/-- Definitional unfolding of `timeSeriesObsMoment`. -/
theorem timeSeriesObsMoment_def (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (φ : ℝ → ℝ) :
    timeSeriesObsMoment x f ω φ =
      ∑ l : Fin M, φ (x l.succ) * (x l.succ - x l.castSucc) * f l.succ * ω (x l.succ) := rfl

/-- Discrete time-series derivative-difference moment `⟨(df/dx) φ⟩ = ∑_{l=1}^M φ(x_l) (f_l -
f_{l-1}) ω(x_l)`. -/
@[expose] def timeSeriesDiffMoment (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ l : Fin M, φ (x l.succ) * (f l.succ - f l.castSucc) * ω (x l.succ)

/-- Definitional unfolding of `timeSeriesDiffMoment`. -/
theorem timeSeriesDiffMoment_def (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (φ : ℝ → ℝ) :
    timeSeriesDiffMoment x f ω φ =
      ∑ l : Fin M, φ (x l.succ) * (f l.succ - f l.castSucc) * ω (x l.succ) := rfl

/-- Discrete time-series logarithmic-derivative moment `⟨(d ln(f)/dx) φ⟩ = ∑_{l=1}^M φ(x_l)
(ln(f_l) - ln(f_{l-1})) ω(x_l)`. -/
@[expose] noncomputable def timeSeriesLogDiffMoment (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (φ : ℝ → ℝ) : ℝ :=
  ∑ l : Fin M, φ (x l.succ) * (Real.log (f l.succ) - Real.log (f l.castSucc)) * ω (x l.succ)

/-- Definitional unfolding of `timeSeriesLogDiffMoment`. -/
theorem timeSeriesLogDiffMoment_def (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (φ : ℝ → ℝ) :
    timeSeriesLogDiffMoment x f ω φ =
      ∑ l : Fin M, φ (x l.succ) * (Real.log (f l.succ) - Real.log (f l.castSucc)) *
        ω (x l.succ) := rfl

/-- Discrete time-series derivative moment evaluated in the value-argument basis `φ(f(x_l))`:
`⟨(df/dx) φ(f)⟩ = ∑_{l=1}^M φ(f_l) (f_l - f_{l-1}) ω(x_l)`. -/
@[expose] def timeSeriesValBasisDiffMoment (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ l : Fin M, φ (f l.succ) * (f l.succ - f l.castSucc) * ω (x l.succ)

/-- Definitional unfolding of `timeSeriesValBasisDiffMoment`. -/
theorem timeSeriesValBasisDiffMoment_def (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (φ : ℝ → ℝ) :
    timeSeriesValBasisDiffMoment x f ω φ =
      ∑ l : Fin M, φ (f l.succ) * (f l.succ - f l.castSucc) * ω (x l.succ) := rfl

/-- Linear functional bundling `timeSeriesMoment`. -/
@[expose] def timeSeriesMomentLinearMap (x : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun := timeSeriesMoment x ω
  map_add' φ ψ := by
    simp only [timeSeriesMoment_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [timeSeriesMoment_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_assoc]

/-- Linear functional bundling `timeSeriesObsMoment`. -/
@[expose] def timeSeriesObsMomentLinearMap (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) :
    (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun := timeSeriesObsMoment x f ω
  map_add' φ ψ := by
    simp only [timeSeriesObsMoment_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [timeSeriesObsMoment_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_assoc]

/-- Linear functional bundling `timeSeriesDiffMoment`. -/
@[expose] def timeSeriesDiffMomentLinearMap (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) :
    (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun := timeSeriesDiffMoment x f ω
  map_add' φ ψ := by
    simp only [timeSeriesDiffMoment_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [timeSeriesDiffMoment_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_assoc]

/-- Discrete Gram matrix `G_{jk} = ⟨Q_j Q_k⟩` from time-series moments. -/
@[expose] def timeSeriesGramMatrix (x : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (Q : Fin n → ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ timeSeriesMoment x ω (fun t ↦ Q j t * Q k t)

/-- Entrywise formula for `timeSeriesGramMatrix`. -/
theorem timeSeriesGramMatrix_apply (x : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (Q : Fin n → ℝ → ℝ)
    (j k : Fin n) :
    timeSeriesGramMatrix x ω Q j k = timeSeriesMoment x ω (fun t ↦ Q j t * Q k t) := rfl

/-- Discrete observable matrix `M_{jk} = ⟨f Q_j Q_k⟩` from time-series moments. -/
@[expose] def timeSeriesObsMatrix (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (Q : Fin n → ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ timeSeriesObsMoment x f ω (fun t ↦ Q j t * Q k t)

/-- Discrete derivative matrix `D_{jk} = ⟨(df/dx) Q_j Q_k⟩` from time-series moments. -/
@[expose] def timeSeriesDiffMatrix (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (Q : Fin n → ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ timeSeriesDiffMoment x f ω (fun t ↦ Q j t * Q k t)

/-- Discrete logarithmic-derivative matrix `L_{jk} = ⟨(d ln(f)/dx) Q_j Q_k⟩`. -/
@[expose] noncomputable def timeSeriesLogDiffMatrix (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ timeSeriesLogDiffMoment x f ω (fun t ↦ Q j t * Q k t)

/-- Quadratic form identity for a finite weighted sum of basis products. -/
private lemma dotProduct_weighted_matrix_mulVec {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (Q : Fin n → ι → ℝ) (v : Fin n → ℝ) :
    dotProduct v ((Matrix.of fun j k ↦ ∑ l : ι, Q j l * Q k l * w l) *ᵥ v) =
      ∑ l : ι, w l * (∑ j : Fin n, v j * Q j l) ^ 2 := by
  rw [dotProduct]
  calc ∑ j : Fin n, v j * ((Matrix.of fun j k ↦ ∑ l : ι, Q j l * Q k l * w l) *ᵥ v) j
      = ∑ j : Fin n, ∑ k : Fin n, ∑ l : ι, w l * ((v j * Q j l) * (v k * Q k l)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ j : Fin n, ∑ l : ι, ∑ k : Fin n, w l * ((v j * Q j l) * (v k * Q k l)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ l : ι, ∑ j : Fin n, ∑ k : Fin n, w l * ((v j * Q j l) * (v k * Q k l)) :=
          Finset.sum_comm
    _ = ∑ l : ι, w l * (∑ j : Fin n, v j * Q j l) ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]

/-- Symmetry of `timeSeriesGramMatrix`. -/
theorem isHermitian_timeSeriesGramMatrix (x : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (Q : Fin n → ℝ → ℝ) :
    (timeSeriesGramMatrix x ω Q).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, timeSeriesGramMatrix, Matrix.of_apply,
    timeSeriesMoment_def]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Symmetry of `timeSeriesObsMatrix`. -/
theorem isHermitian_timeSeriesObsMatrix (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (Q : Fin n → ℝ → ℝ) :
    (timeSeriesObsMatrix x f ω Q).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, timeSeriesObsMatrix, Matrix.of_apply,
    timeSeriesObsMoment_def]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Symmetry of `timeSeriesDiffMatrix`. -/
theorem isHermitian_timeSeriesDiffMatrix (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ) (Q : Fin n → ℝ → ℝ) :
    (timeSeriesDiffMatrix x f ω Q).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, timeSeriesDiffMatrix, Matrix.of_apply,
    timeSeriesDiffMoment_def]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Symmetry of `timeSeriesLogDiffMatrix`. -/
theorem isHermitian_timeSeriesLogDiffMatrix (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) :
    (timeSeriesLogDiffMatrix x f ω Q).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, timeSeriesLogDiffMatrix, Matrix.of_apply,
    timeSeriesLogDiffMoment_def]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Quadratic form of `timeSeriesGramMatrix`: `vᵀ G v = ∑ l, (x_{l+1} - x_l) * ω(x_{l+1}) * (∑
j, v_j Q_j(x_{l+1}))^2`. -/
theorem dotProduct_timeSeriesGramMatrix_mulVec (x : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) (v : Fin n → ℝ) :
    dotProduct v (timeSeriesGramMatrix x ω Q *ᵥ v) =
      ∑ l : Fin M, (x l.succ - x l.castSucc) * ω (x l.succ) *
        (∑ j : Fin n, v j * Q j (x l.succ)) ^ 2 := by
  have heq : timeSeriesGramMatrix x ω Q =
      Matrix.of fun j k ↦
        ∑ l : Fin M,
          Q j (x l.succ) * Q k (x l.succ) * ((x l.succ - x l.castSucc) * ω (x l.succ)) := by
    ext j k
    simp only [timeSeriesGramMatrix, Matrix.of_apply, timeSeriesMoment_def]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq]
  exact dotProduct_weighted_matrix_mulVec
    (fun l : Fin M ↦ (x l.succ - x l.castSucc) * ω (x l.succ))
    (fun j l ↦ Q j (x l.succ)) v

/-- Quadratic form of `timeSeriesObsMatrix`: `vᵀ M_f v = ∑ l, (x_{l+1} - x_l) * f_{l+1} *
ω(x_{l+1}) * (∑ j, v_j Q_j(x_{l+1}))^2`. -/
theorem dotProduct_timeSeriesObsMatrix_mulVec (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) (v : Fin n → ℝ) :
    dotProduct v (timeSeriesObsMatrix x f ω Q *ᵥ v) =
      ∑ l : Fin M, (x l.succ - x l.castSucc) * f l.succ * ω (x l.succ) *
        (∑ j : Fin n, v j * Q j (x l.succ)) ^ 2 := by
  have heq : timeSeriesObsMatrix x f ω Q =
      Matrix.of fun j k ↦
        ∑ l : Fin M, Q j (x l.succ) * Q k (x l.succ) *
          ((x l.succ - x l.castSucc) * f l.succ * ω (x l.succ)) := by
    ext j k
    simp only [timeSeriesObsMatrix, Matrix.of_apply, timeSeriesObsMoment_def]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq]
  exact dotProduct_weighted_matrix_mulVec
    (fun l : Fin M ↦ (x l.succ - x l.castSucc) * f l.succ * ω (x l.succ))
    (fun j l ↦ Q j (x l.succ)) v

/-- Positive semidefiniteness of `timeSeriesGramMatrix` for nondecreasing time stamps `x` and
nonnegative weight `ω`. -/
theorem posSemidef_timeSeriesGramMatrix {x : Fin (M + 1) → ℝ} (hx : Monotone x)
    {ω : ℝ → ℝ} (hω : ∀ t, 0 ≤ ω t) (Q : Fin n → ℝ → ℝ) :
    (timeSeriesGramMatrix x ω Q).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_timeSeriesGramMatrix x ω Q, fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_timeSeriesGramMatrix_mulVec]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  have hdx : 0 ≤ x l.succ - x l.castSucc :=
    sub_nonneg.mpr (hx (Fin.castSucc_le_succ l))
  exact mul_nonneg (mul_nonneg hdx (hω _)) (sq_nonneg _)

/-- Positive definiteness of `timeSeriesGramMatrix` when `x` is nondecreasing, `ω ≥ 0`, and
every nonzero linear combination `∑ j, v_j Q_j` is nonzero at some positively weighted sample
node `x_{l+1}`. -/
theorem posDef_timeSeriesGramMatrix {x : Fin (M + 1) → ℝ} (hx : Monotone x)
    {ω : ℝ → ℝ} (hω : ∀ t, 0 ≤ ω t) {Q : Fin n → ℝ → ℝ}
    (hind : ∀ v : Fin n → ℝ, v ≠ 0 →
      ∃ l : Fin M, 0 < (x l.succ - x l.castSucc) * ω (x l.succ) ∧
        ∑ j : Fin n, v j * Q j (x l.succ) ≠ 0) :
    (timeSeriesGramMatrix x ω Q).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_timeSeriesGramMatrix x ω Q,
    fun v hv ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_timeSeriesGramMatrix_mulVec]
  obtain ⟨l₀, hw₀, hval₀⟩ := hind v hv
  refine Finset.sum_pos' (fun l _ ↦ ?_)
    ⟨l₀, Finset.mem_univ l₀, mul_pos hw₀ (sq_pos_of_ne_zero hval₀)⟩
  have hdx : 0 ≤ x l.succ - x l.castSucc := sub_nonneg.mpr (hx (Fin.castSucc_le_succ l))
  exact mul_nonneg (mul_nonneg hdx (hω _)) (sq_nonneg _)

/-- Positive semidefiniteness of `timeSeriesObsMatrix` when `x` is nondecreasing, `ω ≥ 0`, and
`f ≥ 0`. -/
theorem posSemidef_timeSeriesObsMatrix {x f : Fin (M + 1) → ℝ} (hx : Monotone x)
    (hf : ∀ i, 0 ≤ f i) {ω : ℝ → ℝ} (hω : ∀ t, 0 ≤ ω t) (Q : Fin n → ℝ → ℝ) :
    (timeSeriesObsMatrix x f ω Q).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_timeSeriesObsMatrix x f ω Q, fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_timeSeriesObsMatrix_mulVec]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  have hdx : 0 ≤ x l.succ - x l.castSucc := sub_nonneg.mpr (hx (Fin.castSucc_le_succ l))
  exact mul_nonneg (mul_nonneg (mul_nonneg hdx (hf _)) (hω _)) (sq_nonneg _)

/-- Positive definiteness of `timeSeriesObsMatrix` when `x` is nondecreasing, `ω ≥ 0`, `f > 0`,
and `Q` is linearly independent on the positively weighted sample nodes. -/
theorem posDef_timeSeriesObsMatrix {x f : Fin (M + 1) → ℝ} (hx : Monotone x)
    (hf : ∀ i, 0 < f i) {ω : ℝ → ℝ} (hω : ∀ t, 0 ≤ ω t) {Q : Fin n → ℝ → ℝ}
    (hind : ∀ v : Fin n → ℝ, v ≠ 0 →
      ∃ l : Fin M, 0 < (x l.succ - x l.castSucc) * ω (x l.succ) ∧
        ∑ j : Fin n, v j * Q j (x l.succ) ≠ 0) :
    (timeSeriesObsMatrix x f ω Q).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_timeSeriesObsMatrix x f ω Q,
    fun v hv ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_timeSeriesObsMatrix_mulVec]
  obtain ⟨l₀, hw₀, hval₀⟩ := hind v hv
  refine Finset.sum_pos' (fun l _ ↦ ?_) ⟨l₀, Finset.mem_univ l₀, ?_⟩
  · have hdx : 0 ≤ x l.succ - x l.castSucc := sub_nonneg.mpr (hx (Fin.castSucc_le_succ l))
    exact mul_nonneg (mul_nonneg (mul_nonneg hdx (hf _).le) (hω _)) (sq_nonneg _)
  · have hpos : 0 < (x l₀.succ - x l₀.castSucc) * f l₀.succ * ω (x l₀.succ) := by
      have : (x l₀.succ - x l₀.castSucc) * f l₀.succ * ω (x l₀.succ) =
          ((x l₀.succ - x l₀.castSucc) * ω (x l₀.succ)) * f l₀.succ := by ring
      rw [this]
      exact mul_pos hw₀ (hf l₀.succ)
    exact mul_pos hpos (sq_pos_of_ne_zero hval₀)

/-- On a single linear-degradation stage with constant slope `s` (`f_{l+1} - f_l = s (x_{l+1} -
x_l)`), the derivative moment matrix equals `s • G`, so every generalized eigenvalue equals `s`. -/
theorem timeSeriesDiffMatrix_eq_smul_gram_of_const_slope {x f : Fin (M + 1) → ℝ} {s : ℝ}
    (hslope : ∀ l : Fin M, f l.succ - f l.castSucc = s * (x l.succ - x l.castSucc))
    (ω : ℝ → ℝ) (Q : Fin n → ℝ → ℝ) :
    timeSeriesDiffMatrix x f ω Q = s • timeSeriesGramMatrix x ω Q := by
  ext j k
  simp only [timeSeriesDiffMatrix, timeSeriesGramMatrix, Matrix.smul_apply, Matrix.of_apply,
    timeSeriesDiffMoment_def, timeSeriesMoment_def, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hslope l]
  ring

/-- On a single discrete-exponential relaxation stage with constant rate `r` (`f_{l+1} - f_l = r
(x_{l+1} - x_l) f_{l+1}`), `⟨(df/dx) Q_j Q_k⟩ = r • ⟨f Q_j Q_k⟩`, so every generalized
eigenvalue of `(D, M_f)` equals `r`. -/
theorem timeSeriesDiffMatrix_eq_smul_obs_of_const_rate {x f : Fin (M + 1) → ℝ} {r : ℝ}
    (hrate : ∀ l : Fin M, f l.succ - f l.castSucc = r * (x l.succ - x l.castSucc) * f l.succ)
    (ω : ℝ → ℝ) (Q : Fin n → ℝ → ℝ) :
    timeSeriesDiffMatrix x f ω Q = r • timeSeriesObsMatrix x f ω Q := by
  ext j k
  simp only [timeSeriesDiffMatrix, timeSeriesObsMatrix, Matrix.smul_apply, Matrix.of_apply,
    timeSeriesDiffMoment_def, timeSeriesObsMoment_def, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hrate l]
  ring

/-- On a single logarithmic-relaxation stage with constant exponent `r` (`ln(f_{l+1}) - ln(f_l)
= r (x_{l+1} - x_l)`), `⟨(d ln(f)/dx) Q_j Q_k⟩ = r • G`, so every generalized eigenvalue of `(L,
G)` equals `r`. -/
theorem timeSeriesLogDiffMatrix_eq_smul_gram_of_const_log_rate {x f : Fin (M + 1) → ℝ} {r : ℝ}
    (hrate : ∀ l : Fin M, Real.log (f l.succ) - Real.log (f l.castSucc) =
      r * (x l.succ - x l.castSucc))
    (ω : ℝ → ℝ) (Q : Fin n → ℝ → ℝ) :
    timeSeriesLogDiffMatrix x f ω Q = r • timeSeriesGramMatrix x ω Q := by
  ext j k
  simp only [timeSeriesLogDiffMatrix, timeSeriesGramMatrix, Matrix.smul_apply, Matrix.of_apply,
    timeSeriesLogDiffMoment_def, timeSeriesMoment_def, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hrate l]
  ring

end TimeSeriesMoments

/-! ### 2. 2D Pixel Tensor-Product Moments -/

section PixelMoments2D

variable {dx dy nx ny : ℕ}

/-- 2D discrete pixel moment `⟨f Q_{k_x} Q_{k_y}⟩ = ∑_{t_x, t_y} f(t_x, t_y) φ(t_x, t_y)`. -/
@[expose] def pixelMoment2D (f : Fin dx → Fin dy → ℝ) (φ : Fin dx → Fin dy → ℝ) : ℝ :=
  ∑ tx : Fin dx, ∑ ty : Fin dy, f tx ty * φ tx ty

/-- Definitional unfolding of `pixelMoment2D`. -/
theorem pixelMoment2D_def (f : Fin dx → Fin dy → ℝ) (φ : Fin dx → Fin dy → ℝ) :
    pixelMoment2D f φ = ∑ tx : Fin dx, ∑ ty : Fin dy, f tx ty * φ tx ty := rfl

/-- 2D tensor-product basis evaluation `Q_{(k_x, k_y)}(t_x, t_y) = Qx k_x t_x * Qy k_y t_y`. -/
@[expose] def tensorBasis2D (Qx : Fin nx → Fin dx → ℝ) (Qy : Fin ny → Fin dy → ℝ)
    (k : Fin nx × Fin ny) (p : Fin dx × Fin dy) : ℝ :=
  Qx k.1 p.1 * Qy k.2 p.2

/-- 2D pixel Gram matrix indexed by double indices `(k_x, k_y) : Fin nx × Fin ny`. -/
@[expose] def pixelGramMatrix2D (Qx : Fin nx → Fin dx → ℝ) (Qy : Fin ny → Fin dy → ℝ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  Matrix.of fun j k ↦
    pixelMoment2D (fun _ _ ↦ 1) (fun tx ty ↦ tensorBasis2D Qx Qy j (tx, ty) *
      tensorBasis2D Qx Qy k (tx, ty))

/-- 2D pixel observable moment matrix for grayscale intensity `f : Fin dx → Fin dy → ℝ`. -/
@[expose] def pixelObsMatrix2D (f : Fin dx → Fin dy → ℝ)
    (Qx : Fin nx → Fin dx → ℝ) (Qy : Fin ny → Fin dy → ℝ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  Matrix.of fun j k ↦
    pixelMoment2D f (fun tx ty ↦ tensorBasis2D Qx Qy j (tx, ty) *
      tensorBasis2D Qx Qy k (tx, ty))

/-- Symmetry of `pixelObsMatrix2D`. -/
theorem isHermitian_pixelObsMatrix2D (f : Fin dx → Fin dy → ℝ)
    (Qx : Fin nx → Fin dx → ℝ) (Qy : Fin ny → Fin dy → ℝ) :
    (pixelObsMatrix2D f Qx Qy).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, pixelObsMatrix2D, Matrix.of_apply,
    pixelMoment2D_def]
  refine Finset.sum_congr rfl fun tx _ ↦ Finset.sum_congr rfl fun ty _ ↦ by ring

/-- Positive semidefiniteness of `pixelObsMatrix2D` for nonnegative pixel intensity `f ≥ 0`. -/
theorem posSemidef_pixelObsMatrix2D {f : Fin dx → Fin dy → ℝ} (hf : ∀ tx ty, 0 ≤ f tx ty)
    (Qx : Fin nx → Fin dx → ℝ) (Qy : Fin ny → Fin dy → ℝ) :
    (pixelObsMatrix2D f Qx Qy).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_pixelObsMatrix2D f Qx Qy, fun v ↦ ?_⟩
  simp only [star_trivial]
  have hquad : dotProduct v (pixelObsMatrix2D f Qx Qy *ᵥ v) =
      ∑ tx : Fin dx, ∑ ty : Fin dy,
        f tx ty * (∑ j : Fin nx × Fin ny, v j * tensorBasis2D Qx Qy j (tx, ty)) ^ 2 := by
    rw [dotProduct]
    calc ∑ j : Fin nx × Fin ny, v j * (pixelObsMatrix2D f Qx Qy *ᵥ v) j
        = ∑ j : Fin nx × Fin ny, ∑ k : Fin nx × Fin ny, ∑ tx : Fin dx, ∑ ty : Fin dy,
            f tx ty * ((v j * tensorBasis2D Qx Qy j (tx, ty)) *
              (v k * tensorBasis2D Qx Qy k (tx, ty))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [pixelObsMatrix2D, Matrix.of_apply, pixelMoment2D_def,
              Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun tx _ ↦ Finset.sum_congr rfl fun ty _ ↦ by ring
      _ = ∑ j : Fin nx × Fin ny, ∑ tx : Fin dx, ∑ k : Fin nx × Fin ny, ∑ ty : Fin dy,
            f tx ty * ((v j * tensorBasis2D Qx Qy j (tx, ty)) *
              (v k * tensorBasis2D Qx Qy k (tx, ty))) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ tx : Fin dx, ∑ j : Fin nx × Fin ny, ∑ k : Fin nx × Fin ny, ∑ ty : Fin dy,
            f tx ty * ((v j * tensorBasis2D Qx Qy j (tx, ty)) *
              (v k * tensorBasis2D Qx Qy k (tx, ty))) := Finset.sum_comm
      _ = ∑ tx : Fin dx, ∑ j : Fin nx × Fin ny, ∑ ty : Fin dy, ∑ k : Fin nx × Fin ny,
            f tx ty * ((v j * tensorBasis2D Qx Qy j (tx, ty)) *
              (v k * tensorBasis2D Qx Qy k (tx, ty))) := by
            refine Finset.sum_congr rfl fun tx _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ tx : Fin dx, ∑ ty : Fin dy, ∑ j : Fin nx × Fin ny, ∑ k : Fin nx × Fin ny,
            f tx ty * ((v j * tensorBasis2D Qx Qy j (tx, ty)) *
              (v k * tensorBasis2D Qx Qy k (tx, ty))) := by
            refine Finset.sum_congr rfl fun tx _ ↦ Finset.sum_comm
      _ = ∑ tx : Fin dx, ∑ ty : Fin dy,
            f tx ty * (∑ j : Fin nx × Fin ny, v j * tensorBasis2D Qx Qy j (tx, ty)) ^ 2 := by
            refine Finset.sum_congr rfl fun tx _ ↦ Finset.sum_congr rfl fun ty _ ↦ ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  rw [hquad]
  exact Finset.sum_nonneg fun tx _ ↦ Finset.sum_nonneg fun ty _ ↦
    mul_nonneg (hf tx ty) (sq_nonneg _)

/-- Positive semidefiniteness of `pixelGramMatrix2D`. -/
theorem posSemidef_pixelGramMatrix2D (Qx : Fin nx → Fin dx → ℝ) (Qy : Fin ny → Fin dy → ℝ) :
    (pixelGramMatrix2D Qx Qy).PosSemidef :=
  posSemidef_pixelObsMatrix2D (f := fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) Qx Qy

end PixelMoments2D

/-! ### 3. Continuous 1D Moments, Runge Function, and Integration by Parts -/

section ContinuousMoments

/-- The classical Runge test function `f(x) = 1 / (1 + 25 x^2)`. -/
@[expose] noncomputable def rungeFun (x : ℝ) : ℝ :=
  1 / (1 + 25 * x ^ 2)

/-- Definitional unfolding of `rungeFun`. -/
theorem rungeFun_def (x : ℝ) : rungeFun x = 1 / (1 + 25 * x ^ 2) := rfl

/-- `rungeFun x` is strictly positive for all `x : ℝ`. -/
theorem rungeFun_pos (x : ℝ) : 0 < rungeFun x := by
  rw [rungeFun_def]
  have hden : 0 < 1 + 25 * x ^ 2 := by positivity
  exact div_pos one_pos hden

/-- `rungeFun x ≤ 1` for all `x : ℝ`. -/
theorem rungeFun_le_one (x : ℝ) : rungeFun x ≤ 1 := by
  rw [rungeFun_def]
  have hden : (1 : ℝ) ≤ 1 + 25 * x ^ 2 := by nlinarith [sq_nonneg x]
  exact div_le_one_of_le₀ hden (by linarith)

/-- Exact derivative of the Runge function: `(d/dx) (1 / (1 + 25 x^2)) = -50 x / (1 + 25 x^2)^2`. -/
theorem hasDerivAt_rungeFun (x : ℝ) :
    HasDerivAt rungeFun (-50 * x / (1 + 25 * x ^ 2) ^ 2) x := by
  have hden_ne : 1 + 25 * x ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + 25 * t ^ 2) (50 * x) x := by
    have h1 := ((hasDerivAt_pow 2 x).const_mul (25 : ℝ)).const_add (1 : ℝ)
    convert h1 using 1
    ring
  have hinv := (hasDerivAt_const x (1 : ℝ)).div hden hden_ne
  have hfun : ((fun _ : ℝ ↦ (1 : ℝ)) / fun t : ℝ ↦ 1 + 25 * t ^ 2) = rungeFun := rfl
  rw [hfun] at hinv
  convert hinv using 1
  ring

/-- Continuity of `rungeFun`. -/
theorem continuous_rungeFun : Continuous rungeFun :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_rungeFun x).continuousAt

/-- Continuity of `deriv rungeFun`. -/
theorem continuous_deriv_rungeFun : Continuous (deriv rungeFun) := by
  have heq : deriv rungeFun = fun x ↦ -50 * x / (1 + 25 * x ^ 2) ^ 2 := by
    ext x
    exact (hasDerivAt_rungeFun x).deriv
  rw [heq]
  refine (continuous_const.mul continuous_id).div ?_ fun x ↦ by positivity
  exact (continuous_const.add (continuous_const.mul (continuous_pow 2))).pow 2

/-- Interval integrability of `rungeFun x * P.eval x` on `[a, b]`. -/
theorem intervalIntegrable_rungeFun_mul_poly (P : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ rungeFun x * P.eval x) volume a b :=
  (continuous_rungeFun.mul P.continuous).intervalIntegrable a b

/-- Interval integrability of `deriv rungeFun x * P.eval x` on `[a, b]`. -/
theorem intervalIntegrable_deriv_rungeFun_mul_poly (P : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ deriv rungeFun x * P.eval x) volume a b :=
  (continuous_deriv_rungeFun.mul P.continuous).intervalIntegrable a b

/-- Continuous 1D weighted moment matrix `M_{jk} = ∫_a^b g(x) Q_j(x) Q_k(x) dx`. -/
@[expose] noncomputable def contMomentMatrix {n : ℕ} (a b : ℝ) (g : ℝ → ℝ) (Q : Fin n → ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ ∫ x in a..b, g x * Q j x * Q k x

/-- Symmetry of `contMomentMatrix`. -/
theorem isHermitian_contMomentMatrix {n : ℕ} (a b : ℝ) (g : ℝ → ℝ) (Q : Fin n → ℝ → ℝ) :
    (contMomentMatrix a b g Q).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, contMomentMatrix, Matrix.of_apply]
  refine intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hsum : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
      convert IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) using 1
      ext x
      simp only [Finset.sum_apply]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Quadratic form of `contMomentMatrix` for continuous `g` and `Q_j`. -/
theorem dotProduct_contMomentMatrix_mulVec {n : ℕ} (a b : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) {Q : Fin n → ℝ → ℝ} (hQ : ∀ j, Continuous (Q j)) (v : Fin n → ℝ) :
    dotProduct v (contMomentMatrix a b g Q *ᵥ v) =
      ∫ x in a..b, g x * (∑ j : Fin n, v j * Q j x) ^ 2 := by
  have hint : ∀ j k : Fin n,
      IntervalIntegrable (fun x ↦ v j * v k * (g x * Q j x * Q k x)) volume a b := fun j k ↦
    (continuous_const.mul ((hg.mul (hQ j)).mul (hQ k))).intervalIntegrable a b
  rw [dotProduct]
  calc ∑ j : Fin n, v j * (contMomentMatrix a b g Q *ᵥ v) j
      = ∑ j : Fin n, ∑ k : Fin n, ∫ x in a..b, v j * v k * (g x * Q j x * Q k x) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [contMomentMatrix, Matrix.of_apply]
          rw [show v j * ((∫ x in a..b, g x * Q j x * Q k x) * v k) =
            (v j * v k) * ∫ x in a..b, g x * Q j x * Q k x by ring,
            ← intervalIntegral.integral_const_mul]
    _ = ∑ j : Fin n, ∫ x in a..b, ∑ k : Fin n, v j * v k * (g x * Q j x * Q k x) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact (intervalIntegral_finset_sum Finset.univ fun k _ ↦ hint j k).symm
    _ = ∫ x in a..b, ∑ j : Fin n, ∑ k : Fin n, v j * v k * (g x * Q j x * Q k x) := by
          refine (intervalIntegral_finset_sum Finset.univ fun j _ ↦ ?_).symm
          convert IntervalIntegrable.sum Finset.univ fun k _ ↦ hint j k using 1
          ext x
          simp only [Finset.sum_apply]
    _ = ∫ x in a..b, g x * (∑ j : Fin n, v j * Q j x) ^ 2 := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Positive semidefiniteness of `contMomentMatrix` on `a ≤ b` for continuous `g ≥ 0` and
continuous `Q_j`. -/
theorem posSemidef_contMomentMatrix {n : ℕ} {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Continuous g) (hg0 : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    {Q : Fin n → ℝ → ℝ} (hQ : ∀ j, Continuous (Q j)) :
    (contMomentMatrix a b g Q).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_contMomentMatrix a b g Q, fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_contMomentMatrix_mulVec a b hg hQ v]
  exact intervalIntegral.integral_nonneg hab fun x hx ↦ mul_nonneg (hg0 x hx) (sq_nonneg _)

/-- Positive definiteness of the continuous Gram matrix `contMomentMatrix a b g (fun j x ↦ (P
j).eval x)` on `a < b` when `g` is continuous and strictly positive on `[a, b]` and the
polynomial family `P : Fin n → ℝ[X]` is linearly independent over `ℝ`. -/
theorem posDef_contGramMatrix_of_poly {n : ℕ} {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : Continuous g) (hgpos : ∀ x ∈ Set.Icc a b, 0 < g x)
    {P : Fin n → ℝ[X]} (hP : LinearIndependent ℝ P) :
    (contMomentMatrix a b g (fun j x ↦ (P j).eval x)).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_contMomentMatrix a b g _, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_contMomentMatrix_mulVec a b hg (fun j ↦ (P j).continuous) v]
  set q : ℝ[X] := ∑ j : Fin n, Polynomial.C (v j) * P j
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hlin : ∑ j : Fin n, v j • P j = 0 := by
      simpa only [q, Polynomial.smul_eq_C_mul] using hq0
    have hall : ∀ j : Fin n, v j = 0 := fun j ↦
      Fintype.linearIndependent_iff.mp hP v hlin j
    exact hv (funext hall)
  have hq_eval : ∀ x : ℝ, ∑ j : Fin n, v j * (P j).eval x = q.eval x := by
    intro x
    change ∑ j : Fin n, v j * (P j).eval x = Polynomial.evalRingHom x q
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Polynomial.coe_evalRingHom]
  simp_rw [hq_eval]
  have hex : ∃ x₀ ∈ Set.Icc a b, q.eval x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : (Set.Icc a b).Infinite := Set.Icc_infinite hab
    have hsub : Set.Icc a b ⊆ {x : ℝ | q.IsRoot x} := fun x hx ↦ hall x hx
    have hfin : {x : ℝ | q.IsRoot x}.Finite := by
      refine q.roots.toFinset.finite_toSet.subset fun x hx ↦ ?_
      rw [Set.mem_ofPred_eq] at hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
      exact hx
    exact hinf (hfin.subset hsub)
  obtain ⟨x₀, hx₀, hqx₀⟩ := hex
  have hcont : ContinuousOn (fun x ↦ g x * q.eval x ^ 2) (Set.Icc a b) :=
    (hg.mul (q.continuous.pow 2)).continuousOn
  have hnonneg : ∀ x ∈ Set.Ioc a b, 0 ≤ g x * q.eval x ^ 2 := fun x hx ↦
    mul_nonneg (hgpos x (Set.Ioc_subset_Icc_self hx)).le (sq_nonneg _)
  have hpos_x₀ : 0 < g x₀ * q.eval x₀ ^ 2 := mul_pos (hgpos x₀ hx₀) (sq_pos_of_ne_zero hqx₀)
  exact intervalIntegral.integral_pos hab hcont hnonneg ⟨x₀, hx₀, hpos_x₀⟩

/-- **Integration-by-parts first-derivative moment identity** (Appendix A `df_RN_byparts`,
constant weight `ω = 1`): for `f` with continuous derivative `f'` on `[a, b]` and any polynomial
`P : ℝ[X]`, `∫_a^b f'(x) P(x) dx = f(b) P(b) - f(a) P(a) - ∫_a^b f(x) P'(x) dx`. -/
theorem integral_deriv_mul_poly_eq_by_parts {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b) (P : ℝ[X]) :
    ∫ x in a..b, f' x * P.eval x =
      f b * P.eval b - f a * P.eval a - ∫ x in a..b, f x * (Polynomial.derivative P).eval x := by
  have hP : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ P.eval t) ((Polynomial.derivative P).eval x) x := fun x _ ↦
    P.hasDerivAt x
  have hP' : IntervalIntegrable (fun x ↦ (Polynomial.derivative P).eval x) volume a b :=
    (Polynomial.derivative P).continuous.intervalIntegrable a b
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x ↦ P.eval x) (v := f)
    (u' := fun x ↦ (Polynomial.derivative P).eval x) (v' := f') hP hf hP' hf'
  have hlhs : ∫ x in a..b, f' x * P.eval x = ∫ x in a..b, P.eval x * f' x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hrhs : ∫ x in a..b, f x * (Polynomial.derivative P).eval x =
      ∫ x in a..b, (Polynomial.derivative P).eval x * f x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hlhs, hrhs, h]
  ring

/-- **Integration-by-parts second-derivative moment identity**: for `f'` with continuous
derivative `f''` on `[a, b]` and any polynomial `P : ℝ[X]`, `∫_a^b f''(x) P(x) dx = f'(b) P(b) -
f'(a) P(a) - ∫_a^b f'(x) P'(x) dx`. -/
theorem integral_deriv_deriv_mul_poly_eq_by_parts {a b : ℝ} {f' f'' : ℝ → ℝ}
    (hf' : ∀ x ∈ Set.uIcc a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b) (P : ℝ[X]) :
    ∫ x in a..b, f'' x * P.eval x =
      f' b * P.eval b - f' a * P.eval a - ∫ x in a..b, f' x * (Polynomial.derivative P).eval x :=
  integral_deriv_mul_poly_eq_by_parts hf' hf'' P

end ContinuousMoments

end MomentFunctionals

/-! ### 4. Basis Multiplication Operator (Monomial and Chebyshev Bases) -/

section BasisMul

open Polynomial

/-- A family of functions `Q : ℕ → ℝ → ℝ` has basis multiplication coefficients `c : ℕ → ℕ → ℕ →
ℝ` if `Q_j(x) Q_k(x) = ∑_{l=0}^{j+k} c_l^{jk} Q_l(x)` for all `j, k : ℕ` and `x : ℝ`. -/
@[expose] def HasBasisMulCoeff (Q : ℕ → ℝ → ℝ) (c : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ j k : ℕ, ∀ x : ℝ, Q j x * Q k x = ∑ l ∈ Finset.range (j + k + 1), c j k l * Q l x

/-- Characterization of `HasBasisMulCoeff`. -/
theorem hasBasisMulCoeff_iff (Q : ℕ → ℝ → ℝ) (c : ℕ → ℕ → ℕ → ℝ) :
    HasBasisMulCoeff Q c ↔
      ∀ j k : ℕ, ∀ x : ℝ, Q j x * Q k x = ∑ l ∈ Finset.range (j + k + 1), c j k l * Q l x :=
  Iff.rfl

/-- **Bilinear-to-linear moment reduction**: for any linear functional `L : (ℝ → ℝ) →ₗ[ℝ] ℝ` and
any basis `Q` with multiplication coefficients `c`, every `(j, k)` moment `L (Q_j * Q_k)` is
uniquely determined by the first `j + k + 1` linear moments `L (Q_l)` (`l ∈ [0..j+k]`). In
particular, the `n × n` moment matrix uses only the first `2n - 1` moments `0 ≤ l ≤ 2n - 2`. -/
theorem map_mul_basis_eq_sum_of_hasBasisMulCoeff {Q : ℕ → ℝ → ℝ} {c : ℕ → ℕ → ℕ → ℝ}
    (hc : HasBasisMulCoeff Q c) (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (j k : ℕ) :
    L (fun x ↦ Q j x * Q k x) = ∑ l ∈ Finset.range (j + k + 1), c j k l * L (Q l) := by
  have hfun : (fun x ↦ Q j x * Q k x) = ∑ l ∈ Finset.range (j + k + 1), c j k l • Q l := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hc j k x
  rw [hfun, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Multiplication coefficients for the monomial basis `Q_k(x) = x^k`. -/
@[expose] def monomialMulCoeff (j k l : ℕ) : ℝ :=
  if l = j + k then 1 else 0

/-- The monomial basis `Q_k(x) = x^k` satisfies `HasBasisMulCoeff` with `monomialMulCoeff`. -/
theorem hasBasisMulCoeff_monomial :
    HasBasisMulCoeff (fun k x ↦ x ^ k) monomialMulCoeff := by
  intro j k x
  rw [Finset.sum_eq_single (j + k)]
  · simp [monomialMulCoeff, pow_add]
  · intro l _ hne
    simp [monomialMulCoeff, hne]
  · intro hmem
    exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self (j + k)))).elim

/-- Multiplication coefficients for the first-kind Chebyshev basis `Q_k(x) = T_k(x)`, encoding
`T_j(x) T_k(x) = (1/2) (T_{j+k}(x) + T_{|j-k|}(x))`. -/
@[expose] noncomputable def chebyshevMulCoeff (j k l : ℕ) : ℝ :=
  (if l = j + k then (1 / 2 : ℝ) else 0) + (if l = Int.natAbs ((j : ℤ) - (k : ℤ)) then 1 / 2 else 0)

/-- The first-kind Chebyshev polynomial basis `Q_k(x) = (Chebyshev.T ℝ k).eval x` satisfies
`HasBasisMulCoeff` with `chebyshevMulCoeff`. -/
theorem hasBasisMulCoeff_chebyshev :
    HasBasisMulCoeff (fun k x ↦ (Chebyshev.T ℝ k).eval x) chebyshevMulCoeff := by
  intro j k x
  set d : ℕ := Int.natAbs ((j : ℤ) - (k : ℤ))
  have hd_lt : d < j + k + 1 := by
    dsimp [d]
    omega
  have hTmul : (Chebyshev.T ℝ j).eval x * (Chebyshev.T ℝ k).eval x =
      (1 / 2 : ℝ) * (Chebyshev.T ℝ (j + k)).eval x + (1 / 2 : ℝ) * (Chebyshev.T ℝ d).eval x := by
    have hpoly := Chebyshev.T_mul_T ℝ (j : ℤ) (k : ℤ)
    have heval := congrArg (eval x) hpoly
    simp only [eval_mul, eval_ofNat, eval_add] at heval
    have hdiff : Chebyshev.T ℝ ((j : ℤ) - (k : ℤ)) = Chebyshev.T ℝ (d : ℤ) := by
      rcases Int.natAbs_eq ((j : ℤ) - (k : ℤ)) with h | h
      · rw [h]
      · rw [h, Chebyshev.T_neg]
    rw [hdiff] at heval
    have hadd : ((j : ℤ) + (k : ℤ)) = ((j + k : ℕ) : ℤ) := by push_cast; rfl
    rw [hadd] at heval
    have hadd' : ((j + k : ℕ) : ℤ) = (j : ℤ) + (k : ℤ) := by push_cast; rfl
    rw [← hadd']
    linear_combination (1 / 2 : ℝ) * heval
  rw [hTmul]
  have hsplit : ∑ l ∈ Finset.range (j + k + 1),
      chebyshevMulCoeff j k l * (Chebyshev.T ℝ l).eval x =
      (∑ l ∈ Finset.range (j + k + 1),
        (if l = j + k then (1 / 2 : ℝ) else 0) * (Chebyshev.T ℝ l).eval x) +
      (∑ l ∈ Finset.range (j + k + 1),
        (if l = d then (1 / 2 : ℝ) else 0) * (Chebyshev.T ℝ l).eval x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [chebyshevMulCoeff, d, add_mul]
  rw [hsplit]
  congr 1
  · rw [Finset.sum_eq_single (j + k)]
    · simp
    · intro l _ hne; simp [hne]
    · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self (j + k)))).elim
  · rw [Finset.sum_eq_single d]
    · simp
    · intro l _ hne; simp [hne]
    · intro hmem; exact (hmem (Finset.mem_range.mpr hd_lt)).elim

end BasisMul

end Papers.arxiv_1611_07386
