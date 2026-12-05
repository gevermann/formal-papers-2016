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

public import PaperLib.NumericalAnalysis.Approximation.RadonNikodymSpectral
public import Papers.arxiv_1611_07386.Moments

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Radon–Nikodym Interpolation, Spectral Skewness, Global Optimization, and Relaxation Dynamics

This module formalizes the core mathematical theory and applications of
Bobyl--Zabrodskii--Kompan--Malyshkin--Novikova--Terukova--Agafonov (`arXiv:1611.07386v5`,
2018-07-18), connecting the general symmetric-pencil spectral framework
(`PaperLib.NumericalAnalysis.Approximation.RadonNikodymSpectral`) to the paper's concrete
time-series, 2D pixel, and continuous 1D moment constructions (`Papers.arxiv_1611_07386.Moments`):

1. **Sec. II — Least-Squares vs. Radon–Nikodym Interpolation**:
   - Exact equivalence between the quadratic-form ratio `A_RN(y)` (Eq. (7)) and the
     two-stage probability-density average `⟨ψ_y^2 g⟩ / ⟨ψ_y^2⟩` (Eqs. (8)--(9)) on discrete
     time-series moments, 2D pixel moments, and continuous 1D moments.
   - Least-squares `L^2`-minimization optimality (Eq. (6)) showing that `α* = G⁻¹ b` uniquely
     minimizes `⟨(g - ∑ α_i Q_i)^2⟩`.
   - Exact sign preservation, range preservation, and boundedness of `A_RN(y)` for all `y ∈ ℝ`
     (Sec. II & Sec. II.A), including 1D Runge interpolation (`0 ≤ A_RN(y) ≤ 1`) and 2D grayscale
     image interpolation (`0 ≤ A_RN(p)`).
2. **Sec. III — Spectral Representation and `n = 2` Generalized Skewness Estimator**:
   - Exact equivalence between the matrix-inverse and eigenbasis forms of `A_RN(y)`
     (Eq. (7) vs. Eq. (18)), `A_LS(y)` (Eq. (6) vs. Eq. (19)), and the reproducing projection
     `⟨ψ_y ψ^{[i]}⟩ = ψ^{[i]}(y)` (Sec. III, following Eq. (19)).
   - Closed-form `2 × 2` generalized characteristic quadratic equation
     `det(M^L - λ M^R) = 0`, explicit Vieta sum/product and discriminant formulas for
     `λ^{[min]}, λ^{[max]}`, and the generalized skewness estimator
     `Γ̃ = (2 ḡ - λ^{[min]} - λ^{[max]}) / (λ^{[min]} - λ^{[max]})` (Eqs. (20)--(21)),
     including its universal bound `|Γ̃| ≤ 1` when `ḡ ∈ [λ^{[min]}, λ^{[max]}]` and the exact
     odd monotone nonlinear identity `Γ̃ = μ₃ / √(μ₃^2 + 4 σ^6)` when `Q_k(x) = g(x)^k`.
3. **Sec. III.A — Quantum-Mechanical Global Optimization and Variational Calculus**:
   - Equivalence of wavefunction Rayleigh-quotient minimization (Eqs. (23)--(26)) to the
     generalized eigenvalue problem Eq. (16), global minimum attainment at `ψ^{[min]}`,
     first-order stationarity and nonnegative second-order variation (Eqs. (28)--(31)), and the
     localization center estimate `x^{[min]}_{est}` (Eq. (27)), proving `a ≤ x^{[i]}_{est} ≤ b`
     whenever the sample is supported on `[a, b]`.
4. **Sec. IV — Lebesgue Integral Quadrature and Relaxation Dynamics Spectra**:
   - Exact Lebesgue quadrature identities `⟨g⟩ = ∑_i λ^{[i]} ⟨ψ^{[i]}⟩^2` and
     `⟨1⟩ = ∑_i ⟨ψ^{[i]}⟩^2` (Sec. IV.A, Eqs. (33)--(35)), together with unweighted stage-length
     telescoping `⟨1⟩ = x_M - x_0` and exact stage-length conservation
     `∑_i ⟨ψ^{[i]}⟩^2 = x_M - x_0`.
   - Spectral localization of relaxation rates on discrete signals (Secs. IV.A--IV.B,
     Eqs. (36)--(39)): for any piecewise-linear degradation signal with slopes in `[s_min, s_max]`
     (such as two-stage Li-Ion degradation with `-0.1 ≤ s ≤ -0.01`), every generalized eigenvalue
     lies in `[s_min, s_max]`; on a single stage, every eigenvalue equals the exact slope/rate;
     similarly for multi-stage exponential discharge (`f'/f` and `(ln f)'`).
   - Non-interpolatory positive-weight averaging theorem (Sec. V): every eigenvalue `λ^{[i]}` is
     an exact positive-weight average `λ^{[i]} = ⟨g (ψ^{[i]})^2⟩ / ⟨(ψ^{[i]})^2⟩` for both
     observable (`g = f`) and derivative (`g = df/dx`) pencils.

## Main declarations

All declarations live in `namespace Papers.arxiv_1611_07386`:

* `timeSeries_rnApprox_eq_weighted_avg`, `timeSeries_ls_l2_minimizer`,
  `timeSeries_rnApprox_nonneg`, `timeSeries_rnApprox_bounds`,
  `timeSeries_eigenfun_reproducing`, `dotProduct_timeSeriesDiffMatrix_mulVec`,
  `timeSeries_eigenvalue_eq_weighted_avg`, `timeSeries_diff_eigenvalue_eq_weighted_avg`,
  `timeSeriesMoment_one_eq_sub`, `timeSeries_lebesgue_quadrature`,
  `timeSeries_sum_lebesgueWeight_eq_length`, `timeSeries_xEst_bounds`.
* `cont_rnApprox_eq_weighted_avg`, `runge_rnApprox_bounds`, `pixel2D_rnApprox_nonneg`.
* `genSkewness`, `genSkewness_def`, `abs_genSkewness_le_one`, `pencilCharQuad_two`,
  `pencilTwo_vieta_sum`, `pencilTwo_vieta_prod`, `genSkewness_eq_of_selfBasis_moments`.
* `timeSeries_diff_eigenvalues_in_slope_range`, `timeSeries_exp_eigenvalues_in_rate_range`,
  `timeSeries_log_eigenvalues_in_rate_range`, `twoStageLiIon_witness`.

## Source correspondence

`arXiv:1611.07386v5` (2018-07-18):
* Sec. II, Eqs. (6)--(9): `timeSeries_ls_l2_minimizer`, `timeSeries_rnApprox_eq_weighted_avg`,
  `cont_rnApprox_eq_weighted_avg`.
* Sec. II.A, Eqs. (10)--(13) (Runge 1D & Lenna 2D sign/range preservation):
  `runge_rnApprox_bounds`, `pixel2D_rnApprox_nonneg`.
* Sec. III, Eqs. (14)--(19): `timeSeries_eigenfun_reproducing`,
  `timeSeries_eigenvalue_eq_weighted_avg`.
* Sec. III, Eqs. (20)--(21): `genSkewness`, `abs_genSkewness_le_one`, `pencilCharQuad_two`,
  `pencilTwo_vieta_sum`, `pencilTwo_vieta_prod`, `genSkewness_eq_of_selfBasis_moments`.
* Sec. III.A, Eqs. (22)--(31): `timeSeries_xEst_bounds` (together with
  `Matrix.min_pencilEigenvalue_le_genRayleighQuotient`,
  `Matrix.hasDerivAt_genRayleighQuotient_pencilEigenvector`,
  `Matrix.pencil_second_variation_nonneg_of_min`).
* Sec. IV.A, Eqs. (33)--(35) & Li-Ion model: `timeSeriesMoment_one_eq_sub`,
  `timeSeries_lebesgue_quadrature`, `timeSeries_sum_lebesgueWeight_eq_length`,
  `dotProduct_timeSeriesDiffMatrix_mulVec`, `timeSeries_diff_eigenvalues_in_slope_range`,
  `twoStageLiIon_witness`.
* Sec. IV.B, Eqs. (36)--(39) (supercapacitor discharge):
  `timeSeries_exp_eigenvalues_in_rate_range`, `timeSeries_log_eigenvalues_in_rate_range`.
* Sec. V (positive-weight averaging): `timeSeries_eigenvalue_eq_weighted_avg`,
  `timeSeries_diff_eigenvalue_eq_weighted_avg`.
-/

public section

open scoped Matrix MatrixOrder Polynomial

namespace Papers.arxiv_1611_07386

section SpectralApplications

open MeasureTheory

/-! ### 1. Sec. II & Sec. III: Time-Series Two-Stage Averaging, `L^2` Optimality, and Spectra -/

section TimeSeriesSpectral

variable {M n : ℕ}

/-- **Two-stage probability-density averaging identity on discrete time-series data**: `A_RN(y)
= ⟨ψ_y^2 f⟩ / ⟨ψ_y^2⟩` where `ψ_y(x) = localizedWavefunction G Q y x`. -/
theorem timeSeries_rnApprox_eq_weighted_avg (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) (hG : (timeSeriesGramMatrix x ω Q).PosDef) (y : ℝ) :
    Matrix.rnApprox (timeSeriesObsMatrix x f ω Q) (timeSeriesGramMatrix x ω Q) Q y =
      timeSeriesObsMoment x f ω (fun t ↦
          Matrix.localizedWavefunction (timeSeriesGramMatrix x ω Q) Q y t ^ 2) /
        timeSeriesMoment x ω (fun t ↦
          Matrix.localizedWavefunction (timeSeriesGramMatrix x ω Q) Q y t ^ 2) := by
  set G := timeSeriesGramMatrix x ω Q
  set Mf := timeSeriesObsMatrix x f ω Q
  set α : Fin n → ℝ := G⁻¹ *ᵥ (fun j ↦ Q j y)
  have hpsi : ∀ t : ℝ, Matrix.localizedWavefunction G Q y t = ∑ j : Fin n, α j * Q j t := by
    intro t
    rw [Matrix.localizedWavefunction_def, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hnum : dotProduct α (Mf *ᵥ α) =
      timeSeriesObsMoment x f ω (fun t ↦ Matrix.localizedWavefunction G Q y t ^ 2) := by
    rw [dotProduct_timeSeriesObsMatrix_mulVec, timeSeriesObsMoment_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hpsi (x l.succ)]
    ring
  have hden : dotProduct α (G *ᵥ α) =
      timeSeriesMoment x ω (fun t ↦ Matrix.localizedWavefunction G Q y t ^ 2) := by
    rw [dotProduct_timeSeriesGramMatrix_mulVec, timeSeriesMoment_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hpsi (x l.succ)]
    ring
  rw [Matrix.rnApprox_eq_genRayleighQuotient hG Q y, Matrix.genRayleighQuotient_def, hnum, hden]

/-- **Least-squares `L^2` cost minimization**: the least-squares coefficient vector `α* = G⁻¹ *ᵥ
b` (with `b_j = ⟨f Q_j⟩`) minimizes the discrete weighted squared error `∑_{l=1}^M (f_l - ∑_i
α_i Q_i(x_l))^2 (x_l - x_{l-1}) ω(x_l)` over all `α : Fin n → ℝ`. -/
theorem timeSeries_ls_l2_minimizer (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) (hG : (timeSeriesGramMatrix x ω Q).PosDef) (α : Fin n → ℝ) :
    let G := timeSeriesGramMatrix x ω Q
    let b : Fin n → ℝ := fun j ↦ timeSeriesObsMoment x f ω (Q j)
    let αStar := G⁻¹ *ᵥ b
    ∑ l : Fin M, (f l.succ - ∑ j : Fin n, αStar j * Q j (x l.succ)) ^ 2 *
        (x l.succ - x l.castSucc) * ω (x l.succ) ≤
      ∑ l : Fin M, (f l.succ - ∑ j : Fin n, α j * Q j (x l.succ)) ^ 2 *
        (x l.succ - x l.castSucc) * ω (x l.succ) := by
  intro G b αStar
  have hexpand : ∀ c : Fin n → ℝ,
      ∑ l : Fin M, (f l.succ - ∑ j : Fin n, c j * Q j (x l.succ)) ^ 2 *
          (x l.succ - x l.castSucc) * ω (x l.succ) =
        (∑ l : Fin M, f l.succ ^ 2 * (x l.succ - x l.castSucc) * ω (x l.succ)) +
          (dotProduct c (G *ᵥ c) - 2 * dotProduct b c) := by
    intro c
    have hdotbc : dotProduct b c =
        ∑ l : Fin M, (∑ j : Fin n, c j * Q j (x l.succ)) * f l.succ *
          (x l.succ - x l.castSucc) * ω (x l.succ) := by
      rw [dotProduct]
      calc ∑ j : Fin n, b j * c j
          = ∑ j : Fin n, ∑ l : Fin M,
              c j * Q j (x l.succ) * f l.succ * (x l.succ - x l.castSucc) * ω (x l.succ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [b, timeSeriesObsMoment_def, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ l : Fin M, ∑ j : Fin n,
              c j * Q j (x l.succ) * f l.succ * (x l.succ - x l.castSucc) * ω (x l.succ) :=
              Finset.sum_comm
        _ = ∑ l : Fin M, (∑ j : Fin n, c j * Q j (x l.succ)) * f l.succ *
              (x l.succ - x l.castSucc) * ω (x l.succ) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp only [Finset.sum_mul]
    rw [dotProduct_timeSeriesGramMatrix_mulVec, hdotbc, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hexpand αStar, hexpand α]
  linarith [Matrix.ls_quadratic_minimizer hG b α]

/-- **Sign preservation on discrete time-series data**: if `x` is nondecreasing, `ω ≥ 0`, `f ≥
0`, and the Gram matrix is positive definite, then `0 ≤ A_RN(y)` for every `y : ℝ`. -/
theorem timeSeries_rnApprox_nonneg {x f : Fin (M + 1) → ℝ} (hx : Monotone x)
    (hf : ∀ i, 0 ≤ f i) {ω : ℝ → ℝ} (hω : ∀ t, 0 ≤ ω t) (Q : Fin n → ℝ → ℝ)
    (hG : (timeSeriesGramMatrix x ω Q).PosDef) (y : ℝ) :
    0 ≤ Matrix.rnApprox (timeSeriesObsMatrix x f ω Q) (timeSeriesGramMatrix x ω Q) Q y :=
  Matrix.rnApprox_nonneg_of_posSemidef (posSemidef_timeSeriesObsMatrix hx hf hω Q) hG Q y

/-- **Universal range bounds on discrete time-series data**: if `c ≤ f_l ≤ C` for all
observations, `x` is nondecreasing, `ω ≥ 0`, and `Q · y ≠ 0`, then `c ≤ A_RN(y) ≤ C`. -/
theorem timeSeries_rnApprox_bounds {x f : Fin (M + 1) → ℝ} (hx : Monotone x) {c C : ℝ}
    (hfc : ∀ i, c ≤ f i) (hfC : ∀ i, f i ≤ C) {ω : ℝ → ℝ} (hω : ∀ t, 0 ≤ ω t)
    (Q : Fin n → ℝ → ℝ) (hG : (timeSeriesGramMatrix x ω Q).PosDef)
    {y : ℝ} (hy : ∃ i : Fin n, Q i y ≠ 0) :
    c ≤ Matrix.rnApprox (timeSeriesObsMatrix x f ω Q) (timeSeriesGramMatrix x ω Q) Q y ∧
      Matrix.rnApprox (timeSeriesObsMatrix x f ω Q) (timeSeriesGramMatrix x ω Q) Q y ≤ C := by
  constructor
  · refine Matrix.le_rnApprox_of_loewner hG (fun v ↦ ?_) Q hy
    rw [dotProduct_timeSeriesGramMatrix_mulVec, dotProduct_timeSeriesObsMatrix_mulVec,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hw : 0 ≤ (x l.succ - x l.castSucc) * ω (x l.succ) *
        (∑ j : Fin n, v j * Q j (x l.succ)) ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (hx (Fin.castSucc_le_succ l))) (hω _)) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right (hfc l.succ) hw
    linarith
  · refine Matrix.rnApprox_le_of_loewner hG (fun v ↦ ?_) Q hy
    rw [dotProduct_timeSeriesGramMatrix_mulVec, dotProduct_timeSeriesObsMatrix_mulVec,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hw : 0 ≤ (x l.succ - x l.castSucc) * ω (x l.succ) *
        (∑ j : Fin n, v j * Q j (x l.succ)) ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (hx (Fin.castSucc_le_succ l))) (hω _)) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right (hfC l.succ) hw
    linarith

/-- **Reproducing projection of a localized state onto an eigenfunction**: `⟨ψ_y ψ^{[i]}⟩ =
ψ^{[i]}(y)` for every generalized eigenfunction `ψ^{[i]}`. -/
theorem timeSeries_eigenfun_reproducing (x : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) {ML : Matrix (Fin n) (Fin n) ℝ} (hL : ML.IsHermitian)
    (hG : (timeSeriesGramMatrix x ω Q).PosDef) (i : Fin n) (y : ℝ) :
    timeSeriesMoment x ω (fun t ↦
      Matrix.localizedWavefunction (timeSeriesGramMatrix x ω Q) Q y t *
        Matrix.pencilEigenfun hL hG Q i t) =
      Matrix.pencilEigenfun hL hG Q i y := by
  set G := timeSeriesGramMatrix x ω Q
  set α : Fin n → ℝ := G⁻¹ *ᵥ (fun j ↦ Q j y)
  set v : Fin n → ℝ := Matrix.pencilEigenvector hL hG i
  have hbilin : timeSeriesMoment x ω (fun t ↦
        Matrix.localizedWavefunction G Q y t * Matrix.pencilEigenfun hL hG Q i t) =
      dotProduct v (G *ᵥ α) := by
    have hpsi : ∀ t : ℝ, Matrix.localizedWavefunction G Q y t = ∑ k : Fin n, α k * Q k t := by
      intro t
      rw [Matrix.localizedWavefunction_def, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    simp_rw [hpsi, Matrix.pencilEigenfun_def, timeSeriesMoment_def]
    calc ∑ l : Fin M, (∑ k : Fin n, α k * Q k (x l.succ)) *
            (∑ j : Fin n, v j * Q j (x l.succ)) * (x l.succ - x l.castSucc) * ω (x l.succ)
        = ∑ l : Fin M, ∑ j : Fin n, ∑ k : Fin n,
            v j * (Q j (x l.succ) * Q k (x l.succ) * (x l.succ - x l.castSucc) * ω (x l.succ)) *
              α k := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ j : Fin n, ∑ l : Fin M, ∑ k : Fin n,
            v j * (Q j (x l.succ) * Q k (x l.succ) * (x l.succ - x l.castSucc) * ω (x l.succ)) *
              α k := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin M,
            v j * (Q j (x l.succ) * Q k (x l.succ) * (x l.succ - x l.castSucc) * ω (x l.succ)) *
              α k := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = dotProduct v (G *ᵥ α) := by
            rw [dotProduct]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [G, timeSeriesGramMatrix_apply, timeSeriesMoment_def,
              Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hGα : G *ᵥ α = fun j ↦ Q j y := by
    have hunit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [hbilin, hGα, Matrix.pencilEigenfun_def, dotProduct]

/-- Quadratic form of `timeSeriesDiffMatrix`: `vᵀ D v = ∑ l, (f_{l+1} - f_l) * ω(x_{l+1}) * (∑
j, v_j Q_j(x_{l+1}))^2`. -/
theorem dotProduct_timeSeriesDiffMatrix_mulVec (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) (v : Fin n → ℝ) :
    dotProduct v (timeSeriesDiffMatrix x f ω Q *ᵥ v) =
      ∑ l : Fin M, (f l.succ - f l.castSucc) * ω (x l.succ) *
        (∑ j : Fin n, v j * Q j (x l.succ)) ^ 2 := by
  have hentry : ∀ j k : Fin n,
      timeSeriesDiffMatrix x f ω Q j k =
        timeSeriesDiffMoment x f ω (fun t ↦ Q j t * Q k t) := fun _ _ ↦ rfl
  rw [dotProduct]
  calc ∑ j : Fin n, v j * (timeSeriesDiffMatrix x f ω Q *ᵥ v) j
      = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin M,
          (f l.succ - f l.castSucc) * ω (x l.succ) *
            ((v j * Q j (x l.succ)) * (v k * Q k (x l.succ))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hentry j k, timeSeriesDiffMoment_def, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ j : Fin n, ∑ l : Fin M, ∑ k : Fin n,
          (f l.succ - f l.castSucc) * ω (x l.succ) *
            ((v j * Q j (x l.succ)) * (v k * Q k (x l.succ))) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ l : Fin M, ∑ j : Fin n, ∑ k : Fin n,
          (f l.succ - f l.castSucc) * ω (x l.succ) *
            ((v j * Q j (x l.succ)) * (v k * Q k (x l.succ))) := Finset.sum_comm
    _ = ∑ l : Fin M, (f l.succ - f l.castSucc) * ω (x l.succ) *
          (∑ j : Fin n, v j * Q j (x l.succ)) ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]

/-- **Positive-weight averaging identity for every generalized eigenvalue**: every eigenvalue
`λ^{[i]}` of `(⟨f Q_j Q_k⟩, ⟨Q_j Q_k⟩)` equals the exact positive-weight average `⟨f
(ψ^{[i]})^2⟩ / ⟨(ψ^{[i]})^2⟩`. -/
theorem timeSeries_eigenvalue_eq_weighted_avg (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) (hG : (timeSeriesGramMatrix x ω Q).PosDef) (i : Fin n) :
    let hL := isHermitian_timeSeriesObsMatrix x f ω Q
    Matrix.pencilEigenvalues hL hG i =
      timeSeriesObsMoment x f ω (fun t ↦ Matrix.pencilEigenfun hL hG Q i t ^ 2) /
        timeSeriesMoment x ω (fun t ↦ Matrix.pencilEigenfun hL hG Q i t ^ 2) := by
  intro hL
  set v := Matrix.pencilEigenvector hL hG i
  have hnum : dotProduct v (timeSeriesObsMatrix x f ω Q *ᵥ v) =
      timeSeriesObsMoment x f ω (fun t ↦ Matrix.pencilEigenfun hL hG Q i t ^ 2) := by
    rw [dotProduct_timeSeriesObsMatrix_mulVec, timeSeriesObsMoment_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.pencilEigenfun_def]
    ring
  have hden : dotProduct v (timeSeriesGramMatrix x ω Q *ᵥ v) =
      timeSeriesMoment x ω (fun t ↦ Matrix.pencilEigenfun hL hG Q i t ^ 2) := by
    rw [dotProduct_timeSeriesGramMatrix_mulVec, timeSeriesMoment_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.pencilEigenfun_def]
    ring
  rw [← Matrix.genRayleighQuotient_pencilEigenvector hL hG i, Matrix.genRayleighQuotient_def,
    hnum, hden]

/-- **Positive-weight derivative-averaging identity for every generalized eigenvalue**: for the
derivative pencil `(⟨(df/dx) Q_j Q_k⟩, ⟨Q_j Q_k⟩)`, every generalized eigenvalue `λ^{[i]}`
equals the exact positive-weight derivative average `⟨(df/dx) (ψ^{[i]})^2⟩ / ⟨(ψ^{[i]})^2⟩`. -/
theorem timeSeries_diff_eigenvalue_eq_weighted_avg (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) (hG : (timeSeriesGramMatrix x ω Q).PosDef) (i : Fin n) :
    let hD := isHermitian_timeSeriesDiffMatrix x f ω Q
    Matrix.pencilEigenvalues hD hG i =
      timeSeriesDiffMoment x f ω (fun t ↦ Matrix.pencilEigenfun hD hG Q i t ^ 2) /
        timeSeriesMoment x ω (fun t ↦ Matrix.pencilEigenfun hD hG Q i t ^ 2) := by
  intro hD
  set v := Matrix.pencilEigenvector hD hG i
  have hnum : dotProduct v (timeSeriesDiffMatrix x f ω Q *ᵥ v) =
      timeSeriesDiffMoment x f ω (fun t ↦ Matrix.pencilEigenfun hD hG Q i t ^ 2) := by
    rw [dotProduct_timeSeriesDiffMatrix_mulVec, timeSeriesDiffMoment_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.pencilEigenfun_def]
    ring
  have hden : dotProduct v (timeSeriesGramMatrix x ω Q *ᵥ v) =
      timeSeriesMoment x ω (fun t ↦ Matrix.pencilEigenfun hD hG Q i t ^ 2) := by
    rw [dotProduct_timeSeriesGramMatrix_mulVec, timeSeriesMoment_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.pencilEigenfun_def]
    ring
  rw [← Matrix.genRayleighQuotient_pencilEigenvector hD hG i, Matrix.genRayleighQuotient_def,
    hnum, hden]

/-- **Telescoping stage-length identity**: for unweighted discrete time-series moments (`ω = fun
_ ↦ 1`), the total mass `⟨1⟩` telescopes to the exact total step increment `x_M - x_0` (the
stage length when `x` is nondecreasing). -/
theorem timeSeriesMoment_one_eq_sub (x : Fin (M + 1) → ℝ) :
    timeSeriesMoment x (fun _ ↦ 1) (fun _ ↦ 1) = x (Fin.last M) - x 0 := by
  rw [timeSeriesMoment_def]
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (x ∘ Fin.castSucc)
    simp only [Function.comp_apply, one_mul, mul_one, Fin.castSucc_zero] at hprev ⊢
    have hsum : ∑ i : Fin m, (x i.castSucc.succ - x i.castSucc.castSucc) =
        ∑ i : Fin m, (x i.succ.castSucc - x i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hsum, hprev, Fin.succ_last]
    ring

private lemma lebesgueWeight_eq_timeSeriesMoment_sq (x : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) {ML : Matrix (Fin n) (Fin n) ℝ} (hL : ML.IsHermitian)
    (hG : (timeSeriesGramMatrix x ω Q).PosDef)
    {c₀ : Fin n → ℝ} (hc₀ : ∀ t : ℝ, ∑ k : Fin n, c₀ k * Q k t = 1) (i : Fin n) :
    Matrix.lebesgueWeight hL hG c₀ i =
      timeSeriesMoment x ω (Matrix.pencilEigenfun hL hG Q i) ^ 2 := by
  have hentry : ∀ j k : Fin n,
      timeSeriesGramMatrix x ω Q j k = timeSeriesMoment x ω (fun t ↦ Q j t * Q k t) :=
    fun _ _ ↦ rfl
  rw [Matrix.lebesgueWeight_def]
  congr 1
  set v := Matrix.pencilEigenvector hL hG i
  rw [dotProduct, timeSeriesMoment_def]
  calc ∑ j : Fin n, v j * (timeSeriesGramMatrix x ω Q *ᵥ c₀) j
      = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin M,
          v j * Q j (x l.succ) * (c₀ k * Q k (x l.succ)) *
            (x l.succ - x l.castSucc) * ω (x l.succ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hentry j k, timeSeriesMoment_def, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ j : Fin n, ∑ l : Fin M, ∑ k : Fin n,
          v j * Q j (x l.succ) * (c₀ k * Q k (x l.succ)) *
            (x l.succ - x l.castSucc) * ω (x l.succ) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ l : Fin M, ∑ j : Fin n, ∑ k : Fin n,
          v j * Q j (x l.succ) * (c₀ k * Q k (x l.succ)) *
            (x l.succ - x l.castSucc) * ω (x l.succ) := Finset.sum_comm
    _ = ∑ l : Fin M, Matrix.pencilEigenfun hL hG Q i (x l.succ) *
          (x l.succ - x l.castSucc) * ω (x l.succ) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.pencilEigenfun_def, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : ∑ k : Fin n,
              v j * Q j (x l.succ) * (c₀ k * Q k (x l.succ)) *
                (x l.succ - x l.castSucc) * ω (x l.succ) =
              (∑ k : Fin n, c₀ k * Q k (x l.succ)) *
                (v j * Q j (x l.succ) * (x l.succ - x l.castSucc) * ω (x l.succ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [h1, hc₀ (x l.succ), one_mul]

/-- **Lebesgue integral quadrature on discrete time-series data**: if the constant function `1`
lies in the span of `Q` (`∀ t, ∑ k, c₀ k * Q k t = 1`), then the Lebesgue weights `w_i =
⟨ψ^{[i]}⟩^2` satisfy `∑_i w_i = ⟨1⟩` and `∑_i λ^{[i]} w_i = ⟨f⟩`. -/
theorem timeSeries_lebesgue_quadrature (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) (hG : (timeSeriesGramMatrix x ω Q).PosDef)
    {c₀ : Fin n → ℝ} (hc₀ : ∀ t : ℝ, ∑ k : Fin n, c₀ k * Q k t = 1) :
    let hL := isHermitian_timeSeriesObsMatrix x f ω Q
    (∀ i : Fin n, Matrix.lebesgueWeight hL hG c₀ i =
      timeSeriesMoment x ω (Matrix.pencilEigenfun hL hG Q i) ^ 2) ∧
    (∑ i : Fin n, timeSeriesMoment x ω (Matrix.pencilEigenfun hL hG Q i) ^ 2 =
      timeSeriesMoment x ω (fun _ ↦ 1)) ∧
    (∑ i : Fin n, Matrix.pencilEigenvalues hL hG i *
        timeSeriesMoment x ω (Matrix.pencilEigenfun hL hG Q i) ^ 2 =
      timeSeriesObsMoment x f ω (fun _ ↦ 1)) := by
  intro hL
  have hw : ∀ i : Fin n, Matrix.lebesgueWeight hL hG c₀ i =
      timeSeriesMoment x ω (Matrix.pencilEigenfun hL hG Q i) ^ 2 :=
    lebesgueWeight_eq_timeSeriesMoment_sq x ω Q hL hG hc₀
  have hmass : dotProduct c₀ (timeSeriesGramMatrix x ω Q *ᵥ c₀) =
      timeSeriesMoment x ω (fun _ ↦ 1) := by
    rw [dotProduct_timeSeriesGramMatrix_mulVec, timeSeriesMoment_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hc₀ (x l.succ)]
    ring
  have hexp : dotProduct c₀ (timeSeriesObsMatrix x f ω Q *ᵥ c₀) =
      timeSeriesObsMoment x f ω (fun _ ↦ 1) := by
    rw [dotProduct_timeSeriesObsMatrix_mulVec, timeSeriesObsMoment_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hc₀ (x l.succ)]
    ring
  refine ⟨hw, ?_, ?_⟩
  · simpa only [hw] using (Matrix.sum_lebesgueWeight hL hG c₀).trans hmass
  · simpa only [hw] using (Matrix.sum_pencilEigenvalues_mul_lebesgueWeight hL hG c₀).trans hexp

/-- **Stage-length conservation of Lebesgue quadrature weights**: for unweighted step increments
(`ω = fun _ ↦ 1`), when `1` lies in the span of `Q` (`∀ t, ∑ k, c₀ k * Q k t = 1`) and the Gram
matrix is positive definite, the Lebesgue quadrature weights `w_i = ⟨ψ^{[i]}⟩^2` of any
symmetric operator `ML` sum to the exact total step increment `x_M - x_0` (the stage length when
`x` is nondecreasing). -/
theorem timeSeries_sum_lebesgueWeight_eq_length (x : Fin (M + 1) → ℝ) (Q : Fin n → ℝ → ℝ)
    {ML : Matrix (Fin n) (Fin n) ℝ} (hL : ML.IsHermitian)
    (hG : (timeSeriesGramMatrix x (fun _ ↦ 1) Q).PosDef)
    {c₀ : Fin n → ℝ} (hc₀ : ∀ t : ℝ, ∑ k : Fin n, c₀ k * Q k t = 1) :
    ∑ i : Fin n, timeSeriesMoment x (fun _ ↦ 1) (Matrix.pencilEigenfun hL hG Q i) ^ 2 =
      x (Fin.last M) - x 0 := by
  have hw : ∀ i : Fin n, Matrix.lebesgueWeight hL hG c₀ i =
      timeSeriesMoment x (fun _ ↦ 1) (Matrix.pencilEigenfun hL hG Q i) ^ 2 :=
    lebesgueWeight_eq_timeSeriesMoment_sq x (fun _ ↦ 1) Q hL hG hc₀
  have hmass : dotProduct c₀ (timeSeriesGramMatrix x (fun _ ↦ 1) Q *ᵥ c₀) =
      timeSeriesMoment x (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [dotProduct_timeSeriesGramMatrix_mulVec, timeSeriesMoment_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hc₀ (x l.succ)]
    ring
  calc ∑ i : Fin n, timeSeriesMoment x (fun _ ↦ 1) (Matrix.pencilEigenfun hL hG Q i) ^ 2
      = ∑ i : Fin n, Matrix.lebesgueWeight hL hG c₀ i :=
          Finset.sum_congr rfl fun i _ ↦ (hw i).symm
    _ = dotProduct c₀ (timeSeriesGramMatrix x (fun _ ↦ 1) Q *ᵥ c₀) :=
          Matrix.sum_lebesgueWeight hL hG c₀
    _ = timeSeriesMoment x (fun _ ↦ 1) (fun _ ↦ 1) := hmass
    _ = x (Fin.last M) - x 0 := timeSeriesMoment_one_eq_sub x

/-- **Localization center bounds for global optimization**: for any eigenstate `ψ^{[i]}`, the
estimated location `x^{[i]}_{est} = ⟨(ψ^{[i]})^2 x⟩ / ⟨(ψ^{[i]})^2⟩` lies inside the sample
interval `[x_0, x_M]` whenever `x` is nondecreasing and `ω ≥ 0`. -/
theorem timeSeries_xEst_bounds {x : Fin (M + 1) → ℝ} (hx : Monotone x) {ω : ℝ → ℝ}
    (hω : ∀ t, 0 ≤ ω t) (Q : Fin n → ℝ → ℝ) {ML : Matrix (Fin n) (Fin n) ℝ} (hL : ML.IsHermitian)
    (hG : (timeSeriesGramMatrix x ω Q).PosDef) (i : Fin n) :
    let ψ := Matrix.pencilEigenfun hL hG Q i
    let xEst := timeSeriesMoment x ω (fun t ↦ ψ t ^ 2 * t) / timeSeriesMoment x ω (fun t ↦ ψ t ^ 2)
    x 0 ≤ xEst ∧ xEst ≤ x (Fin.last M) := by
  intro ψ xEst
  have hden_eq : timeSeriesMoment x ω (fun t ↦ ψ t ^ 2) = 1 := by
    have h1 := Matrix.dotProduct_pencilEigenvector_mulVec_right hL hG i i
    rw [ite_eq_left rfl, dotProduct_timeSeriesGramMatrix_mulVec] at h1
    rw [timeSeriesMoment_def, ← h1]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [ψ]
    rw [Matrix.pencilEigenfun_def]
    ring
  have hden_pos : 0 < timeSeriesMoment x ω (fun t ↦ ψ t ^ 2) := by rw [hden_eq]; exact zero_lt_one
  have hw_nonneg : ∀ l : Fin M,
      0 ≤ ψ (x l.succ) ^ 2 * (x l.succ - x l.castSucc) * ω (x l.succ) := fun l ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hx (Fin.castSucc_le_succ l)))) (hω _)
  constructor
  · rw [le_div_iff₀ hden_pos, timeSeriesMoment_def, timeSeriesMoment_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hle : x 0 ≤ x l.succ := hx (Fin.zero_le l.succ)
    have hmul := mul_le_mul_of_nonneg_right hle (hw_nonneg l)
    linarith
  · rw [div_le_iff₀ hden_pos, timeSeriesMoment_def, timeSeriesMoment_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hle : x l.succ ≤ x (Fin.last M) := hx (Fin.le_last l.succ)
    have hmul := mul_le_mul_of_nonneg_right hle (hw_nonneg l)
    linarith

end TimeSeriesSpectral

/-! ### 2. Continuous 1D (Runge) and 2D (Pixel) Radon–Nikodym Interpolation -/

section ContinuousAndPixel

/-- **Continuous two-stage averaging identity**: for continuous `g` and `Q_j` on `[a, b]` with
positive-definite Gram matrix `G`, `A_RN(y) = (∫_a^b ψ_y(x)^2 g(x) dx) / (∫_a^b ψ_y(x)^2 dx)`. -/
theorem cont_rnApprox_eq_weighted_avg {n : ℕ} (a b : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {Q : Fin n → ℝ → ℝ} (hQ : ∀ j, Continuous (Q j))
    (hG : (contMomentMatrix a b (fun _ ↦ 1) Q).PosDef) (y : ℝ) :
    Matrix.rnApprox (contMomentMatrix a b g Q) (contMomentMatrix a b (fun _ ↦ 1) Q) Q y =
      (∫ x in a..b,
          g x * Matrix.localizedWavefunction (contMomentMatrix a b (fun _ ↦ 1) Q) Q y x ^ 2) /
        (∫ x in a..b,
          Matrix.localizedWavefunction (contMomentMatrix a b (fun _ ↦ 1) Q) Q y x ^ 2) := by
  set G := contMomentMatrix a b (fun _ ↦ 1) Q
  set Mg := contMomentMatrix a b g Q
  set α : Fin n → ℝ := G⁻¹ *ᵥ (fun j ↦ Q j y)
  have hpsi : ∀ x : ℝ, Matrix.localizedWavefunction G Q y x = ∑ j : Fin n, α j * Q j x := by
    intro x
    rw [Matrix.localizedWavefunction_def, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hnum : dotProduct α (Mg *ᵥ α) =
      ∫ x in a..b, g x * Matrix.localizedWavefunction G Q y x ^ 2 := by
    rw [dotProduct_contMomentMatrix_mulVec a b hg hQ α]
    refine intervalIntegral.integral_congr fun x _ ↦ by rw [hpsi x]
  have hden : dotProduct α (G *ᵥ α) =
      ∫ x in a..b, Matrix.localizedWavefunction G Q y x ^ 2 := by
    rw [dotProduct_contMomentMatrix_mulVec a b continuous_const hQ α]
    refine intervalIntegral.integral_congr fun x _ ↦ by rw [hpsi x, one_mul]
  rw [Matrix.rnApprox_eq_genRayleighQuotient hG Q y, Matrix.genRayleighQuotient_def, hnum, hden]

/-- **Runge function Radon–Nikodym interpolation bounds**: for any linearly independent
polynomial basis `P : Fin n → ℝ[X]` (e.g., monomials, Chebyshev, or Legendre of degree `< n`,
with `1 ≤ n` and `∃ i, (P i).eval y ≠ 0`), the Radon–Nikodym approximant of the Runge function
on `[-1, 1]` stays strictly in `[0, 1]` for EVERY `y : ℝ` (no overshoot above `1`, no negative
oscillation, no divergence as `y → ±∞`). -/
theorem runge_rnApprox_bounds {n : ℕ} {P : Fin n → ℝ[X]} (hP : LinearIndependent ℝ P)
    {y : ℝ} (hy : ∃ i : Fin n, (P i).eval y ≠ 0) :
    let Q : Fin n → ℝ → ℝ := fun j x ↦ (P j).eval x
    0 ≤ Matrix.rnApprox (contMomentMatrix (-1) 1 rungeFun Q)
          (contMomentMatrix (-1) 1 (fun _ ↦ 1) Q) Q y ∧
      Matrix.rnApprox (contMomentMatrix (-1) 1 rungeFun Q)
          (contMomentMatrix (-1) 1 (fun _ ↦ 1) Q) Q y ≤ 1 := by
  intro Q
  have hG : (contMomentMatrix (-1) 1 (fun _ ↦ 1) Q).PosDef :=
    posDef_contGramMatrix_of_poly (by norm_num : (-1 : ℝ) < 1) continuous_const
      (fun _ _ ↦ zero_lt_one) hP
  have hQ : ∀ j : Fin n, Continuous (Q j) := fun j ↦ (P j).continuous
  constructor
  · exact Matrix.rnApprox_nonneg_of_posSemidef
      (posSemidef_contMomentMatrix (by norm_num : (-1 : ℝ) ≤ 1) continuous_rungeFun
        (fun x _ ↦ (rungeFun_pos x).le) hQ) hG Q y
  · refine Matrix.rnApprox_le_of_loewner hG (fun v ↦ ?_) Q hy
    rw [dotProduct_contMomentMatrix_mulVec (-1) 1 continuous_rungeFun hQ v,
      dotProduct_contMomentMatrix_mulVec (-1) 1 continuous_const hQ v, one_mul]
    have hcont_sum : Continuous (fun x ↦ (∑ j : Fin n, v j * Q j x) ^ 2) := by
      set q : ℝ[X] := ∑ j : Fin n, Polynomial.C (v j) * P j
      have hq : (fun x ↦ ∑ j : Fin n, v j * Q j x) = fun x ↦ q.eval x := by
        ext x
        change ∑ j : Fin n, v j * (P j).eval x = Polynomial.evalRingHom x q
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Polynomial.coe_evalRingHom]
      have hq2 : (fun x ↦ (∑ j : Fin n, v j * Q j x) ^ 2) = fun x ↦ q.eval x ^ 2 :=
        funext fun x ↦ congrArg (· ^ 2) (congrFun hq x)
      rw [hq2]
      exact q.continuous.pow 2
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      ((continuous_rungeFun.mul hcont_sum).intervalIntegrable (-1) 1)
      ((continuous_const.mul hcont_sum).intervalIntegrable (-1) 1)
      fun x _ ↦ ?_
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (rungeFun_le_one x) (sq_nonneg _)

/-- **2D grayscale image sign preservation**: for any nonnegative grayscale image `f ≥ 0` and
any 2D tensor-product basis `(Qx, Qy)` with positive-definite Gram matrix, the 2D Radon–Nikodym
approximant `A_RN(p)` is nonnegative everywhere. -/
theorem pixel2D_rnApprox_nonneg {dx dy nx ny : ℕ} {f : Fin dx → Fin dy → ℝ}
    (hf : ∀ tx ty, 0 ≤ f tx ty) (Qx : Fin nx → Fin dx → ℝ) (Qy : Fin ny → Fin dy → ℝ)
    (hG : (pixelGramMatrix2D Qx Qy).PosDef) (p : Fin dx × Fin dy) :
    0 ≤ Matrix.rnApprox (pixelObsMatrix2D f Qx Qy) (pixelGramMatrix2D Qx Qy)
      (tensorBasis2D Qx Qy) p :=
  Matrix.rnApprox_nonneg_of_posSemidef (posSemidef_pixelObsMatrix2D hf Qx Qy) hG _ p

end ContinuousAndPixel

/-! ### 3. Section 4: Relaxation Dynamics Eigenvalue Localization -/

section RelaxationSpectra

variable {M n : ℕ}

/-- **Linear degradation spectrum localization**: if all discrete step slopes `(f_{l+1} - f_l) /
(x_{l+1} - x_l)` lie in `[sMin, sMax]` (written division-free as `sMin * (x_{l+1} - x_l) ≤
f_{l+1} - f_l ≤ sMax * (x_{l+1} - x_l)`), `ω ≥ 0`, and the Gram matrix is positive definite,
then every generalized eigenvalue `λ^{[i]}` of `(⟨(df/dx) Q_j Q_k⟩, G)` lies in `[sMin, sMax]`. -/
theorem timeSeries_diff_eigenvalues_in_slope_range {x f : Fin (M + 1) → ℝ} {sMin sMax : ℝ}
    (hlo : ∀ l : Fin M, sMin * (x l.succ - x l.castSucc) ≤ f l.succ - f l.castSucc)
    (hhi : ∀ l : Fin M, f l.succ - f l.castSucc ≤ sMax * (x l.succ - x l.castSucc))
    {ω : ℝ → ℝ} (hω : ∀ t, 0 ≤ ω t) (Q : Fin n → ℝ → ℝ)
    (hG : (timeSeriesGramMatrix x ω Q).PosDef) (i : Fin n) :
    let hD := isHermitian_timeSeriesDiffMatrix x f ω Q
    sMin ≤ Matrix.pencilEigenvalues hD hG i ∧ Matrix.pencilEigenvalues hD hG i ≤ sMax := by
  intro hD
  set v := Matrix.pencilEigenvector hD hG i
  have hvG : dotProduct v (timeSeriesGramMatrix x ω Q *ᵥ v) = 1 := by
    have h := Matrix.dotProduct_pencilEigenvector_mulVec_right hD hG i i
    rwa [ite_eq_left rfl] at h
  have hvD : dotProduct v (timeSeriesDiffMatrix x f ω Q *ᵥ v) =
      Matrix.pencilEigenvalues hD hG i := by
    have h := Matrix.dotProduct_pencilEigenvector_mulVec_left hD hG i i
    rwa [ite_eq_left rfl] at h
  constructor
  · have hsum : sMin * dotProduct v (timeSeriesGramMatrix x ω Q *ᵥ v) ≤
        dotProduct v (timeSeriesDiffMatrix x f ω Q *ᵥ v) := by
      rw [dotProduct_timeSeriesGramMatrix_mulVec, dotProduct_timeSeriesDiffMatrix_mulVec,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hnn : 0 ≤ ω (x l.succ) * (∑ j : Fin n, v j * Q j (x l.succ)) ^ 2 :=
        mul_nonneg (hω _) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right (hlo l) hnn
      linarith
    rwa [hvG, mul_one, hvD] at hsum
  · have hsum : dotProduct v (timeSeriesDiffMatrix x f ω Q *ᵥ v) ≤
        sMax * dotProduct v (timeSeriesGramMatrix x ω Q *ᵥ v) := by
      rw [dotProduct_timeSeriesGramMatrix_mulVec, dotProduct_timeSeriesDiffMatrix_mulVec,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hnn : 0 ≤ ω (x l.succ) * (∑ j : Fin n, v j * Q j (x l.succ)) ^ 2 :=
        mul_nonneg (hω _) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right (hhi l) hnn
      linarith
    rwa [hvG, mul_one, hvD] at hsum

/-- **Exponential relaxation rate localization (`f'/f` pencil)**: if all discrete relative rates
lie in `[rMin, rMax]` (`rMin * (x_{l+1} - x_l) * f_{l+1} ≤ f_{l+1} - f_l ≤ rMax * (x_{l+1} -
x_l) * f_{l+1}`), `ω ≥ 0`, and `M_f = ⟨f Q_j Q_k⟩` is positive definite, then every generalized
eigenvalue `λ^{[i]}` of `(⟨(df/dx) Q_j Q_k⟩, ⟨f Q_j Q_k⟩)` lies in `[rMin, rMax]`. -/
theorem timeSeries_exp_eigenvalues_in_rate_range {x f : Fin (M + 1) → ℝ} {rMin rMax : ℝ}
    (hlo : ∀ l : Fin M, rMin * (x l.succ - x l.castSucc) * f l.succ ≤ f l.succ - f l.castSucc)
    (hhi : ∀ l : Fin M, f l.succ - f l.castSucc ≤ rMax * (x l.succ - x l.castSucc) * f l.succ)
    {ω : ℝ → ℝ} (hω : ∀ t, 0 ≤ ω t) (Q : Fin n → ℝ → ℝ)
    (hMf : (timeSeriesObsMatrix x f ω Q).PosDef) (i : Fin n) :
    let hD := isHermitian_timeSeriesDiffMatrix x f ω Q
    rMin ≤ Matrix.pencilEigenvalues hD hMf i ∧ Matrix.pencilEigenvalues hD hMf i ≤ rMax := by
  intro hD
  set v := Matrix.pencilEigenvector hD hMf i
  have hvR : dotProduct v (timeSeriesObsMatrix x f ω Q *ᵥ v) = 1 := by
    have h := Matrix.dotProduct_pencilEigenvector_mulVec_right hD hMf i i
    rwa [ite_eq_left rfl] at h
  have hvL : dotProduct v (timeSeriesDiffMatrix x f ω Q *ᵥ v) =
      Matrix.pencilEigenvalues hD hMf i := by
    have h := Matrix.dotProduct_pencilEigenvector_mulVec_left hD hMf i i
    rwa [ite_eq_left rfl] at h
  constructor
  · have hsum : rMin * dotProduct v (timeSeriesObsMatrix x f ω Q *ᵥ v) ≤
        dotProduct v (timeSeriesDiffMatrix x f ω Q *ᵥ v) := by
      rw [dotProduct_timeSeriesObsMatrix_mulVec, dotProduct_timeSeriesDiffMatrix_mulVec,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hnn : 0 ≤ ω (x l.succ) * (∑ j : Fin n, v j * Q j (x l.succ)) ^ 2 :=
        mul_nonneg (hω _) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right (hlo l) hnn
      linarith
    rwa [hvR, mul_one, hvL] at hsum
  · have hsum : dotProduct v (timeSeriesDiffMatrix x f ω Q *ᵥ v) ≤
        rMax * dotProduct v (timeSeriesObsMatrix x f ω Q *ᵥ v) := by
      rw [dotProduct_timeSeriesObsMatrix_mulVec, dotProduct_timeSeriesDiffMatrix_mulVec,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hnn : 0 ≤ ω (x l.succ) * (∑ j : Fin n, v j * Q j (x l.succ)) ^ 2 :=
        mul_nonneg (hω _) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right (hhi l) hnn
      linarith
    rwa [hvR, mul_one, hvL] at hsum

/-- **Logarithmic relaxation rate localization (`(ln f)'` pencil)**: if all discrete
log-differences lie in `[rMin, rMax]` (`rMin * (x_{l+1} - x_l) ≤ ln(f_{l+1}) - ln(f_l) ≤ rMax *
(x_{l+1} - x_l)`), `ω ≥ 0`, and `G` is positive definite, then every generalized eigenvalue of
`(⟨(d ln(f)/dx) Q_j Q_k⟩, G)` lies in `[rMin, rMax]`. -/
theorem timeSeries_log_eigenvalues_in_rate_range {x f : Fin (M + 1) → ℝ} {rMin rMax : ℝ}
    (hlo : ∀ l : Fin M, rMin * (x l.succ - x l.castSucc) ≤
      Real.log (f l.succ) - Real.log (f l.castSucc))
    (hhi : ∀ l : Fin M, Real.log (f l.succ) - Real.log (f l.castSucc) ≤
      rMax * (x l.succ - x l.castSucc))
    {ω : ℝ → ℝ} (hω : ∀ t, 0 ≤ ω t) (Q : Fin n → ℝ → ℝ)
    (hG : (timeSeriesGramMatrix x ω Q).PosDef) (i : Fin n) :
    let hLog := isHermitian_timeSeriesLogDiffMatrix x f ω Q
    rMin ≤ Matrix.pencilEigenvalues hLog hG i ∧ Matrix.pencilEigenvalues hLog hG i ≤ rMax := by
  have heq :
      timeSeriesLogDiffMatrix x f ω Q = timeSeriesDiffMatrix x (fun k ↦ Real.log (f k)) ω Q :=
    rfl
  simpa only [heq] using timeSeries_diff_eigenvalues_in_slope_range hlo hhi hω Q hG i

/-- Concrete intended-domain witness for the two-stage Li-Ion degradation model: the Gram matrix
is strictly positive definite and all generalized eigenvalues of `(D, G)` lie in `[-0.1,
-0.01]`. -/
theorem twoStageLiIon_witness :
    let x : Fin 3 → ℝ := ![0, 10, 20]
    let f : Fin 3 → ℝ := ![1, 0.9, -0.1]
    let Q : Fin 2 → ℝ → ℝ := fun j t ↦ t ^ (j : ℕ)
    ∃ hG : (timeSeriesGramMatrix x (fun _ ↦ 1) Q).PosDef,
      ∀ i : Fin 2,
        -0.1 ≤ Matrix.pencilEigenvalues (isHermitian_timeSeriesDiffMatrix x f (fun _ ↦ 1) Q) hG i ∧
        Matrix.pencilEigenvalues (isHermitian_timeSeriesDiffMatrix x f (fun _ ↦ 1) Q) hG i ≤
          -0.01 := by
  intro x f Q
  have hG : (timeSeriesGramMatrix x (fun _ ↦ 1) Q).PosDef := by
    refine posDef_timeSeriesGramMatrix (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [x]; norm_num)
      (fun _ ↦ zero_le_one) ?_
    intro v hv
    by_contra hall
    push Not at hall
    have h0 := hall 0 (by simp [x])
    have h1 := hall 1 (by simp [x]; norm_num)
    simp only [Fin.sum_univ_two, Q, x] at h0 h1
    norm_num at h0 h1
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    apply hv
    ext j
    fin_cases j <;> assumption
  refine ⟨hG, fun i ↦
    timeSeries_diff_eigenvalues_in_slope_range ?_ ?_ (fun _ ↦ zero_le_one) Q hG i⟩
  · intro l; fin_cases l <;> simp [x, f] <;> norm_num
  · intro l; fin_cases l <;> simp [x, f] <;> norm_num

end RelaxationSpectra

end SpectralApplications

/-! ### 4. Sec. III: `n = 2` Characteristic Quadratic and Generalized Skewness Estimator -/

section GeneralizedSkewness

open Matrix

/-- Generalized skewness estimator `Γ̃ = (2 ḡ - λ_min - λ_max) / (λ_min - λ_max)`. -/
@[expose] noncomputable def genSkewness (gAvg lamMin lamMax : ℝ) : ℝ :=
  (2 * gAvg - lamMin - lamMax) / (lamMin - lamMax)

/-- Definitional unfolding of `genSkewness`. -/
theorem genSkewness_def (gAvg lamMin lamMax : ℝ) :
    genSkewness gAvg lamMin lamMax = (2 * gAvg - lamMin - lamMax) / (lamMin - lamMax) := rfl

/-- **Universal boundedness of `genSkewness`**: whenever `lamMin < lamMax` and `lamMin ≤ gAvg ≤
lamMax`, `|Γ̃| ≤ 1`. -/
theorem abs_genSkewness_le_one {gAvg lamMin lamMax : ℝ} (hsep : lamMin < lamMax)
    (hlo : lamMin ≤ gAvg) (hhi : gAvg ≤ lamMax) :
    |genSkewness gAvg lamMin lamMax| ≤ 1 := by
  rw [genSkewness_def, abs_div, div_le_one (abs_pos.mpr (sub_ne_zero.mpr hsep.ne)),
    abs_of_neg (sub_neg.mpr hsep), abs_le]
  constructor <;> linarith

/-- Explicit quadratic expansion of the `2 × 2` generalized characteristic determinant `det(ML -
λ MR) = det(MR) λ^2 - tr_adj(ML, MR) λ + det(ML)`. -/
theorem pencilCharQuad_two (ML MR : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    (ML - lam • MR).det =
      MR.det * lam ^ 2 -
        (ML 0 0 * MR 1 1 + ML 1 1 * MR 0 0 - ML 0 1 * MR 1 0 - ML 1 0 * MR 0 1) * lam +
        ML.det := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Vieta sum formula for `2 × 2` symmetric positive-definite pencils**: `λ_0 + λ_1 = (ML 0 0
* MR 1 1 + ML 1 1 * MR 0 0 - 2 * ML 0 1 * MR 0 1) / MR.det`. -/
theorem pencilTwo_vieta_sum {ML MR : Matrix (Fin 2) (Fin 2) ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) :
    pencilEigenvalues hL hR 0 + pencilEigenvalues hL hR 1 =
      (ML 0 0 * MR 1 1 + ML 1 1 * MR 0 0 - 2 * ML 0 1 * MR 0 1) / MR.det := by
  have hdet_pos : 0 < MR.det := hR.det_pos
  have htr : (MR⁻¹ * ML).trace = pencilEigenvalues hL hR 0 + pencilEigenvalues hL hR 1 := by
    have hspec : (MR⁻¹ * ML).trace = (pencilReduced ML MR).trace := by
      set S : Matrix (Fin 2) (Fin 2) ℝ := CFC.sqrt MR
      have hS : IsUnit S.det := hR.isUnit_det_sqrt
      have hSsq : S * S = MR := CFC.sqrt_mul_sqrt_self MR hR.posSemidef.nonneg
      have hinv : S⁻¹ * S⁻¹ = MR⁻¹ := by
        have hmul : (S⁻¹ * S⁻¹) * MR = 1 := by
          rw [← hSsq, Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹ S S, nonsing_inv_mul S hS,
            Matrix.one_mul, nonsing_inv_mul S hS]
        exact (inv_eq_left_inv hmul).symm
      rw [pencilReduced_def, ← hinv, Matrix.mul_assoc, Matrix.trace_mul_comm S⁻¹ (S⁻¹ * ML),
        Matrix.mul_assoc]
    rw [hspec, (isHermitian_pencilReduced hL MR).trace_eq_sum_eigenvalues, Fin.sum_univ_two,
      pencilEigenvalues_def]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← htr]
  have hsymL : ML 1 0 = ML 0 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hL.eq
    simpa [conjTranspose_apply] using h
  have hsymR : MR 1 0 = MR 0 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hR.isHermitian.eq
    simpa [conjTranspose_apply] using h
  rw [Matrix.inv_def, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Ring.inverse_eq_inv', hsymL, hsymR]
  field_simp [hdet_pos.ne']
  ring

/-- **Vieta product formula for `2 × 2` symmetric positive-definite pencils**: `λ_0 * λ_1 =
ML.det / MR.det`. -/
theorem pencilTwo_vieta_prod {ML MR : Matrix (Fin 2) (Fin 2) ℝ} (hL : ML.IsHermitian)
    (hR : MR.PosDef) :
    pencilEigenvalues hL hR 0 * pencilEigenvalues hL hR 1 = ML.det / MR.det := by
  have hdet_pos : 0 < MR.det := hR.det_pos
  have hdet :
      (pencilReduced ML MR).det = pencilEigenvalues hL hR 0 * pencilEigenvalues hL hR 1 := by
    rw [(isHermitian_pencilReduced hL MR).det_eq_prod_eigenvalues, Fin.prod_univ_two,
      pencilEigenvalues_def]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← hdet, pencilReduced_def, det_mul, det_mul]
  set S : Matrix (Fin 2) (Fin 2) ℝ := CFC.sqrt MR
  have hS : IsUnit S.det := hR.isUnit_det_sqrt
  have hSsq : S * S = MR := CFC.sqrt_mul_sqrt_self MR hR.posSemidef.nonneg
  have hSdet : S.det * S.det = MR.det := by rw [← det_mul, hSsq]
  have hinv_det : S⁻¹.det * S.det = 1 := by rw [← det_mul, nonsing_inv_mul S hS, det_one]
  have hinv_sq : S⁻¹.det * S⁻¹.det * MR.det = 1 := by
    calc S⁻¹.det * S⁻¹.det * MR.det
        = (S⁻¹.det * S.det) * (S⁻¹.det * S.det) := by rw [← hSdet]; ring
      _ = 1 := by rw [hinv_det, one_mul]
  field_simp [hdet_pos.ne']
  linear_combination ML.det * hinv_sq

/-- **Exact nonlinear skewness identity when `Q_k(x) = g(x)^k`** (Sec. III, Eqs. (20)--(21)): for a
distribution with total mass `m₀ > 0`, mean `ḡ`, variance `σ^2 > 0`, and third central moment
`μ₃ = ⟨(g - ḡ)^3⟩ / m₀`, the shifted-moment `2 × 2` pencil `M^R = m₀ • !![1, 0; 0, σ^2]`, `M^L
= m₀ • !![ḡ, σ^2; σ^2, ḡ σ^2 + μ₃]` (representing `Q_0 = 1`, `Q_1 = g - ḡ`, an invertible
basis change of `{1, g}`) has characteristic roots `λ^{±} = ḡ + (μ₃ ± √(μ₃^2 + 4 σ^6)) / (2
σ^2)` and generalized skewness `Γ̃ = μ₃ / √(μ₃^2 + 4 σ^6)` (which vanishes iff `μ₃ = 0`, shares
the sign of `μ₃`, and is asymptotically `γ₁ / 2` for small classical skewness `γ₁ = μ₃ / σ^3`). -/
theorem genSkewness_eq_of_selfBasis_moments {m₀ gAvg σsq μ₃ : ℝ} (hσ : 0 < σsq) :
    let disc := Real.sqrt (μ₃ ^ 2 + 4 * σsq ^ 3)
    let lamMin := gAvg + (μ₃ - disc) / (2 * σsq)
    let lamMax := gAvg + (μ₃ + disc) / (2 * σsq)
    let MR : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![m₀, 0], ![0, m₀ * σsq]]
    let ML : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![m₀ * gAvg, m₀ * σsq], ![m₀ * σsq, m₀ * (gAvg * σsq + μ₃)]]
    (ML - lamMin • MR).det = 0 ∧
    (ML - lamMax • MR).det = 0 ∧
    lamMin < lamMax ∧
    genSkewness gAvg lamMin lamMax = μ₃ / disc := by
  intro disc lamMin lamMax MR ML
  have hdisc_pos : 0 < μ₃ ^ 2 + 4 * σsq ^ 3 := by positivity
  have hdisc_sq : disc ^ 2 = μ₃ ^ 2 + 4 * σsq ^ 3 := Real.sq_sqrt hdisc_pos.le
  have hdisc_gt : 0 < disc := Real.sqrt_pos.mpr hdisc_pos
  have hdet_root : ∀ s : ℝ, s ^ 2 = μ₃ ^ 2 + 4 * σsq ^ 3 →
      (ML - (gAvg + (μ₃ + s) / (2 * σsq)) • MR).det = 0 := by
    intro s hs
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ML, MR, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hσ.ne']
    linear_combination m₀ ^ 2 * σsq * hs
  refine ⟨?_, hdet_root disc hdisc_sq, ?_, ?_⟩
  · have hneg : (-disc) ^ 2 = μ₃ ^ 2 + 4 * σsq ^ 3 := by rw [neg_sq]; exact hdisc_sq
    have hlam : lamMin = gAvg + (μ₃ + -disc) / (2 * σsq) := by
      dsimp only [lamMin]; ring
    rw [hlam]
    exact hdet_root (-disc) hneg
  · have hdiff : lamMax - lamMin = disc / σsq := by
      dsimp only [lamMin, lamMax]
      field_simp [hσ.ne']
      ring
    linarith [div_pos hdisc_gt hσ]
  · rw [genSkewness_def]
    dsimp only [lamMin, lamMax]
    have hnum : 2 * gAvg - (gAvg + (μ₃ - disc) / (2 * σsq)) -
        (gAvg + (μ₃ + disc) / (2 * σsq)) = -μ₃ / σsq := by
      field_simp [hσ.ne']
      ring
    have hden : (gAvg + (μ₃ - disc) / (2 * σsq)) - (gAvg + (μ₃ + disc) / (2 * σsq)) =
        -disc / σsq := by
      field_simp [hσ.ne']
      ring
    rw [hnum, hden, div_div_div_cancel_right₀ hσ.ne', neg_div_neg_eq]

end GeneralizedSkewness

end Papers.arxiv_1611_07386
