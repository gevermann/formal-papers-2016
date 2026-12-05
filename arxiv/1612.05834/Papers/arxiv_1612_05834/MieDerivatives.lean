module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Kyrion, "Reconstruction of
   Refractive Indices from Spectral Measurements of Monodisperse Aerosols", arXiv:1612.05834,
   https://arxiv.org/abs/1612.05834. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_1612_05834.Defs

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mie Extinction Series and Analytic Derivatives with Respect to Refractive Index

This module formalizes the physical measurement setup, Mie scattering functions in an absorbing
medium, Bessel and Riccati–Bessel derivative recurrences, and partial derivatives with respect to
the real and imaginary parts of the particle refractive index from Tobias Kyrion,
*"Reconstruction of Refractive Indices from Spectral Measurements of Monodisperse Aerosols"*
(`arXiv:1612.05834v1`), proved under standard Lean axioms:

1. **Monodisperse Dirac kernel evaluation and spectral extinction**: integration of `mieKernel`
   against `(ENNReal.ofReal nPart) • Measure.dirac rM` on `ℝ` and on `Set.Ioi 0`, and positivity
   of `spectralExtinction`.
2. **Incident intensity continuity, half-integer closed forms, and Wiscombe bound**:
   removable-singularity continuity of `incidentIntensity` across `kMed = 0`, closed forms of
   `mieXi 0`, `deriv (mieXi 0)`, and `miePsi 0` for positive real arguments and their comparison
   with spherical Bessel and Hankel functions, and lower bounds on `wiscombeTruncationIndex`.
3. **Bessel and Riccati–Bessel derivative recurrences**: derivative formulas for
   `z ↦ z ^ α * besselJ α z` and `z ↦ z ^ α * besselY α z` on `Complex.slitPlane`, first-order
   derivatives of `mieXi` and `miePsi`, and the pure `J_{n + 1/2}` representation of
   `deriv (deriv (mieXi n))`.
4. **Cauchy–Riemann relations and Mie partial derivatives**: complex and componentwise
   Cauchy–Riemann identities along `nPart + I * kPart`, partial derivatives of `mieXi` and
   `deriv (mieXi n)` at `z_part = ρ * (nPart + I * kPart)`, holomorphic and partial derivatives
   of `mieNumA`, `mieDenomAD`, `mieDenomBC`, `mieA`, `mieB`, `mieC`, `mieD`, and squared norms,
   partial derivatives of `mieU1`, `mieU2`, `mieAmpA`, `mieAmpB`, and `mieExtinctionTrunc`, and a
   concrete counterexample refuting a partial-derivative copy-paste typo.

## Main declarations

* `Papers.arxiv_1612_05834.integral_mieKernel_monodisperse`,
  `setIntegral_mieKernel_monodisperse_Ioi`, `spectralExtinction_pos`.
* `Papers.arxiv_1612_05834.tendsto_incidentIntensity_im_zero`,
  `continuous_incidentIntensity_im`, `mieXi_zero_ofReal`, `deriv_mieXi_zero_ofReal`,
  `miePsi_zero_ofReal`, `wiscombeTruncationIndex_ge_two`, `wiscombeTruncationIndex_ge_three`.
* `Papers.arxiv_1612_05834.hasDerivAt_cpow_mul_besselJ`, `hasDerivAt_cpow_mul_besselY`,
  `hasDerivAt_mieXi`, `deriv_mieXi_eq`, `hasDerivAt_miePsi`, `deriv_miePsi_eq`,
  `hasDerivAt_deriv_mieXi`, `deriv_deriv_mieXi_eq`.
* `Papers.arxiv_1612_05834.mieU1`, `mieU2`, `hasDerivAt_mieNumA`, `hasDerivAt_mieDenomAD`,
  `hasDerivAt_mieA`, `deriv_norm_sq_mieA_nPart`, `deriv_norm_sq_mieA_kPart`,
  `deriv_mieU1_nPart`, `deriv_mieU2_nPart`, `deriv_mieU1_kPart`, `deriv_mieU2_kPart`,
  `hasDerivAt_mieAmpA_nPart`, `hasDerivAt_mieAmpA_kPart`, `deriv_im_mieAmpA_nPart`,
  `deriv_im_mieAmpA_kPart`, `hasDerivAt_mieAmpB_nPart`, `hasDerivAt_mieAmpB_kPart`,
  `deriv_im_mieAmpB_nPart`, `deriv_im_mieAmpB_kPart`, `exists_counterexample_ampA_kPart_typo`.

## Source correspondence

* `ReconRefrac.tex:84-94` (`\eqref{operator_equation}` and monodisperse Dirac evaluation):
  `integral_mieKernel_monodisperse`, `setIntegral_mieKernel_monodisperse_Ioi`,
  `spectralExtinction_pos`.
* `ReconRefrac.tex:120-177` (`\eqref{funcXi}`, `\eqref{funcPsi}`, `\eqref{Intensity}`,
  `\eqref{truncation_index}`): `tendsto_incidentIntensity_im_zero`,
  `continuous_incidentIntensity_im`, `mieXi_zero_ofReal`, `deriv_mieXi_zero_ofReal`,
  `miePsi_zero_ofReal`, `wiscombeTruncationIndex_ge_two`.
* `ReconRefrac.tex:182-206` (`\eqref{diff_recurrence}`, `\eqref{xi_first_diff}`,
  `\eqref{first_diff_psi}`, `\eqref{xi_second_diff}`): `hasDerivAt_cpow_mul_besselJ`,
  `deriv_cpow_mul_besselJ`, `hasDerivAt_cpow_mul_besselY`, `deriv_cpow_mul_besselY`,
  `hasDerivAt_mieXi`, `deriv_mieXi_eq`, `hasDerivAt_miePsi`, `deriv_miePsi_eq`,
  `hasDerivAt_deriv_mieXi`, `deriv_deriv_mieXi_eq`.
* `ReconRefrac.tex:208-324` (`\eqref{CauchyRiemann}`, `\eqref{partial_derivatives}`, and Mie
  partial derivatives): `deriv_re_line`, `deriv_im_line`, `neg_I_mul_deriv_im_line`,
  `deriv_re_im_cauchyRiemann`, `mieU1`, `mieU2`, `hasDerivAt_mieNumA`, `hasDerivAt_mieDenomAD`,
  `hasDerivAt_mieA`, `hasDerivAt_mieAmpA_nPart`, `hasDerivAt_mieAmpA_kPart`,
  `hasDerivAt_mieAmpB_nPart`, `hasDerivAt_mieAmpB_kPart`, `deriv_mieExtinctionTrunc_nPart`,
  `deriv_mieExtinctionTrunc_kPart`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full context.
* In `ReconRefrac.tex:298` (`arXiv:1612.05834v1`), the displayed formula for
  `\frac{\partial}{\partial k_{part}} A_n` writes
  `- \frac{\partial}{\partial n_{part}}(|d_n|^2) U_2` instead of the true product-rule term
  `- \frac{\partial}{\partial k_{part}}(|d_n|^2) U_2`. We prove the genuine derivative in
  `hasDerivAt_mieAmpA_kPart` and `deriv_im_mieAmpA_kPart`, and refute the unedited formula on
  smooth holomorphic components in `exists_counterexample_ampA_kPart_typo`.
* In the unnumbered intermediate display `ReconRefrac.tex:196` (`arXiv:1612.05834v1`), the middle
  term `(1 - 2n) J_{n - 1/2}(z)` omits a factor of `z` (`(1 - 2n) z J_{n - 1/2}(z)`), which
  cancels `z^2 ((2n - 1) / z) J_{n - 1/2}(z)` to yield the exact numbered identity Eq. (3.4)
  (`ReconRefrac.tex:204`), proved in `deriv_deriv_mieXi_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_1612_05834

open Complex Filter MeasureTheory Set
open scoped BigOperators Real Topology

/-! ### 1. Monodisperse Dirac Kernel Evaluation & Spectral Extinction -/

/-- Integrating the Mie extinction kernel `mieKernel qExt` against the monodisperse particle size
measure `(ENNReal.ofReal nPart) • Measure.dirac rM` evaluates directly to
`nPart * (π rM^2 qExt(rM))`. -/
theorem integral_mieKernel_monodisperse (qExt : ℝ → ℝ) {nPart : ℝ} (hn : 0 ≤ nPart) (rM : ℝ) :
    ∫ r, mieKernel qExt r ∂(ENNReal.ofReal nPart • Measure.dirac rM) =
      nPart * (Real.pi * rM ^ 2 * qExt rM) := by
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hn, mieKernel_apply,
    smul_eq_mul]

/-- Integrating the Mie extinction kernel `mieKernel qExt` over `(0, ∞)` against
`(ENNReal.ofReal nPart) • Measure.dirac rM` for `rM > 0` yields `nPart * (π rM^2 qExt(rM))`. -/
theorem setIntegral_mieKernel_monodisperse_Ioi (qExt : ℝ → ℝ) {nPart rM : ℝ}
    (hn : 0 ≤ nPart) (hrM : 0 < rM) :
    ∫ r in Set.Ioi (0 : ℝ), mieKernel qExt r ∂(ENNReal.ofReal nPart • Measure.dirac rM) =
      nPart * (Real.pi * rM ^ 2 * qExt rM) := by
  classical
  have hmem : rM ∈ Set.Ioi (0 : ℝ) := hrM
  rw [Measure.restrict_smul, restrict_dirac' measurableSet_Ioi]
  simp only [hmem, ↓reduceIte]
  exact integral_mieKernel_monodisperse qExt hn rM

/-- Two-path-length spectral extinction is strictly positive whenever `0 < iLong < iShort` and
`lShort < lLong`. -/
theorem spectralExtinction_pos {iLong iShort lLong lShort : ℝ}
    (hiLong : 0 < iLong) (hInt : iLong < iShort) (hLen : lShort < lLong) :
    0 < spectralExtinction iLong iShort lLong lShort := by
  rw [spectralExtinction_apply]
  exact div_pos (by linarith [Real.log_lt_log hiLong hInt]) (sub_pos.mpr hLen)

/-! ### 2. Incident Intensity Continuity, Half-Integer Sanity & Wiscombe Lower Bound -/

private lemma tendsto_one_add_sub_one_mul_exp_div_sq :
    Tendsto (fun u : ℝ ↦ (1 + (u - 1) * Real.exp u) / u ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
  have hnum : ∀ u : ℝ,
      HasDerivAt (fun t : ℝ ↦ 1 + (t - 1) * Real.exp t) (u * Real.exp u) u := fun u ↦
    ((((hasDerivAt_id' u).sub_const 1).mul (Real.hasDerivAt_exp u)).const_add 1).congr_deriv
      (by ring)
  have hden : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := fun u ↦
    ((hasDerivAt_id' u).pow 2).congr_deriv (by simp)
  refine deriv.lhopital_zero_nhdsNE
    (Filter.Eventually.of_forall fun u ↦ (hnum u).differentiableAt)
    (eventually_nhdsWithin_of_forall fun u (hu : u ≠ 0) ↦ by
      rw [(hden u).deriv]; exact mul_ne_zero two_ne_zero hu) ?_ ?_ ?_
  · have hc : Continuous (fun t : ℝ ↦ 1 + (t - 1) * Real.exp t) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · have hc : Continuous (fun t : ℝ ↦ t ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · have hc : Continuous (fun u : ℝ ↦ Real.exp u / 2) := by fun_prop
    have hlim : Tendsto (fun u : ℝ ↦ Real.exp u / 2) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    rw [(hnum u).deriv, (hden u).deriv]; field_simp [hu]

/-- As the imaginary part `kMed` of the surrounding-medium refractive index approaches `0`, the
absorbing-medium formula for `incidentIntensity` converges to the transparent-medium limit
`π r^2 (nMed / (2 c))`. -/
theorem tendsto_incidentIntensity_im_zero (c r : ℝ) {l : ℝ} (hl : l ≠ 0) (nMed : ℝ) :
    Tendsto (fun kMed : ℝ ↦ incidentIntensity c r l ((nMed : ℂ) + I * (kMed : ℂ)))
      (𝓝 0) (𝓝 (incidentIntensity c r l (nMed : ℂ))) := by
  have him0 : (nMed : ℂ).im = 0 := Complex.ofReal_im nMed
  have hre0 : (nMed : ℂ).re = nMed := Complex.ofReal_re nMed
  suffices ht : Tendsto (fun kMed : ℝ ↦ incidentIntensity c r l ((nMed : ℂ) + I * (kMed : ℂ)))
      (𝓝[≠] 0) (𝓝 (incidentIntensity c r l (nMed : ℂ))) by
    rw [Filter.tendsto_def]
    intro s hs
    filter_upwards [mem_nhdsWithin_iff_eventually.mp (ht hs)] with k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using mem_of_mem_nhds hs
    · exact hk hk0
  rcases eq_or_ne r 0 with rfl | hr
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : k ≠ 0)
    have him : ((nMed : ℂ) + I * (k : ℂ)).im = k := by simp
    rw [incidentIntensity_of_im_eq_zero _ _ _ him0,
      incidentIntensity_of_im_ne_zero _ _ _ (by simpa [him] using hk), him]; simp
  · have hscale : 4 * Real.pi * (r / l) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (div_ne_zero hr hl)
    have hu : Tendsto (fun k : ℝ ↦ 4 * Real.pi * k * (r / l)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun k : ℝ ↦ 4 * Real.pi * k * (r / l)) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with k (hk : k ≠ 0)
        change 4 * Real.pi * k * (r / l) ≠ 0
        rw [show 4 * Real.pi * k * (r / l) = (4 * Real.pi * (r / l)) * k by ring]
        exact mul_ne_zero hscale hk
    have hmul := (tendsto_one_add_sub_one_mul_exp_div_sq.comp hu).const_mul
      (2 * Real.pi * r ^ 2 * (nMed / (2 * c)))
    rw [incidentIntensity_of_im_eq_zero _ _ _ him0, hre0,
      show Real.pi * r ^ 2 * (nMed / (2 * c)) =
        2 * Real.pi * r ^ 2 * (nMed / (2 * c)) * (1 / 2 : ℝ) by ring]
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : k ≠ 0)
    have him : ((nMed : ℂ) + I * (k : ℂ)).im = k := by simp
    have hre : ((nMed : ℂ) + I * (k : ℂ)).re = nMed := by simp
    rw [incidentIntensity_of_im_ne_zero _ _ _ (by simpa [him] using hk), him, hre]
    dsimp only [Function.comp_apply]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hl, hk, hr]; ring

/-- For any nonzero wavelength `l`, `incidentIntensity` is continuous across all real values of
the medium extinction coefficient `kMed`, including `kMed = 0`. -/
theorem continuous_incidentIntensity_im (c r : ℝ) {l : ℝ} (hl : l ≠ 0) (nMed : ℝ) :
    Continuous (fun kMed : ℝ ↦ incidentIntensity c r l ((nMed : ℂ) + I * (kMed : ℂ))) := by
  rw [continuous_iff_continuousAt]
  intro k₀
  rcases eq_or_ne k₀ 0 with rfl | hk₀
  · simpa [ContinuousAt] using tendsto_incidentIntensity_im_zero c r hl nMed
  · have hform : ContinuousAt
        (fun k : ℝ ↦ l ^ 2 / (8 * Real.pi * k ^ 2) * (nMed / (2 * c)) *
          (1 + (4 * Real.pi * k * (r / l) - 1) * Real.exp (4 * Real.pi * k * (r / l)))) k₀ := by
      have hden : 8 * Real.pi * k₀ ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 2 hk₀)
      fun_prop (disch := assumption)
    refine hform.congr ?_
    filter_upwards [eventually_ne_nhds hk₀] with k hk
    have him : ((nMed : ℂ) + I * (k : ℂ)).im = k := by simp
    have hre : ((nMed : ℂ) + I * (k : ℂ)).re = nMed := by simp
    rw [incidentIntensity_of_im_ne_zero _ _ _ (by simpa [him] using hk), him, hre]

private lemma sqrt_pi_div_two_mul_sqrt_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.sqrt (Real.pi / 2) * Real.sqrt x * Real.sqrt (2 / (Real.pi * x)) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    show Real.pi / 2 * x * (2 / (Real.pi * x)) = 1 by field_simp [hpi.ne', hx.ne'],
    Real.sqrt_one]

private lemma ofReal_cpow_one_half {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx (1 / 2)]; norm_num

/-- At multipole order `n = 0` and positive real argument `x > 0`, `mieXi 0 x = sin x`. -/
theorem mieXi_zero_ofReal {x : ℝ} (hx : 0 < x) :
    mieXi 0 (x : ℂ) = Complex.sin (x : ℂ) := by
  rw [mieXi_apply, ofReal_cpow_one_half hx.le,
    show ((0 : ℕ) : ℂ) + 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Real.ofReal_besselJ_of_pos (1 / 2) hx, Real.besselJ_one_half hx, ← Complex.ofReal_sin,
    Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    sqrt_pi_div_two_mul_sqrt_mul_sqrt hx, Complex.ofReal_one, one_mul]

/-- At multipole order `n = 0` and positive real argument `x > 0`, `mieXi 0 x` agrees with
`x * sphericalBesselJ 0 x`. -/
theorem mieXi_zero_ofReal_eq_mul_sphericalBesselJ {x : ℝ} (hx : 0 < x) :
    mieXi 0 (x : ℂ) = (x : ℂ) * Complex.sphericalBesselJ 0 (x : ℂ) := by
  rw [mieXi_zero_ofReal hx, ← Complex.mul_sphericalBesselJ_zero_eq_sin]

/-- At multipole order `n = 0` and positive real argument `x > 0`, `miePsi 0 x = sin x - i cos x`.
-/
theorem miePsi_zero_ofReal {x : ℝ} (hx : 0 < x) :
    miePsi 0 (x : ℂ) = Complex.sin (x : ℂ) - I * Complex.cos (x : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hxi := mieXi_zero_ofReal hx
  rw [mieXi_apply] at hxi
  rw [miePsi_apply, hxi, ofReal_cpow_one_half hx.le,
    show ((0 : ℕ) : ℂ) + 1 / 2 = (1 / 2 : ℂ) by norm_num, Complex.besselY_one_half hx0,
    show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
    ← Real.ofReal_besselJ_of_pos (-1 / 2) hx, Real.besselJ_neg_one_half hx,
    Complex.ofReal_mul, Complex.ofReal_cos]
  have hsq : (Real.sqrt (Real.pi / 2) : ℂ) * (Real.sqrt x : ℂ) *
      (Real.sqrt (2 / (Real.pi * x)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, sqrt_pi_div_two_mul_sqrt_mul_sqrt hx,
      Complex.ofReal_one]
  linear_combination -I * Complex.cos (x : ℂ) * hsq

/-- At multipole order `n = 0` and positive real argument `x > 0`, `miePsi 0 x` agrees with
`x * sphericalHankel1 0 x`. -/
theorem miePsi_zero_ofReal_eq_mul_sphericalHankel1 {x : ℝ} (hx : 0 < x) :
    miePsi 0 (x : ℂ) = (x : ℂ) * Complex.sphericalHankel1 0 (x : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [miePsi_zero_ofReal hx, Complex.sphericalHankel1_zero_eq hx0, mul_comm I (x : ℂ),
    Complex.exp_mul_I]
  field_simp [hx0, Complex.I_ne_zero]
  linear_combination -Complex.cos (x : ℂ) * Complex.I_sq

/-- The maximal scaled size parameter in Wiscombe's heuristic truncation rule is nonnegative. -/
theorem wiscombeMaxParam_nonneg (r l : ℝ) (mMed mPart : ℂ) :
    0 ≤ wiscombeMaxParam r l mMed mPart := by
  rw [wiscombeMaxParam_apply]
  exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- Wiscombe's heuristic Mie truncation index is always at least `2`. -/
theorem wiscombeTruncationIndex_ge_two (r l : ℝ) (mMed mPart : ℂ) :
    2 ≤ wiscombeTruncationIndex r l mMed mPart := by
  rw [wiscombeTruncationIndex_apply]
  set M := wiscombeMaxParam r l mMed mPart
  have hM : 0 ≤ M := wiscombeMaxParam_nonneg r l mMed mPart
  have hrpow : 0 ≤ M ^ (1 / 3 : ℝ) := Real.rpow_nonneg hM _
  have h1 : (1 : ℝ) < M + (405 / 100 : ℝ) * M ^ (1 / 3 : ℝ) + 2 := by linarith
  exact Nat.lt_ceil.mpr (by simpa only [Nat.cast_one] using lt_of_lt_of_le h1 (le_abs_self _))

/-- For strictly positive particle radius `r > 0` and wavelength `l > 0`, Wiscombe's truncation
index is at least `3`. -/
theorem wiscombeTruncationIndex_ge_three {r l : ℝ} (hr : 0 < r) (hl : 0 < l)
    (mMed mPart : ℂ) :
    3 ≤ wiscombeTruncationIndex r l mMed mPart := by
  rw [wiscombeTruncationIndex_apply]
  set M := wiscombeMaxParam r l mMed mPart
  have hρ : 0 < sizeParameter r l := by rw [sizeParameter_apply]; positivity
  have hM : 0 < M := by
    rw [show M = wiscombeMaxParam r l mMed mPart from rfl, wiscombeMaxParam_apply]
    exact lt_of_lt_of_le (abs_pos.mpr hρ.ne') (le_max_left _ _)
  have hrpow : 0 ≤ M ^ (1 / 3 : ℝ) := Real.rpow_nonneg hM.le _
  have h2 : (2 : ℝ) < M + (405 / 100 : ℝ) * M ^ (1 / 3 : ℝ) + 2 := by linarith
  exact Nat.lt_ceil.mpr (by simpa only [Nat.cast_ofNat] using lt_of_lt_of_le h2 (le_abs_self _))

/-! ### 3. Bessel & Riccati–Bessel Derivative Recurrences -/

private lemma cpow_sub_one_eq_div (α : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (α - 1) = z ^ α / z := by
  have h1 : z ^ α = z ^ (α - 1) * z := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring, Complex.cpow_add _ _ hz, Complex.cpow_one]
  rw [h1, mul_div_cancel_right₀ _ hz]

private lemma hasDerivAt_besselJ_sub (α : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (besselJ α) (besselJ (α - 1) z - α / z * besselJ α z) z := by
  refine (Complex.hasDerivAt_besselJ α hz).congr_deriv ?_
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  field_simp [hz0]
  linear_combination Complex.two_mul_self_mul_besselJ α z

/-- Derivative recurrence `d/dz (z^α J_α(z)) = z^α J_{α - 1}(z)` on `Complex.slitPlane`. -/
theorem hasDerivAt_cpow_mul_besselJ (α : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ w ^ α * besselJ α w) (z ^ α * besselJ (α - 1) z) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hpow := ((hasDerivAt_id' z).cpow_const (c := α) hz).congr_deriv (mul_one _)
  refine (hpow.mul (hasDerivAt_besselJ_sub α hz)).congr_deriv ?_
  rw [cpow_sub_one_eq_div α hz0]; field_simp [hz0]; ring

/-- Holomorphic `deriv` form of `d/dz (z^α J_α(z)) = z^α J_{α - 1}(z)` on `Complex.slitPlane`. -/
theorem deriv_cpow_mul_besselJ (α : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (fun w : ℂ ↦ w ^ α * besselJ α w) z = z ^ α * besselJ (α - 1) z :=
  (hasDerivAt_cpow_mul_besselJ α hz).deriv

/-- Derivative recurrence `d/dz (z^α Y_α(z)) = z^α Y_{α - 1}(z)` on `Complex.slitPlane`. -/
theorem hasDerivAt_cpow_mul_besselY (α : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ w ^ α * besselY α w) (z ^ α * besselY (α - 1) z) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hpow := ((hasDerivAt_id' z).cpow_const (c := α) hz).congr_deriv (mul_one _)
  refine (hpow.mul (Complex.hasDerivAt_besselY_sub α hz)).congr_deriv ?_
  rw [cpow_sub_one_eq_div α hz0]; field_simp [hz0]; ring

/-- Holomorphic `deriv` form of `d/dz (z^α Y_α(z)) = z^α Y_{α - 1}(z)` on `Complex.slitPlane`. -/
theorem deriv_cpow_mul_besselY (α : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (fun w : ℂ ↦ w ^ α * besselY α w) z = z ^ α * besselY (α - 1) z :=
  (hasDerivAt_cpow_mul_besselY α hz).deriv

private lemma hasDerivAt_sqrt_mul_cylinder {f : ℂ → ℂ → ℂ} (n : ℕ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane)
    (hrec : HasDerivAt (fun w : ℂ ↦ w ^ ((n : ℂ) + 1 / 2) * f ((n : ℂ) + 1 / 2) w)
      (z ^ ((n : ℂ) + 1 / 2) * f (((n : ℂ) + 1 / 2) - 1) z) z) :
    HasDerivAt (fun w : ℂ ↦ w ^ (1 / 2 : ℂ) * f ((n : ℂ) + 1 / 2) w)
      (z ^ (1 / 2 : ℂ) *
        (f ((n : ℂ) - 1 / 2) z - (n : ℂ) / z * f ((n : ℂ) + 1 / 2) z)) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hpow := ((hasDerivAt_id' z).cpow_const (c := -(n : ℂ)) hz).congr_deriv (mul_one _)
  have hev : (fun w : ℂ ↦ w ^ (1 / 2 : ℂ) * f ((n : ℂ) + 1 / 2) w) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ w ^ (-(n : ℂ))) *
        fun w : ℂ ↦ w ^ ((n : ℂ) + 1 / 2) * f ((n : ℂ) + 1 / 2) w := by
    filter_upwards [eventually_ne_nhds hz0] with w hw
    dsimp only [Pi.mul_apply]
    rw [← mul_assoc, ← Complex.cpow_add _ _ hw,
      show -(n : ℂ) + ((n : ℂ) + 1 / 2) = (1 / 2 : ℂ) by ring]
  refine ((hpow.mul hrec).congr_of_eventuallyEq hev).congr_deriv ?_
  have h1 : z ^ (-(n : ℂ)) * z ^ ((n : ℂ) + 1 / 2) = z ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_add _ _ hz0, show -(n : ℂ) + ((n : ℂ) + 1 / 2) = (1 / 2 : ℂ) by ring]
  have h2 : z ^ (-(n : ℂ) - 1) * z ^ ((n : ℂ) + 1 / 2) = z ^ (1 / 2 : ℂ) / z := by
    rw [cpow_sub_one_eq_div (-(n : ℂ)) hz0, div_mul_eq_mul_div, h1]
  rw [show ((n : ℂ) + 1 / 2) - 1 = (n : ℂ) - 1 / 2 by ring]
  linear_combination -(n : ℂ) * f ((n : ℂ) + 1 / 2) z * h2 + f ((n : ℂ) - 1 / 2) z * h1

/-- First derivative of the Riccati–Bessel function `mieXi n` on `Complex.slitPlane` in terms of
`J_{n - 1/2}` and `J_{n + 1/2}`. -/
theorem hasDerivAt_mieXi (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (mieXi n)
      ((Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) *
        (besselJ ((n : ℂ) - 1 / 2) z - (n : ℂ) / z * besselJ ((n : ℂ) + 1 / 2) z)) z := by
  rw [mieXi_def]
  have h := (hasDerivAt_sqrt_mul_cylinder n hz
    (hasDerivAt_cpow_mul_besselJ ((n : ℂ) + 1 / 2) hz)).const_mul (Real.sqrt (Real.pi / 2) : ℂ)
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv
    (by ring)

/-- Formula for `deriv (mieXi n) z` on `Complex.slitPlane`. -/
theorem deriv_mieXi_eq (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (mieXi n) z =
      (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) *
        (besselJ ((n : ℂ) - 1 / 2) z - (n : ℂ) / z * besselJ ((n : ℂ) + 1 / 2) z) :=
  (hasDerivAt_mieXi n hz).deriv

/-- At multipole order `n = 0` and positive real argument `x > 0`, `deriv (mieXi 0) x = cos x`. -/
theorem deriv_mieXi_zero_ofReal {x : ℝ} (hx : 0 < x) :
    deriv (mieXi 0) (x : ℂ) = Complex.cos (x : ℂ) := by
  have hz : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  rw [deriv_mieXi_eq 0 hz, ofReal_cpow_one_half hx.le]
  simp only [Nat.cast_zero, zero_div, zero_mul, sub_zero]
  rw [show (0 : ℂ) - 1 / 2 = ((-1 / 2 : ℝ) : ℂ) by norm_num,
    ← Real.ofReal_besselJ_of_pos (-1 / 2) hx, Real.besselJ_neg_one_half hx,
    Complex.ofReal_mul, Complex.ofReal_cos, ← mul_assoc, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, sqrt_pi_div_two_mul_sqrt_mul_sqrt hx, Complex.ofReal_one, one_mul]

/-- At multipole order `n = 0` and positive real argument `x > 0`, `deriv (mieXi 0) x` agrees with
`Complex.riccatiBesselJ 0 x` (which equals `d/dz (z sphericalBesselJ 0 z)`). -/
theorem deriv_mieXi_zero_ofReal_eq_riccatiBesselJ {x : ℝ} (hx : 0 < x) :
    deriv (mieXi 0) (x : ℂ) = Complex.riccatiBesselJ 0 (x : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [deriv_mieXi_zero_ofReal hx, Complex.riccatiBesselJ_eq, Complex.sphericalBesselJ_zero_eq hx0,
    Complex.sphericalBesselJ_one_eq hx0]
  field_simp [hx0]; ring

/-- First derivative of the third-kind Riccati–Bessel function `miePsi n` on `Complex.slitPlane`
in terms of `J_{n ± 1/2}` and `Y_{n ± 1/2}`. -/
theorem hasDerivAt_miePsi (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (miePsi n)
      ((Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) *
          (besselJ ((n : ℂ) - 1 / 2) z - (n : ℂ) / z * besselJ ((n : ℂ) + 1 / 2) z) +
        (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) *
          (besselY ((n : ℂ) - 1 / 2) z - (n : ℂ) / z * besselY ((n : ℂ) + 1 / 2) z) * I) z := by
  rw [miePsi_def]
  have hJ := (hasDerivAt_sqrt_mul_cylinder n hz
    (hasDerivAt_cpow_mul_besselJ ((n : ℂ) + 1 / 2) hz)).const_mul (Real.sqrt (Real.pi / 2) : ℂ)
  have hY := (hasDerivAt_sqrt_mul_cylinder n hz
    (hasDerivAt_cpow_mul_besselY ((n : ℂ) + 1 / 2) hz)).const_mul
      (I * (Real.sqrt (Real.pi / 2) : ℂ))
  exact ((hJ.add hY).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.add_apply]; ring)).congr_deriv (by ring)

/-- Formula for `deriv (miePsi n) z` on `Complex.slitPlane`. -/
theorem deriv_miePsi_eq (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (miePsi n) z =
      (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) *
          (besselJ ((n : ℂ) - 1 / 2) z - (n : ℂ) / z * besselJ ((n : ℂ) + 1 / 2) z) +
        (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) *
          (besselY ((n : ℂ) - 1 / 2) z - (n : ℂ) / z * besselY ((n : ℂ) + 1 / 2) z) * I :=
  (hasDerivAt_miePsi n hz).deriv

/-- Second derivative of `mieXi n` on `Complex.slitPlane`, eliminating `J_{n - 3/2}` and
`J_{n - 1/2}` via the three-term Bessel recurrence so only `J_{n + 1/2}` remains. -/
theorem hasDerivAt_deriv_mieXi (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (deriv (mieXi n))
      ((Real.sqrt (Real.pi / 2) : ℂ) * (z ^ (1 / 2 : ℂ) / z ^ 2) *
        ((n : ℂ) * ((n : ℂ) + 1) - z ^ 2) * besselJ ((n : ℂ) + 1 / 2) z) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) ((1 / 2 : ℂ) * (z ^ (1 / 2 : ℂ) / z)) z :=
    ((hasDerivAt_id' z).cpow_const (c := (1 / 2 : ℂ)) hz).congr_deriv
      (by rw [cpow_sub_one_eq_div (1 / 2 : ℂ) hz0]; ring)
  have hinv : HasDerivAt (fun w : ℂ ↦ (n : ℂ) / w) (-(n : ℂ) / z ^ 2) z :=
    (((hasDerivAt_id' z).inv hz0).const_mul (n : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ div_eq_mul_inv (n : ℂ) w) |>.congr_deriv (by ring)
  have hprod := (hpow.mul ((hasDerivAt_besselJ_sub ((n : ℂ) - 1 / 2) hz).sub
    (hinv.mul (hasDerivAt_besselJ_sub ((n : ℂ) + 1 / 2) hz)))).const_mul
      (Real.sqrt (Real.pi / 2) : ℂ)
  have hev : deriv (mieXi n) =ᶠ[𝓝 z] fun w : ℂ ↦ (Real.sqrt (Real.pi / 2) : ℂ) *
      ((fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) *
        (besselJ ((n : ℂ) - 1 / 2) -
          (fun w : ℂ ↦ (n : ℂ) / w) * besselJ ((n : ℂ) + 1 / 2))) w := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    dsimp only [Pi.mul_apply, Pi.sub_apply]
    rw [deriv_mieXi_eq n hw, mul_assoc]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.sub_apply]
  have hord1 : ((n : ℂ) - 1 / 2) - 1 = (n : ℂ) - 3 / 2 := by ring
  have hord2 : ((n : ℂ) + 1 / 2) - 1 = (n : ℂ) - 1 / 2 := by ring
  have hord3 : ((n : ℂ) - 1 / 2) + 1 = (n : ℂ) + 1 / 2 := by ring
  have hrec := Complex.two_mul_self_mul_besselJ ((n : ℂ) - 1 / 2) z
  rw [hord1, hord3] at hrec
  rw [hord1, hord2]
  set jm3 := besselJ ((n : ℂ) - 3 / 2) z
  set jm1 := besselJ ((n : ℂ) - 1 / 2) z
  set jp1 := besselJ ((n : ℂ) + 1 / 2) z
  set sqz := z ^ (1 / 2 : ℂ)
  set cpi := (Real.sqrt (Real.pi / 2) : ℂ)
  have hjm3 : jm3 = 2 * ((n : ℂ) - 1 / 2) / z * jm1 - jp1 := by
    field_simp [hz0]; linear_combination -hrec
  rw [hjm3]; field_simp [hz0]; ring

/-- Formula for the second derivative `deriv (deriv (mieXi n)) z` on `Complex.slitPlane`. -/
theorem deriv_deriv_mieXi_eq (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (deriv (mieXi n)) z =
      (Real.sqrt (Real.pi / 2) : ℂ) * (z ^ (1 / 2 : ℂ) / z ^ 2) *
        ((n : ℂ) * ((n : ℂ) + 1) - z ^ 2) * besselJ ((n : ℂ) + 1 / 2) z :=
  (hasDerivAt_deriv_mieXi n hz).deriv

/-! ### 4. Cauchy–Riemann Relations & Mie Partial Derivatives -/

private lemma hasDerivAt_ofReal_add_I_mul (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) + I * (y : ℂ)) 1 x :=
  Complex.ofRealCLM.hasDerivAt.add_const (I * (y : ℂ))

private lemma hasDerivAt_add_I_mul_ofReal (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (x : ℂ) + I * (t : ℂ)) I y :=
  ((Complex.ofRealCLM.hasDerivAt.const_mul I).const_add (x : ℂ)).congr_deriv (mul_one _)

/-- Partial derivative along `x ↦ f (x + I * y)` equals `deriv f (x + I * y)` for
complex-differentiable `f`. -/
theorem hasDerivAt_re_line {f : ℂ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℂ f ((x : ℂ) + I * (y : ℂ))) :
    HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) + I * (y : ℂ)))
      (deriv f ((x : ℂ) + I * (y : ℂ))) x :=
  (hf.hasDerivAt.scomp x (hasDerivAt_ofReal_add_I_mul x y)).congr_deriv (one_smul _ _)

/-- Partial `deriv` formula `∂/∂x f(x + i y) = f'(x + i y)` for complex-differentiable `f`. -/
theorem deriv_re_line {f : ℂ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℂ f ((x : ℂ) + I * (y : ℂ))) :
    deriv (fun t : ℝ ↦ f ((t : ℂ) + I * (y : ℂ))) x = deriv f ((x : ℂ) + I * (y : ℂ)) :=
  (hasDerivAt_re_line hf).deriv

/-- Partial derivative along `y ↦ f (x + I * y)` equals `I * deriv f (x + I * y)` for
complex-differentiable `f`. -/
theorem hasDerivAt_im_line {f : ℂ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℂ f ((x : ℂ) + I * (y : ℂ))) :
    HasDerivAt (fun t : ℝ ↦ f ((x : ℂ) + I * (t : ℂ)))
      (I * deriv f ((x : ℂ) + I * (y : ℂ))) y :=
  (hf.hasDerivAt.scomp y (hasDerivAt_add_I_mul_ofReal x y)).congr_deriv (smul_eq_mul _ _)

/-- Partial `deriv` formula `∂/∂y f(x + i y) = i f'(x + i y)` for complex-differentiable `f`. -/
theorem deriv_im_line {f : ℂ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℂ f ((x : ℂ) + I * (y : ℂ))) :
    deriv (fun t : ℝ ↦ f ((x : ℂ) + I * (t : ℂ))) y =
      I * deriv f ((x : ℂ) + I * (y : ℂ)) :=
  (hasDerivAt_im_line hf).deriv

/-- Complex Cauchy–Riemann identity `-i ∂/∂y f(x + i y) = f'(x + i y)`. -/
theorem neg_I_mul_deriv_im_line {f : ℂ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℂ f ((x : ℂ) + I * (y : ℂ))) :
    -I * deriv (fun t : ℝ ↦ f ((x : ℂ) + I * (t : ℂ))) y =
      deriv f ((x : ℂ) + I * (y : ℂ)) := by
  rw [deriv_im_line hf, ← mul_assoc]; simp

private lemma hasDerivAt_re_comp {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ (g s).re) g'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg

private lemma hasDerivAt_im_comp {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ (g s).im) g'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg

/-- `deriv (fun s ↦ (g s).im) t = (deriv g t).im` for `ℝ`-differentiable `g : ℝ → ℂ`. -/
theorem deriv_im_comp {g : ℝ → ℂ} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    deriv (fun s : ℝ ↦ (g s).im) t = (deriv g t).im :=
  (hasDerivAt_im_comp hg.hasDerivAt).deriv

private lemma hasDerivAt_star_comp {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ star (g s)) (star g') t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hg

/-- `deriv (fun s ↦ star (g s)) t = star (deriv g t)` for `ℝ`-differentiable `g : ℝ → ℂ`. -/
theorem deriv_star_comp {g : ℝ → ℂ} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    deriv (fun s : ℝ ↦ star (g s)) t = star (deriv g t) :=
  (hasDerivAt_star_comp hg.hasDerivAt).deriv

/-- Componentwise Cauchy–Riemann partial derivatives `u_x = Re(f'(z))`, `u_y = -Im(f'(z))`,
`v_x = Im(f'(z))`, and `v_y = Re(f'(z))` for complex-differentiable `f`. -/
theorem deriv_re_im_cauchyRiemann {f : ℂ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℂ f ((x : ℂ) + I * (y : ℂ))) :
    let z := (x : ℂ) + I * (y : ℂ)
    deriv (fun t : ℝ ↦ (f ((t : ℂ) + I * (y : ℂ))).re) x = (deriv f z).re ∧
      deriv (fun t : ℝ ↦ (f ((x : ℂ) + I * (t : ℂ))).re) y = -(deriv f z).im ∧
      deriv (fun t : ℝ ↦ (f ((t : ℂ) + I * (y : ℂ))).im) x = (deriv f z).im ∧
      deriv (fun t : ℝ ↦ (f ((x : ℂ) + I * (t : ℂ))).im) y = (deriv f z).re :=
  ⟨(hasDerivAt_re_comp (hasDerivAt_re_line hf)).deriv,
    by simpa using (hasDerivAt_re_comp (hasDerivAt_im_line hf)).deriv,
    (hasDerivAt_im_comp (hasDerivAt_re_line hf)).deriv,
    by simpa using (hasDerivAt_im_comp (hasDerivAt_im_line hf)).deriv⟩

private lemma hasDerivAt_scaled_re_line {f : ℂ → ℂ} {ρ nPart kPart : ℝ}
    (hf : DifferentiableAt ℂ f ((ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)))) :
    HasDerivAt (fun t : ℝ ↦ f ((ρ : ℂ) * ((t : ℂ) + I * (kPart : ℂ))))
      ((ρ : ℂ) * deriv f ((ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)))) nPart := by
  have hlin := ((hasDerivAt_ofReal_add_I_mul nPart kPart).const_mul (ρ : ℂ)).congr_deriv
    (mul_one _)
  exact (hf.hasDerivAt.scomp nPart hlin).congr_deriv (smul_eq_mul _ _)

private lemma hasDerivAt_scaled_im_line {f : ℂ → ℂ} {ρ nPart kPart : ℝ}
    (hf : DifferentiableAt ℂ f ((ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)))) :
    HasDerivAt (fun t : ℝ ↦ f ((ρ : ℂ) * ((nPart : ℂ) + I * (t : ℂ))))
      ((ρ : ℂ) * (deriv f ((ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ))) * I)) kPart := by
  have hlin := (hasDerivAt_add_I_mul_ofReal nPart kPart).const_mul (ρ : ℂ)
  exact (hf.hasDerivAt.scomp kPart hlin).congr_deriv (by rw [smul_eq_mul]; ring)

/-- Partial derivatives of `Re(ξ_n(z_part))` and `Im(ξ_n(z_part))` with respect to `nPart` and
`kPart` for `z_part = ρ (nPart + i kPart) ∈ Complex.slitPlane`. -/
theorem deriv_re_im_mieXi_nPart_kPart (n : ℕ) {ρ nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane) :
    let zPart := (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ))
    deriv (fun s : ℝ ↦ (mieXi n ((ρ : ℂ) * ((s : ℂ) + I * (kPart : ℂ)))).re) nPart =
        ρ * (deriv (mieXi n) zPart).re ∧
      deriv (fun s : ℝ ↦ (mieXi n ((ρ : ℂ) * ((nPart : ℂ) + I * (s : ℂ)))).re) kPart =
        -ρ * (deriv (mieXi n) zPart).im ∧
      deriv (fun s : ℝ ↦ (mieXi n ((ρ : ℂ) * ((s : ℂ) + I * (kPart : ℂ)))).im) nPart =
        ρ * (deriv (mieXi n) zPart).im ∧
      deriv (fun s : ℝ ↦ (mieXi n ((ρ : ℂ) * ((nPart : ℂ) + I * (s : ℂ)))).im) kPart =
        ρ * (deriv (mieXi n) zPart).re := by
  have hf := (hasDerivAt_mieXi n hz).differentiableAt
  exact ⟨by simpa using (hasDerivAt_re_comp (hasDerivAt_scaled_re_line hf)).deriv,
    by simpa [neg_mul] using (hasDerivAt_re_comp (hasDerivAt_scaled_im_line hf)).deriv,
    by simpa using (hasDerivAt_im_comp (hasDerivAt_scaled_re_line hf)).deriv,
    by simpa using (hasDerivAt_im_comp (hasDerivAt_scaled_im_line hf)).deriv⟩

/-- Partial derivatives of `Re(ξ_n'(z_part))` and `Im(ξ_n'(z_part))` with respect to `nPart` and
`kPart` for `z_part = ρ (nPart + i kPart) ∈ Complex.slitPlane`. -/
theorem deriv_re_im_deriv_mieXi_nPart_kPart (n : ℕ) {ρ nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane) :
    let zPart := (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ))
    deriv (fun s : ℝ ↦ (deriv (mieXi n) ((ρ : ℂ) * ((s : ℂ) + I * (kPart : ℂ)))).re) nPart =
        ρ * (deriv (deriv (mieXi n)) zPart).re ∧
      deriv (fun s : ℝ ↦ (deriv (mieXi n) ((ρ : ℂ) * ((nPart : ℂ) + I * (s : ℂ)))).re) kPart =
        -ρ * (deriv (deriv (mieXi n)) zPart).im ∧
      deriv (fun s : ℝ ↦ (deriv (mieXi n) ((ρ : ℂ) * ((s : ℂ) + I * (kPart : ℂ)))).im) nPart =
        ρ * (deriv (deriv (mieXi n)) zPart).im ∧
      deriv (fun s : ℝ ↦ (deriv (mieXi n) ((ρ : ℂ) * ((nPart : ℂ) + I * (s : ℂ)))).im) kPart =
        ρ * (deriv (deriv (mieXi n)) zPart).re := by
  have hf := (hasDerivAt_deriv_mieXi n hz).differentiableAt
  exact ⟨by simpa using (hasDerivAt_re_comp (hasDerivAt_scaled_re_line hf)).deriv,
    by simpa [neg_mul] using (hasDerivAt_re_comp (hasDerivAt_scaled_im_line hf)).deriv,
    by simpa using (hasDerivAt_im_comp (hasDerivAt_scaled_re_line hf)).deriv,
    by simpa using (hasDerivAt_im_comp (hasDerivAt_scaled_im_line hf)).deriv⟩

/-! ### 5. Holomorphic & Partial Derivatives of Mie Coefficients and Squared Norms -/

private lemma hasDerivAt_mieXi_scale (n : ℕ) (ρ : ℝ) {mPart : ℂ}
    (hz : (ρ : ℂ) * mPart ∈ Complex.slitPlane) :
    HasDerivAt (fun m : ℂ ↦ mieXi n ((ρ : ℂ) * m))
      ((ρ : ℂ) * deriv (mieXi n) ((ρ : ℂ) * mPart)) mPart :=
  ((hasDerivAt_mieXi n hz).differentiableAt.hasDerivAt.comp mPart
    (((hasDerivAt_id' mPart).const_mul (ρ : ℂ)).congr_deriv (mul_one _))).congr_deriv
      (mul_comm _ _)

private lemma hasDerivAt_deriv_mieXi_scale (n : ℕ) (ρ : ℝ) {mPart : ℂ}
    (hz : (ρ : ℂ) * mPart ∈ Complex.slitPlane) :
    HasDerivAt (fun m : ℂ ↦ deriv (mieXi n) ((ρ : ℂ) * m))
      ((ρ : ℂ) * deriv (deriv (mieXi n)) ((ρ : ℂ) * mPart)) mPart :=
  ((hasDerivAt_deriv_mieXi n hz).differentiableAt.hasDerivAt.comp mPart
    (((hasDerivAt_id' mPart).const_mul (ρ : ℂ)).congr_deriv (mul_one _))).congr_deriv
      (mul_comm _ _)

/-- Complex derivative with respect to `mPart` of the numerator `mieNumA` of `mieA`. -/
theorem hasDerivAt_mieNumA (n : ℕ) (ρ : ℝ) (mMed : ℂ) {mPart : ℂ}
    (hz : (ρ : ℂ) * mPart ∈ Complex.slitPlane) :
    HasDerivAt (mieNumA n ρ mMed)
      (deriv (mieXi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart) +
        mPart * deriv (mieXi n) ((ρ : ℂ) * mMed) *
          ((ρ : ℂ) * deriv (mieXi n) ((ρ : ℂ) * mPart)) -
        mMed * mieXi n ((ρ : ℂ) * mMed) *
          ((ρ : ℂ) * deriv (deriv (mieXi n)) ((ρ : ℂ) * mPart))) mPart := by
  rw [mieNumA_def]
  have h1 := ((hasDerivAt_id' mPart).mul_const (deriv (mieXi n) ((ρ : ℂ) * mMed))).mul
    (hasDerivAt_mieXi_scale n ρ hz)
  have h2 := (hasDerivAt_deriv_mieXi_scale n ρ hz).const_mul (mMed * mieXi n ((ρ : ℂ) * mMed))
  exact (h1.sub h2).congr_deriv (by ring)

/-- Complex derivative with respect to `mPart` of the denominator `mieDenomAD` shared by `mieA`
and `mieD`. -/
theorem hasDerivAt_mieDenomAD (n : ℕ) (ρ : ℝ) (mMed : ℂ) {mPart : ℂ}
    (hz : (ρ : ℂ) * mPart ∈ Complex.slitPlane) :
    HasDerivAt (mieDenomAD n ρ mMed)
      (deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart) +
        mPart * deriv (miePsi n) ((ρ : ℂ) * mMed) *
          ((ρ : ℂ) * deriv (mieXi n) ((ρ : ℂ) * mPart)) -
        mMed * miePsi n ((ρ : ℂ) * mMed) *
          ((ρ : ℂ) * deriv (deriv (mieXi n)) ((ρ : ℂ) * mPart))) mPart := by
  rw [mieDenomAD_def]
  have h1 := ((hasDerivAt_id' mPart).mul_const (deriv (miePsi n) ((ρ : ℂ) * mMed))).mul
    (hasDerivAt_mieXi_scale n ρ hz)
  have h2 := (hasDerivAt_deriv_mieXi_scale n ρ hz).const_mul (mMed * miePsi n ((ρ : ℂ) * mMed))
  exact (h1.sub h2).congr_deriv (by ring)

/-- Complex derivative with respect to `mPart` of the denominator `mieDenomBC` shared by `mieB`
and `mieC`. -/
theorem hasDerivAt_mieDenomBC (n : ℕ) (ρ : ℝ) (mMed : ℂ) {mPart : ℂ}
    (hz : (ρ : ℂ) * mPart ∈ Complex.slitPlane) :
    HasDerivAt (mieDenomBC n ρ mMed)
      (miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart) +
        mPart * miePsi n ((ρ : ℂ) * mMed) *
          ((ρ : ℂ) * deriv (deriv (mieXi n)) ((ρ : ℂ) * mPart)) -
        mMed * deriv (miePsi n) ((ρ : ℂ) * mMed) *
          ((ρ : ℂ) * deriv (mieXi n) ((ρ : ℂ) * mPart))) mPart := by
  rw [mieDenomBC_def]
  have h1 := ((hasDerivAt_id' mPart).mul_const (miePsi n ((ρ : ℂ) * mMed))).mul
    (hasDerivAt_deriv_mieXi_scale n ρ hz)
  have h2 := (hasDerivAt_mieXi_scale n ρ hz).const_mul (mMed * deriv (miePsi n) ((ρ : ℂ) * mMed))
  exact (h1.sub h2).congr_deriv (by ring)

/-- Quotient-rule complex derivative with respect to `mPart` of `mieA`. -/
theorem hasDerivAt_mieA (n : ℕ) (ρ : ℝ) (mMed : ℂ) {mPart : ℂ}
    (hz : (ρ : ℂ) * mPart ∈ Complex.slitPlane) (hD : mieDenomAD n ρ mMed mPart ≠ 0) :
    HasDerivAt (mieA n ρ mMed)
      ((deriv (mieNumA n ρ mMed) mPart * mieDenomAD n ρ mMed mPart -
          mieNumA n ρ mMed mPart * deriv (mieDenomAD n ρ mMed) mPart) /
        (mieDenomAD n ρ mMed mPart) ^ 2) mPart := by
  rw [mieA_def]
  exact (hasDerivAt_mieNumA n ρ mMed hz).differentiableAt.hasDerivAt.div
    (hasDerivAt_mieDenomAD n ρ mMed hz).differentiableAt.hasDerivAt hD

/-- Complex differentiability of `mieA` in `mPart`. -/
theorem differentiableAt_mieA (n : ℕ) (ρ : ℝ) (mMed : ℂ) {mPart : ℂ}
    (hz : (ρ : ℂ) * mPart ∈ Complex.slitPlane) (hD : mieDenomAD n ρ mMed mPart ≠ 0) :
    DifferentiableAt ℂ (mieA n ρ mMed) mPart :=
  (hasDerivAt_mieA n ρ mMed hz hD).differentiableAt

/-- Complex differentiability of `mieB` in `mPart`. -/
theorem differentiableAt_mieB (n : ℕ) (ρ : ℝ) (mMed : ℂ) {mPart : ℂ}
    (hz : (ρ : ℂ) * mPart ∈ Complex.slitPlane) (hBC : mieDenomBC n ρ mMed mPart ≠ 0) :
    DifferentiableAt ℂ (mieB n ρ mMed) mPart := by
  rw [mieB_def]
  have h1 := (((hasDerivAt_id' mPart).mul_const (mieXi n ((ρ : ℂ) * mMed))).mul
    (hasDerivAt_deriv_mieXi_scale n ρ hz)).differentiableAt
  have h2 := ((hasDerivAt_mieXi_scale n ρ hz).const_mul
    (mMed * deriv (mieXi n) ((ρ : ℂ) * mMed))).differentiableAt
  exact (h1.sub h2).div (hasDerivAt_mieDenomBC n ρ mMed hz).differentiableAt hBC

/-- Complex differentiability of `mieC` in `mPart`. -/
theorem differentiableAt_mieC (n : ℕ) (ρ : ℝ) (mMed : ℂ) {mPart : ℂ}
    (hz : (ρ : ℂ) * mPart ∈ Complex.slitPlane) (hBC : mieDenomBC n ρ mMed mPart ≠ 0) :
    DifferentiableAt ℂ (mieC n ρ mMed) mPart := by
  rw [mieC_def]
  have hnum : DifferentiableAt ℂ (fun m : ℂ ↦
      m * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mMed) -
        m * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mMed)) mPart := by fun_prop
  exact hnum.div (hasDerivAt_mieDenomBC n ρ mMed hz).differentiableAt hBC

/-- Complex differentiability of `mieD` in `mPart`. -/
theorem differentiableAt_mieD (n : ℕ) (ρ : ℝ) (mMed : ℂ) {mPart : ℂ}
    (hz : (ρ : ℂ) * mPart ∈ Complex.slitPlane) (hAD : mieDenomAD n ρ mMed mPart ≠ 0) :
    DifferentiableAt ℂ (mieD n ρ mMed) mPart := by
  rw [mieD_def]
  have hnum : DifferentiableAt ℂ (fun m : ℂ ↦
      m * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mMed) -
        m * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mMed)) mPart := by fun_prop
  exact hnum.div (hasDerivAt_mieDenomAD n ρ mMed hz).differentiableAt hAD

private lemma ofReal_norm_sq_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]

private lemma hasDerivAt_ofReal_norm_sq {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ ((‖g s‖ ^ 2 : ℝ) : ℂ)) (g' * star (g t) + g t * star g') t :=
  (hg.mul (hasDerivAt_star_comp hg)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ofReal_norm_sq_eq_mul_star (g s))

private lemma hasDerivAt_norm_sq {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ ‖g s‖ ^ 2) (2 * (g' * star (g t)).re) t :=
  ((hasDerivAt_re_comp (hasDerivAt_ofReal_norm_sq hg)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (Complex.ofReal_re _).symm)).congr_deriv
      (by simp; ring)

private lemma hasDerivAt_ofReal_comp {h : ℝ → ℝ} {t : ℝ} (hh : DifferentiableAt ℝ h t) :
    HasDerivAt (fun s : ℝ ↦ (h s : ℂ)) ((deriv h t : ℝ) : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hh.hasDerivAt

/-- Partial derivatives of `mieA` and `‖mieA‖^2` with respect to `nPart`. -/
theorem deriv_norm_sq_mieA_nPart (n : ℕ) (ρ : ℝ) (mMed : ℂ) {nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane)
    (hD : mieDenomAD n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0) :
    let mPart := (nPart : ℂ) + I * (kPart : ℂ)
    let g := fun s : ℝ ↦ mieA n ρ mMed ((s : ℂ) + I * (kPart : ℂ))
    deriv g nPart = deriv (mieA n ρ mMed) mPart ∧
      ((deriv (fun s : ℝ ↦ ‖g s‖ ^ 2) nPart : ℝ) : ℂ) =
        deriv g nPart * star (g nPart) + g nPart * deriv (fun s : ℝ ↦ star (g s)) nPart ∧
      deriv (fun s : ℝ ↦ ‖g s‖ ^ 2) nPart =
        2 * (deriv (mieA n ρ mMed) mPart * star (mieA n ρ mMed mPart)).re := by
  have hg := hasDerivAt_re_line (differentiableAt_mieA n ρ mMed hz hD)
  refine ⟨hg.deriv, ?_, (hasDerivAt_norm_sq hg).deriv⟩
  have h1 := (hasDerivAt_ofReal_comp (hasDerivAt_norm_sq hg).differentiableAt).unique
    (hasDerivAt_ofReal_norm_sq hg)
  rw [h1, hg.deriv, deriv_star_comp hg.differentiableAt, hg.deriv]

/-- Partial derivatives of `mieA` and `‖mieA‖^2` with respect to `kPart`. -/
theorem deriv_norm_sq_mieA_kPart (n : ℕ) (ρ : ℝ) (mMed : ℂ) {nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane)
    (hD : mieDenomAD n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0) :
    let mPart := (nPart : ℂ) + I * (kPart : ℂ)
    let g := fun s : ℝ ↦ mieA n ρ mMed ((nPart : ℂ) + I * (s : ℂ))
    deriv g kPart = deriv (mieA n ρ mMed) mPart * I ∧
      ((deriv (fun s : ℝ ↦ ‖g s‖ ^ 2) kPart : ℝ) : ℂ) =
        deriv g kPart * star (g kPart) + g kPart * deriv (fun s : ℝ ↦ star (g s)) kPart ∧
      deriv (fun s : ℝ ↦ ‖g s‖ ^ 2) kPart =
        2 * ((deriv (mieA n ρ mMed) mPart * I) * star (mieA n ρ mMed mPart)).re := by
  have hg := (hasDerivAt_im_line (differentiableAt_mieA n ρ mMed hz hD)).congr_deriv
    (mul_comm I _)
  refine ⟨hg.deriv, ?_, (hasDerivAt_norm_sq hg).deriv⟩
  have h1 := (hasDerivAt_ofReal_comp (hasDerivAt_norm_sq hg).differentiableAt).unique
    (hasDerivAt_ofReal_norm_sq hg)
  rw [h1, hg.deriv, deriv_star_comp hg.differentiableAt, hg.deriv]

/-! ### 6. Partial Derivatives of `mieU1`, `mieU2`, `mieAmpA`, `mieAmpB` & Discrepancy Witness -/

/-- First internal-field factor `U_1 = ξ_n(ρ m_part) conj(ξ_n'(ρ m_part)) / m_part`. -/
def mieU1 (n : ℕ) (ρ : ℝ) (mPart : ℂ) : ℂ :=
  mieXi n ((ρ : ℂ) * mPart) * star (deriv (mieXi n) ((ρ : ℂ) * mPart)) / mPart

theorem mieU1_def (n : ℕ) (ρ : ℝ) :
    mieU1 n ρ = fun mPart ↦
      mieXi n ((ρ : ℂ) * mPart) * star (deriv (mieXi n) ((ρ : ℂ) * mPart)) / mPart := by rfl

@[simp, grind =]
theorem mieU1_apply (n : ℕ) (ρ : ℝ) (mPart : ℂ) :
    mieU1 n ρ mPart =
      mieXi n ((ρ : ℂ) * mPart) * star (deriv (mieXi n) ((ρ : ℂ) * mPart)) / mPart := by rfl

/-- Second internal-field factor `U_2 = ξ_n'(ρ m_part) conj(ξ_n(ρ m_part)) / m_part`. -/
def mieU2 (n : ℕ) (ρ : ℝ) (mPart : ℂ) : ℂ :=
  deriv (mieXi n) ((ρ : ℂ) * mPart) * star (mieXi n ((ρ : ℂ) * mPart)) / mPart

theorem mieU2_def (n : ℕ) (ρ : ℝ) :
    mieU2 n ρ = fun mPart ↦
      deriv (mieXi n) ((ρ : ℂ) * mPart) * star (mieXi n ((ρ : ℂ) * mPart)) / mPart := by rfl

@[simp, grind =]
theorem mieU2_apply (n : ℕ) (ρ : ℝ) (mPart : ℂ) :
    mieU2 n ρ mPart =
      deriv (mieXi n) ((ρ : ℂ) * mPart) * star (mieXi n ((ρ : ℂ) * mPart)) / mPart := by rfl

/-- Decomposition of `mieAmpA` in terms of `mieU1` and `mieU2`. -/
theorem mieAmpA_eq_mieU1_mieU2 (n : ℕ) (l ρ : ℝ) (mMed mPart : ℂ) :
    mieAmpA n l ρ mMed mPart =
      (l : ℂ) / (2 * Real.pi) *
        (((‖mieC n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * mieU1 n ρ mPart -
          ((‖mieD n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * mieU2 n ρ mPart) := by
  rw [mieAmpA_apply, mieU1_apply, mieU2_apply]
  rcases eq_or_ne mPart 0 with rfl | hm
  · simp
  · have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hm, hpi]

private lemma hasDerivAt_quot_conj_re {f g : ℂ → ℂ} {ρ nPart kPart : ℝ}
    (hf : DifferentiableAt ℂ f ((ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ))))
    (hg : DifferentiableAt ℂ g ((ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ))))
    (hm : (nPart : ℂ) + I * (kPart : ℂ) ≠ 0) :
    let mPart := (nPart : ℂ) + I * (kPart : ℂ)
    let zPart := (ρ : ℂ) * mPart
    HasDerivAt (fun s : ℝ ↦
        f ((ρ : ℂ) * ((s : ℂ) + I * (kPart : ℂ))) *
          star (g ((ρ : ℂ) * ((s : ℂ) + I * (kPart : ℂ)))) / ((s : ℂ) + I * (kPart : ℂ)))
      (1 / mPart ^ 2 *
        (((ρ : ℂ) * deriv f zPart * star (g zPart) +
            f zPart * (ρ : ℂ) * star (deriv g zPart)) * mPart -
          f zPart * star (g zPart))) nPart := by
  have hdiv := ((hasDerivAt_scaled_re_line hf).mul
    (hasDerivAt_star_comp (hasDerivAt_scaled_re_line hg))).div
      (hasDerivAt_ofReal_add_I_mul nPart kPart) hm
  refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring

private lemma hasDerivAt_quot_conj_im {f g : ℂ → ℂ} {ρ nPart kPart : ℝ}
    (hf : DifferentiableAt ℂ f ((ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ))))
    (hg : DifferentiableAt ℂ g ((ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ))))
    (hm : (nPart : ℂ) + I * (kPart : ℂ) ≠ 0) :
    let mPart := (nPart : ℂ) + I * (kPart : ℂ)
    let zPart := (ρ : ℂ) * mPart
    HasDerivAt (fun s : ℝ ↦
        f ((ρ : ℂ) * ((nPart : ℂ) + I * (s : ℂ))) *
          star (g ((ρ : ℂ) * ((nPart : ℂ) + I * (s : ℂ)))) / ((nPart : ℂ) + I * (s : ℂ)))
      (1 / mPart ^ 2 *
        (((ρ : ℂ) * (deriv f zPart * I) * star (g zPart) +
            f zPart * (ρ : ℂ) * star (deriv g zPart * I)) * mPart -
          f zPart * star (g zPart) * I)) kPart := by
  have hdiv := ((hasDerivAt_scaled_im_line hf).mul
    (hasDerivAt_star_comp (hasDerivAt_scaled_im_line hg))).div
      (hasDerivAt_add_I_mul_ofReal nPart kPart) hm
  refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  have hstar : star ((ρ : ℂ) *
      (deriv g ((ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ))) * I)) =
      (ρ : ℂ) * star (deriv g ((ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ))) * I) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [hstar]; ring

/-- Partial derivative of `mieU1` with respect to `nPart`. -/
theorem deriv_mieU1_nPart (n : ℕ) {ρ nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane) :
    let mPart := (nPart : ℂ) + I * (kPart : ℂ)
    let zPart := (ρ : ℂ) * mPart
    deriv (fun s : ℝ ↦ mieU1 n ρ ((s : ℂ) + I * (kPart : ℂ))) nPart =
      1 / mPart ^ 2 *
        (((ρ : ℂ) * deriv (mieXi n) zPart * star (deriv (mieXi n) zPart) +
            mieXi n zPart * (ρ : ℂ) * star (deriv (deriv (mieXi n)) zPart)) * mPart -
          mieXi n zPart * star (deriv (mieXi n) zPart)) :=
  ((hasDerivAt_quot_conj_re (hasDerivAt_mieXi n hz).differentiableAt
    (hasDerivAt_deriv_mieXi n hz).differentiableAt
    (right_ne_zero_of_mul (Complex.slitPlane_ne_zero hz))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mieU1_apply n ρ _)).deriv

/-- Partial derivative of `mieU2` with respect to `nPart`. -/
theorem deriv_mieU2_nPart (n : ℕ) {ρ nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane) :
    let mPart := (nPart : ℂ) + I * (kPart : ℂ)
    let zPart := (ρ : ℂ) * mPart
    deriv (fun s : ℝ ↦ mieU2 n ρ ((s : ℂ) + I * (kPart : ℂ))) nPart =
      1 / mPart ^ 2 *
        (((ρ : ℂ) * deriv (deriv (mieXi n)) zPart * star (mieXi n zPart) +
            deriv (mieXi n) zPart * (ρ : ℂ) * star (deriv (mieXi n) zPart)) * mPart -
          deriv (mieXi n) zPart * star (mieXi n zPart)) :=
  ((hasDerivAt_quot_conj_re (hasDerivAt_deriv_mieXi n hz).differentiableAt
    (hasDerivAt_mieXi n hz).differentiableAt
    (right_ne_zero_of_mul (Complex.slitPlane_ne_zero hz))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mieU2_apply n ρ _)).deriv

/-- Partial derivative of `mieU1` with respect to `kPart`. -/
theorem deriv_mieU1_kPart (n : ℕ) {ρ nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane) :
    let mPart := (nPart : ℂ) + I * (kPart : ℂ)
    let zPart := (ρ : ℂ) * mPart
    deriv (fun s : ℝ ↦ mieU1 n ρ ((nPart : ℂ) + I * (s : ℂ))) kPart =
      1 / mPart ^ 2 *
        (((ρ : ℂ) * (deriv (mieXi n) zPart * I) * star (deriv (mieXi n) zPart) +
            mieXi n zPart * (ρ : ℂ) * star (deriv (deriv (mieXi n)) zPart * I)) * mPart -
          mieXi n zPart * star (deriv (mieXi n) zPart) * I) :=
  ((hasDerivAt_quot_conj_im (hasDerivAt_mieXi n hz).differentiableAt
    (hasDerivAt_deriv_mieXi n hz).differentiableAt
    (right_ne_zero_of_mul (Complex.slitPlane_ne_zero hz))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mieU1_apply n ρ _)).deriv

/-- Partial derivative of `mieU2` with respect to `kPart`. -/
theorem deriv_mieU2_kPart (n : ℕ) {ρ nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane) :
    let mPart := (nPart : ℂ) + I * (kPart : ℂ)
    let zPart := (ρ : ℂ) * mPart
    deriv (fun s : ℝ ↦ mieU2 n ρ ((nPart : ℂ) + I * (s : ℂ))) kPart =
      1 / mPart ^ 2 *
        (((ρ : ℂ) * (deriv (deriv (mieXi n)) zPart * I) * star (mieXi n zPart) +
            deriv (mieXi n) zPart * (ρ : ℂ) * star (deriv (mieXi n) zPart * I)) * mPart -
          deriv (mieXi n) zPart * star (mieXi n zPart) * I) :=
  ((hasDerivAt_quot_conj_im (hasDerivAt_deriv_mieXi n hz).differentiableAt
    (hasDerivAt_mieXi n hz).differentiableAt
    (right_ne_zero_of_mul (Complex.slitPlane_ne_zero hz))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mieU2_apply n ρ _)).deriv

private lemma hasDerivAt_amp_linear_comb (l : ℝ) {c d u₁ u₂ : ℝ → ℂ} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hd : DifferentiableAt ℝ d t)
    (hu₁ : DifferentiableAt ℝ u₁ t) (hu₂ : DifferentiableAt ℝ u₂ t) :
    HasDerivAt (fun s : ℝ ↦ (l : ℂ) / (2 * Real.pi) *
        (((‖c s‖ ^ 2 : ℝ) : ℂ) * u₁ s - ((‖d s‖ ^ 2 : ℝ) : ℂ) * u₂ s))
      ((l : ℂ) / (2 * Real.pi) *
        (((deriv (fun s : ℝ ↦ ‖c s‖ ^ 2) t : ℝ) : ℂ) * u₁ t +
          ((‖c t‖ ^ 2 : ℝ) : ℂ) * deriv u₁ t -
          ((deriv (fun s : ℝ ↦ ‖d s‖ ^ 2) t : ℝ) : ℂ) * u₂ t -
          ((‖d t‖ ^ 2 : ℝ) : ℂ) * deriv u₂ t)) t := by
  have hcn := hasDerivAt_ofReal_comp (hasDerivAt_norm_sq hc.hasDerivAt).differentiableAt
  have hdn := hasDerivAt_ofReal_comp (hasDerivAt_norm_sq hd.hasDerivAt).differentiableAt
  have hcomb := ((hcn.mul hu₁.hasDerivAt).sub (hdn.mul hu₂.hasDerivAt)).const_mul
    ((l : ℂ) / (2 * Real.pi))
  exact (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by ring)

/-- Product-rule partial derivative of `mieAmpA` with respect to `nPart`. -/
theorem hasDerivAt_mieAmpA_nPart (n : ℕ) (l ρ : ℝ) (mMed : ℂ) {nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane)
    (hBC : mieDenomBC n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0)
    (hAD : mieDenomAD n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0) :
    let mPart := (nPart : ℂ) + I * (kPart : ℂ)
    HasDerivAt (fun s : ℝ ↦ mieAmpA n l ρ mMed ((s : ℂ) + I * (kPart : ℂ)))
      ((l : ℂ) / (2 * Real.pi) *
        (((deriv (fun s : ℝ ↦ ‖mieC n ρ mMed ((s : ℂ) + I * (kPart : ℂ))‖ ^ 2) nPart : ℝ) : ℂ) *
            mieU1 n ρ mPart +
          ((‖mieC n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) *
            deriv (fun s : ℝ ↦ mieU1 n ρ ((s : ℂ) + I * (kPart : ℂ))) nPart -
          ((deriv (fun s : ℝ ↦ ‖mieD n ρ mMed ((s : ℂ) + I * (kPart : ℂ))‖ ^ 2) nPart : ℝ) : ℂ) *
            mieU2 n ρ mPart -
          ((‖mieD n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) *
            deriv (fun s : ℝ ↦ mieU2 n ρ ((s : ℂ) + I * (kPart : ℂ))) nPart)) nPart := by
  have hm := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hz)
  have hu1 := ((hasDerivAt_quot_conj_re (hasDerivAt_mieXi n hz).differentiableAt
    (hasDerivAt_deriv_mieXi n hz).differentiableAt hm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mieU1_apply n ρ _)).differentiableAt
  have hu2 := ((hasDerivAt_quot_conj_re (hasDerivAt_deriv_mieXi n hz).differentiableAt
    (hasDerivAt_mieXi n hz).differentiableAt hm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mieU2_apply n ρ _)).differentiableAt
  exact (hasDerivAt_amp_linear_comb l
    (hasDerivAt_re_line (differentiableAt_mieC n ρ mMed hz hBC)).differentiableAt
    (hasDerivAt_re_line (differentiableAt_mieD n ρ mMed hz hAD)).differentiableAt
    hu1 hu2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mieAmpA_eq_mieU1_mieU2 n l ρ mMed _)

/-- Partial derivative of `Im(mieAmpA)` with respect to `nPart`. -/
theorem deriv_im_mieAmpA_nPart (n : ℕ) (l ρ : ℝ) (mMed : ℂ) {nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane)
    (hBC : mieDenomBC n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0)
    (hAD : mieDenomAD n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0) :
    deriv (fun s : ℝ ↦ (mieAmpA n l ρ mMed ((s : ℂ) + I * (kPart : ℂ))).im) nPart =
      (deriv (fun s : ℝ ↦ mieAmpA n l ρ mMed ((s : ℂ) + I * (kPart : ℂ))) nPart).im :=
  deriv_im_comp (hasDerivAt_mieAmpA_nPart n l ρ mMed hz hBC hAD).differentiableAt

/-- Product-rule partial derivative of `mieAmpA` with respect to `kPart` (with the true
product-rule term `∂/∂kPart (‖mieD‖^2) * mieU2`). -/
theorem hasDerivAt_mieAmpA_kPart (n : ℕ) (l ρ : ℝ) (mMed : ℂ) {nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane)
    (hBC : mieDenomBC n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0)
    (hAD : mieDenomAD n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0) :
    let mPart := (nPart : ℂ) + I * (kPart : ℂ)
    HasDerivAt (fun s : ℝ ↦ mieAmpA n l ρ mMed ((nPart : ℂ) + I * (s : ℂ)))
      ((l : ℂ) / (2 * Real.pi) *
        (((deriv (fun s : ℝ ↦ ‖mieC n ρ mMed ((nPart : ℂ) + I * (s : ℂ))‖ ^ 2) kPart : ℝ) : ℂ) *
            mieU1 n ρ mPart +
          ((‖mieC n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) *
            deriv (fun s : ℝ ↦ mieU1 n ρ ((nPart : ℂ) + I * (s : ℂ))) kPart -
          ((deriv (fun s : ℝ ↦ ‖mieD n ρ mMed ((nPart : ℂ) + I * (s : ℂ))‖ ^ 2) kPart : ℝ) : ℂ) *
            mieU2 n ρ mPart -
          ((‖mieD n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) *
            deriv (fun s : ℝ ↦ mieU2 n ρ ((nPart : ℂ) + I * (s : ℂ))) kPart)) kPart := by
  have hm := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hz)
  have hu1 := ((hasDerivAt_quot_conj_im (hasDerivAt_mieXi n hz).differentiableAt
    (hasDerivAt_deriv_mieXi n hz).differentiableAt hm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mieU1_apply n ρ _)).differentiableAt
  have hu2 := ((hasDerivAt_quot_conj_im (hasDerivAt_deriv_mieXi n hz).differentiableAt
    (hasDerivAt_mieXi n hz).differentiableAt hm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mieU2_apply n ρ _)).differentiableAt
  exact (hasDerivAt_amp_linear_comb l
    (hasDerivAt_im_line (differentiableAt_mieC n ρ mMed hz hBC)).differentiableAt
    (hasDerivAt_im_line (differentiableAt_mieD n ρ mMed hz hAD)).differentiableAt
    hu1 hu2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mieAmpA_eq_mieU1_mieU2 n l ρ mMed _)

/-- Partial derivative of `Im(mieAmpA)` with respect to `kPart`. -/
theorem deriv_im_mieAmpA_kPart (n : ℕ) (l ρ : ℝ) (mMed : ℂ) {nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane)
    (hBC : mieDenomBC n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0)
    (hAD : mieDenomAD n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0) :
    deriv (fun s : ℝ ↦ (mieAmpA n l ρ mMed ((nPart : ℂ) + I * (s : ℂ))).im) kPart =
      (deriv (fun s : ℝ ↦ mieAmpA n l ρ mMed ((nPart : ℂ) + I * (s : ℂ))) kPart).im :=
  deriv_im_comp (hasDerivAt_mieAmpA_kPart n l ρ mMed hz hBC hAD).differentiableAt

private lemma mieAmpB_eq_split (n : ℕ) (l ρ : ℝ) (mMed mPart : ℂ) :
    mieAmpB n l ρ mMed mPart =
      (l : ℂ) / (2 * Real.pi) *
        (((‖mieA n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) *
            (deriv (miePsi n) ((ρ : ℂ) * mMed) * star (miePsi n ((ρ : ℂ) * mMed)) / mMed) -
          ((‖mieB n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) *
            (miePsi n ((ρ : ℂ) * mMed) * star (deriv (miePsi n) ((ρ : ℂ) * mMed)) / mMed)) := by
  rw [mieAmpB_apply]
  rcases eq_or_ne mMed 0 with rfl | hm
  · simp
  · have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hm, hpi]

/-- Partial derivative of `mieAmpB` with respect to `nPart`. -/
theorem hasDerivAt_mieAmpB_nPart (n : ℕ) (l ρ : ℝ) (mMed : ℂ) {nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane)
    (hAD : mieDenomAD n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0)
    (hBC : mieDenomBC n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0) :
    let zMed := (ρ : ℂ) * mMed
    HasDerivAt (fun s : ℝ ↦ mieAmpB n l ρ mMed ((s : ℂ) + I * (kPart : ℂ)))
      ((l : ℂ) / (2 * Real.pi) *
        (((deriv (fun s : ℝ ↦ ‖mieA n ρ mMed ((s : ℂ) + I * (kPart : ℂ))‖ ^ 2) nPart : ℝ) : ℂ) *
            (deriv (miePsi n) zMed * star (miePsi n zMed) / mMed) -
          ((deriv (fun s : ℝ ↦ ‖mieB n ρ mMed ((s : ℂ) + I * (kPart : ℂ))‖ ^ 2) nPart : ℝ) : ℂ) *
            (miePsi n zMed * star (deriv (miePsi n) zMed) / mMed))) nPart :=
  ((hasDerivAt_amp_linear_comb l
    (hasDerivAt_re_line (differentiableAt_mieA n ρ mMed hz hAD)).differentiableAt
    (hasDerivAt_re_line (differentiableAt_mieB n ρ mMed hz hBC)).differentiableAt
    (differentiableAt_const _) (differentiableAt_const _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mieAmpB_eq_split n l ρ mMed _)).congr_deriv (by simp)

/-- Partial derivative of `Im(mieAmpB)` with respect to `nPart`. -/
theorem deriv_im_mieAmpB_nPart (n : ℕ) (l ρ : ℝ) (mMed : ℂ) {nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane)
    (hAD : mieDenomAD n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0)
    (hBC : mieDenomBC n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0) :
    deriv (fun s : ℝ ↦ (mieAmpB n l ρ mMed ((s : ℂ) + I * (kPart : ℂ))).im) nPart =
      (deriv (fun s : ℝ ↦ mieAmpB n l ρ mMed ((s : ℂ) + I * (kPart : ℂ))) nPart).im :=
  deriv_im_comp (hasDerivAt_mieAmpB_nPart n l ρ mMed hz hAD hBC).differentiableAt

/-- Partial derivative of `mieAmpB` with respect to `kPart`. -/
theorem hasDerivAt_mieAmpB_kPart (n : ℕ) (l ρ : ℝ) (mMed : ℂ) {nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane)
    (hAD : mieDenomAD n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0)
    (hBC : mieDenomBC n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0) :
    let zMed := (ρ : ℂ) * mMed
    HasDerivAt (fun s : ℝ ↦ mieAmpB n l ρ mMed ((nPart : ℂ) + I * (s : ℂ)))
      ((l : ℂ) / (2 * Real.pi) *
        (((deriv (fun s : ℝ ↦ ‖mieA n ρ mMed ((nPart : ℂ) + I * (s : ℂ))‖ ^ 2) kPart : ℝ) : ℂ) *
            (deriv (miePsi n) zMed * star (miePsi n zMed) / mMed) -
          ((deriv (fun s : ℝ ↦ ‖mieB n ρ mMed ((nPart : ℂ) + I * (s : ℂ))‖ ^ 2) kPart : ℝ) : ℂ) *
            (miePsi n zMed * star (deriv (miePsi n) zMed) / mMed))) kPart :=
  ((hasDerivAt_amp_linear_comb l
    (hasDerivAt_im_line (differentiableAt_mieA n ρ mMed hz hAD)).differentiableAt
    (hasDerivAt_im_line (differentiableAt_mieB n ρ mMed hz hBC)).differentiableAt
    (differentiableAt_const _) (differentiableAt_const _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ mieAmpB_eq_split n l ρ mMed _)).congr_deriv (by simp)

/-- Partial derivative of `Im(mieAmpB)` with respect to `kPart`. -/
theorem deriv_im_mieAmpB_kPart (n : ℕ) (l ρ : ℝ) (mMed : ℂ) {nPart kPart : ℝ}
    (hz : (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane)
    (hAD : mieDenomAD n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0)
    (hBC : mieDenomBC n ρ mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0) :
    deriv (fun s : ℝ ↦ (mieAmpB n l ρ mMed ((nPart : ℂ) + I * (s : ℂ))).im) kPart =
      (deriv (fun s : ℝ ↦ mieAmpB n l ρ mMed ((nPart : ℂ) + I * (s : ℂ))) kPart).im :=
  deriv_im_comp (hasDerivAt_mieAmpB_kPart n l ρ mMed hz hAD hBC).differentiableAt

/-- Partial derivative of the truncated Mie extinction efficiency `mieExtinctionTrunc` with
respect to `nPart`. -/
theorem deriv_mieExtinctionTrunc_nPart (nTr : ℕ) (c r l : ℝ) (mMed : ℂ) {nPart kPart : ℝ}
    (hz : (sizeParameter r l : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane)
    (hAD : ∀ n ∈ Finset.Icc 1 nTr,
      mieDenomAD n (sizeParameter r l) mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0)
    (hBC : ∀ n ∈ Finset.Icc 1 nTr,
      mieDenomBC n (sizeParameter r l) mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0) :
    deriv (fun s : ℝ ↦ mieExtinctionTrunc nTr c r l mMed ((s : ℂ) + I * (kPart : ℂ))) nPart =
      ∑ n ∈ Finset.Icc 1 nTr,
        l / (2 * c * incidentIntensity c r l mMed) *
          ((2 * (n : ℝ) + 1) *
            ((deriv (fun s : ℝ ↦ mieAmpA n l (sizeParameter r l) mMed
                ((s : ℂ) + I * (kPart : ℂ))) nPart).im +
              (deriv (fun s : ℝ ↦ mieAmpB n l (sizeParameter r l) mMed
                ((s : ℂ) + I * (kPart : ℂ))) nPart).im)) := by
  have hterm : ∀ n ∈ Finset.Icc 1 nTr,
      HasDerivAt (fun s : ℝ ↦ mieModeTerm n c r l mMed ((s : ℂ) + I * (kPart : ℂ)))
        (l / (2 * c * incidentIntensity c r l mMed) *
          ((2 * (n : ℝ) + 1) *
            ((deriv (fun s : ℝ ↦ mieAmpA n l (sizeParameter r l) mMed
                ((s : ℂ) + I * (kPart : ℂ))) nPart).im +
              (deriv (fun s : ℝ ↦ mieAmpB n l (sizeParameter r l) mMed
                ((s : ℂ) + I * (kPart : ℂ))) nPart).im))) nPart := fun n hn ↦ by
    have ha := (hasDerivAt_mieAmpA_nPart n l (sizeParameter r l) mMed hz
      (hBC n hn) (hAD n hn)).differentiableAt.hasDerivAt
    have hb := (hasDerivAt_mieAmpB_nPart n l (sizeParameter r l) mMed hz
      (hAD n hn) (hBC n hn)).differentiableAt.hasDerivAt
    exact (((hasDerivAt_im_comp (ha.add hb)).const_mul (2 * (n : ℝ) + 1)).const_mul
      (l / (2 * c * incidentIntensity c r l mMed))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ mieModeTerm_apply n c r l mMed _)
  exact ((HasDerivAt.sum hterm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [mieExtinctionTrunc_apply, Finset.sum_apply])).deriv

/-- Partial derivative of the truncated Mie extinction efficiency `mieExtinctionTrunc` with
respect to `kPart`. -/
theorem deriv_mieExtinctionTrunc_kPart (nTr : ℕ) (c r l : ℝ) (mMed : ℂ) {nPart kPart : ℝ}
    (hz : (sizeParameter r l : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane)
    (hAD : ∀ n ∈ Finset.Icc 1 nTr,
      mieDenomAD n (sizeParameter r l) mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0)
    (hBC : ∀ n ∈ Finset.Icc 1 nTr,
      mieDenomBC n (sizeParameter r l) mMed ((nPart : ℂ) + I * (kPart : ℂ)) ≠ 0) :
    deriv (fun s : ℝ ↦ mieExtinctionTrunc nTr c r l mMed ((nPart : ℂ) + I * (s : ℂ))) kPart =
      ∑ n ∈ Finset.Icc 1 nTr,
        l / (2 * c * incidentIntensity c r l mMed) *
          ((2 * (n : ℝ) + 1) *
            ((deriv (fun s : ℝ ↦ mieAmpA n l (sizeParameter r l) mMed
                ((nPart : ℂ) + I * (s : ℂ))) kPart).im +
              (deriv (fun s : ℝ ↦ mieAmpB n l (sizeParameter r l) mMed
                ((nPart : ℂ) + I * (s : ℂ))) kPart).im)) := by
  have hterm : ∀ n ∈ Finset.Icc 1 nTr,
      HasDerivAt (fun s : ℝ ↦ mieModeTerm n c r l mMed ((nPart : ℂ) + I * (s : ℂ)))
        (l / (2 * c * incidentIntensity c r l mMed) *
          ((2 * (n : ℝ) + 1) *
            ((deriv (fun s : ℝ ↦ mieAmpA n l (sizeParameter r l) mMed
                ((nPart : ℂ) + I * (s : ℂ))) kPart).im +
              (deriv (fun s : ℝ ↦ mieAmpB n l (sizeParameter r l) mMed
                ((nPart : ℂ) + I * (s : ℂ))) kPart).im))) kPart := fun n hn ↦ by
    have ha := (hasDerivAt_mieAmpA_kPart n l (sizeParameter r l) mMed hz
      (hBC n hn) (hAD n hn)).differentiableAt.hasDerivAt
    have hb := (hasDerivAt_mieAmpB_kPart n l (sizeParameter r l) mMed hz
      (hAD n hn) (hBC n hn)).differentiableAt.hasDerivAt
    exact (((hasDerivAt_im_comp (ha.add hb)).const_mul (2 * (n : ℝ) + 1)).const_mul
      (l / (2 * c * incidentIntensity c r l mMed))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ mieModeTerm_apply n c r l mMed _)
  exact ((HasDerivAt.sum hterm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [mieExtinctionTrunc_apply, Finset.sum_apply])).deriv

/-- Concrete smooth holomorphic counterexample showing that replacing the `kPart` derivative
`∂/∂kPart (‖d‖^2) * U_2` by `∂/∂nPart (‖d‖^2) * U_2` in the formula for `∂/∂kPart A_n` (and its
imaginary part) yields a strictly wrong value. -/
theorem exists_counterexample_ampA_kPart_typo :
    ∃ (l ρ nPart kPart : ℝ) (c d ξ : ℂ → ℂ),
      0 < l ∧ 0 < ρ ∧ 0 < nPart ∧
      (ρ : ℂ) * ((nPart : ℂ) + I * (kPart : ℂ)) ∈ Complex.slitPlane ∧
      Differentiable ℂ c ∧ Differentiable ℂ d ∧ Differentiable ℂ ξ ∧
      let U₁ := fun m : ℂ ↦ ξ ((ρ : ℂ) * m) * star (deriv ξ ((ρ : ℂ) * m)) / m
      let U₂ := fun m : ℂ ↦ deriv ξ ((ρ : ℂ) * m) * star (ξ ((ρ : ℂ) * m)) / m
      let A := fun m : ℂ ↦
        (l : ℂ) / (2 * Real.pi) *
          (((‖c m‖ ^ 2 : ℝ) : ℂ) * U₁ m - ((‖d m‖ ^ 2 : ℝ) : ℂ) * U₂ m)
      let mPart := (nPart : ℂ) + I * (kPart : ℂ)
      let typoExpr :=
        (l : ℂ) / (2 * Real.pi) *
          (((deriv (fun s : ℝ ↦ ‖c ((nPart : ℂ) + I * (s : ℂ))‖ ^ 2) kPart : ℝ) : ℂ) * U₁ mPart +
            ((‖c mPart‖ ^ 2 : ℝ) : ℂ) *
              deriv (fun s : ℝ ↦ U₁ ((nPart : ℂ) + I * (s : ℂ))) kPart -
            ((deriv (fun s : ℝ ↦ ‖d ((s : ℂ) + I * (kPart : ℂ))‖ ^ 2) nPart : ℝ) : ℂ) *
              U₂ mPart -
            ((‖d mPart‖ ^ 2 : ℝ) : ℂ) *
              deriv (fun s : ℝ ↦ U₂ ((nPart : ℂ) + I * (s : ℂ))) kPart)
      deriv (fun s : ℝ ↦ A ((nPart : ℂ) + I * (s : ℂ))) kPart ≠ typoExpr ∧
        deriv (fun s : ℝ ↦ (A ((nPart : ℂ) + I * (s : ℂ))).im) kPart ≠ typoExpr.im := by
  refine ⟨2 * Real.pi, 1, 1, 0, fun _ ↦ 0, fun m ↦ m, fun z ↦ 1 + I * z,
    by positivity, by norm_num, by norm_num, by simp [Complex.one_mem_slitPlane],
    by fun_prop, by fun_prop, by fun_prop, ?_⟩
  intro U₁ U₂ A mPart typoExpr
  have hxi : Differentiable ℂ (fun z : ℂ ↦ 1 + I * z) := by fun_prop
  have hdxi : ∀ z : ℂ, deriv (fun w : ℂ ↦ 1 + I * w) z = I := fun z ↦
    (((hasDerivAt_id' z).const_mul I).const_add 1 |>.congr_deriv (by ring)).deriv
  have hdxi_diff : Differentiable ℂ (deriv (fun w : ℂ ↦ 1 + I * w)) := by
    rw [funext hdxi]; fun_prop
  have hm : ((1 : ℝ) : ℂ) + I * ((0 : ℝ) : ℂ) ≠ 0 := by simp
  have hu1 : DifferentiableAt ℝ (fun s : ℝ ↦ U₁ (((1 : ℝ) : ℂ) + I * (s : ℂ))) 0 :=
    (hasDerivAt_quot_conj_im (ρ := 1) (nPart := 1) (kPart := 0)
      (hxi _) (hdxi_diff _) hm).differentiableAt
  have hu2 : DifferentiableAt ℝ (fun s : ℝ ↦ U₂ (((1 : ℝ) : ℂ) + I * (s : ℂ))) 0 :=
    (hasDerivAt_quot_conj_im (ρ := 1) (nPart := 1) (kPart := 0)
      (hdxi_diff _) (hxi _) hm).differentiableAt
  have hA := hasDerivAt_amp_linear_comb (2 * Real.pi)
    (differentiableAt_const (0 : ℂ)) (hasDerivAt_add_I_mul_ofReal 1 0).differentiableAt hu1 hu2
  have hdk : deriv (fun s : ℝ ↦ ‖((1 : ℝ) : ℂ) + I * (s : ℂ)‖ ^ 2) 0 = 0 :=
    (hasDerivAt_norm_sq (hasDerivAt_add_I_mul_ofReal 1 0)).deriv.trans (by simp)
  have hdn : deriv (fun s : ℝ ↦ ‖(s : ℂ) + I * ((0 : ℝ) : ℂ)‖ ^ 2) 1 = 2 :=
    (hasDerivAt_norm_sq (hasDerivAt_ofReal_add_I_mul 1 0)).deriv.trans (by norm_num)
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcoeff : ((2 * Real.pi : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) = 1 := by
    push_cast; exact div_self hpi
  have hU2_val : U₂ mPart = 1 + I := by
    change deriv (fun w : ℂ ↦ 1 + I * w) ((1 : ℝ) * ((1 : ℝ) + I * ((0 : ℝ) : ℂ))) *
        star (1 + I * ((1 : ℝ) * ((1 : ℝ) + I * ((0 : ℝ) : ℂ)))) /
          ((1 : ℝ) + I * ((0 : ℝ) : ℂ)) = 1 + I
    rw [hdxi]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_one, mul_zero, add_zero,
      div_one, star_add, star_one, Complex.star_def, Complex.conj_I]
    rw [mul_add, mul_one, mul_neg, Complex.I_mul_I]
    ring
  have hdiff : deriv (fun s : ℝ ↦ A (((1 : ℝ) : ℂ) + I * (s : ℂ))) 0 - typoExpr =
      2 + 2 * I := by
    dsimp only [typoExpr, mPart]
    rw [hA.deriv, hdk, hdn, hcoeff]
    have hU2' : U₂ (((1 : ℝ) : ℂ) + I * ((0 : ℝ) : ℂ)) = 1 + I := hU2_val
    rw [hU2']
    norm_num
    ring
  have him_ne : (deriv (fun s : ℝ ↦ A (((1 : ℝ) : ℂ) + I * (s : ℂ))) 0).im ≠ typoExpr.im := by
    intro heq
    have h := congrArg Complex.im hdiff
    rw [Complex.sub_im, heq, sub_self] at h
    norm_num at h
  exact ⟨fun h ↦ him_ne (congrArg Complex.im h), by
    rw [deriv_im_comp hA.differentiableAt]; exact him_ne⟩

end Papers.arxiv_1612_05834
