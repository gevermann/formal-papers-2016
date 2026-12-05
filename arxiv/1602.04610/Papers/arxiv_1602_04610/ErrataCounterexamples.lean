module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sêcloka Lazare Guedezounme, Antonin Danvidé
   Kanfon, Dine Ousmane Samary, "Spherically symmetric potential in noncommutative spacetime
   with a compactified extra dimensions", arXiv:1602.04610, https://arxiv.org/abs/1602.04610v1,
   DOI: https://doi.org/10.1140/epjc/s10052-016-4359-3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1602_04610.CompactifiedLattice
public import Papers.arxiv_1602_04610.CompactifiedSpectrum
public import Papers.arxiv_1602_04610.Defs
public import Papers.arxiv_1602_04610.NonCompactRadial

import PaperLib.Analysis.SpecialFunctions.PeriodicCylinderKernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Counterexamples and Repaired Identities for Source Discrepancies in `arXiv:1602.04610`

This module formalizes under standard Lean axioms explicit, non-degenerate Lean counterexamples
and repaired identities corresponding to the compiled-source discrepancies in
`DLK-Reponse.tex`:

1. **Zero-order radial Bessel order and `1 / r` prefactor**:
   - `counterexample_bessel_order_nu_not_solution`: `(1 / r) J_\nu(\alpha r)` with
     `\nu = \sqrt{2}` does not solve the `\theta = 0` radial Schrödinger equation
     `radialSchrodingerOp4 = 0`, whereas the corrected order `\varepsilon` satisfying
     `\varepsilon^2 = 1 + \lambda_4 - \nu^2` does (`radialSchrodingerOp4_zero_theta_solution`).
   - `counterexample_homogeneous_missing_inv_r`: `r \mapsto J_\varepsilon(\alpha r)` without the
     `1 / r` prefactor does not satisfy the reduced homogeneous radial equation, whereas
     `r \mapsto (1 / r) J_\varepsilon(\alpha r)` does.
2. **Differentiated periodic lattice sum sign and Fourier coefficient `b_n(r)`**:
   - `counterexample_differentiated_lattice_sum_sign`,
     `counterexample_differentiated_lattice_sum_sign_unit`: at `w = 0` for all `0 < r` and `0 < R`
     (and specifically `r = 1`, `R = 1`), `G(r) + F(r) < 0` whereas the differentiated lattice sum
     `\sum_{n \in \mathbb{Z}} 2 r (r^2 + (w - 2 \pi n R)^2)^{-2} = -(G(r) + F(r))` is strictly
     positive (`tsum_compactifiedCoulombKernel_sq_eq`).
   - `counterexample_fourier_b_missing_r_div_R`: at `q_e = 1`, `R = 2`, `r = 1`, `n = 1`, the
     formula `-(q_e^2 / (2 R r^2)) (1 + |n|) \exp(-|n| r / R)` evaluates to `-(1 / 2) e^{-1/2}`,
     differing from the exact coefficient `coulombFourierB 1 2 1 1 = -(3 / 8) e^{-1/2}`
     (`compactifiedCoulombFirstOrder_eq_fourier`).
3. **First-order `\theta`-dependence of quantization and screened Yukawa lattice sum**:
   - `counterexample_energyBranch1_first_order_theta`: at `m = 1`, `\hbar = 1`, `q_e = 1`,
     `R = 1`, `\ell = 0`, `l = 0`, `n = 1` (`E_1 = 3 / 8`), holding `E = E_1` constant satisfies
     `radialQuantumNumber = 0` at `\theta = 0` but fails at `\theta = 1 / 2` and leaves a nonzero
     `\theta`-derivative `3 / 8` at `\theta = 0`, whereas `E_{\mathrm{corr}}(\theta) =
     3 / 8 - (3 / 32) \theta` cancels the `O(\theta)` variation.
   - `counterexample_yukawa_lattice_sum`, `counterexample_yukawa_lattice_sum_unit`: for all
     `0 < c`, `0 < b`, and `a : \mathbb{R}` (and specifically `a = 0`, `b = 1`, `c = 1`), the
     screened periodic sum `\sum_{n \in \mathbb{Z}} \exp(-c \sqrt{(a - n)^2 + b^2}) /
     ((a - n)^2 + b^2)` is strictly smaller than `(\pi / b) \sinh(2 \pi b) / (\cosh(2 \pi b) -
     \cos(2 \pi a))` (`yukawaLatticeSum_lt_coulomb`), with equality holding only at `c = 0`.
4. **Klein-Gordon commutator factor, `\coth` derivative, duplicate Fourier phase, and `b_4` pole**:
   - `kgTimeOperatorSq_harmonic_eigenvalue`, `counterexample_kg_commutator_factor_three`: acting
     on `e^{-i E t / \hbar}`, the first-order `\theta`-coefficient of `(i \hbar \partial_0 - V)^2`
     carries factor `-2 \wp c E^2 A_r` (giving `2 \wp E^2 (-A_r) / c` at `\hbar = 1`), not `3`.
   - `counterexample_deriv_inv_r_sq_coth`, `counterexample_deriv_inv_r_sq_coth_concrete`: for all
     `0 < r` and `0 < R`, `\partial_r (r^{-2} \coth(r / R)) = -r^{-2} ((2 / r) \coth(r / R) +
     (R \sinh^2(r / R))^{-1})`, differing from
     `-r^{-2} ((2 / r) \coth(r / R) + r / \sinh^2(r / R))` whenever `r \ne 1 / R` (e.g. `r = 1`,
     `R = 2`).
   - `counterexample_malfra1_duplicate_phase`: `\sum_{n \in \mathbb{Z}} e^{i n w / R}
     e^{i n w / R}` is not summable for any `R > 0`, `w : \mathbb{R}`, whereas replacing the first
     factor by `e^{-|n| r / R}` (`r > 0`) converges to `2 r R` times
     `compactifiedKernelClosedForm R r w`.
   - `counterexample_kg_paper_b4_coeff`: at unit parameters with `\ell = 0`, `n = 0`, the paper's
     `b_4 = 1 / 2` differs from `kgTaylorCoeff 1 1 1 1 1 1 1 0 0 4 = 3 / 4`, leaving an uncanceled
     `(1 / 4) r^{-4}` pole that diverges to `+\infty` as `r \to 0^+` and is unbounded on `(0, 1)`.
-/

public section

noncomputable section

open Complex Real Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_1602_04610

/-! ### 1. Zero-Order Bessel Order `\varepsilon` vs. `\nu` and Homogeneous `1 / r` Prefactor -/

private lemma two_lt_pi_aux : (2 : ℝ) < Real.pi := by
  linarith [Real.pi_gt_three]

private lemma besselJ_one_pos_of_half_lt {ν : ℝ} (hν : 1 / 2 < ν) :
    0 < Real.besselJ ν 1 := by
  rw [Real.besselJ_eq_poisson_integral (by linarith) zero_lt_one]
  have hpre : 0 < ((1 : ℝ) / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) := by
    have h1 : 0 < ((1 : ℝ) / 2) ^ ν := Real.rpow_pos_of_pos (by norm_num) ν
    have h2 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h3 : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (1 * t)
  have hf_cont : Continuous f := by
    have hp : Continuous (fun t : ℝ ↦ (1 - t ^ 2) ^ (ν - 1 / 2)) :=
      (Real.continuous_rpow_const (by linarith)).comp (continuous_const.sub (continuous_id.pow 2))
    exact hp.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hf_nonneg : ∀ t ∈ Ioc (-1 : ℝ) 1, 0 ≤ f t := by
    intro t ht
    dsimp only [f]
    have hbase : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hpow : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) := Real.rpow_nonneg hbase _
    have hpi : (2 : ℝ) < Real.pi := two_lt_pi_aux
    have hcos : 0 < Real.cos (1 * t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact mul_nonneg hpow hcos.le
  have hf_pos0 : 0 < f 0 := by
    dsimp only [f]
    simp
  have hint : 0 < ∫ t in (-1 : ℝ)..1, f t :=
    intervalIntegral.integral_pos (by norm_num) hf_cont.continuousOn hf_nonneg
      ⟨0, ⟨by norm_num, by norm_num⟩, hf_pos0⟩
  exact mul_pos hpre hint

private lemma inv_mul_besselJ_one_apply_eq (ε : ℝ) :
    let u : ℝ → ℝ := fun s ↦ (1 / s) * Real.besselJ ε (1 * s)
    deriv (deriv u) 1 + 3 * deriv u 1 + (1 - (ε ^ 2 - 1)) * u 1 = 0 := by
  intro u
  have hu_eq : u = fun s : ℝ ↦ (1 / s) * Real.besselJ ε s := by
    ext s; simp only [u, one_mul]
  have hd1 : ∀ s > 0, deriv (fun t : ℝ ↦ (1 / t) * Real.besselJ ε t) s =
      -(1 / s ^ 2) * Real.besselJ ε s + (1 / s) * deriv (Real.besselJ ε) s := by
    intro s hs
    have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / s ^ 2)) s := by
      simpa [one_div] using (hasDerivAt_inv hs.ne')
    have hJ : HasDerivAt (Real.besselJ ε) (deriv (Real.besselJ ε) s) s :=
      (Real.hasDerivAt_besselJ ε hs).differentiableAt.hasDerivAt
    refine (hinv.mul hJ).congr_deriv ?_ |>.deriv
    ring
  have hev : deriv (fun t : ℝ ↦ (1 / t) * Real.besselJ ε t) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ -(1 / s ^ 2) * Real.besselJ ε s + (1 / s) * deriv (Real.besselJ ε) s := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with s hs using hd1 s hs
  have hJ1 : HasDerivAt (Real.besselJ ε) (deriv (Real.besselJ ε) 1) 1 :=
    (Real.hasDerivAt_besselJ ε zero_lt_one).differentiableAt.hasDerivAt
  have hdJ_diff : DifferentiableAt ℝ (deriv (Real.besselJ ε)) 1 := by
    have hevJ : deriv (Real.besselJ ε) =ᶠ[𝓝 (1 : ℝ)]
        fun y : ℝ ↦ (ε / y) * Real.besselJ ε y - Real.besselJ (ε + 1) y := by
      filter_upwards [eventually_gt_nhds zero_lt_one] with y hy using
        (Real.hasDerivAt_besselJ ε hy).deriv
    have hd : DifferentiableAt ℝ
        (fun y : ℝ ↦ (ε / y) * Real.besselJ ε y - Real.besselJ (ε + 1) y) 1 :=
      (((differentiableAt_const ε).div differentiableAt_id (by norm_num)).mul
        (Real.hasDerivAt_besselJ ε zero_lt_one).differentiableAt).sub
        (Real.hasDerivAt_besselJ (ε + 1) zero_lt_one).differentiableAt
    exact hd.congr_of_eventuallyEq hevJ
  have hJ2 : HasDerivAt (deriv (Real.besselJ ε)) (deriv (deriv (Real.besselJ ε)) 1) 1 :=
    hdJ_diff.hasDerivAt
  have hinv2 : HasDerivAt (fun s : ℝ ↦ -(1 / s ^ 2)) 2 1 := by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (1 : ℝ)) 1 := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    have hdiv := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).div hpow (by norm_num)).neg
    refine hdiv.congr_deriv ?_
    norm_num
  have hinv1 : HasDerivAt (fun s : ℝ ↦ 1 / s) (-1) 1 := by
    simpa [one_div] using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).congr_deriv (by norm_num)
  have hd2 : HasDerivAt
      (fun s : ℝ ↦ -(1 / s ^ 2) * Real.besselJ ε s + (1 / s) * deriv (Real.besselJ ε) s)
      (2 * Real.besselJ ε 1 + (-(1 / (1 : ℝ) ^ 2)) * deriv (Real.besselJ ε) 1 +
        ((-1) * deriv (Real.besselJ ε) 1 + (1 / (1 : ℝ)) * deriv (deriv (Real.besselJ ε)) 1)) 1 :=
    (hinv2.mul hJ1).add (hinv1.mul hJ2)
  have hb := Real.sq_mul_deriv_deriv_besselJ_add ε zero_lt_one
  rw [hu_eq, hev.deriv_eq, hd2.deriv, hd1 1 zero_lt_one]
  linarith

/-- Counterexample showing that using the Bessel order `\nu` rather than `\varepsilon =
(1 + \lambda_4 - \nu^2)^{1/2}` fails to solve the zero-order (`\theta = 0`) radial Schrödinger
equation `radialSchrodingerOp4 = 0`:
- At `m = 1`, `\hbar = 1`, `q_e = 1`, `E = 1 / 2`, `\ell = 0`, `r = 1` (`\nu = \sqrt{2}`,
  `\alpha = 1`, `\lambda_4 = 0`), `r \mapsto (1 / r) J_{\sqrt{2}}(r)` gives a nonzero residual.
- At `\ell = 2` (same `m = 1`, `\hbar = 1`, `q_e = 1`, `E = 1 / 2`, `r = 1`), `\nu = \sqrt{2}`
  still fails whereas the corrected order `\varepsilon = \sqrt{7}` (`\varepsilon^2 =
  1 + \lambda_4 - \nu^2`) solves the equation; similarly for `q_e = 1 / \sqrt{2}`, `\ell = 0`,
  `\nu = 1` fails whereas `\varepsilon = 0` solves it. -/
theorem counterexample_bessel_order_nu_not_solution :
    radialSchrodingerOp4 1 1 (1 / 2) 1 0 0
        (fun s ↦ (1 / s) * Real.besselJ (Real.sqrt 2) (1 * s)) 1 ≠ 0 ∧
      radialSchrodingerOp4 1 1 (1 / 2) 1 0 2
        (fun s ↦ (1 / s) * Real.besselJ (Real.sqrt 2) (1 * s)) 1 ≠ 0 ∧
      radialSchrodingerOp4 1 1 (1 / 2) 1 0 2
        (fun s ↦ (1 / s) * Real.besselJ (Real.sqrt 7) (1 * s)) 1 = 0 ∧
      radialSchrodingerOp4 1 1 (1 / 2) (1 / Real.sqrt 2) 0 0
        (fun s ↦ (1 / s) * Real.besselJ 1 (1 * s)) 1 ≠ 0 ∧
      radialSchrodingerOp4 1 1 (1 / 2) (1 / Real.sqrt 2) 0 0
        (fun s ↦ (1 / s) * Real.besselJ 0 (1 * s)) 1 = 0 := by
  have hJ_sqrt2 : 0 < Real.besselJ (Real.sqrt 2) 1 := by
    apply besselJ_one_pos_of_half_lt
    have h1 : (1 / 2 : ℝ) < 1 := by norm_num
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have hJ_one : 0 < Real.besselJ 1 1 :=
    besselJ_one_pos_of_half_lt (by norm_num)
  have hode_sqrt2 := inv_mul_besselJ_one_apply_eq (Real.sqrt 2)
  have hode_one := inv_mul_besselJ_one_apply_eq 1
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [radialSchrodingerOp4_def, hypersphericalEigenvalue_def]
    norm_num only [Nat.cast_ofNat, Nat.cast_zero]
    dsimp only at hode_sqrt2
    rw [hsq2] at hode_sqrt2
    linarith
  · simp only [radialSchrodingerOp4_def, hypersphericalEigenvalue_def]
    norm_num only [Nat.cast_ofNat]
    dsimp only at hode_sqrt2
    rw [hsq2] at hode_sqrt2
    linarith
  · have h := radialSchrodingerOp4_zero_theta_solution 1 1 (1 / 2) 1 1 (Real.sqrt 7) 1 0 2
      zero_lt_one (by norm_num)
      (by rw [hypersphericalEigenvalue_def, Real.sq_sqrt (by norm_num)]; norm_num) zero_lt_one
    simpa only [zero_div, zero_mul, add_zero] using h
  · simp only [radialSchrodingerOp4_def, hypersphericalEigenvalue_def]
    norm_num only [Nat.cast_ofNat, Nat.cast_zero]
    dsimp only at hode_one
    have hhalf : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, hsq2]
    rw [hhalf]
    linarith
  · have h := radialSchrodingerOp4_zero_theta_solution 1 1 (1 / 2) (1 / Real.sqrt 2) 1 0 1 0 0
      zero_lt_one (by norm_num)
      (by
        rw [hypersphericalEigenvalue_def, div_pow, one_pow, hsq2]
        norm_num)
      zero_lt_one
    simpa only [zero_div, zero_mul, add_zero] using h

/-- Counterexample showing that omitting the `1 / r` prefactor from the homogeneous Bessel
basis functions (`r \mapsto J_\varepsilon(\alpha r)` instead of `r \mapsto (1 / r)
J_\varepsilon(\alpha r)`) fails to satisfy the reduced `(4 + 1)`-dimensional homogeneous ODE
`f''(r) + (3 / r) f'(r) + (\alpha^2 - (\varepsilon^2 - 1) / r^2) f(r) = 0` at `\alpha = 1`,
`\varepsilon = 1 / 2`, `r = 1`, whereas `r \mapsto (1 / r) J_{1/2}(r)` solves it. -/
theorem counterexample_homogeneous_missing_inv_r :
    let f : ℝ → ℝ := fun r ↦ Real.besselJ (1 / 2) (1 * r)
    let g : ℝ → ℝ := fun r ↦ (1 / r) * Real.besselJ (1 / 2) (1 * r)
    deriv (deriv f) 1 + (3 / 1) * deriv f 1 + (1 ^ 2 - ((1 / 2) ^ 2 - 1) / 1 ^ 2) * f 1 ≠ 0 ∧
      deriv (deriv g) 1 + (3 / 1) * deriv g 1 +
        (1 ^ 2 - ((1 / 2) ^ 2 - 1) / 1 ^ 2) * g 1 = 0 := by
  intro f g
  have hf_bessel : f = Real.besselJ (1 / 2) := by
    ext r
    simp only [f, one_mul]
  let c : ℝ := Real.sqrt (2 / Real.pi)
  have hclosed : ∀ x > 0, Real.besselJ (1 / 2) x = c * Real.sin x / Real.sqrt x := by
    intro x hx
    rw [Real.besselJ_one_half hx]
    dsimp only [c]
    have hsq : Real.sqrt (2 / (Real.pi * x)) = Real.sqrt (2 / Real.pi) / Real.sqrt x := by
      rw [show 2 / (Real.pi * x) = (2 / Real.pi) / x by ring, Real.sqrt_div (by positivity)]
    rw [hsq]
    ring
  have hd1 : ∀ x > 0, deriv (Real.besselJ (1 / 2)) x =
      (c * Real.cos x * Real.sqrt x - c * Real.sin x * ((1 / 2) * x ^ ((1 / 2 : ℝ) - 1))) /
        (Real.sqrt x) ^ 2 := by
    intro x hx
    have hev : Real.besselJ (1 / 2) =ᶠ[𝓝 x] fun y : ℝ ↦ c * Real.sin y / Real.sqrt y := by
      filter_upwards [eventually_gt_nhds hx] with y hy using hclosed y hy
    rw [hev.deriv_eq]
    have hnum : HasDerivAt (fun y : ℝ ↦ c * Real.sin y) (c * Real.cos x) x :=
      (Real.hasDerivAt_sin x).const_mul c
    have hden : HasDerivAt Real.sqrt ((1 / 2) * x ^ ((1 / 2 : ℝ) - 1)) x := by
      have hr : Real.sqrt = fun y : ℝ ↦ y ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
      rw [hr]
      exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hden_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    exact (hnum.div hden hden_ne).deriv
  have hf1 : f 1 = c * Real.sin 1 := by
    rw [hf_bessel, hclosed 1 zero_lt_one]
    simp
  have hdf1 : deriv f 1 = c * Real.cos 1 - (1 / 2) * c * Real.sin 1 := by
    rw [hf_bessel, hd1 1 zero_lt_one]
    simp only [Real.sqrt_one, mul_one, Real.one_rpow, one_pow, div_one]
    ring
  have hode := Real.sq_mul_deriv_deriv_besselJ_add (1 / 2) zero_lt_one
  rw [← hf_bessel] at hode
  have hval : deriv (deriv f) 1 + (3 / 1) * deriv f 1 +
      (1 ^ 2 - ((1 / 2) ^ 2 - 1) / 1 ^ 2) * f 1 = 2 * c * Real.cos 1 := by
    linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  have hcos_pos : 0 < Real.cos 1 := by
    have hpi : (2 : ℝ) < Real.pi := two_lt_pi_aux
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · rw [hval]
    positivity
  · have hg_ode := inv_mul_besselJ_one_apply_eq (1 / 2)
    dsimp only [g]
    linarith

/-! ### 2. Differentiated Lattice Sum Sign and First-Order Fourier Coefficient `b_n(r)` -/

/-- Counterexample showing that for all `0 < r` and `0 < R` at `w = 0`, the paper's `G(r) + F(r)`
is strictly negative while the differentiated lattice sum `\sum_{n \in \mathbb{Z}} 2 r /
(r^2 + (w - 2 \pi n R)^2)^2` is strictly positive (matching `-(G(r) + F(r))` in
`tsum_compactifiedCoulombKernel_sq_eq`). -/
theorem counterexample_differentiated_lattice_sum_sign {R r : ℝ} (hr : 0 < r) (hR : 0 < R) :
    compactifiedGradG R r 0 + compactifiedGradF R r 0 < 0 ∧
      0 < ∑' n : ℤ, 2 * r / (r ^ 2 + (0 - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2 ∧
      compactifiedGradG R r 0 + compactifiedGradF R r 0 ≠
        ∑' n : ℤ, 2 * r / (r ^ 2 + (0 - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2 := by
  have hx : 0 < r / R := div_pos hr hR
  have hcosh : 1 < Real.cosh (r / R) := Real.one_lt_cosh.mpr hx.ne'
  have hsinh : 0 < Real.sinh (r / R) := Real.sinh_pos_iff.mpr hx
  have hG : compactifiedGradG R r 0 < 0 := by
    rw [compactifiedGradG_def, zero_div, Real.cos_zero]
    have h1 : 0 < 1 / (2 * R * r ^ 2) := by positivity
    have h2 : 0 < Real.sinh (r / R) / (Real.cosh (r / R) - 1) := div_pos hsinh (by linarith)
    nlinarith
  have hF : compactifiedGradF R r 0 < 0 := by
    rw [compactifiedGradF_def, zero_div, Real.cos_zero, mul_one]
    have h1 : 0 < 1 / (2 * R ^ 2 * r) := by positivity
    have h2 : (1 - Real.cosh (r / R)) / (Real.cosh (r / R) - 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith))
    nlinarith
  have hGF_neg : compactifiedGradG R r 0 + compactifiedGradF R r 0 < 0 := add_neg hG hF
  have hsum_eq := tsum_compactifiedCoulombKernel_sq_eq hr hR 0
  have hsum_pos : 0 < ∑' n : ℤ, 2 * r / (r ^ 2 + (0 - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2 := by
    linarith
  exact ⟨hGF_neg, hsum_pos, by linarith⟩

/-- Concrete instantiation at `r = 1`, `R = 1`, `w = 0` of the sign discrepancy between
`G(r) + F(r)` and the differentiated lattice sum. -/
theorem counterexample_differentiated_lattice_sum_sign_unit :
    compactifiedGradG 1 1 0 + compactifiedGradF 1 1 0 < 0 ∧
      0 < ∑' n : ℤ, 2 * (1 : ℝ) / ((1 : ℝ) ^ 2 + (0 - 2 * Real.pi * (n : ℝ) * 1) ^ 2) ^ 2 ∧
      compactifiedGradG 1 1 0 + compactifiedGradF 1 1 0 ≠
        ∑' n : ℤ, 2 * (1 : ℝ) / ((1 : ℝ) ^ 2 + (0 - 2 * Real.pi * (n : ℝ) * 1) ^ 2) ^ 2 :=
  counterexample_differentiated_lattice_sum_sign zero_lt_one zero_lt_one

/-- Counterexample showing that at `q_e = 1`, `R = 2`, `r = 1`, `n = 1`, omitting the factor
`r / R = 1 / 2` in `-(q_e^2 / (2 R r^2)) (1 + |n|) \exp(-|n| r / R)` yields `-(1 / 2) e^{-1/2}`
instead of the exact Fourier coefficient `coulombFourierB 1 2 1 1 = -(3 / 8) e^{-1/2}` from
`compactifiedCoulombFirstOrder_eq_fourier`. -/
theorem counterexample_fourier_b_missing_r_div_R :
    -((1 : ℝ) ^ 2 / (2 * 2 * 1 ^ 2)) * (1 + (|(1 : ℤ)| : ℝ)) *
        Real.exp (-((|(1 : ℤ)| : ℝ) * 1 / 2)) ≠
      coulombFourierB 1 2 1 1 ∧
      coulombFourierB 1 2 1 1 = -(3 / 8) * Real.exp (-(1 / 2)) := by
  rw [coulombFourierB_def]
  simp only [Int.cast_one, abs_one]
  have hexp : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  refine ⟨?_, by norm_num⟩
  have h1 : -((1 : ℝ) ^ 2 / (2 * 2 * 1 ^ 2)) * (1 + 1) * Real.exp (-(1 * 1 / 2)) =
      -(1 / 2) * Real.exp (-(1 / 2)) := by norm_num
  have h2 : -((1 : ℝ) ^ 2 / (2 * 2 * 1 ^ 2)) * (1 + 1 * 1 / 2) * Real.exp (-(1 * 1 / 2)) =
      -(3 / 8) * Real.exp (-(1 / 2)) := by norm_num
  rw [h1, h2]
  linarith

/-! ### 3. First-Order Quantization Slope and Screened Yukawa Lattice Sum -/

/-- Counterexample showing that at `m = 1`, `\hbar = 1`, `q_e = 1`, `R = 1`, `\ell = 0`, `l = 0`,
`n = 1` (`E_1 = 3 / 8`), holding the energy fixed at `compactifiedEnergySpectrum 1 1 1 1 0 0 1`
satisfies `radialQuantumNumber = 0` at `\theta = 0` but violates it at `\theta = 1 / 2` (where
`4 \nu_\theta^2 + 1 = 1 / 4 > 0`) and has nonzero first-order `\theta`-derivative `3 / 8` at
`\theta = 0`, whereas the repaired first-order energy `E_{\mathrm{corr}}(\theta) =
3 / 8 - (3 / 32) \theta` achieves zero `\theta`-derivative at `\theta = 0`. -/
theorem counterexample_energyBranch1_first_order_theta :
    let E₁ : ℝ := compactifiedEnergySpectrum 1 1 1 1 0 0 1
    E₁ = 3 / 8 ∧
      radialQuantumNumber 1 1 1 0 E₁ 1 0 1 = 0 ∧
      0 < 4 * (hypersphericalEigenvalue 4 0 -
        ((2 * (1 : ℝ) * 1 ^ 2 / 1 ^ 2) / (2 * 1)) * E₁ * (1 / 2) / 1) + 1 ∧
      radialQuantumNumber 1 1 1 (1 / 2) E₁ 1 0 1 ≠ 0 ∧
      deriv (fun θ ↦ radialQuantumNumber 1 1 1 θ E₁ 1 0 1) 0 = 3 / 8 ∧
      deriv (fun θ ↦ radialQuantumNumber 1 1 1 θ (3 / 8 - (3 / 32) * θ) 1 0 1) 0 = 0 := by
  intro E₁
  have hsqrt1 : Real.sqrt (1 + 4 * hypersphericalEigenvalue 4 0) = 1 := by
    rw [hypersphericalEigenvalue_def]
    norm_num
  have hE₁ : E₁ = 3 / 8 := by
    dsimp only [E₁]
    rw [compactifiedEnergySpectrum_def, energyBranch1_def]
    dsimp only
    rw [hsqrt1]
    norm_num
  have hE₁' : compactifiedEnergySpectrum 1 1 1 1 0 0 1 = 3 / 8 := hE₁
  have h0 : radialQuantumNumber 1 1 1 0 E₁ 1 0 1 = 0 := by
    simpa [E₁] using
      (radialQuantumNumber_at_zero_theta 1 1 1 1 0 0 1 zero_lt_one zero_lt_one one_ne_zero
        zero_lt_one).2
  have hpos : 0 < 4 * (hypersphericalEigenvalue 4 0 -
      ((2 * (1 : ℝ) * 1 ^ 2 / 1 ^ 2) / (2 * 1)) * E₁ * (1 / 2) / 1) + 1 := by
    rw [hypersphericalEigenvalue_def, hE₁]
    norm_num
  have hhalf : radialQuantumNumber 1 1 1 (1 / 2) E₁ 1 0 1 ≠ 0 := by
    rw [radialQuantumNumber_def, hypersphericalEigenvalue_def, hE₁]
    have hsq_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hr1 : 4 * ((0 : ℕ) * ((0 : ℕ) + (4 : ℕ) - 2) -
        2 * 1 * 1 ^ 2 / 1 ^ 2 / (2 * 1) * (3 / 8) * (1 / 2) / 1) + 1 = (1 / 4 : ℝ) := by
      norm_num
    have hr2 : ((1 : ℤ) : ℝ) ^ 2 - 2 * 1 * (3 / 8) / 1 ^ 2 * 1 ^ 2 = (1 / 4 : ℝ) := by
      norm_num
    dsimp only
    rw [hr1, hr2, hsq_quarter]
    norm_num
  have hder := hasDerivAt_radialQuantumNumber_const_and_repaired 1 1 1 1 0 0 1
    zero_lt_one zero_lt_one one_ne_zero zero_lt_one
  have hd_const : deriv (fun θ ↦ radialQuantumNumber 1 1 1 θ E₁ 1 0 1) 0 = 3 / 8 := by
    have hd1 := hder.1.deriv
    dsimp only [E₁] at hd1 ⊢
    rw [hd1, hE₁', hsqrt1]
    norm_num
  have hd_rep :
      deriv (fun θ ↦ radialQuantumNumber 1 1 1 θ (3 / 8 - (3 / 32) * θ) 1 0 1) 0 = 0 := by
    have hd2 := hder.2.2.deriv
    have hfn : (fun θ : ℝ ↦ radialQuantumNumber 1 1 1 θ
        (compactifiedEnergySpectrum 1 1 1 1 0 0 1 - θ * (4 * ((2 * 1 * 1 ^ 2 / 1 ^ 2) / (2 * 1)) *
          ((1 ^ 2 / (2 * 1)) * (((2 * 1 * 1 ^ 2 / 1 ^ 2) / (2 * 1)) ^ 2 /
            (2 * (0 : ℕ) + 1 + Real.sqrt (1 + 4 * hypersphericalEigenvalue 4 0)) ^ 2)) *
          compactifiedEnergySpectrum 1 1 1 1 0 0 1 /
          (1 * Real.sqrt (1 + 4 * hypersphericalEigenvalue 4 0) *
            (2 * (0 : ℕ) + 1 + Real.sqrt (1 + 4 * hypersphericalEigenvalue 4 0))))) 1 0 1) =
        fun θ : ℝ ↦ radialQuantumNumber 1 1 1 θ (3 / 8 - (3 / 32) * θ) 1 0 1 := by
      ext θ
      congr 1
      rw [hE₁', hsqrt1]
      ring
    dsimp only at hd2
    rwa [← hfn]
  exact ⟨hE₁, h0, hpos, hhalf, hd_const, hd_rep⟩

/-- Counterexample showing that for every `0 < c`, `0 < b`, and `a : \mathbb{R}`, the screened
periodic Yukawa lattice sum `\sum_{n \in \mathbb{Z}} \exp(-c \sqrt{(a - n)^2 + b^2}) /
((a - n)^2 + b^2)` does not equal the unscreened closed form `(\pi / b) \sinh(2 \pi b) /
(\cosh(2 \pi b) - \cos(2 \pi a))` (which holds only at `c = 0` by
`coulombNormalizedLatticeSum_eq`). -/
theorem counterexample_yukawa_lattice_sum {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (a : ℝ) :
    ∑' n : ℤ, Real.exp (-c * Real.sqrt ((a - (n : ℝ)) ^ 2 + b ^ 2)) /
        ((a - (n : ℝ)) ^ 2 + b ^ 2) ≠
      (Real.pi / b) *
        (Real.sinh (2 * Real.pi * b) /
          (Real.cosh (2 * Real.pi * b) - Real.cos (2 * Real.pi * a))) :=
  ne_of_lt (yukawaLatticeSum_lt_coulomb hc hb a)

/-- Concrete instantiation at `a = 0`, `b = 1`, `c = 1` of the Yukawa lattice sum inequality,
contrasted with equality at `c = 0`. -/
theorem counterexample_yukawa_lattice_sum_unit :
    (∑' n : ℤ, Real.exp (-(1 : ℝ) * Real.sqrt ((0 - (n : ℝ)) ^ 2 + 1 ^ 2)) /
        ((0 - (n : ℝ)) ^ 2 + 1 ^ 2) ≠
      (Real.pi / 1) *
        (Real.sinh (2 * Real.pi * 1) /
          (Real.cosh (2 * Real.pi * 1) - Real.cos (2 * Real.pi * 0)))) ∧
      (∑' n : ℤ, Real.exp (-(0 : ℝ) * Real.sqrt ((0 - (n : ℝ)) ^ 2 + 1 ^ 2)) /
          ((0 - (n : ℝ)) ^ 2 + 1 ^ 2) =
        (Real.pi / 1) *
          (Real.sinh (2 * Real.pi * 1) /
            (Real.cosh (2 * Real.pi * 1) - Real.cos (2 * Real.pi * 0)))) := by
  refine ⟨counterexample_yukawa_lattice_sum zero_lt_one zero_lt_one 0, ?_⟩
  simp only [neg_zero, zero_mul, Real.exp_zero]
  exact coulombNormalizedLatticeSum_eq zero_lt_one 0

/-! ### 4. Klein-Gordon Commutator, `\coth` Derivative, Duplicate Phase, and `b_4` Pole -/

/-- Exact eigenvalue of the squared time-covariant operator `(i \hbar \partial_t - V)^2` acting on
the harmonic mode `t \mapsto \exp(-i E t / \hbar)` for `V u t = (-\wp \hbar c A_0) u(t) +
i \theta \wp \hbar c A_r \partial_t u(t)` when `\hbar \ne 0`: the first-order `\theta`-coefficient
multiplying `A_r` is `-2 \wp c E^2 A_r` (not `-3 \wp c E^2 A_r`). -/
theorem kgTimeOperatorSq_harmonic_eigenvalue {hbar : ℝ} (hhbar : hbar ≠ 0)
    (c wp E θ A₀ A_r : ℝ) (t : ℝ) :
    let ψ : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (E : ℂ) * (s : ℂ) / (hbar : ℂ))
    let V : (ℝ → ℂ) → (ℝ → ℂ) := fun u s ↦
      ((-wp * hbar * c * A₀ : ℝ) : ℂ) * u s +
        ((θ * wp * hbar * c * A_r : ℝ) : ℂ) * Complex.I * deriv u s
    let D_op : (ℝ → ℂ) → (ℝ → ℂ) := fun u s ↦
      Complex.I * (hbar : ℂ) * deriv u s - V u s
    D_op (D_op ψ) t =
      (((E + wp * hbar * c * A₀) ^ 2 -
          θ * (2 * wp * c * E ^ 2 * A_r + 2 * wp ^ 2 * hbar * c ^ 2 * E * A₀ * A_r) +
          θ ^ 2 * (wp * c * E * A_r) ^ 2 : ℝ) : ℂ) * ψ t := by
  intro ψ V D_op
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  let ω : ℂ := -Complex.I * (E : ℂ) / (hbar : ℂ)
  have hψ_hasDeriv : ∀ s : ℝ, HasDerivAt ψ (ω * ψ s) s := by
    intro s
    have hlin : HasDerivAt (fun τ : ℝ ↦ ω * (τ : ℂ)) ω s := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul ω
    have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (ω * (τ : ℂ)))
        (ω * Complex.exp (ω * (s : ℂ))) s := by
      refine ((Complex.hasDerivAt_exp (ω * (s : ℂ))).comp s hlin).congr_deriv ?_
      ring
    have hfn : (fun τ : ℝ ↦ Complex.exp (ω * (τ : ℂ))) = ψ := by
      ext τ; dsimp only [ψ, ω]; ring_nf
    have hval : Complex.exp (ω * (s : ℂ)) = ψ s := congrFun hfn s
    rw [hfn, hval] at hexp
    exact hexp
  have hψ_deriv : ∀ s : ℝ, deriv ψ s = ω * ψ s := fun s ↦ (hψ_hasDeriv s).deriv
  let μ : ℂ := ((E + wp * hbar * c * A₀ - θ * wp * c * E * A_r : ℝ) : ℂ)
  have hD1 : D_op ψ = fun s ↦ μ * ψ s := by
    ext s
    dsimp only [D_op, V]
    rw [hψ_deriv s]
    dsimp only [ω, μ]
    push_cast
    field_simp [hhbarC]
    rw [Complex.I_sq]
    ring
  have hD2 : D_op (D_op ψ) t = μ ^ 2 * ψ t := by
    rw [hD1]
    dsimp only [D_op, V]
    have hconst_deriv : deriv (fun s : ℝ ↦ μ * ψ s) t = μ * (ω * ψ t) :=
      ((hψ_hasDeriv t).const_mul μ).deriv
    rw [hconst_deriv]
    dsimp only [ω, μ]
    push_cast
    field_simp [hhbarC]
    rw [Complex.I_sq]
    ring
  rw [hD2]
  congr 1
  dsimp only [μ]
  push_cast
  ring

/-- Counterexample at `\hbar = 1`, `c = 1`, `\wp = 1`, `E = 1`, `\theta = 1`, `A_0 = 0`,
`A_r = -1` showing that the first-order `\theta`-coefficient of `(i \hbar \partial_0 - V)^2`
acting on `e^{-i E t / \hbar}` is `2 \wp E^2 (-A_r) / c = 2`, not `3 \wp E^2 (-A_r) / c = 3`. -/
theorem counterexample_kg_commutator_factor_three :
    let hbar : ℝ := 1
    let c : ℝ := 1
    let wp : ℝ := 1
    let E : ℝ := 1
    let A_r : ℝ := -1
    let lam : ℝ → ℝ := fun θ ↦
      (E + wp * hbar * c * 0) ^ 2 -
        θ * (2 * wp * c * E ^ 2 * A_r + 2 * wp ^ 2 * hbar * c ^ 2 * E * 0 * A_r) +
        θ ^ 2 * (wp * c * E * A_r) ^ 2
    deriv lam 0 = 2 * wp * E ^ 2 * (-A_r) / c ∧
      deriv lam 0 ≠ 3 * wp * E ^ 2 * (-A_r) / c := by
  intro hbar c wp E A_r lam
  have hfn : lam = fun θ : ℝ ↦ 1 + 2 * θ + θ ^ 2 := by
    ext θ
    dsimp only [lam, hbar, c, wp, E, A_r]
    ring
  have hd : HasDerivAt (fun θ : ℝ ↦ 1 + 2 * θ + θ ^ 2) (0 + 2 * 1 + 2 * (0 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ (1 : ℝ) + 2 * θ) (0 + 2 * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id' (0 : ℝ)).const_mul 2)
    have h2 : HasDerivAt (fun θ : ℝ ↦ θ ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    exact h1.add h2
  rw [hfn, hd.deriv]
  dsimp only [hbar, c, wp, E, A_r]
  norm_num

/-- Counterexample showing that for all `0 < r` and `0 < R`, `\partial_r (r^{-2} \coth(r / R)) =
-r^{-2} ((2 / r) \coth(r / R) + (R \sinh^2(r / R))^{-1})`, which differs from the paper's
expression `-r^{-2} ((2 / r) \coth(r / R) + r / \sinh^2(r / R))` whenever `r \ne 1 / R`. -/
theorem counterexample_deriv_inv_r_sq_coth {R r : ℝ} (hr : 0 < r) (hR : 0 < R) :
    deriv (fun ρ ↦ (1 / ρ ^ 2) * Real.coth (ρ / R)) r =
      -(1 / r ^ 2) * (2 / r * Real.coth (r / R) + 1 / (R * Real.sinh (r / R) ^ 2)) ∧
      (r ≠ 1 / R →
        deriv (fun ρ ↦ (1 / ρ ^ 2) * Real.coth (ρ / R)) r ≠
          -(1 / r ^ 2) * (2 / r * Real.coth (r / R) + r / Real.sinh (r / R) ^ 2)) := by
  have hdivR : HasDerivAt (fun ρ : ℝ ↦ ρ / R) (1 / R) r := by
    simpa only [id_eq, one_mul, div_eq_mul_inv] using (hasDerivAt_id r).div_const R
  have hcoth : HasDerivAt (fun ρ : ℝ ↦ Real.coth (ρ / R))
      ((-1 / Real.sinh (r / R) ^ 2) * (1 / R)) r := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_coth (div_pos hr hR).ne').comp r hdivR
  have hinv2 : HasDerivAt (fun ρ : ℝ ↦ 1 / ρ ^ 2) (-(2 * r) / (r ^ 2) ^ 2) r := by
    have hpow : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hdiv := (hasDerivAt_const r (1 : ℝ)).div hpow (pow_ne_zero 2 hr.ne')
    refine hdiv.congr_deriv ?_
    ring
  have hsh_ne : Real.sinh (r / R) ≠ 0 := Real.sinh_ne_zero.mpr (div_pos hr hR).ne'
  have hderiv : deriv (fun ρ ↦ (1 / ρ ^ 2) * Real.coth (ρ / R)) r =
      -(1 / r ^ 2) * (2 / r * Real.coth (r / R) + 1 / (R * Real.sinh (r / R) ^ 2)) := by
    refine (hinv2.mul hcoth).congr_deriv ?_ |>.deriv
    field_simp [hR.ne', hr.ne', hsh_ne]
    ring
  refine ⟨hderiv, fun hrR ↦ ?_⟩
  rw [hderiv]
  intro heq
  have hdiff : (r - 1 / R) / (r ^ 2 * Real.sinh (r / R) ^ 2) = 0 := by
    have h0 := sub_eq_zero.mpr heq
    convert h0 using 1
    field_simp [hR.ne', hr.ne', hsh_ne]
    ring
  have hden_ne : r ^ 2 * Real.sinh (r / R) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hr.ne') (pow_ne_zero 2 hsh_ne)
  exact hrR (sub_eq_zero.mp ((div_eq_zero_iff.mp hdiff).resolve_right hden_ne))

/-- Concrete instantiation at `r = 1`, `R = 2` (`r = 1 \ne 1 / 2 = 1 / R`) of the derivative
discrepancy for `\partial_r (r^{-2} \coth(r / R))`. -/
theorem counterexample_deriv_inv_r_sq_coth_concrete :
    deriv (fun ρ ↦ (1 / ρ ^ 2) * Real.coth (ρ / 2)) 1 =
      -(1 / (1 : ℝ) ^ 2) * (2 / 1 * Real.coth (1 / 2) + 1 / (2 * Real.sinh (1 / 2) ^ 2)) ∧
      deriv (fun ρ ↦ (1 / ρ ^ 2) * Real.coth (ρ / 2)) 1 ≠
        -(1 / (1 : ℝ) ^ 2) * (2 / 1 * Real.coth (1 / 2) + 1 / Real.sinh (1 / 2) ^ 2) := by
  have h := counterexample_deriv_inv_r_sq_coth zero_lt_one (by norm_num : (0 : ℝ) < 2)
  exact ⟨h.1, h.2 (by norm_num)⟩

/-- Counterexample showing that for all `0 < r`, `0 < R`, and `w : \mathbb{R}`, the series
`\sum_{n \in \mathbb{Z}} e^{i n w / R} e^{i n w / R}` with duplicate phase factors is not summable
over `\mathbb{Z}`, whereas replacing the first factor by `e^{-|n| r / R}` yields an
unconditionally summable Fourier series equal to `2 r R` times
`compactifiedKernelClosedForm R r w`. -/
theorem counterexample_malfra1_duplicate_phase {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    ¬ Summable (fun n : ℤ ↦
        Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))) ∧
      Summable (fun n : ℤ ↦
        ((Real.exp (-((|n| : ℝ) * r / R)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))) ∧
      (compactifiedKernelClosedForm R r w : ℂ) =
        ((1 / (2 * r * R) : ℝ) : ℂ) *
          ∑' n : ℤ, ((Real.exp (-((|n| : ℝ) * r / R)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
  have hnot : ¬ Summable (fun n : ℤ ↦
      Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))) := by
    intro hs
    have hnat : Summable (fun k : ℕ ↦
        Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (w : ℂ) / (R : ℂ)) *
          Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (w : ℂ) / (R : ℂ))) :=
      hs.comp_injective Nat.cast_injective
    have htend : Tendsto (fun k : ℕ ↦
        ‖Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (w : ℂ) / (R : ℂ)) *
          Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (w : ℂ) / (R : ℂ))‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hnat.tendsto_atTop_zero.norm
    have hnorm1 : ∀ k : ℕ,
        ‖Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (w : ℂ) / (R : ℂ)) *
          Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (w : ℂ) / (R : ℂ))‖ = 1 := by
      intro k
      have harg : Complex.I * ((k : ℤ) : ℂ) * (w : ℂ) / (R : ℂ) =
          Complex.I * (((k : ℝ) * w / R : ℝ) : ℂ) := by
        push_cast
        ring
      rw [norm_mul, harg, Complex.norm_exp_I_mul_ofReal, mul_one]
    simp_rw [hnorm1] at htend
    exact one_ne_zero (tendsto_const_nhds_iff.mp htend)
  have hfn : (fun n : ℤ ↦
      ((Real.exp (-((|n| : ℝ) * r / R)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))) =
      fun n : ℤ ↦
        ((Real.exp (-((|n| : ℝ) * (r / R))) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * ((w / R : ℝ) : ℂ)) := by
    ext n
    congr 2
    · congr 1
      ring
    · push_cast
      ring
  have hhas : HasSum
      (fun n : ℤ ↦
        ((Real.exp (-((|n| : ℝ) * r / R)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)))
      ((Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R)) : ℝ) : ℂ) := by
    rw [hfn]
    exact hasSum_exp_neg_abs_mul_cexp (div_pos hr hR) (w / R)
  refine ⟨hnot, hhas.summable, ?_⟩
  rw [hhas.tsum_eq, compactifiedKernelClosedForm_def]
  push_cast
  ring

/-- Counterexample at `m = 1`, `\hbar = 1`, `c = 1`, `\wp = 1`, `E = 1`, `\theta = 1`, `R = 1`,
`\ell = 0`, `n = 0` showing that the coefficient `\theta \wp^2 E / (2 R \hbar) = 1 / 2` of
`r^{-4}` differs from `kgTaylorCoeff 1 1 1 1 1 1 1 0 0 4 = 3 / 4` (giving distinct `r^{-4}` terms
at `r = 1 / 2`), and that subtracting the five-term inverse-power sum with coefficients
`b_0 = 0`, `b_1 = 13 / 12`, `b_2 = 5 / 3`, `b_3 = 1 / 2`, `b_4 = 1 / 2` from
`kgEffectivePotential 1 1 1 1 1 1 0 r` leaves an uncanceled `(1 / 4) r^{-4}` pole that diverges to
`+\infty` as `r \to 0^+` and is unbounded on `(0, 1)`. -/
theorem counterexample_kg_paper_b4_coeff :
    let bPaper : Fin 5 → ℝ := fun j ↦
      match j with
      | 0 => 0
      | 1 => 13 / 12
      | 2 => 5 / 3
      | 3 => 1 / 2
      | 4 => 1 / 2
    bPaper 4 = (1 : ℝ) * 1 ^ 2 * 1 / (2 * 1 * 1) ∧
      kgTaylorCoeff 1 1 1 1 1 1 1 0 0 4 = 3 / 4 ∧
      kgTaylorCoeff 1 1 1 1 1 1 1 0 0 4 / (1 / 2 : ℝ) ^ 4 ≠
        bPaper 4 / (1 / 2 : ℝ) ^ 4 ∧
      Tendsto
        (fun r : ℝ ↦
          kgEffectivePotential 1 1 1 1 1 1 0 r -
            ∑ j : Fin 5, bPaper j / r ^ (j : ℕ))
        (𝓝[>] 0) atTop ∧
      ¬ ∃ M : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1,
        |kgEffectivePotential 1 1 1 1 1 1 0 r -
          ∑ j : Fin 5, bPaper j / r ^ (j : ℕ)| ≤ M := by
  intro bPaper
  have hb4_paper : bPaper 4 = (1 : ℝ) * 1 ^ 2 * 1 / (2 * 1 * 1) := by
    dsimp only [bPaper]
    norm_num
  have hb4_true : kgTaylorCoeff 1 1 1 1 1 1 1 0 0 4 = 3 / 4 := by
    rw [kgTaylorCoeff_def]
    norm_num
  have hne_half :
      kgTaylorCoeff 1 1 1 1 1 1 1 0 0 4 / (1 / 2 : ℝ) ^ 4 ≠
        bPaper 4 / (1 / 2 : ℝ) ^ 4 := by
    rw [hb4_true, hb4_paper]
    norm_num
  have hlower : ∀ r ∈ Ioo (0 : ℝ) (1 / 4),
      (1 / 8 : ℝ) * (r ^ 4)⁻¹ ≤
        kgEffectivePotential 1 1 1 1 1 1 0 r - ∑ j : Fin 5, bPaper j / r ^ (j : ℕ) := by
    intro r ⟨hr, hr4⟩
    have hmc : 1 < r * Real.coth r := by
      rw [← Real.mulCoth_of_ne_zero hr.ne']
      exact Real.one_lt_mulCoth_of_ne_zero hr.ne'
    have hcoth : 1 / r < Real.coth r := (div_lt_iff₀ hr).mpr (by linarith)
    have hcoth_sq : (1 / r) ^ 2 < Real.coth r ^ 2 :=
      sq_lt_sq' (by linarith [one_div_pos.mpr hr]) hcoth
    have hsinh : 1 / r ^ 2 - 1 < 1 / Real.sinh r ^ 2 := by
      rw [← Real.coth_sq_sub_one hr.ne']
      have h1 : (1 / r) ^ 2 = 1 / r ^ 2 := by ring
      linarith
    have hsum : ∑ j : Fin 5, bPaper j / r ^ (j : ℕ) =
        (13 / 12) / r + (5 / 3) / r ^ 2 + (1 / 2) / r ^ 3 + (1 / 2) / r ^ 4 := by
      rw [Fin.sum_univ_five]
      dsimp only [bPaper, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    have hveff :
        3 / (4 * r ^ 4) + 1 / (4 * r ^ 3) + 3 / (4 * r ^ 2) + 1 / r ≤
          kgEffectivePotential 1 1 1 1 1 1 0 r := by
      rw [kgEffectivePotential_def, hypersphericalEigenvalue_def]
      norm_num only [Nat.cast_zero, Nat.cast_ofNat, zero_mul, neg_zero, zero_div, zero_add,
        mul_one, one_mul, one_pow, div_one]
      have ht1 : (1 / (4 * r ^ 2)) * (1 / r) ≤ (1 / (2 * r) ^ 2) * Real.coth r := by
        rw [show (2 * r) ^ 2 = 4 * r ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left hcoth.le (by positivity)
      have ht2 : (1 / (4 * r ^ 2)) * (2 / r * (1 / r) + (1 / r ^ 2 - 1)) ≤
          (1 / (2 * r) ^ 2) * (2 / r * Real.coth r + 1 / Real.sinh r ^ 2) := by
        rw [show (2 * r) ^ 2 = 4 * r ^ 2 by ring]
        have h2r : 2 / r * (1 / r) ≤ 2 / r * Real.coth r :=
          mul_le_mul_of_nonneg_left hcoth.le (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have halg : 1 / r ^ 2 + 1 / r + (1 / (4 * r ^ 2)) * (1 / r) +
          (1 / (4 * r ^ 2)) * (2 / r * (1 / r) + (1 / r ^ 2 - 1)) =
          3 / (4 * r ^ 4) + 1 / (4 * r ^ 3) + 3 / (4 * r ^ 2) + 1 / r := by
        field_simp [hr.ne']
        ring
      linarith
    have hpoly : (1 / 8 : ℝ) * (r ^ 4)⁻¹ ≤
        (3 / (4 * r ^ 4) + 1 / (4 * r ^ 3) + 3 / (4 * r ^ 2) + 1 / r) -
          ((13 / 12) / r + (5 / 3) / r ^ 2 + (1 / 2) / r ^ 3 + (1 / 2) / r ^ 4) := by
      have hnum : 0 ≤ (1 / 8 : ℝ) - (1 / 4) * r - (11 / 12) * r ^ 2 - (1 / 12) * r ^ 3 := by
        have hr2 : r ^ 2 < 1 / 16 := by nlinarith
        have hr3 : r ^ 3 < 1 / 64 := by nlinarith
        linarith
      have hdiv : 0 ≤ ((1 / 8 : ℝ) - (1 / 4) * r - (11 / 12) * r ^ 2 - (1 / 12) * r ^ 3) /
          r ^ 4 := div_nonneg hnum (by positivity)
      have heq :
          (3 / (4 * r ^ 4) + 1 / (4 * r ^ 3) + 3 / (4 * r ^ 2) + 1 / r) -
            ((13 / 12) / r + (5 / 3) / r ^ 2 + (1 / 2) / r ^ 3 + (1 / 2) / r ^ 4) -
            (1 / 8 : ℝ) * (r ^ 4)⁻¹ =
          ((1 / 8 : ℝ) - (1 / 4) * r - (11 / 12) * r ^ 2 - (1 / 12) * r ^ 3) / r ^ 4 := by
        field_simp [hr.ne']
        ring
      linarith
    rw [hsum]
    linarith
  have htend_inv4 : Tendsto (fun r : ℝ ↦ (1 / 8 : ℝ) * (r ^ 4)⁻¹) (𝓝[>] 0) atTop := by
    have hp4 : Tendsto (fun r : ℝ ↦ (r⁻¹) ^ 4) (𝓝[>] (0 : ℝ)) atTop :=
      (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_inv_nhdsGT_zero
    have hp4' : Tendsto (fun r : ℝ ↦ (r ^ 4)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      hp4.congr fun r ↦ inv_pow r 4
    exact hp4'.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8)
  have htend : Tendsto
      (fun r : ℝ ↦
        kgEffectivePotential 1 1 1 1 1 1 0 r - ∑ j : Fin 5, bPaper j / r ^ (j : ℕ))
      (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' (𝓝[>] 0)
      (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) hlower) htend_inv4
  refine ⟨hb4_paper, hb4_true, hne_half, htend, ?_⟩
  rintro ⟨M, hM⟩
  have hev_mem : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 :=
    eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)
  obtain ⟨r, hr_mem, hr_ge⟩ := (hev_mem.and ((tendsto_atTop.mp htend) (M + 1))).exists
  have habs := hM r hr_mem
  linarith [le_abs_self
    (kgEffectivePotential 1 1 1 1 1 1 0 r - ∑ j : Fin 5, bPaper j / r ^ (j : ℕ))]

end Papers.arxiv_1602_04610
