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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_1602_04610.Defs

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.RadialMoments
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Compactified `(4 + 1)`-Dimensional Radial Wavefunctions, Normalization, and Energy Spectrum

This module formalizes the exact solution of the compactified `(4 + 1)`-dimensional noncommutative
radial Schrödinger equation in terms of generalized Laguerre polynomials, the spherical `L^2`
normalization of the radial eigenfunctions, the bound-state quantization condition and first-order
energy quadratic branches, the first-order `\theta`-expansion and repaired slope of the
quantization condition, the rejection of the singular `\theta \to 0` branch, a concrete
non-degenerate `\theta \neq 0` bound-state witness, and the parameter correspondence with the
compactified `(4 + 1)`-dimensional Yukawa problem from Section 3 of Guedezounme, Kanfon, and
Samary (`arXiv:1602.04610`), building on
`PaperLib.Analysis.OrthogonalPolynomials.Laguerre.RadialMoments`.

## Main declarations

* `Papers.arxiv_1602_04610.compactifiedCoulomb4_radial_ode_zero_mode`: algebraic equivalence
  connecting the Kaluza-Klein eigenvalue `kkEigenvalue` and zero-mode Fourier potential
  `coulombFourierA` / `coulombFourierB` to the compactified `D = 4` radial differential equation.
* `Papers.arxiv_1602_04610.compactifiedRadialWave_solves_radialSchrodinger`: verification that
  `compactifiedRadialWave` solves the compactified `(4 + 1)`-dimensional radial Schrödinger
  equation under the bound-state quantization condition.
* `Papers.arxiv_1602_04610.integral_compactifiedRadialWave_sq_mul_r_sq`: spherical `L^2`
  normalization `\int_0^\infty |\psi_{n,l}(r)|^2 r^2 dr = 1` of `compactifiedRadialWave`.
* `Papers.arxiv_1602_04610.radialQuantumNumber_eq_iff`,
  `Papers.arxiv_1602_04610.radialQuantumNumber_at_zero_theta`: algebraic equivalence between the
  radial quantum number relation and its squared dispersion form, and exact satisfaction at
  `\theta = 0` by `compactifiedEnergySpectrum`.
* `Papers.arxiv_1602_04610.hasDerivAt_quantization_dispersion_theta`,
  `Papers.arxiv_1602_04610.hasDerivAt_radialQuantumNumber_const_and_repaired`,
  `Papers.arxiv_1602_04610.firstOrder_energy_quadratic_roots`: first-order `\theta` Taylor
  quadratic of the squared dispersion relation, comparison with the truncated-discriminant
  branches `energyBranch1` and `energyBranch2`, nonzero `O(\theta)` residual at constant `E_1`,
  and exact `O(\theta^2)` cancellation for the repaired first-order energy.
* `Papers.arxiv_1602_04610.compactifiedEnergySpectrum_eq_kk_add_reduced`: decomposition of the
  physical energy spectrum into Kaluza-Klein and reduced-dimension parts.
* `Papers.arxiv_1602_04610.tendsto_energyBranch2_at_zero`,
  `Papers.arxiv_1602_04610.tendsto_compactifiedEnergySpectrum_at_zero`: singular divergence of
  `energyBranch2` as `\theta \to 0` contrasted with `\theta`-independence of
  `compactifiedEnergySpectrum`.
* `Papers.arxiv_1602_04610.exists_nondegenerate_compactified_boundState`: non-degenerate
  `\theta = 1 / 10 \neq 0` bound-state existence witness via the Intermediate Value Theorem.
* `Papers.arxiv_1602_04610.yukawa_compactified_spectrum_correspondence`: parameter mapping and
  radial Schrödinger / spectrum correspondence for the `D = 4` compactified Yukawa problem.

## Source correspondence

* `DLK-Reponse.tex` (`arXiv:1602.04610`):
  - Lines 322-343: `compactifiedCoulomb4_radial_ode_zero_mode`,
    `compactifiedRadialWave_solves_radialSchrodinger`,
    `integral_compactifiedRadialWave_sq_mul_r_sq`,
    `exists_nondegenerate_compactified_boundState`.
  - Lines 345-370:
    `radialQuantumNumber_eq_iff`, `radialQuantumNumber_at_zero_theta`,
    `hasDerivAt_quantization_dispersion_theta`,
    `hasDerivAt_radialQuantumNumber_const_and_repaired`, `firstOrder_energy_quadratic_roots`,
    `compactifiedEnergySpectrum_eq_kk_add_reduced`, `tendsto_energyBranch2_at_zero`,
    `tendsto_compactifiedEnergySpectrum_at_zero`.
  - Lines 431-435: `yukawa_compactified_spectrum_correspondence`.

## Formalization Notes

* In `DLK-Reponse.tex` lines 346-360, expanding the squared quantization relation to first order
  in `\theta`
  yields `A E^2 - (1 + A E_{\mathrm{KK}}) E + E_1 = 0`, whereas `energyBranch1` (`E_1`) and
  `energyBranch2` are the roots of `A E^2 - (1 + A E_{\mathrm{KK}}) E + E_1 (1 + A \Delta) = 0`
  obtained by truncating the discriminant square root at `O(\theta)` before dividing by `2 A`.
  Consequently, holding `E = E_1` constant leaves a nonzero `O(\theta)` derivative
  `\zeta E_1 / (\hbar s)` in `radialQuantumNumber` whenever `E_1 \neq 0`, while the repaired
  first-order energy `E_1 - \theta (4 \zeta \Delta E_1 / (\hbar s (2 l + 1 + s)))` cancels the
  `O(\theta)` variation (`hasDerivAt_quantization_dispersion_theta`,
  `hasDerivAt_radialQuantumNumber_const_and_repaired`).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_1602_04610

/-! ### Generalized Laguerre Radial Schrödinger Solution and Spherical Normalization -/

section RadialODE

private lemma compactifiedRadialWave_eq_eigenfunction (m hbar q_e θ E R : ℝ) (ℓ l : ℕ) :
    let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
    let a := Real.sqrt (4 * (hypersphericalEigenvalue 4 ℓ - ζ * E * θ / hbar) + 1)
    compactifiedRadialWave m hbar q_e θ E R ℓ l =
      Polynomial.genLaguerreRadialEigenfunction a ζ l := by
  intro ζ a
  ext r
  rw [compactifiedRadialWave_def, Polynomial.genLaguerreRadialEigenfunction_def,
    Polynomial.genLaguerreRadialProfile_def]
  dsimp only [ζ, a]
  ring

/-- For nonzero mass, Planck constant, compactification radius, and radial coordinate, the
compactified `(4 + 1)`-dimensional radial Schrödinger eigenvalue equation with Kaluza-Klein
kinetic eigenvalue `kkEigenvalue R n` and zero-mode Fourier potential
`coulombFourierA q_e R r 0 + (θ * E / hbar) * coulombFourierB q_e R r 0` is algebraically
equivalent to the reduced confluent radial differential equation. -/
theorem compactifiedCoulomb4_radial_ode_zero_mode
    {m hbar R r : ℝ} (hm : m ≠ 0) (hhbar : hbar ≠ 0) (hR : R ≠ 0) (hr : r ≠ 0)
    (q_e E θ : ℝ) (ℓ : ℕ) (n : ℤ) (ψ : ℝ → ℝ) :
    -(hbar ^ 2 / (2 * m)) *
        (deriv (deriv ψ) r + (2 / r) * deriv ψ r -
          hypersphericalEigenvalue 4 ℓ / r ^ 2 * ψ r + kkEigenvalue R n * ψ r) +
      (coulombFourierA q_e R r 0 + (θ * E / hbar) * coulombFourierB q_e R r 0) * ψ r =
      E * ψ r ↔
      deriv (deriv ψ) r + (2 / r) * deriv ψ r +
        (-(n : ℝ) ^ 2 / R ^ 2 + 2 * m * E / hbar ^ 2 +
          ((2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)) / r -
          (hypersphericalEigenvalue 4 ℓ -
            ((2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)) * E * θ / hbar) / r ^ 2) * ψ r = 0 := by
  rw [kkEigenvalue_def, coulombFourierA_def, coulombFourierB_def]
  simp only [abs_zero, Int.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one,
    add_zero]
  have hc : -(hbar ^ 2 / (2 * m)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hhbar) (mul_ne_zero two_ne_zero hm))
  have hrel :
      -(hbar ^ 2 / (2 * m)) *
          (deriv (deriv ψ) r + (2 / r) * deriv ψ r -
            hypersphericalEigenvalue 4 ℓ / r ^ 2 * ψ r + -((n : ℝ) ^ 2 / R ^ 2) * ψ r) +
        (-(q_e ^ 2 / (2 * r * R)) + θ * E / hbar * -(q_e ^ 2 / (2 * R * r ^ 2))) * ψ r -
        E * ψ r =
      -(hbar ^ 2 / (2 * m)) *
        (deriv (deriv ψ) r + (2 / r) * deriv ψ r +
          (-(n : ℝ) ^ 2 / R ^ 2 + 2 * m * E / hbar ^ 2 +
            ((2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)) / r -
            (hypersphericalEigenvalue 4 ℓ -
              ((2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)) * E * θ / hbar) / r ^ 2) * ψ r) := by
    field_simp [hm, hhbar, hR, hr]
    ring
  rw [← sub_eq_zero, hrel, mul_eq_zero]
  simp [hc]

/-- Under physical parameter positivity, nonzero charge, sub-threshold bound-state energy
`E < (\hbar^2 / (2 m)) (n^2 / R^2)`, and the bound-state quantization condition
`l = radialQuantumNumber m hbar q_e θ E R ℓ n`, the normalized wavefunction
`compactifiedRadialWave m hbar q_e θ E R ℓ l` solves the compactified `(4 + 1)`-dimensional
radial Schrödinger equation for all `r > 0`. -/
theorem compactifiedRadialWave_solves_radialSchrodinger
    (m hbar q_e θ E R : ℝ) (ℓ l : ℕ) (n : ℤ)
    (hm : 0 < m) (hhbar : 0 < hbar) (hq : q_e ≠ 0) (hR : 0 < R)
    (hνθ : 0 < 4 * (hypersphericalEigenvalue 4 ℓ -
      ((2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)) * E * θ / hbar) + 1)
    (hE : E < (hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2))
    (hl : (l : ℝ) = radialQuantumNumber m hbar q_e θ E R ℓ n) :
    let ψ := compactifiedRadialWave m hbar q_e θ E R ℓ l
    let αsq := 2 * m * E / hbar ^ 2
    let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
    let νθsq := hypersphericalEigenvalue 4 ℓ - ζ * E * θ / hbar
    ∀ r : ℝ, 0 < r →
      DifferentiableAt ℝ ψ r ∧
      DifferentiableAt ℝ (deriv ψ) r ∧
      deriv (deriv ψ) r + (2 / r) * deriv ψ r +
        (-(n : ℝ) ^ 2 / R ^ 2 + αsq + ζ / r - νθsq / r ^ 2) * ψ r = 0 := by
  intro ψ αsq ζ νθsq r hr
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  let a := Real.sqrt (4 * νθsq + 1)
  have ha_gt : -1 < a := by linarith [Real.sqrt_nonneg (4 * νθsq + 1)]
  have hψ_eq : ψ = Polynomial.genLaguerreRadialEigenfunction a ζ l :=
    compactifiedRadialWave_eq_eigenfunction m hbar q_e θ E R ℓ l
  rw [hψ_eq]
  obtain ⟨hd1, hd2, hode⟩ := Polynomial.genLaguerreRadialEigenfunction_ode ha_gt ζ l hr
  refine ⟨hd1, hd2, ?_⟩
  let κ := ζ / (2 * (l : ℝ) + a + 1)
  have ha_sq : a ^ 2 = 4 * νθsq + 1 := Real.sq_sqrt hνθ.le
  have hdisc : 0 < (n : ℝ) ^ 2 - αsq * R ^ 2 := by
    have hmul : 0 < (2 * m * R ^ 2 / hbar ^ 2) *
        ((hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2) - E) :=
      mul_pos (by positivity) (sub_pos.mpr hE)
    refine hmul.trans_eq ?_
    dsimp only [αsq]; field_simp [hm.ne', hhbar.ne', hR.ne']
  let d := Real.sqrt ((n : ℝ) ^ 2 - αsq * R ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc
  have hd_sq : d ^ 2 = (n : ℝ) ^ 2 - αsq * R ^ 2 := Real.sq_sqrt hdisc.le
  have hquant : 2 * (l : ℝ) + a + 1 = ζ * R / d := by
    have hl' : (l : ℝ) = -(1 / 2) - (1 / 2) * a + ζ * R / (2 * d) := by
      rw [radialQuantumNumber_def] at hl; simpa only [αsq, ζ, νθsq, a, d] using hl
    linarith [show ζ * R / (2 * d) = (ζ * R / d) / 2 by ring]
  have hκ_eq : κ = d / R := by
    dsimp only [κ]; rw [hquant]; field_simp [hζ.ne', hR.ne', hd_pos.ne']
  have hcoeff1 : -(ζ / (2 * (l : ℝ) + a + 1)) ^ 2 = -(n : ℝ) ^ 2 / R ^ 2 + αsq := by
    change -κ ^ 2 = _
    rw [hκ_eq, div_pow, hd_sq]; field_simp [hR.ne']; ring
  have hcoeff3 : (a ^ 2 - 1) / (4 * r ^ 2) = νθsq / r ^ 2 := by
    rw [ha_sq]; field_simp [hr.ne']; ring
  rwa [hcoeff1, hcoeff3] at hode

/-- Spherical `L^2` normalization `\int_0^\infty |\psi_{n,l}(r)|^2 r^2 dr = 1` of the compactified
`(4 + 1)`-dimensional radial wavefunction `compactifiedRadialWave m hbar q_e θ E R ℓ l` for
positive mass, Planck constant, and compactification radius and nonzero charge. -/
theorem integral_compactifiedRadialWave_sq_mul_r_sq (m hbar q_e θ E R : ℝ) (ℓ l : ℕ)
    (hm : 0 < m) (hhbar : 0 < hbar) (hq : q_e ≠ 0) (hR : 0 < R) :
    ∫ r in Set.Ioi (0 : ℝ), (compactifiedRadialWave m hbar q_e θ E R ℓ l r) ^ 2 * r ^ 2 = 1 := by
  let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
  let a := Real.sqrt (4 * (hypersphericalEigenvalue 4 ℓ - ζ * E * θ / hbar) + 1)
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have ha : -1 < a := by linarith
  rw [compactifiedRadialWave_eq_eigenfunction m hbar q_e θ E R ℓ l]
  exact Polynomial.integral_genLaguerreRadialEigenfunction_sq_mul_sq ha hζ l

end RadialODE

/-! ### Energy Spectrum Derivation, Branch Selection, and Yukawa Correspondence -/

section EnergySpectrum

private lemma hypersphericalEigenvalue_four_nonneg (ℓ : ℕ) :
    0 ≤ hypersphericalEigenvalue 4 ℓ := by
  rw [hypersphericalEigenvalue_def]
  ring_nf
  positivity

/-- Equivalence between the bound-state radial quantum number relation
`l = radialQuantumNumber m hbar q_e θ E R ℓ n` and its squared dispersion form
`(2 l + 1 + \sqrt{4 \nu_\theta^2 + 1})^2 (n^2 / R^2 - \alpha^2) = \zeta^2` for `m > 0`,
`\hbar > 0`, `R > 0`, and `n^2 - \alpha^2 R^2 > 0`. -/
theorem radialQuantumNumber_eq_iff (m hbar q_e θ E R : ℝ) (ℓ l : ℕ) (n : ℤ)
    (hm : 0 < m) (hhbar : 0 < hbar) (hR : 0 < R)
    (hdisc : 0 < (n : ℝ) ^ 2 - (2 * m * E / hbar ^ 2) * R ^ 2) :
    (l : ℝ) = radialQuantumNumber m hbar q_e θ E R ℓ n ↔
      (2 * (l : ℝ) + 1 +
          Real.sqrt (4 * (hypersphericalEigenvalue 4 ℓ -
            ((2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)) * E * θ / hbar) + 1)) ^ 2 *
        ((n : ℝ) ^ 2 / R ^ 2 - 2 * m * E / hbar ^ 2) =
        ((2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)) ^ 2 := by
  let αsq := 2 * m * E / hbar ^ 2
  let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
  let νθsq := hypersphericalEigenvalue 4 ℓ - ζ * E * θ / hbar
  let a := Real.sqrt (4 * νθsq + 1)
  let d := Real.sqrt ((n : ℝ) ^ 2 - αsq * R ^ 2)
  have hζ : 0 ≤ ζ :=
    div_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hm.le) (sq_nonneg q_e))
        (sq_pos_of_pos hhbar).le)
      (mul_nonneg zero_le_two hR.le)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hd : 0 < d := Real.sqrt_pos.mpr hdisc
  have hd_sq : d ^ 2 = (n : ℝ) ^ 2 - αsq * R ^ 2 := Real.sq_sqrt hdisc.le
  have hK : 0 < 2 * (l : ℝ) + 1 + a := by positivity
  have hKd : 0 < (2 * (l : ℝ) + 1 + a) * d := mul_pos hK hd
  have hζR : 0 ≤ ζ * R := mul_nonneg hζ hR.le
  have step1 : (l : ℝ) = -(1 / 2) - (1 / 2) * a + ζ * R / (2 * d) ↔
      (2 * (l : ℝ) + 1 + a) * d = ζ * R := by
    constructor
    · intro h
      have hdiv : 2 * (l : ℝ) + 1 + a = ζ * R / d := by
        linarith [show ζ * R / (2 * d) = (ζ * R / d) / 2 by ring]
      exact (eq_div_iff hd.ne').mp hdiv
    · intro h
      have hdiv : 2 * (l : ℝ) + 1 + a = ζ * R / d := (eq_div_iff hd.ne').mpr h
      linarith [show ζ * R / (2 * d) = (ζ * R / d) / 2 by ring]
  have step2 : (2 * (l : ℝ) + 1 + a) * d = ζ * R ↔
      ((2 * (l : ℝ) + 1 + a) * d) ^ 2 = (ζ * R) ^ 2 :=
    ⟨fun h ↦ by rw [h], fun h ↦ (sq_eq_sq₀ hKd.le hζR).mp h⟩
  have step3 : ((2 * (l : ℝ) + 1 + a) * d) ^ 2 = (ζ * R) ^ 2 ↔
      (2 * (l : ℝ) + 1 + a) ^ 2 * ((n : ℝ) ^ 2 / R ^ 2 - αsq) = ζ ^ 2 := by
    have hmul : ((2 * (l : ℝ) + 1 + a) * d) ^ 2 =
        (2 * (l : ℝ) + 1 + a) ^ 2 * ((n : ℝ) ^ 2 - αsq * R ^ 2) := by
      rw [mul_pow, hd_sq]
    rw [hmul, mul_pow]
    have hRne : R ≠ 0 := hR.ne'
    constructor
    · intro h
      calc (2 * (l : ℝ) + 1 + a) ^ 2 * ((n : ℝ) ^ 2 / R ^ 2 - αsq)
          = ((2 * (l : ℝ) + 1 + a) ^ 2 * ((n : ℝ) ^ 2 - αsq * R ^ 2)) / R ^ 2 := by
            field_simp [hRne]
        _ = (ζ ^ 2 * R ^ 2) / R ^ 2 := by rw [h]
        _ = ζ ^ 2 := by field_simp [hRne]
    · intro h
      calc (2 * (l : ℝ) + 1 + a) ^ 2 * ((n : ℝ) ^ 2 - αsq * R ^ 2)
          = ((2 * (l : ℝ) + 1 + a) ^ 2 * ((n : ℝ) ^ 2 / R ^ 2 - αsq)) * R ^ 2 := by
            field_simp [hRne]
        _ = ζ ^ 2 * R ^ 2 := by rw [h]
  rw [radialQuantumNumber_def]
  simpa only [αsq, ζ, νθsq, a, d] using step1.trans (step2.trans step3)

/-- At `\theta = 0`, the physical first-order energy `compactifiedEnergySpectrum m hbar q_e R ℓ l n`
lies strictly below the Kaluza-Klein continuum threshold `(\hbar^2 / (2 m)) (n^2 / R^2)` and
satisfies the bound-state radial quantum number relation `radialQuantumNumber = l` identically. -/
theorem radialQuantumNumber_at_zero_theta (m hbar q_e R : ℝ) (ℓ l : ℕ) (n : ℤ)
    (hm : 0 < m) (hhbar : 0 < hbar) (hq : q_e ≠ 0) (hR : 0 < R) :
    let E₁ := compactifiedEnergySpectrum m hbar q_e R ℓ l n
    E₁ < (hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2) ∧
    radialQuantumNumber m hbar q_e 0 E₁ R ℓ n = (l : ℝ) := by
  intro E₁
  let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
  let lam4 := hypersphericalEigenvalue 4 ℓ
  let s := Real.sqrt (1 + 4 * lam4)
  let K := 2 * (l : ℝ) + 1 + s
  have hlam : 0 ≤ lam4 := hypersphericalEigenvalue_four_nonneg ℓ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hζ_pos : 0 < ζ := by dsimp only [ζ]; positivity
  have hE₁_eq : E₁ = (hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2 - ζ ^ 2 / K ^ 2) := by
    dsimp only [E₁, ζ, lam4, s, K]; rw [compactifiedEnergySpectrum_def, energyBranch1_def]
  have hsub_pos : 0 < (hbar ^ 2 / (2 * m)) * (ζ ^ 2 / K ^ 2) := by positivity
  refine ⟨by linarith [show E₁ = (hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2) -
      (hbar ^ 2 / (2 * m)) * (ζ ^ 2 / K ^ 2) by rw [hE₁_eq]; ring], ?_⟩
  rw [radialQuantumNumber_def]
  have hdisc_eq : (n : ℝ) ^ 2 - (2 * m * E₁ / hbar ^ 2) * R ^ 2 = (ζ * R / K) ^ 2 := by
    rw [hE₁_eq]; field_simp [hm.ne', hhbar.ne', hR.ne', hK_pos.ne']; ring
  have hsqrt_d : Real.sqrt ((n : ℝ) ^ 2 - (2 * m * E₁ / hbar ^ 2) * R ^ 2) = ζ * R / K := by
    rw [hdisc_eq, Real.sqrt_sq (by positivity)]
  have hsqrt_lam : Real.sqrt (4 * (lam4 - ζ * E₁ * 0 / hbar) + 1) = s := by
    dsimp only [s]; congr 1; ring
  change -(1 / 2) - (1 / 2) * Real.sqrt (4 * (lam4 - ζ * E₁ * 0 / hbar) + 1) +
      ζ * R / (2 * Real.sqrt ((n : ℝ) ^ 2 - (2 * m * E₁ / hbar ^ 2) * R ^ 2)) = (l : ℝ)
  rw [hsqrt_lam, hsqrt_d]
  dsimp only [K]
  field_simp [hζ_pos.ne', hR.ne', hK_pos.ne']
  ring

/-- Sum, product, and quadratic factorization identities for the two energy branches
`energyBranch1` and `energyBranch2` arising from the first-order `\theta`-expanded
quantization equation. -/
theorem firstOrder_energy_quadratic_roots (m hbar q_e θ R : ℝ) (ℓ l : ℕ) (n : ℤ)
    (hm : m ≠ 0) (hhbar : hbar ≠ 0) (hq : q_e ≠ 0) (hθ : θ ≠ 0) (hR : R ≠ 0) :
    let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
    let s := Real.sqrt (1 + 4 * hypersphericalEigenvalue 4 ℓ)
    let K := 2 * (l : ℝ) + 1
    let E₁ := energyBranch1 m hbar q_e R ℓ l n
    let E₂ := energyBranch2 m hbar q_e θ R ℓ l
    let A := 4 * ζ * θ / (hbar * s * (K + s))
    let Δ := (hbar ^ 2 / (2 * m)) * (ζ ^ 2 / (K + s) ^ 2)
    E₁ + E₂ = (hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2) + (hbar * s / (4 * θ * ζ)) * (K + s) ∧
    E₁ * E₂ = E₁ * ((hbar * s / (4 * θ * ζ)) * (K + s)) + E₁ * Δ ∧
    (∀ E : ℝ, A * (E - E₁) * (E - E₂) =
      A * E ^ 2 - (1 + A * ((hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2))) * E +
        E₁ * (1 + A * Δ)) ∧
    (∀ E : ℝ, A * E ^ 2 - (1 + A * ((hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2))) * E +
      E₁ * (1 + A * Δ) = 0 ↔ E = E₁ ∨ E = E₂) := by
  intro ζ s K E₁ E₂ A Δ
  have hlam : 0 ≤ hypersphericalEigenvalue 4 ℓ := hypersphericalEigenvalue_four_nonneg ℓ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hKs_pos : 0 < K + s := by dsimp only [K]; positivity
  have hζ_ne : ζ ≠ 0 := by dsimp only [ζ]; positivity [pow_ne_zero 2 hq, pow_ne_zero 2 hhbar]
  have hA_ne : A ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hζ_ne) hθ)
    (mul_ne_zero (mul_ne_zero hhbar hs_pos.ne') hKs_pos.ne')
  have hA_inv : 1 / A = (hbar * s / (4 * θ * ζ)) * (K + s) := by
    dsimp only [A]; field_simp [hhbar, hs_pos.ne', hKs_pos.ne', hθ, hζ_ne]
  have hE₂ : E₂ = Δ + 1 / A := by rw [hA_inv]; dsimp only [E₂, Δ]; rw [energyBranch2_def]
  have hsum : E₁ + E₂ =
      (hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2) + (hbar * s / (4 * θ * ζ)) * (K + s) := by
    dsimp only [E₁, E₂]; rw [energyBranch1_def, energyBranch2_def]; dsimp only [ζ, s, K]; ring
  have hprod : E₁ * E₂ = E₁ * ((hbar * s / (4 * θ * ζ)) * (K + s)) + E₁ * Δ := by
    rw [hE₂, hA_inv]; ring
  have hfac : ∀ E : ℝ, A * (E - E₁) * (E - E₂) =
      A * E ^ 2 - (1 + A * ((hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2))) * E +
        E₁ * (1 + A * Δ) := fun E ↦ by
    have hE₁_add : E₁ + Δ = (hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2) := by
      dsimp only [E₁, Δ]; rw [energyBranch1_def]; dsimp only [ζ, s, K]; ring
    rw [← hE₁_add, hE₂]
    calc A * (E - E₁) * (E - (Δ + 1 / A))
        = A * E ^ 2 - (A * (1 / A) + A * (E₁ + Δ)) * E + E₁ * (A * (1 / A) + A * Δ) := by ring
      _ = A * E ^ 2 - (1 + A * (E₁ + Δ)) * E + E₁ * (1 + A * Δ) := by rw [mul_one_div_cancel hA_ne]
  refine ⟨hsum, hprod, hfac, fun E ↦ ?_⟩
  rw [← hfac E, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [hA_ne]

/-- First-order `\theta`-expansion of the squared bound-state dispersion function
`F(\theta, E) = (2 l + 1 + \sqrt{4 \nu_\theta^2 + 1})^2 (n^2 / R^2 - 2 m E / \hbar^2) - \zeta^2`
at `\theta = 0`: its `\theta`-derivative at `\theta = 0` yields the first-order Taylor polynomial
vanishing condition `A E^2 - (1 + A E_{\mathrm{KK}}) E + E_1 = 0`, whereas replacing the constant
term `E_1` by `E_1 (1 + A \Delta)` yields the quadratic with roots `E_1` and `energyBranch2`. -/
theorem hasDerivAt_quantization_dispersion_theta (m hbar q_e R : ℝ) (ℓ l : ℕ) (n : ℤ)
    (hm : 0 < m) (hhbar : 0 < hbar) (hq : q_e ≠ 0) (hR : 0 < R) :
    let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
    let lam4 := hypersphericalEigenvalue 4 ℓ
    let s := Real.sqrt (1 + 4 * lam4)
    let K := 2 * (l : ℝ) + 1 + s
    let E_KK := (hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2)
    let Δ := (hbar ^ 2 / (2 * m)) * (ζ ^ 2 / K ^ 2)
    let E₁ := compactifiedEnergySpectrum m hbar q_e R ℓ l n
    let F : ℝ → ℝ → ℝ := fun θ E ↦
      (2 * (l : ℝ) + 1 + Real.sqrt (4 * (lam4 - ζ * E * θ / hbar) + 1)) ^ 2 *
        ((n : ℝ) ^ 2 / R ^ 2 - 2 * m * E / hbar ^ 2) - ζ ^ 2
    let F'₀ : ℝ → ℝ := fun E ↦
      -(4 * K * ζ * E / (hbar * s)) * ((n : ℝ) ^ 2 / R ^ 2 - 2 * m * E / hbar ^ 2)
    (∀ E : ℝ, HasDerivAt (fun θ ↦ F θ E) (F'₀ E) 0) ∧
    (∀ θ E : ℝ,
      let A := 4 * ζ * θ / (hbar * s * K)
      F 0 E + θ * deriv (fun θ' ↦ F θ' E) 0 =
        (2 * m * K ^ 2 / hbar ^ 2) * (A * E ^ 2 - (1 + A * E_KK) * E + E₁)) ∧
    (∀ θ E : ℝ,
      let A := 4 * ζ * θ / (hbar * s * K)
      F 0 E + θ * deriv (fun θ' ↦ F θ' E) 0 = 0 ↔
        A * E ^ 2 - (1 + A * E_KK) * E + E₁ = 0) ∧
    (∀ θ E : ℝ, θ ≠ 0 →
      let A := 4 * ζ * θ / (hbar * s * K)
      A * E ^ 2 - (1 + A * E_KK) * E + E₁ * (1 + A * Δ) = 0 ↔
        E = E₁ ∨ E = energyBranch2 m hbar q_e θ R ℓ l) := by
  intro ζ lam4 s K E_KK Δ E₁ F F'₀
  have hlam : 0 ≤ lam4 := hypersphericalEigenvalue_four_nonneg ℓ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hderiv : ∀ E : ℝ, HasDerivAt (fun θ ↦ F θ E) (F'₀ E) 0 := fun E ↦ by
    have hg0_pos : 0 < 4 * (lam4 - ζ * E * 0 / hbar) + 1 := by
      rw [mul_zero, zero_div, sub_zero]; linarith
    have hsqrt_eq : Real.sqrt (4 * (lam4 - ζ * E * 0 / hbar) + 1) = s := by
      dsimp only [s]; congr 1; ring
    have hlin : HasDerivAt (fun θ : ℝ ↦ ζ * E * θ / hbar) ((ζ * E / hbar) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (ζ * E / hbar)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun θ ↦ by dsimp; ring)
    have hg := (((hasDerivAt_const (0 : ℝ) lam4).sub hlin).const_mul 4).add
      (hasDerivAt_const (0 : ℝ) 1)
    have hu := (hasDerivAt_const (0 : ℝ) (2 * (l : ℝ) + 1)).add (hg.sqrt hg0_pos.ne')
    have hF0 := ((hu.mul hu).mul_const ((n : ℝ) ^ 2 / R ^ 2 - 2 * m * E / hbar ^ 2)).sub
      (hasDerivAt_const (0 : ℝ) (ζ ^ 2))
    have hF : HasDerivAt (fun θ ↦ F θ E) _ 0 :=
      hF0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ by
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, F, sq])
    refine hF.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hsqrt_eq]
    dsimp only [F'₀, K]
    field_simp [hhbar.ne', hs_pos.ne']
    ring
  have hpoly : ∀ θ E : ℝ,
      let A := 4 * ζ * θ / (hbar * s * K)
      F 0 E + θ * deriv (fun θ' ↦ F θ' E) 0 =
        (2 * m * K ^ 2 / hbar ^ 2) * (A * E ^ 2 - (1 + A * E_KK) * E + E₁) := fun θ E ↦ by
    intro A
    rw [(hderiv E).deriv]
    have hsqrt_eq : Real.sqrt (4 * (lam4 - ζ * E * 0 / hbar) + 1) = s := by
      dsimp only [s]; congr 1; ring
    dsimp only [F, F'₀, A, E_KK, E₁]
    rw [hsqrt_eq, compactifiedEnergySpectrum_def, energyBranch1_def]
    dsimp only [ζ, lam4, s, K]
    field_simp [hm.ne', hhbar.ne', hR.ne', hs_pos.ne', hK_pos.ne']
    ring
  have hiff : ∀ θ E : ℝ,
      let A := 4 * ζ * θ / (hbar * s * K)
      F 0 E + θ * deriv (fun θ' ↦ F θ' E) 0 = 0 ↔
        A * E ^ 2 - (1 + A * E_KK) * E + E₁ = 0 := fun θ E ↦ by
    intro A
    have hpref : 2 * m * K ^ 2 / hbar ^ 2 ≠ 0 := by positivity
    rw [hpoly θ E, mul_eq_zero]
    simp [hpref, A]
  refine ⟨hderiv, hpoly, hiff, fun θ E hθ ↦ ?_⟩
  have hquad := (firstOrder_energy_quadratic_roots m hbar q_e θ R ℓ l n
    hm.ne' hhbar.ne' hq hθ hR.ne').2.2.2 E
  dsimp only [E₁, E_KK, Δ]
  rw [compactifiedEnergySpectrum_def]
  simpa only [ζ, lam4, s, K, add_assoc] using hquad

private lemma hasDerivAt_radialQuantumNumber_comp_zero
    (m hbar q_e R : ℝ) (ℓ l : ℕ) (n : ℤ)
    (hm : 0 < m) (hhbar : 0 < hbar) (hq : q_e ≠ 0) (hR : 0 < R)
    {E : ℝ → ℝ} {E' : ℝ}
    (hE0 : E 0 = compactifiedEnergySpectrum m hbar q_e R ℓ l n)
    (hE : HasDerivAt E E' 0) :
    let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
    let lam4 := hypersphericalEigenvalue 4 ℓ
    let s := Real.sqrt (1 + 4 * lam4)
    let K := 2 * (l : ℝ) + 1 + s
    let Δ := (hbar ^ 2 / (2 * m)) * (ζ ^ 2 / K ^ 2)
    let E₁ := compactifiedEnergySpectrum m hbar q_e R ℓ l n
    HasDerivAt (fun θ ↦ radialQuantumNumber m hbar q_e θ (E θ) R ℓ n)
      (ζ * E₁ / (hbar * s) + (K / (4 * Δ)) * E') 0 := by
  intro ζ lam4 s K Δ E₁
  have hlam : 0 ≤ lam4 := hypersphericalEigenvalue_four_nonneg ℓ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hζ_pos : 0 < ζ := by dsimp only [ζ]; positivity
  have hterm1 : HasDerivAt (fun θ : ℝ ↦ ζ * E θ * θ / hbar)
      ((ζ / hbar) * (E' * 0 + E 0 * 1)) 0 :=
    ((hE.mul (hasDerivAt_id (0 : ℝ))).const_mul (ζ / hbar)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ ↦ by dsimp; ring)
  have hg1 := (((hasDerivAt_const (0 : ℝ) lam4).sub hterm1).const_mul 4).add
    (hasDerivAt_const (0 : ℝ) 1)
  have hg1_pos : 0 < 4 * (lam4 - ζ * E 0 * 0 / hbar) + 1 := by
    rw [mul_zero, zero_div, sub_zero]; linarith
  have hsqrt1_eq : Real.sqrt (4 * (lam4 - ζ * E 0 * 0 / hbar) + 1) = s := by
    dsimp only [s]; congr 1; ring
  have hp1 := (hasDerivAt_const (0 : ℝ) (-(1 / 2 : ℝ))).sub
    ((hg1.sqrt hg1_pos.ne').const_mul (1 / 2 : ℝ))
  have hterm2 : HasDerivAt (fun θ : ℝ ↦ 2 * m * E θ / hbar ^ 2 * R ^ 2)
      ((2 * m * R ^ 2 / hbar ^ 2) * E') 0 :=
    (hE.const_mul (2 * m * R ^ 2 / hbar ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ ↦ by dsimp; ring)
  have hg2 := (hasDerivAt_const (0 : ℝ) ((n : ℝ) ^ 2)).sub hterm2
  have hg2_eq : (n : ℝ) ^ 2 - 2 * m * E 0 / hbar ^ 2 * R ^ 2 = (ζ * R / K) ^ 2 := by
    rw [hE0, compactifiedEnergySpectrum_def, energyBranch1_def]
    dsimp only [ζ, lam4, s, K]; field_simp [hm.ne', hhbar.ne', hR.ne', hK_pos.ne']; ring
  have hd0_pos : 0 < ζ * R / K := by positivity
  have hg2_pos : 0 < (n : ℝ) ^ 2 - 2 * m * E 0 / hbar ^ 2 * R ^ 2 := by rw [hg2_eq]; positivity
  have hsqrt2_eq : Real.sqrt ((n : ℝ) ^ 2 - 2 * m * E 0 / hbar ^ 2 * R ^ 2) = ζ * R / K := by
    rw [hg2_eq, Real.sqrt_sq hd0_pos.le]
  have hd0_ne : 2 * Real.sqrt ((n : ℝ) ^ 2 - 2 * m * E 0 / hbar ^ 2 * R ^ 2) ≠ 0 := by
    rw [hsqrt2_eq]; positivity
  have hp2 := (hasDerivAt_const (0 : ℝ) (ζ * R)).fun_div
    ((hg2.sqrt hg2_pos.ne').const_mul (2 : ℝ)) hd0_ne
  have hsum : HasDerivAt (fun θ : ℝ ↦ radialQuantumNumber m hbar q_e θ (E θ) R ℓ n) _ 0 :=
    (hp1.add hp2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, radialQuantumNumber_def, lam4, ζ])
  refine hsum.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [hsqrt1_eq, hsqrt2_eq, hE0]
  dsimp only [E₁, Δ]
  field_simp [hm.ne', hhbar.ne', hR.ne', hζ_pos.ne', hs_pos.ne', hK_pos.ne']
  ring

/-- First-order `\theta`-sensitivity of `radialQuantumNumber` around `\theta = 0`: holding
`E = E_1` constant leaves derivative `\zeta E_1 / (\hbar s)` at `\theta = 0` (nonzero whenever
`E_1 \neq 0`), whereas the repaired first-order energy
`E_{\mathrm{corr}}(\theta) = E_1 - \theta (4 \zeta \Delta E_1 / (\hbar s (2 l + 1 + s)))` cancels
the `O(\theta)` variation so that `radialQuantumNumber` has zero derivative at `\theta = 0`. -/
theorem hasDerivAt_radialQuantumNumber_const_and_repaired
    (m hbar q_e R : ℝ) (ℓ l : ℕ) (n : ℤ)
    (hm : 0 < m) (hhbar : 0 < hbar) (hq : q_e ≠ 0) (hR : 0 < R) :
    let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
    let lam4 := hypersphericalEigenvalue 4 ℓ
    let s := Real.sqrt (1 + 4 * lam4)
    let K := 2 * (l : ℝ) + 1 + s
    let Δ := (hbar ^ 2 / (2 * m)) * (ζ ^ 2 / K ^ 2)
    let E₁ := compactifiedEnergySpectrum m hbar q_e R ℓ l n
    let E_corr : ℝ → ℝ := fun θ ↦ E₁ - θ * (4 * ζ * Δ * E₁ / (hbar * s * K))
    HasDerivAt (fun θ ↦ radialQuantumNumber m hbar q_e θ E₁ R ℓ n)
      (ζ * E₁ / (hbar * s)) 0 ∧
    (E₁ ≠ 0 → ζ * E₁ / (hbar * s) ≠ 0) ∧
    HasDerivAt (fun θ ↦ radialQuantumNumber m hbar q_e θ (E_corr θ) R ℓ n) 0 0 := by
  intro ζ lam4 s K Δ E₁ E_corr
  have hlam : 0 ≤ lam4 := hypersphericalEigenvalue_four_nonneg ℓ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hζ_pos : 0 < ζ := by dsimp only [ζ]; positivity
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hconst : HasDerivAt (fun θ ↦ radialQuantumNumber m hbar q_e θ E₁ R ℓ n)
      (ζ * E₁ / (hbar * s)) 0 :=
    (hasDerivAt_radialQuantumNumber_comp_zero m hbar q_e R ℓ l n hm hhbar hq hR
      rfl (hasDerivAt_const (0 : ℝ) E₁)).congr_deriv (by
        change ζ * E₁ / (hbar * s) + K / (4 * Δ) * 0 = ζ * E₁ / (hbar * s)
        ring)
  have hne : E₁ ≠ 0 → ζ * E₁ / (hbar * s) ≠ 0 := fun hE₁ ↦
    div_ne_zero (mul_ne_zero hζ_pos.ne' hE₁) (mul_ne_zero hhbar.ne' hs_pos.ne')
  have hEcorr0 : E_corr 0 = E₁ := by simp [E_corr]
  have hEcorr_deriv : HasDerivAt E_corr (-(4 * ζ * Δ * E₁ / (hbar * s * K))) 0 :=
    ((hasDerivAt_const (0 : ℝ) E₁).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (4 * ζ * Δ * E₁ / (hbar * s * K)))).congr_deriv (by ring)
  have hrep : HasDerivAt (fun θ ↦ radialQuantumNumber m hbar q_e θ (E_corr θ) R ℓ n) 0 0 :=
    (hasDerivAt_radialQuantumNumber_comp_zero m hbar q_e R ℓ l n hm hhbar hq hR
      hEcorr0 hEcorr_deriv).congr_deriv (by
        change ζ * E₁ / (hbar * s) + K / (4 * Δ) * -(4 * ζ * Δ * E₁ / (hbar * s * K)) = 0
        field_simp [hΔ_pos.ne', hhbar.ne', hs_pos.ne', hK_pos.ne']
        ring)
  exact ⟨hconst, hne, hrep⟩

/-- Decomposition of the physical compactified `(4 + 1)`-dimensional energy spectrum into the
Kaluza-Klein kinetic contribution `(\hbar^2 / (2 m)) (n^2 / R^2)` and the reduced-dimension
binding energy `reducedDimensionEnergy m hbar q_e R ℓ l` for nonzero `m`, `\hbar`, and `R`. -/
theorem compactifiedEnergySpectrum_eq_kk_add_reduced (m hbar q_e R : ℝ) (ℓ l : ℕ) (n : ℤ)
    (hm : m ≠ 0) (hhbar : hbar ≠ 0) (hR : R ≠ 0) :
    compactifiedEnergySpectrum m hbar q_e R ℓ l n =
      (hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2) +
        reducedDimensionEnergy m hbar q_e R ℓ l := by
  have hlam : 0 ≤ hypersphericalEigenvalue 4 ℓ := hypersphericalEigenvalue_four_nonneg ℓ
  have hKs : 2 * (l : ℝ) + 1 + Real.sqrt (1 + 4 * hypersphericalEigenvalue 4 ℓ) ≠ 0 := by
    positivity
  rw [compactifiedEnergySpectrum_def, energyBranch1_def, reducedDimensionEnergy_def]
  field_simp [hm, hhbar, hR, hKs]
  ring

/-- As the noncommutativity parameter `\theta \to 0` (`\theta \neq 0`), the magnitude of the
singular branch `energyBranch2 m hbar q_e θ R ℓ l` diverges to `+\infty` for positive mass,
Planck constant, and compactification radius and nonzero charge. -/
theorem tendsto_energyBranch2_at_zero (m hbar q_e R : ℝ) (ℓ l : ℕ)
    (hm : 0 < m) (hhbar : 0 < hbar) (hq : q_e ≠ 0) (hR : 0 < R) :
    Filter.Tendsto (fun θ : ℝ ↦ ‖energyBranch2 m hbar q_e θ R ℓ l‖)
      (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
  let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  let s := Real.sqrt (1 + 4 * hypersphericalEigenvalue 4 ℓ)
  let K := 2 * (l : ℝ) + 1
  let c₀ := (hbar ^ 2 / (2 * m)) * (ζ ^ 2 / (K + s) ^ 2)
  let c₁ := (hbar * s / (4 * ζ)) * (K + s)
  have hlam : 0 ≤ hypersphericalEigenvalue 4 ℓ := hypersphericalEigenvalue_four_nonneg ℓ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁, K]; positivity
  have heq : ∀ θ : ℝ, energyBranch2 m hbar q_e θ R ℓ l = c₀ + c₁ * θ⁻¹ := fun θ ↦ by
    rw [energyBranch2_def]; dsimp only [c₀, c₁, ζ, s, K]; ring
  have hinv : Filter.Tendsto (fun θ : ℝ ↦ ‖θ⁻¹‖) (nhdsWithin 0 {0}ᶜ) Filter.atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr Filter.tendsto_inv₀_nhdsNE_zero
  have hmul : Filter.Tendsto (fun θ : ℝ ↦ ‖c₁ * θ⁻¹‖) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
    simpa only [norm_mul, Real.norm_eq_abs] using hinv.const_mul_atTop (abs_pos.mpr hc₁_pos.ne')
  have hshift := Filter.tendsto_atTop_add_const_right (nhdsWithin 0 {0}ᶜ) (-‖c₀‖) hmul
  refine Filter.tendsto_atTop_mono (fun θ ↦ ?_) hshift
  rw [heq θ]
  have htri : ‖c₁ * θ⁻¹‖ ≤ ‖c₀ + c₁ * θ⁻¹‖ + ‖c₀‖ := by
    calc ‖c₁ * θ⁻¹‖ = ‖(c₀ + c₁ * θ⁻¹) + (-c₀)‖ := by ring_nf
      _ ≤ ‖c₀ + c₁ * θ⁻¹‖ + ‖-c₀‖ := norm_add_le _ _
      _ = ‖c₀ + c₁ * θ⁻¹‖ + ‖c₀‖ := by rw [norm_neg]
  linarith

/-- The physical energy spectrum `compactifiedEnergySpectrum` is independent of `\theta` and
therefore converges trivially to itself as `\theta \to 0` (`\theta \neq 0`). -/
theorem tendsto_compactifiedEnergySpectrum_at_zero (m hbar q_e R : ℝ) (ℓ l : ℕ) (n : ℤ) :
    Filter.Tendsto (fun _θ : ℝ ↦ compactifiedEnergySpectrum m hbar q_e R ℓ l n)
      (nhdsWithin 0 {0}ᶜ) (nhds (compactifiedEnergySpectrum m hbar q_e R ℓ l n)) :=
  tendsto_const_nhds

/-- Joint satisfiability of all bound-state hypotheses of
`compactifiedRadialWave_solves_radialSchrodinger` at concrete non-degenerate physical parameters
`m = 1`, `hbar = 1`, `q_e = 1`, `\theta = 1 / 10 \neq 0`, `R = 1`, `\ell = 1`, `l = 1`, `n = 2`:
there exists a positive sub-threshold bound-state energy `E \in (0, 2)` satisfying the exact
noncommutative quantization condition `1 = radialQuantumNumber 1 1 1 (1 / 10) E 1 1 2` and the
compactified radial Schrödinger equation on `(0, \infty)`. -/
theorem exists_nondegenerate_compactified_boundState :
    ∃ E : ℝ,
      0 < E ∧
      E < (1 ^ 2 / (2 * (1 : ℝ))) * (((2 : ℤ) : ℝ) ^ 2 / (1 : ℝ) ^ 2) ∧
      0 < 4 * (hypersphericalEigenvalue 4 1 -
        ((2 * (1 : ℝ) * 1 ^ 2 / 1 ^ 2) / (2 * 1)) * E * (1 / 10) / 1) + 1 ∧
      ((1 : ℕ) : ℝ) = radialQuantumNumber 1 1 1 (1 / 10) E 1 1 2 ∧
      (∀ r : ℝ, 0 < r →
        let ψ := compactifiedRadialWave 1 1 1 (1 / 10) E 1 1 1
        DifferentiableAt ℝ ψ r ∧
        DifferentiableAt ℝ (deriv ψ) r ∧
        deriv (deriv ψ) r + (2 / r) * deriv ψ r +
          (-((2 : ℤ) : ℝ) ^ 2 / 1 ^ 2 + 2 * 1 * E / 1 ^ 2 +
            ((2 * 1 * 1 ^ 2 / 1 ^ 2) / (2 * 1)) / r -
            (hypersphericalEigenvalue 4 1 -
              ((2 * 1 * 1 ^ 2 / 1 ^ 2) / (2 * 1)) * E * (1 / 10) / 1) / r ^ 2) * ψ r = 0) := by
  let f : ℝ → ℝ := fun E ↦ radialQuantumNumber 1 1 1 (1 / 10) E 1 1 2
  let g : ℝ → ℝ := fun E ↦
    -(1 / 2) - (1 / 2) * Real.sqrt (13 - (2 / 5) * E) + 1 / (2 * Real.sqrt (4 - 2 * E))
  have harg1 : ∀ E : ℝ,
      4 * (hypersphericalEigenvalue 4 1 -
        ((2 * (1 : ℝ) * 1 ^ 2 / 1 ^ 2) / (2 * 1)) * E * (1 / 10) / 1) + 1 =
        13 - (2 / 5) * E := fun E ↦ by rw [hypersphericalEigenvalue_def]; norm_num; ring
  have harg2 : ∀ E : ℝ,
      ((2 : ℤ) : ℝ) ^ 2 - (2 * (1 : ℝ) * E / 1 ^ 2) * 1 ^ 2 = 4 - 2 * E := fun E ↦ by
    push_cast; ring
  have hfg : ∀ E : ℝ, f E = g E := fun E ↦ by
    dsimp only [f, g]; rw [radialQuantumNumber_def]; dsimp only; rw [harg1 E, harg2 E]; ring
  have hg_cont : ContinuousOn g (Set.Icc 0 (199 / 100)) :=
    ((continuous_const.sub (continuous_const.mul
      (continuous_const.sub (continuous_const.mul continuous_id)).sqrt)).continuousOn).add
      (continuousOn_const.div
        (continuous_const.mul
          (continuous_const.sub (continuous_const.mul continuous_id)).sqrt).continuousOn
        fun E hE ↦ mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by linarith [hE.2])).ne')
  have hf_cont : ContinuousOn f (Set.Icc 0 (199 / 100)) := hg_cont.congr fun E _ ↦ hfg E
  have hf0 : f 0 < 1 := by
    rw [hfg 0]; dsimp only [g]
    have hsqrt4 : Real.sqrt (4 - 2 * (0 : ℝ)) = 2 := by
      rw [show (4 - 2 * (0 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]; linarith [Real.sqrt_nonneg (13 - (2 / 5) * (0 : ℝ))]
  have hf199 : 1 < f (199 / 100) := by
    rw [hfg (199 / 100)]; dsimp only [g]
    have hsqrt_hi : Real.sqrt (13 - (2 / 5) * (199 / 100 : ℝ)) ≤ 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsqrt_lo_pos : 0 < Real.sqrt (4 - 2 * (199 / 100 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_lo_lt : Real.sqrt (4 - 2 * (199 / 100 : ℝ)) < 1 / 7 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hinv_gt : (7 / 2 : ℝ) < 1 / (2 * Real.sqrt (4 - 2 * (199 / 100 : ℝ))) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  obtain ⟨E, ⟨hE0, hE1⟩, hfE⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 199 / 100) hf_cont ⟨hf0.le, hf199.le⟩
  have hE_pos : 0 < E := lt_of_le_of_ne hE0 (by rintro rfl; linarith)
  have hE_lt : E < (1 ^ 2 / (2 * (1 : ℝ))) * (((2 : ℤ) : ℝ) ^ 2 / (1 : ℝ) ^ 2) := by
    push_cast; linarith
  have hνθ : 0 < 4 * (hypersphericalEigenvalue 4 1 -
      ((2 * (1 : ℝ) * 1 ^ 2 / 1 ^ 2) / (2 * 1)) * E * (1 / 10) / 1) + 1 := by
    rw [harg1 E]; linarith
  have hl_eq : ((1 : ℕ) : ℝ) = radialQuantumNumber 1 1 1 (1 / 10) E 1 1 2 := by
    simpa [f] using hfE.symm
  exact ⟨E, hE_pos, hE_lt, hνθ, hl_eq,
    compactifiedRadialWave_solves_radialSchrodinger 1 1 1 (1 / 10) E 1 1 1 2
      zero_lt_one zero_lt_one one_ne_zero zero_lt_one hνθ hE_lt hl_eq⟩

/-- Under the coupling substitution `q_e = \sqrt{V_0}` (`V_0 \ge 0`), the compactified
`(4 + 1)`-dimensional Coulomb parameters `(\zeta, \nu_\theta^2)` coincide with the compactified
`(4 + 1)`-dimensional Yukawa parameters `u = m V_0 / (\hbar^2 R)` and
`v = \lambda_4 - m V_0 E \theta / (\hbar^3 R)`, so `compactifiedRadialWave` and
`compactifiedEnergySpectrum` solve the compactified Yukawa radial equation and spectrum. -/
theorem yukawa_compactified_spectrum_correspondence
    (m hbar V₀ θ E R : ℝ) (ℓ l : ℕ) (n : ℤ)
    (hhbar : hbar ≠ 0) (hR : R ≠ 0) (hV₀ : 0 ≤ V₀) :
    let q_eff := Real.sqrt V₀
    let u := m * V₀ / (hbar ^ 2 * R)
    let v := hypersphericalEigenvalue 4 ℓ - m * V₀ * E * θ / (hbar ^ 3 * R)
    (2 * m * q_eff ^ 2 / hbar ^ 2) / (2 * R) = u ∧
    hypersphericalEigenvalue 4 ℓ -
      ((2 * m * q_eff ^ 2 / hbar ^ 2) / (2 * R)) * E * θ / hbar = v ∧
    compactifiedEnergySpectrum m hbar q_eff R ℓ l n =
      (hbar ^ 2 / (2 * m)) *
        ((n : ℝ) ^ 2 / R ^ 2 -
          u ^ 2 / (2 * (l : ℝ) + 1 + Real.sqrt (1 + 4 * hypersphericalEigenvalue 4 ℓ)) ^ 2) ∧
    (∀ r : ℝ, 0 < r → 0 < m → 0 < hbar → 0 < R → 0 < V₀ →
      0 < 4 * v + 1 →
      E < (hbar ^ 2 / (2 * m)) * ((n : ℝ) ^ 2 / R ^ 2) →
      (l : ℝ) = radialQuantumNumber m hbar q_eff θ E R ℓ n →
      let ψ := compactifiedRadialWave m hbar q_eff θ E R ℓ l
      deriv (deriv ψ) r + (2 / r) * deriv ψ r +
        (-(n : ℝ) ^ 2 / R ^ 2 + 2 * m * E / hbar ^ 2 + u / r - v / r ^ 2) * ψ r = 0) := by
  intro q_eff u v
  have hq_sq : q_eff ^ 2 = V₀ := Real.sq_sqrt hV₀
  have hζ_eq : (2 * m * q_eff ^ 2 / hbar ^ 2) / (2 * R) = u := by
    rw [hq_sq]; dsimp only [u]; field_simp [hhbar, hR]
  have hνθ_eq : hypersphericalEigenvalue 4 ℓ -
      ((2 * m * q_eff ^ 2 / hbar ^ 2) / (2 * R)) * E * θ / hbar = v := by
    rw [hζ_eq]; dsimp only [u, v]; field_simp [hhbar, hR]
  refine ⟨hζ_eq, hνθ_eq, ?_, ?_⟩
  · rw [compactifiedEnergySpectrum_def, energyBranch1_def, hζ_eq]
  · intro r hr hm_pos hhbar_pos hR_pos hV₀_pos hv_pos hE hl ψ
    have hq_ne : q_eff ≠ 0 := Real.sqrt_ne_zero'.mpr hV₀_pos
    have hνθ_pos : 0 < 4 * (hypersphericalEigenvalue 4 ℓ -
        ((2 * m * q_eff ^ 2 / hbar ^ 2) / (2 * R)) * E * θ / hbar) + 1 := by rwa [hνθ_eq]
    have hv' : hypersphericalEigenvalue 4 ℓ - u * E * θ / hbar = v := by
      dsimp only [u, v]; field_simp [hhbar, hR]
    have hsol := (compactifiedRadialWave_solves_radialSchrodinger
      m hbar q_eff θ E R ℓ l n hm_pos hhbar_pos hq_ne hR_pos hνθ_pos hE hl r hr).2.2
    rwa [hζ_eq, hv'] at hsol

end EnergySpectrum

end Papers.arxiv_1602_04610
