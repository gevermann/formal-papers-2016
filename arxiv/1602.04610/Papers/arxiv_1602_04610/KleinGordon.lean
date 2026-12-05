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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1602_04610.Defs

import PaperLib.Analysis.SpecialFunctions.PeriodicCylinderKernel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_1602_04610.CompactifiedLattice

/-!
# Compactified `(4 + 1)`-Dimensional Noncommutative Klein-Gordon Analysis

This module formalizes the `D = 4` compactified noncommutative Klein-Gordon analysis in Section 4
(`Discussion and conclusion`) of Guedezounme, Kanfon, and Samary (`arXiv:1602.04610`) under
standard Lean axioms, building on `PaperLib.Analysis.SpecialFunctions.PeriodicCylinderKernel`:

1. **Operator expansion and squared-kernel Fourier series**: exact first-order `\theta` expansion
   of `(i \hbar \partial_0 - V)^2` on time-harmonic modes (with the repaired factor `2` on
   `\theta \partial_r A \partial_0^2`), radial derivative identity for `A(r, w)^2`, and exact
   `ℤ`-Fourier series of `A(r, w)^2`.
2. **Zero-mode effective potential and radial asymptotics**: reduction of the `n = 0` Kaluza-Klein
   mode to the radial differential equation with `kgEffectivePotential`, vanishing of
   `kgEffectivePotential` as `r \to +\infty`, small-`r / R` asymptotic expansion into the five
   inverse-power coefficients `kgTaylorCoeff`, equivalence under the radial substitution
   `\Psi(r) = U(r) e^{-\sqrt{-b_0} r} / r`, and exact asymptotic solution
   `\Psi^\infty_n(r) = U_0 e^{-\sqrt{-b_0} r} / r` of the constant-coefficient tail equation.

## Main declarations

* `Papers.arxiv_1602_04610.deriv_compactifiedKernelClosedForm_sq_r`,
  `Papers.arxiv_1602_04610.kgOperator_first_order_expansion`: radial derivative of `A(r, w)^2`
  and repaired first-order `\theta` expansion of `(i \hbar \partial_0 - V)^2`.
* `Papers.arxiv_1602_04610.compactifiedKernelClosedForm_sq_eq_fourier`: exact `ℤ`-Fourier series
  of `A(r, w)^2` with `(|n| + \coth(r / R))` coefficients.
* `Papers.arxiv_1602_04610.kgEffectivePotential_from_zero_mode`,
  `Papers.arxiv_1602_04610.tendsto_kgEffectivePotential_atTop`: zero-mode Klein-Gordon radial
  differential equation and large-`r` vanishing `\lim_{r \to +\infty} V_{\mathrm{eff}}(r) = 0`.
* `Papers.arxiv_1602_04610.kgEffectivePotential_sub_taylor_eq`,
  `Papers.arxiv_1602_04610.kgEffectivePotential_taylor_expansion`: small-`r / R` remainder
  decomposition and `O(1)` asymptotic error bound relative to `kgTaylorCoeff`.
* `Papers.arxiv_1602_04610.kgAsymptoticSubstitution_ode`,
  `Papers.arxiv_1602_04610.kgAsymptoticInfinite_solves_ode`: equivalence under the substitution
  `\Psi(r) = U(r) e^{-\sqrt{-b_0} r} / r` and solution of the asymptotic `r \to \infty` ODE.

## Source correspondence

* `DLK-Reponse.tex` (`arXiv:1602.04610`):
  - `\label{KG}`, `\label{oui}` (lines 468-488):
    `kgOperator_first_order_expansion`, `deriv_compactifiedKernelClosedForm_sq_r`.
  - `\label{malfra2}` (lines 497-500): `compactifiedKernelClosedForm_sq_eq_fourier`.
  - `\label{eqnaprox}`, `\label{svgarde}` (lines 503-535): `kgEffectivePotential_from_zero_mode`,
    `kgEffectivePotential_sub_taylor_eq`, `kgEffectivePotential_taylor_expansion`.
  - Lines 538-552: `tendsto_kgEffectivePotential_atTop`, `kgAsymptoticInfinite_solves_ode`,
    `kgAsymptoticSubstitution_ode`.

## Formalization Notes

* In `DLK-Reponse.tex` lines 486, 509-510, 529-531, the Klein-Gordon expansion writes
  `3 \theta \partial_r A \partial_0^2` instead of `2 \theta \partial_r A \partial_0^2` and
  `r / \sinh^2(r / R)` instead of `1 / (R \sinh^2(r / R))`; `kgOperator_first_order_expansion`,
  `kgEffectivePotential_from_zero_mode`, and `kgEffectivePotential_taylor_expansion` formalize
  the repaired expressions.
-/

public section

noncomputable section

open Asymptotics Complex Real Filter Set
open scoped Topology

namespace Papers.arxiv_1602_04610

/-! ### Section 1: `D = 4` Compactified Noncommutative Klein-Gordon Equation -/

/-- Radial derivative identity `2 A(r, w) \partial_r A(r, w) = \partial_r(A(r, w)^2)` for
`0 < r` and `0 < R`. -/
theorem deriv_compactifiedKernelClosedForm_sq_r {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    deriv (fun ρ ↦ compactifiedKernelClosedForm R ρ w ^ 2) r =
      2 * compactifiedKernelClosedForm R r w *
        (compactifiedGradG R r w + compactifiedGradF R r w) := by
  have hd : HasDerivAt (fun ρ ↦ compactifiedKernelClosedForm R ρ w ^ 2)
      (2 * compactifiedKernelClosedForm R r w *
        (compactifiedGradG R r w + compactifiedGradF R r w)) r := by
    change HasDerivAt ((fun ρ ↦ compactifiedKernelClosedForm R ρ w) ^ 2) _ r
    refine ((hasDerivAt_compactifiedKernelClosedForm_r hr hR w).pow 2).congr_deriv ?_
    ring
  exact hd.deriv

/-- Exact operator expansion and plane-wave evaluation of `(i \hbar \partial_0 - V)^2` for
`V = -\wp \hbar c A + i \wp \hbar c \theta A_r \partial_0` acting on `e^{-i E t / \hbar}`,
with the corrected first-order commutator factor `2 \theta A_r \partial_0^2`. -/
theorem kgOperator_first_order_expansion {hbar : ℝ} (hhbar : hbar ≠ 0) (c wp E θ A A_r t : ℝ) :
    let ψ : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (E : ℂ) * (s : ℂ) / (hbar : ℂ))
    let V : (ℝ → ℂ) → ℝ → ℂ := fun f s ↦
      ((-(wp * hbar * c * A) : ℝ) : ℂ) * f s +
        Complex.I * ((wp * hbar * c * θ * A_r : ℝ) : ℂ) * deriv f s
    let D_kg : (ℝ → ℂ) → ℝ → ℂ := fun f s ↦ Complex.I * (hbar : ℂ) * deriv f s - V f s
    D_kg (D_kg ψ) t =
      (-((hbar : ℂ) ^ 2) * deriv (deriv ψ) t +
        ((wp * hbar ^ 2 * c : ℝ) : ℂ) *
          (2 * Complex.I * (A : ℂ) * deriv ψ t + 2 * (θ : ℂ) * (A_r : ℂ) * deriv (deriv ψ) t) +
        ((wp ^ 2 * hbar ^ 2 * c ^ 2 : ℝ) : ℂ) *
          (((A ^ 2 : ℝ) : ℂ) * ψ t - Complex.I * (θ : ℂ) * ((2 * A * A_r : ℝ) : ℂ) * deriv ψ t) -
        ((θ ^ 2 * wp ^ 2 * hbar ^ 2 * c ^ 2 * A_r ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) t) ∧
    D_kg (D_kg ψ) t +
        ((θ ^ 2 * wp ^ 2 * hbar ^ 2 * c ^ 2 * A_r ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) t =
      ((E ^ 2 + 2 * wp * hbar * c * E * A - 2 * θ * wp * c * E ^ 2 * A_r +
        wp ^ 2 * hbar ^ 2 * c ^ 2 * A ^ 2 - 2 * θ * wp ^ 2 * hbar * c ^ 2 * E * A * A_r : ℝ) : ℂ) *
        ψ t := by
  intro ψ V D_kg
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  let ω : ℂ := -Complex.I * (E : ℂ) / (hbar : ℂ)
  have hψ1 : ∀ s : ℝ, HasDerivAt ψ (ω * ψ s) s := by
    intro s
    have hs : HasDerivAt (fun τ : ℝ ↦ ω * (τ : ℂ)) ω s := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul ω
    have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (ω * (τ : ℂ)))
        (Complex.exp (ω * (s : ℂ)) * ω) s :=
      (Complex.hasDerivAt_exp (ω * (s : ℂ))).comp s hs
    have hfn : (fun τ : ℝ ↦ Complex.exp (ω * (τ : ℂ))) = ψ := by
      ext τ
      simp only [ψ, ω]
      ring_nf
    rw [← hfn]
    refine hexp.congr_deriv ?_
    ring
  have hdψ : deriv ψ = fun s ↦ ω * ψ s := funext fun s ↦ (hψ1 s).deriv
  have hψ2 : ∀ s : ℝ, HasDerivAt (deriv ψ) (ω ^ 2 * ψ s) s := by
    intro s
    rw [hdψ]
    refine ((hψ1 s).const_mul ω).congr_deriv ?_
    ring
  have hddψ : deriv (deriv ψ) = fun s ↦ ω ^ 2 * ψ s := funext fun s ↦ (hψ2 s).deriv
  let α : ℂ :=
    Complex.I * (hbar : ℂ) * ω -
      (((-(wp * hbar * c * A) : ℝ) : ℂ) +
        Complex.I * ((wp * hbar * c * θ * A_r : ℝ) : ℂ) * ω)
  have hDψ : D_kg ψ = fun s ↦ α * ψ s := by
    ext s
    simp only [D_kg, V, hdψ, α]
    ring
  have hdDψ : deriv (D_kg ψ) t = α * (ω * ψ t) := by
    rw [hDψ]
    exact ((hψ1 t).const_mul α).deriv
  have hDψ_t : D_kg ψ t = α * ψ t := congrFun hDψ t
  have hDDψ : D_kg (D_kg ψ) t = α ^ 2 * ψ t := by
    change Complex.I * (hbar : ℂ) * deriv (D_kg ψ) t -
        (((-(wp * hbar * c * A) : ℝ) : ℂ) * D_kg ψ t +
          Complex.I * ((wp * hbar * c * θ * A_r : ℝ) : ℂ) * deriv (D_kg ψ) t) =
      α ^ 2 * ψ t
    rw [hdDψ, hDψ_t]
    dsimp only [α]
    ring
  have hω_sq : ω ^ 2 = -((E : ℂ) ^ 2) / (hbar : ℂ) ^ 2 := by
    dsimp only [ω]
    rw [div_pow, mul_pow, neg_sq, Complex.I_sq]
    ring
  have h1 : D_kg (D_kg ψ) t =
      (-((hbar : ℂ) ^ 2) * deriv (deriv ψ) t +
        ((wp * hbar ^ 2 * c : ℝ) : ℂ) *
          (2 * Complex.I * (A : ℂ) * deriv ψ t + 2 * (θ : ℂ) * (A_r : ℂ) * deriv (deriv ψ) t) +
        ((wp ^ 2 * hbar ^ 2 * c ^ 2 : ℝ) : ℂ) *
          (((A ^ 2 : ℝ) : ℂ) * ψ t - Complex.I * (θ : ℂ) * ((2 * A * A_r : ℝ) : ℂ) * deriv ψ t) -
        ((θ ^ 2 * wp ^ 2 * hbar ^ 2 * c ^ 2 * A_r ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) t) := by
    rw [hDDψ, hddψ, hdψ]
    dsimp only [α]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, hddψ, hdψ]
  have hcancel :
      (-((hbar : ℂ) ^ 2) * (ω ^ 2 * ψ t) +
        ((wp * hbar ^ 2 * c : ℝ) : ℂ) *
          (2 * Complex.I * (A : ℂ) * (ω * ψ t) + 2 * (θ : ℂ) * (A_r : ℂ) * (ω ^ 2 * ψ t)) +
        ((wp ^ 2 * hbar ^ 2 * c ^ 2 : ℝ) : ℂ) *
          (((A ^ 2 : ℝ) : ℂ) * ψ t - Complex.I * (θ : ℂ) * ((2 * A * A_r : ℝ) : ℂ) * (ω * ψ t)) -
        ((θ ^ 2 * wp ^ 2 * hbar ^ 2 * c ^ 2 * A_r ^ 2 : ℝ) : ℂ) * (ω ^ 2 * ψ t)) +
      ((θ ^ 2 * wp ^ 2 * hbar ^ 2 * c ^ 2 * A_r ^ 2 : ℝ) : ℂ) * (ω ^ 2 * ψ t) =
      (-((hbar : ℂ) ^ 2) * ω ^ 2 +
        ((wp * hbar ^ 2 * c : ℝ) : ℂ) *
          (2 * Complex.I * (A : ℂ) * ω + 2 * (θ : ℂ) * (A_r : ℂ) * ω ^ 2) +
        ((wp ^ 2 * hbar ^ 2 * c ^ 2 : ℝ) : ℂ) *
          (((A ^ 2 : ℝ) : ℂ) - Complex.I * (θ : ℂ) * ((2 * A * A_r : ℝ) : ℂ) * ω)) * ψ t := by
    ring
  rw [hcancel]
  congr 1
  rw [hω_sq]
  dsimp only [ω]
  push_cast
  field_simp [hhbarC]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exact `ℤ`-Fourier series expansion of the squared compactified kernel `A(r, w)^2` for
`0 < r` and `0 < R`: `A(r, w)^2 = (2 R r)^{-2} \sum_{n \in \mathbb{Z}} (|n| + \coth(r / R))`
`e^{-|n| r / R} e^{i n w / R}`. -/
theorem compactifiedKernelClosedForm_sq_eq_fourier {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    ((compactifiedKernelClosedForm R r w ^ 2 : ℝ) : ℂ) =
      ∑' n : ℤ,
        ((1 / (2 * R * r) ^ 2) * ((|n| : ℝ) + Real.coth (r / R)) *
            Real.exp (-((|n| : ℝ) * r / R)) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
  have heq : compactifiedKernelClosedForm R r w = Real.periodicCylinderClosedForm R r w := by
    rw [compactifiedKernelClosedForm_def, Real.periodicCylinderClosedForm_def]
  rw [heq]
  exact Real.periodicCylinderClosedForm_sq_eq_fourier hr hR w

private lemma hasDerivAt_zeroMode_A {R r : ℝ} (hr : 0 < r) (hR : 0 < R) :
    HasDerivAt (fun ρ ↦ (1 / (2 * R * ρ)) * Real.exp (-((|(0 : ℤ)| : ℝ) * ρ / R)))
      (-1 / (2 * R * r ^ 2)) r := by
  have hfn : (fun ρ : ℝ ↦ (1 / (2 * R * ρ)) * Real.exp (-((|(0 : ℤ)| : ℝ) * ρ / R))) =
      fun ρ : ℝ ↦ (1 / (2 * R)) * ρ⁻¹ := by
    ext ρ
    simp only [Int.cast_zero, abs_zero, zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]
    ring
  rw [hfn]
  refine ((hasDerivAt_inv hr.ne').const_mul (1 / (2 * R))).congr_deriv ?_
  field_simp [hR.ne', hr.ne']

private lemma hasDerivAt_zeroMode_ASq {R r : ℝ} (hr : 0 < r) (hR : 0 < R) :
    HasDerivAt (fun ρ ↦ (1 / (2 * R * ρ) ^ 2) *
        ((|(0 : ℤ)| : ℝ) + Real.coth (ρ / R)) * Real.exp (-((|(0 : ℤ)| : ℝ) * ρ / R)))
      (-(1 / (2 * R * r) ^ 2) *
        (2 / r * Real.coth (r / R) + 1 / (R * Real.sinh (r / R) ^ 2))) r := by
  have hfn : (fun ρ ↦ (1 / (2 * R * ρ) ^ 2) *
        ((|(0 : ℤ)| : ℝ) + Real.coth (ρ / R)) * Real.exp (-((|(0 : ℤ)| : ℝ) * ρ / R))) =
      fun ρ : ℝ ↦ (1 / (2 * R) ^ 2) * ((ρ ^ 2)⁻¹ * Real.coth (ρ / R)) := by
    ext ρ
    simp only [Int.cast_zero, abs_zero, zero_add, zero_mul, zero_div, neg_zero, Real.exp_zero,
      mul_one]
    ring
  rw [hfn]
  have hdivR : HasDerivAt (fun ρ : ℝ ↦ ρ / R) (1 / R) r := by
    simpa only [id_eq, one_mul, div_eq_mul_inv] using (hasDerivAt_id r).div_const R
  have hcoth : HasDerivAt (fun ρ : ℝ ↦ Real.coth (ρ / R))
      ((-1 / Real.sinh (r / R) ^ 2) * (1 / R)) r := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_coth (div_pos hr hR).ne').comp r hdivR
  have hr2 : HasDerivAt (fun ρ : ℝ ↦ (ρ ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
    refine ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).congr_deriv ?_
    ring
  have hsh_ne : Real.sinh (r / R) ≠ 0 := Real.sinh_ne_zero.mpr (div_pos hr hR).ne'
  refine ((hr2.mul hcoth).const_mul (1 / (2 * R) ^ 2)).congr_deriv ?_
  field_simp [hR.ne', hr.ne', hsh_ne]
  ring

/-- Substituting the `n = 0` Fourier modes `A_0(r) = (2 R r)^{-1}` and
`(A^2)_0(r) = (2 R r)^{-2} \coth(r / R)` into the `(4 + 1)`-dimensional noncommutative
Klein-Gordon equation yields the radial differential equation with `kgEffectivePotential`. -/
theorem kgEffectivePotential_from_zero_mode {hbar c R r : ℝ} (hhbar : hbar ≠ 0) (hc : c ≠ 0)
    (hR : 0 < R) (hr : 0 < r) (m wp E θ : ℝ) (ℓ : ℕ) (n : ℤ) (Ψ : ℝ → ℝ) :
    let aZero := (1 / (2 * R * r)) * Real.exp (-((|(0 : ℤ)| : ℝ) * r / R))
    let aSqZero := (1 / (2 * R * r) ^ 2) * ((|(0 : ℤ)| : ℝ) + Real.coth (r / R)) *
      Real.exp (-((|(0 : ℤ)| : ℝ) * r / R))
    let dAZero := deriv (fun ρ ↦ (1 / (2 * R * ρ)) * Real.exp (-((|(0 : ℤ)| : ℝ) * ρ / R))) r
    let dASqZero := deriv (fun ρ ↦ (1 / (2 * R * ρ) ^ 2) *
      ((|(0 : ℤ)| : ℝ) + Real.coth (ρ / R)) * Real.exp (-((|(0 : ℤ)| : ℝ) * ρ / R))) r
    (E ^ 2 + 2 * wp * hbar * c * E * aZero - 2 * θ * wp * c * E ^ 2 * dAZero +
        wp ^ 2 * hbar ^ 2 * c ^ 2 * aSqZero - θ * wp ^ 2 * hbar * c ^ 2 * E * dASqZero) * Ψ r =
      m ^ 2 * c ^ 4 * Ψ r -
        hbar ^ 2 * c ^ 2 *
          (deriv (deriv Ψ) r + (2 / r) * deriv Ψ r -
            hypersphericalEigenvalue 4 ℓ / r ^ 2 * Ψ r - (n : ℝ) ^ 2 / R ^ 2 * Ψ r) ↔
    deriv (deriv Ψ) r + (2 / r) * deriv Ψ r +
      (kgEffectivePotential hbar c wp E θ R ℓ r + E ^ 2 / (hbar ^ 2 * c ^ 2) -
        m ^ 2 * c ^ 2 / hbar ^ 2 - (n : ℝ) ^ 2 / R ^ 2) * Ψ r = 0 := by
  intro aZero aSqZero dAZero dASqZero
  have ha0 : aZero = 1 / (2 * R * r) := by
    simp only [aZero, Int.cast_zero, abs_zero, zero_mul, zero_div, neg_zero, Real.exp_zero,
      mul_one]
  have ha20 : aSqZero = (1 / (2 * R * r) ^ 2) * Real.coth (r / R) := by
    simp only [aSqZero, Int.cast_zero, abs_zero, zero_add, zero_mul, zero_div, neg_zero,
      Real.exp_zero, mul_one]
  have hdA0 : dAZero = -1 / (2 * R * r ^ 2) := (hasDerivAt_zeroMode_A hr hR).deriv
  have hdA20 : dASqZero = -(1 / (2 * R * r) ^ 2) *
      (2 / r * Real.coth (r / R) + 1 / (R * Real.sinh (r / R) ^ 2)) :=
    (hasDerivAt_zeroMode_ASq hr hR).deriv
  rw [ha0, ha20, hdA0, hdA20, kgEffectivePotential_def]
  have hsh_ne : Real.sinh (r / R) ≠ 0 := Real.sinh_ne_zero.mpr (div_pos hr hR).ne'
  constructor
  · intro h
    have hmul : (1 / (hbar ^ 2 * c ^ 2)) *
        ((E ^ 2 + 2 * wp * hbar * c * E * (1 / (2 * R * r)) -
            2 * θ * wp * c * E ^ 2 * (-1 / (2 * R * r ^ 2)) +
            wp ^ 2 * hbar ^ 2 * c ^ 2 * ((1 / (2 * R * r) ^ 2) * Real.coth (r / R)) -
            θ * wp ^ 2 * hbar * c ^ 2 * E *
              (-(1 / (2 * R * r) ^ 2) *
                (2 / r * Real.coth (r / R) + 1 / (R * Real.sinh (r / R) ^ 2)))) * Ψ r -
          (m ^ 2 * c ^ 4 * Ψ r -
            hbar ^ 2 * c ^ 2 *
              (deriv (deriv Ψ) r + (2 / r) * deriv Ψ r -
                hypersphericalEigenvalue 4 ℓ / r ^ 2 * Ψ r - (n : ℝ) ^ 2 / R ^ 2 * Ψ r))) = 0 := by
      rw [sub_eq_zero.mpr h, mul_zero]
    convert hmul using 1
    field_simp [hhbar, hc, hR.ne', hr.ne', hsh_ne]
    ring
  · intro h
    have hmul : (hbar ^ 2 * c ^ 2) *
        (deriv (deriv Ψ) r + (2 / r) * deriv Ψ r +
          (-hypersphericalEigenvalue 4 ℓ / r ^ 2 +
              θ * wp * E ^ 2 / (r ^ 2 * R * hbar ^ 2 * c) + wp * E / (r * R * hbar * c) +
              (wp ^ 2 / (2 * R * r) ^ 2) * Real.coth (r / R) +
              (θ * wp ^ 2 * E / ((2 * R * r) ^ 2 * hbar)) *
                (2 / r * Real.coth (r / R) + 1 / (R * Real.sinh (r / R) ^ 2)) +
              E ^ 2 / (hbar ^ 2 * c ^ 2) - m ^ 2 * c ^ 2 / hbar ^ 2 - (n : ℝ) ^ 2 / R ^ 2) *
            Ψ r) = 0 := by
      rw [h, mul_zero]
    apply sub_eq_zero.mp
    convert hmul using 1
    field_simp [hhbar, hc, hR.ne', hr.ne', hsh_ne]
    ring

/-- Large-radius vanishing `\lim_{r \to +\infty} V_{\mathrm{eff}}(r) = 0` of the
`(4 + 1)`-dimensional compactified noncommutative Klein-Gordon effective potential for `0 < R`. -/
theorem tendsto_kgEffectivePotential_atTop (hbar c wp E θ : ℝ) {R : ℝ} (hR : 0 < R) (ℓ : ℕ) :
    Tendsto (kgEffectivePotential hbar c wp E θ R ℓ) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun r : ℝ ↦ r / R) atTop atTop :=
    tendsto_id.atTop_div_const hR
  have hcoth : Tendsto (fun r : ℝ ↦ Real.coth (r / R)) atTop (𝓝 1) :=
    Real.tendsto_coth_atTop.comp hdiv
  have hsinh_inv_sq : Tendsto (fun x : ℝ ↦ 1 / Real.sinh x ^ 2) atTop (𝓝 0) := by
    have hcoth_sq : Tendsto (fun x : ℝ ↦ Real.coth x ^ 2 - 1) atTop (𝓝 0) := by
      simpa using (Real.tendsto_coth_atTop.pow 2).sub_const 1
    refine hcoth_sq.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
    exact Real.coth_sq_sub_one hx.ne'
  have hsinh : Tendsto (fun r : ℝ ↦ 1 / Real.sinh (r / R) ^ 2) atTop (𝓝 0) :=
    hsinh_inv_sq.comp hdiv
  have hinv : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun r : ℝ ↦ (r⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using hinv.pow 2
  let lam4 := hypersphericalEigenvalue 4 ℓ
  let c1 := θ * wp * E ^ 2 / (R * hbar ^ 2 * c)
  let c2 := wp * E / (R * hbar * c)
  let c3 := wp ^ 2 / (2 * R) ^ 2
  let c4 := θ * wp ^ 2 * E / ((2 * R) ^ 2 * hbar)
  have ht1 : Tendsto (fun r : ℝ ↦ (-lam4) * (r⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using hinv2.const_mul (-lam4)
  have ht2 : Tendsto (fun r : ℝ ↦ c1 * (r⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using hinv2.const_mul c1
  have ht3 : Tendsto (fun r : ℝ ↦ c2 * r⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul c2
  have ht4 : Tendsto (fun r : ℝ ↦ c3 * (r⁻¹) ^ 2 * Real.coth (r / R)) atTop (𝓝 0) := by
    simpa using (hinv2.const_mul c3).mul hcoth
  have ht5_inner :
      Tendsto (fun r : ℝ ↦ 2 * r⁻¹ * Real.coth (r / R) + R⁻¹ * (1 / Real.sinh (r / R) ^ 2))
        atTop (𝓝 0) := by
    simpa using ((hinv.const_mul 2).mul hcoth).add (hsinh.const_mul R⁻¹)
  have ht5 :
      Tendsto (fun r : ℝ ↦ (c4 * (r⁻¹) ^ 2) *
        (2 * r⁻¹ * Real.coth (r / R) + R⁻¹ * (1 / Real.sinh (r / R) ^ 2))) atTop (𝓝 0) := by
    simpa using (hinv2.const_mul c4).mul ht5_inner
  have hsum :
      Tendsto (fun r : ℝ ↦
        (-lam4) * (r⁻¹) ^ 2 + c1 * (r⁻¹) ^ 2 + c2 * r⁻¹ +
          c3 * (r⁻¹) ^ 2 * Real.coth (r / R) +
          (c4 * (r⁻¹) ^ 2) *
            (2 * r⁻¹ * Real.coth (r / R) + R⁻¹ * (1 / Real.sinh (r / R) ^ 2))) atTop (𝓝 0) := by
    simpa using (((ht1.add ht2).add ht3).add ht4).add ht5
  refine hsum.congr fun r ↦ ?_
  rw [kgEffectivePotential_def]
  dsimp only [lam4, c1, c2, c3, c4]
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-! ### Section 2: Small-`r / R` Expansion and Asymptotic `U(r)` ODE -/

/-- Exact remainder identity decomposing `kgEffectivePotential` minus its five inverse-power
Taylor terms (`j = 0, \dots, 4`) into the small-`u = r / R` remainders of `\coth u` and
`1 / \sinh^2 u` for `0 < r` and `0 < R`. -/
theorem kgEffectivePotential_sub_taylor_eq {hbar c R r : ℝ} (hhbar : hbar ≠ 0) (hc : c ≠ 0)
    (hR : 0 < R) (hr : 0 < r) (m wp E θ : ℝ) (ℓ : ℕ) (n : ℤ) :
    let u : ℝ := r / R
    kgEffectivePotential hbar c wp E θ R ℓ r + E ^ 2 / (hbar ^ 2 * c ^ 2) -
        m ^ 2 * c ^ 2 / hbar ^ 2 - (n : ℝ) ^ 2 / R ^ 2 -
        ∑ j : Fin 5, kgTaylorCoeff m hbar c wp E θ R ℓ n j / r ^ (j : ℕ) =
      (wp ^ 2 / (4 * R ^ 4)) * ((Real.coth u - 1 / u - u / 3) / u ^ 2) +
        (θ * wp ^ 2 * E / (4 * R ^ 5 * hbar)) *
          ((2 / u) * ((Real.coth u - 1 / u - u / 3) / u ^ 2) +
            (1 / Real.sinh u ^ 2 - 1 / u ^ 2 + 1 / 3) / u ^ 2) := by
  intro u
  rw [Fin.sum_univ_five]
  simp only [kgEffectivePotential_def, kgTaylorCoeff_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, div_one]
  dsimp [u]
  field_simp [hhbar, hc, hR.ne', hr.ne']
  ring

/-- Small-`r / R` asymptotic error bound (`O(1)` as `r \to 0^+`) for the compactified
`(4 + 1)`-dimensional noncommutative Klein-Gordon radial potential relative to its five-term
inverse-power expansion `kgTaylorCoeff`. -/
theorem kgEffectivePotential_taylor_expansion {hbar c R : ℝ} (hhbar : hbar ≠ 0) (hc : c ≠ 0)
    (hR : 0 < R) (m wp E θ : ℝ) (ℓ : ℕ) (n : ℤ) :
    (fun r : ℝ ↦
        kgEffectivePotential hbar c wp E θ R ℓ r + E ^ 2 / (hbar ^ 2 * c ^ 2) -
           m ^ 2 * c ^ 2 / hbar ^ 2 - (n : ℝ) ^ 2 / R ^ 2 -
          ∑ j : Fin 5, kgTaylorCoeff m hbar c wp E θ R ℓ n j / r ^ (j : ℕ)) =O[𝓝[>] 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h1 := Real.isBigO_coth_sub_inv_sub_div_three
  have h2 := Real.isBigO_inv_sinh_sq_sub_inv_sq_add_inv_three
  rw [Asymptotics.isBigO_iff] at h1 h2 ⊢
  rcases h1 with ⟨C1, hC1⟩
  rcases h2 with ⟨C2, hC2⟩
  have ht1 : Tendsto (fun r : ℝ ↦ r / R) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc0 : ContinuousAt (fun r : ℝ ↦ r / R) 0 := continuousAt_id.div_const R
      simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact (div_pos hr hR).ne'
  refine ⟨|wp ^ 2 / (4 * R ^ 4)| * C1 + |θ * wp ^ 2 * E / (4 * R ^ 5 * hbar)| * (2 * C1 + C2), ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR),
    ht1.eventually hC1, ht1.eventually hC2] with r (hr : 0 < r) (hrR : r < R) hu1 hu2
  set u : ℝ := r / R
  have hu_pos : 0 < u := div_pos hr hR
  have hu_le1 : u ≤ 1 := (div_le_one hR).mpr hrR.le
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hu_abs : |u| = u := abs_of_pos hu_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hu1 hu2
  have hC1_nn : 0 ≤ C1 := by
    have : 0 ≤ C1 * u ^ 3 := le_trans (abs_nonneg _) (by simpa [hu_abs] using hu1)
    exact nonneg_of_mul_nonneg_left this (pow_pos hu_pos 3)
  have hC2_nn : 0 ≤ C2 := by
    have : 0 ≤ C2 * u ^ 2 := le_trans (abs_nonneg _) (by simpa [hu_abs] using hu2)
    exact nonneg_of_mul_nonneg_left this (sq_pos_of_pos hu_pos)
  have hb1 : |(Real.coth u - 1 / u - u / 3) / u ^ 2| ≤ C1 * u := by
    rw [abs_div, abs_pow, hu_abs]
    have hsq_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
    calc
      |Real.coth u - 1 / u - u / 3| / u ^ 2 ≤ (C1 * u ^ 3) / u ^ 2 :=
        div_le_div_of_nonneg_right (by simpa [hu_abs] using hu1) hsq_pos.le
      _ = C1 * u := by field_simp [hu_ne]
  have hb1_le : |(Real.coth u - 1 / u - u / 3) / u ^ 2| ≤ C1 :=
    le_trans hb1 (mul_le_of_le_one_right hC1_nn hu_le1)
  have hb1_mul : |(2 / u) * ((Real.coth u - 1 / u - u / 3) / u ^ 2)| ≤ 2 * C1 := by
    rw [abs_mul, abs_div, abs_of_pos two_pos, hu_abs]
    calc
      (2 / u) * |(Real.coth u - 1 / u - u / 3) / u ^ 2| ≤ (2 / u) * (C1 * u) :=
        mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = 2 * C1 := by field_simp [hu_ne]
  have hb2_le : |(1 / Real.sinh u ^ 2 - 1 / u ^ 2 + 1 / 3) / u ^ 2| ≤ C2 := by
    rw [abs_div, abs_pow, hu_abs]
    have hsq_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
    calc
      |1 / Real.sinh u ^ 2 - 1 / u ^ 2 + 1 / 3| / u ^ 2 ≤ (C2 * u ^ 2) / u ^ 2 :=
        div_le_div_of_nonneg_right (by simpa [hu_abs] using hu2) hsq_pos.le
      _ = C2 := by field_simp [hu_ne]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
    kgEffectivePotential_sub_taylor_eq hhbar hc hR hr m wp E θ ℓ n]
  calc
    |(wp ^ 2 / (4 * R ^ 4)) * ((Real.coth u - 1 / u - u / 3) / u ^ 2) +
        (θ * wp ^ 2 * E / (4 * R ^ 5 * hbar)) *
          ((2 / u) * ((Real.coth u - 1 / u - u / 3) / u ^ 2) +
            (1 / Real.sinh u ^ 2 - 1 / u ^ 2 + 1 / 3) / u ^ 2)|
      ≤ |(wp ^ 2 / (4 * R ^ 4)) * ((Real.coth u - 1 / u - u / 3) / u ^ 2)| +
          |(θ * wp ^ 2 * E / (4 * R ^ 5 * hbar)) *
            ((2 / u) * ((Real.coth u - 1 / u - u / 3) / u ^ 2) +
              (1 / Real.sinh u ^ 2 - 1 / u ^ 2 + 1 / 3) / u ^ 2)| := abs_add_le _ _
    _ = |wp ^ 2 / (4 * R ^ 4)| * |(Real.coth u - 1 / u - u / 3) / u ^ 2| +
          |θ * wp ^ 2 * E / (4 * R ^ 5 * hbar)| *
            |(2 / u) * ((Real.coth u - 1 / u - u / 3) / u ^ 2) +
              (1 / Real.sinh u ^ 2 - 1 / u ^ 2 + 1 / 3) / u ^ 2| := by
        rw [abs_mul, abs_mul]
    _ ≤ |wp ^ 2 / (4 * R ^ 4)| * C1 +
          |θ * wp ^ 2 * E / (4 * R ^ 5 * hbar)| * (2 * C1 + C2) := by
        have hsum_le :
            |(2 / u) * ((Real.coth u - 1 / u - u / 3) / u ^ 2) +
                (1 / Real.sinh u ^ 2 - 1 / u ^ 2 + 1 / 3) / u ^ 2| ≤ 2 * C1 + C2 :=
          le_trans (abs_add_le _ _) (add_le_add hb1_mul hb2_le)
        gcongr

/-- Equivalence under the asymptotic substitution `\Psi(r) = U(r) e^{-\sqrt{-b_0} r} / r`
between the small-`r / R` radial Klein-Gordon differential equation and the reduced `U(r)`
differential equation for `b_0 < 0` and `0 < r`. -/
theorem kgAsymptoticSubstitution_ode {b₀ r : ℝ} (hb₀ : b₀ < 0) (hr : 0 < r) (b : ℕ → ℝ)
    (U : ℝ → ℝ) (hU1 : ∀ᶠ ρ in 𝓝 r, DifferentiableAt ℝ U ρ)
    (hU2 : DifferentiableAt ℝ (deriv U) r) :
    let Ψ : ℝ → ℝ := fun ρ ↦ U ρ * Real.exp (-Real.sqrt (-b₀) * ρ) / ρ
    deriv (deriv Ψ) r + (2 / r) * deriv Ψ r +
        (b₀ + ∑ j ∈ Finset.Icc 1 4, b j / r ^ j) * Ψ r = 0 ↔
      deriv (deriv U) r - 2 * Real.sqrt (-b₀) * deriv U r +
        (∑ j ∈ Finset.Icc 1 4, b j / r ^ j) * U r = 0 := by
  intro Ψ
  let κ : ℝ := Real.sqrt (-b₀)
  have hκ_sq : κ ^ 2 = -b₀ := Real.sq_sqrt (by linarith)
  have hΨ1_at : ∀ {ρ : ℝ}, 0 < ρ → DifferentiableAt ℝ U ρ →
      HasDerivAt Ψ ((deriv U ρ - (κ + 1 / ρ) * U ρ) * Real.exp (-κ * ρ) / ρ) ρ := by
    intro ρ hρ hUρ
    have hdU : HasDerivAt U (deriv U ρ) ρ := hUρ.hasDerivAt
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-κ * t)) (Real.exp (-κ * ρ) * (-κ * 1)) ρ :=
      ((hasDerivAt_id ρ).const_mul (-κ)).exp
    have hnum := hdU.mul hexp
    have hquot := hnum.div (hasDerivAt_id ρ) hρ.ne'
    refine hquot.congr_deriv ?_
    dsimp only [id_eq, Pi.mul_apply, κ]
    field_simp [hρ.ne']
    ring
  have hdΨ_ev : deriv Ψ =ᶠ[𝓝 r]
      fun ρ : ℝ ↦ (deriv U ρ - (κ + 1 / ρ) * U ρ) * Real.exp (-κ * ρ) / ρ := by
    filter_upwards [Ioi_mem_nhds hr, hU1] with ρ hρ hUρ
    exact (hΨ1_at hρ hUρ).deriv
  have hdΨ_r : deriv Ψ r = (deriv U r - (κ + 1 / r) * U r) * Real.exp (-κ * r) / r :=
    hdΨ_ev.self_of_nhds
  have hdΨ_deriv :
      HasDerivAt (fun ρ : ℝ ↦ (deriv U ρ - (κ + 1 / ρ) * U ρ) * Real.exp (-κ * ρ) / ρ)
        ((deriv (deriv U) r - (2 * κ + 2 / r) * deriv U r +
            (κ ^ 2 + 2 * κ / r + 2 / r ^ 2) * U r) *
          Real.exp (-κ * r) / r) r := by
    have hdU_r : HasDerivAt (fun ρ ↦ U ρ) (deriv U r) r := hU1.self_of_nhds.hasDerivAt
    have hddU_r : HasDerivAt (fun ρ ↦ deriv U ρ) (deriv (deriv U) r) r := hU2.hasDerivAt
    have hinv : HasDerivAt (fun ρ : ℝ ↦ κ + 1 / ρ) (-(1 / r ^ 2)) r := by
      simpa only [one_div] using (hasDerivAt_inv hr.ne').const_add κ
    have hprod : HasDerivAt (fun ρ : ℝ ↦ (κ + 1 / ρ) * U ρ)
        ((-(1 / r ^ 2)) * U r + (κ + 1 / r) * deriv U r) r :=
      hinv.mul hdU_r
    have hbracket := hddU_r.sub hprod
    have hexp : HasDerivAt (fun ρ : ℝ ↦ Real.exp (-κ * ρ)) (Real.exp (-κ * r) * (-κ * 1)) r :=
      ((hasDerivAt_id r).const_mul (-κ)).exp
    have hquot := (hbracket.mul hexp).div (hasDerivAt_id r) hr.ne'
    refine hquot.congr_deriv ?_
    dsimp only [id_eq, Pi.sub_apply, Pi.mul_apply]
    field_simp [hr.ne']
    ring
  have hddΨ_r : deriv (deriv Ψ) r =
      (deriv (deriv U) r - (2 * κ + 2 / r) * deriv U r +
          (κ ^ 2 + 2 * κ / r + 2 / r ^ 2) * U r) *
        Real.exp (-κ * r) / r :=
    (hdΨ_deriv.congr_of_eventuallyEq hdΨ_ev).deriv
  let S : ℝ := ∑ j ∈ Finset.Icc 1 4, b j / r ^ j
  have hfactor :
      deriv (deriv Ψ) r + (2 / r) * deriv Ψ r + (b₀ + S) * Ψ r =
        (deriv (deriv U) r - 2 * κ * deriv U r + S * U r) * (Real.exp (-κ * r) / r) := by
    rw [hddΨ_r, hdΨ_r]
    dsimp only [Ψ]
    change (deriv (deriv U) r - (2 * κ + 2 / r) * deriv U r +
            (κ ^ 2 + 2 * κ / r + 2 / r ^ 2) * U r) *
          Real.exp (-κ * r) / r +
        (2 / r) * ((deriv U r - (κ + 1 / r) * U r) * Real.exp (-κ * r) / r) +
        (b₀ + S) * (U r * Real.exp (-κ * r) / r) =
      (deriv (deriv U) r - 2 * κ * deriv U r + S * U r) * (Real.exp (-κ * r) / r)
    have hb0_eq : b₀ = -κ ^ 2 := by linarith
    rw [hb0_eq]
    field_simp [hr.ne']
    ring
  have hpos : Real.exp (-κ * r) / r ≠ 0 := by positivity
  rw [hfactor]
  exact mul_eq_zero_iff_right hpos

/-- Asymptotic radial wavefunction `\Psi^\infty_n(r) = U_0 e^{-\sqrt{-b_0} r} / r` solving the
large-`r` radial Klein-Gordon differential equation `\Psi'' + (2 / r) \Psi' + b_0 \Psi = 0` for
`b_0 < 0` and `0 < r`. -/
theorem kgAsymptoticInfinite_solves_ode {b₀ r : ℝ} (hb₀ : b₀ < 0) (hr : 0 < r) (U₀ : ℝ) :
    let Ψ_inf : ℝ → ℝ := fun ρ ↦ U₀ * Real.exp (-Real.sqrt (-b₀) * ρ) / ρ
    deriv (deriv Ψ_inf) r + (2 / r) * deriv Ψ_inf r + b₀ * Ψ_inf r = 0 := by
  intro Ψ_inf
  have hd_const : deriv (fun _ : ℝ ↦ U₀) = fun _ : ℝ ↦ 0 := by
    ext ρ
    exact deriv_const ρ U₀
  have hsub := kgAsymptoticSubstitution_ode hb₀ hr (fun _ ↦ 0) (fun _ ↦ U₀)
    (Filter.Eventually.of_forall fun _ ↦ differentiableAt_const U₀)
    (hd_const ▸ differentiableAt_const (0 : ℝ))
  dsimp only at hsub
  simp only [zero_div, Finset.sum_const_zero, add_zero, zero_mul, hd_const, deriv_const,
    mul_zero, sub_self, iff_true] at hsub
  exact hsub

end Papers.arxiv_1602_04610
