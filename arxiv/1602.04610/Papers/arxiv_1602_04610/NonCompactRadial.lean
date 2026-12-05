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

public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_1602_04610.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Non-Compactified Noncommutative Radial Schrödinger Analysis

This module formalizes the space-time noncommutative Bopp-shift operator representation and the
non-compactified `(D + 1)`- and `(4 + 1)`-dimensional radial Schrödinger analysis for Coulomb and
Yukawa potentials from Guedezounme, Kanfon, and Samary (`arXiv:1602.04610`):

1. **Bopp-shift commutation relations and stationary time-harmonic modes**: realization of the
   space-time noncommutative coordinates `x^0 = t`, `x^j = x_c^j - i \theta^j \partial_0`, and
   momenta `p^k = -i \hbar \partial_k`, proving `[x^0, x^j] = i \theta^j`, `[x^j, x^k] = 0`,
   `[x^j, p^k] = i \hbar \delta^{jk}`, `[p^j, p^k] = 0`, and stationary-mode eigenvalue and shift
   identities on `\exp(-i E t / \hbar)`.
2. **First-order noncommutative potential expansions**: derivatives at `\theta = 0` of the
   shifted `(D + 1)`-dimensional Coulomb and Yukawa potentials `V(r - \theta E / \hbar)` and
   agreement of their first-order Taylor expansions with `ncCoulombPotentialFirstOrder` and
   `ncYukawaPotentialFirstOrder`.
3. **Hyperspherical harmonics and radial Schrödinger equations**: spherical Laplace–Beltrami
   eigenvalue equation `-\Delta_{S^{D - 1}} Y = \lambda_D Y`, polar separation of variables for
   the `D`-dimensional Euclidean Laplacian, equivalence on `r > 0` of the `(D + 1)`-dimensional
   radial Schrödinger equation with `radialSchrodingerOp` (Coulomb) and `yukawaRadialCoeff`
   (Yukawa), and specialization to `D = 4`.
4. **Perturbative `\theta`-expansion and Wronskian solution in `D = 4`**: canonical `Real.besselJ`
   and `Real.besselY` on `(0, \infty)`, Lommel's Wronskian `J_\varepsilon Y_\varepsilon' -
   J_\varepsilon' Y_\varepsilon = 2 / (\pi x)`, the zero-order solution `\psi_0(r)`, the
   first-order inhomogeneous radial ODE, `wronskianParticularChi`, and the full general solution
   `wronskianGeneralChi`.

## Main declarations

* `Papers.arxiv_1602_04610.timeHarmonicMode`, `Papers.arxiv_1602_04610.timeHarmonicMode_deriv`,
  `Papers.arxiv_1602_04610.boppTimeOp`, `Papers.arxiv_1602_04610.boppSpaceOp`,
  `Papers.arxiv_1602_04610.boppMomentumOp`, `Papers.arxiv_1602_04610.boppShift_time_space_comm`,
  `Papers.arxiv_1602_04610.boppShift_space_space_comm`,
  `Papers.arxiv_1602_04610.boppShift_space_momentum_comm`,
  `Papers.arxiv_1602_04610.boppShift_momentum_momentum_comm`: Bopp-shift commutators and modes.
* `Papers.arxiv_1602_04610.hasDerivAt_coulombPotential_shift`,
  `Papers.arxiv_1602_04610.hasDerivAt_coulombPotential_ncShift`,
  `Papers.arxiv_1602_04610.coulombPotential_first_order_taylor`,
  `Papers.arxiv_1602_04610.hasDerivAt_yukawaPotential_shift`,
  `Papers.arxiv_1602_04610.yukawaPotential_first_order_taylor`: first-order potential expansions.
* `Papers.arxiv_1602_04610.hypersphericalHarmonic_eigenvalue`,
  `Papers.arxiv_1602_04610.laplacian_radial_mul_sphericalHarmonic`,
  `Papers.arxiv_1602_04610.radialSchrodingerOp_eq_euclidean_iff`,
  `Papers.arxiv_1602_04610.radialSchrodingerOp_eq_zero_iff`,
  `Papers.arxiv_1602_04610.radialSchrodingerOp_four_eq`,
  `Papers.arxiv_1602_04610.yukawaRadialSchrodinger_eq_zero_iff`,
  `Papers.arxiv_1602_04610.yukawaRadialSchrodinger4_eq_zero_iff`: spherical harmonic eigenvalues,
  polar separation of variables, and radial Schrödinger equations.
* `Papers.arxiv_1602_04610.besselJY_wronskian`,
  `Papers.arxiv_1602_04610.radialSchrodingerOp4_zero_theta_solution`,
  `Papers.arxiv_1602_04610.radialSchrodingerOp4_first_order_expansion`,
  `Papers.arxiv_1602_04610.hasDerivAt_radialSchrodingerOp4_perturb`,
  `Papers.arxiv_1602_04610.wronskianParticularChi`,
  `Papers.arxiv_1602_04610.hasDerivAt_wronskianParticularChi`,
  `Papers.arxiv_1602_04610.wronskianParticularChi_solves_inhomogeneous`,
  `Papers.arxiv_1602_04610.wronskianGeneralChi`,
  `Papers.arxiv_1602_04610.wronskianGeneralChi_solves_inhomogeneous`,
  `Papers.arxiv_1602_04610.wronskianGeneralChi_solves_firstOrder_radial`: Bessel Wronskian and
  perturbative solution of the `(4 + 1)`-dimensional noncommutative hydrogen radial equation.

## Source correspondence

* `DLK-Reponse.tex` (`arXiv:1602.04610`):
  - Lines 174-178, line 219: `timeHarmonicMode`, `timeHarmonicMode_deriv`, `boppTimeOp`,
    `boppSpaceOp`, `boppMomentumOp`, `boppSpaceOp_mul_timeHarmonicMode`,
    `boppShift_time_space_comm`, `boppShift_space_space_comm`, `boppShift_space_momentum_comm`,
    `boppShift_momentum_momentum_comm`.
  - `\label{intpot}` (lines 206-209): `hasDerivAt_coulombPotential_shift`,
    `hasDerivAt_coulombPotential_ncShift`, `coulombPotential_first_order_taylor`.
  - `\label{Hamilton}`, `\label{sch1}` (lines 202-232):
    `hypersphericalHarmonic_eigenvalue`, `laplacian_radial_mul_sphericalHarmonic`,
    `radialSchrodingerOp_eq_euclidean_iff`, `radialSchrodingerOp_eq_zero_iff`,
    `radialSchrodingerOp_four_eq`.
  - `\label{sol1}` (lines 237-244): `radialSchrodingerOp4_zero_theta_solution`.
  - `\label{eqnow}` (lines 246-250): `radialSchrodingerOp4_first_order_expansion`,
    `hasDerivAt_radialSchrodingerOp4_perturb`.
  - `\label{malade}` (lines 252-256): `wronskianParticularChi`,
    `hasDerivAt_wronskianParticularChi`, `wronskianParticularChi_solves_inhomogeneous`,
    `wronskianGeneralChi`, `wronskianGeneralChi_solves_inhomogeneous`,
    `wronskianGeneralChi_solves_firstOrder_radial`.
  - `\label{Yukawa}` (lines 260-282): `hasDerivAt_yukawaPotential_shift`,
    `yukawaPotential_first_order_taylor`, `yukawaRadialSchrodinger_eq_zero_iff`,
    `yukawaRadialSchrodinger4_eq_zero_iff`.

## Formalization Notes

* In `DLK-Reponse.tex` lines 242-243, the zero-order Bessel order in `\psi(r, 0)` is written as
  `\nu` rather than `\epsilon = (1 + \lambda_4 - \nu^2)^{1/2}` (compare line 251);
  `radialSchrodingerOp4_zero_theta_solution` uses `\epsilon` with
  `\epsilon^2 = 1 + \lambda_4 - \nu^2`.
* In `DLK-Reponse.tex` line 253, the homogeneous term of `\tilde{\chi}(r)` is
  written `c J_\epsilon(\alpha r) + c' Y_\epsilon(\alpha r)` omitting the `1 / r` factor of the
  homogeneous basis `(c / r) J_\epsilon(\alpha r) + (c' / r) Y_\epsilon(\alpha r)`;
  `wronskianGeneralChi` includes the `1 / r` prefactor.
-/

public section

noncomputable section

open Complex Real Filter Set MeasureTheory
open scoped ContDiff Topology Laplacian Manifold

namespace Papers.arxiv_1602_04610

/-! ### Bopp-Shift Operators, Commutation Relations, and Stationary Time-Harmonic Modes -/

/-- Stationary time-harmonic factor `f(t) = \exp(-i E t / \hbar)` of energy `E`. -/
def timeHarmonicMode (E hbar t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ) / (hbar : ℂ))

/-- Definitional unfolding of `timeHarmonicMode`. -/
theorem timeHarmonicMode_def (E hbar t : ℝ) :
    timeHarmonicMode E hbar t =
      Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ) / (hbar : ℂ)) := by
  rfl

private lemma hasDerivAt_ofReal_id (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
  exact hc.congr_deriv (by simp)

private lemma hasDerivAt_timeHarmonicMode (E hbar t : ℝ) :
    HasDerivAt (timeHarmonicMode E hbar)
      (timeHarmonicMode E hbar t * (-Complex.I * (E : ℂ) / (hbar : ℂ))) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ -Complex.I * (E : ℂ) * (s : ℂ) / (hbar : ℂ))
      (-Complex.I * (E : ℂ) / (hbar : ℂ)) t := by
    refine (((hasDerivAt_ofReal_id t).const_mul (-Complex.I * (E : ℂ))).div_const
      (hbar : ℂ)).congr_deriv ?_
    ring
  exact harg.cexp

/-- Time-derivative eigenvalue identity `i \hbar f'(t) = E f(t)` for `timeHarmonicMode E hbar`
when `\hbar \ne 0`. -/
theorem timeHarmonicMode_deriv (E : ℝ) {hbar : ℝ} (hhbar : hbar ≠ 0) (t : ℝ) :
    Complex.I * (hbar : ℂ) * deriv (timeHarmonicMode E hbar) t =
      (E : ℂ) * timeHarmonicMode E hbar t := by
  rw [(hasDerivAt_timeHarmonicMode E hbar t).deriv]
  have hhc : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  calc
    Complex.I * (hbar : ℂ) * (timeHarmonicMode E hbar t * (-Complex.I * (E : ℂ) / (hbar : ℂ)))
        = -(Complex.I * Complex.I) * ((hbar : ℂ) / (hbar : ℂ)) *
            ((E : ℂ) * timeHarmonicMode E hbar t) := by ring
    _ = (E : ℂ) * timeHarmonicMode E hbar t := by rw [Complex.I_mul_I, div_self hhc]; ring

/-- Commutative time-coordinate multiplication operator `(x^0 \psi)(t, x) = t \psi(t, x)` on
`(D + 1)`-dimensional spacetime wavefunctions. -/
def boppTimeOp {D : ℕ} (ψ : ℝ × (Fin D → ℝ) → ℂ) (tx : ℝ × (Fin D → ℝ)) : ℂ :=
  (tx.1 : ℂ) * ψ tx

/-- Definitional unfolding of `boppTimeOp`. -/
theorem boppTimeOp_def {D : ℕ} (ψ : ℝ × (Fin D → ℝ) → ℂ) (tx : ℝ × (Fin D → ℝ)) :
    boppTimeOp ψ tx = (tx.1 : ℂ) * ψ tx := by rfl

/-- Bopp-shifted noncommutative spatial coordinate operator
`(x^j \psi)(t, x) = x_c^j \psi(t, x) - i \theta^j \partial_t \psi(t, x)`. -/
def boppSpaceOp {D : ℕ} (θ : Fin D → ℝ) (j : Fin D) (ψ : ℝ × (Fin D → ℝ) → ℂ)
    (tx : ℝ × (Fin D → ℝ)) : ℂ :=
  (tx.2 j : ℂ) * ψ tx - Complex.I * (θ j : ℂ) * deriv (fun s : ℝ ↦ ψ (s, tx.2)) tx.1

/-- Definitional unfolding of `boppSpaceOp`. -/
theorem boppSpaceOp_def {D : ℕ} (θ : Fin D → ℝ) (j : Fin D) (ψ : ℝ × (Fin D → ℝ) → ℂ)
    (tx : ℝ × (Fin D → ℝ)) :
    boppSpaceOp θ j ψ tx =
      (tx.2 j : ℂ) * ψ tx - Complex.I * (θ j : ℂ) * deriv (fun s : ℝ ↦ ψ (s, tx.2)) tx.1 := by rfl

/-- Spatial momentum operator `(p^k \psi)(t, x) = -i \hbar \partial_{x_k} \psi(t, x)`. -/
def boppMomentumOp {D : ℕ} (hbar : ℝ) (k : Fin D) (ψ : ℝ × (Fin D → ℝ) → ℂ)
    (tx : ℝ × (Fin D → ℝ)) : ℂ :=
  -Complex.I * (hbar : ℂ) * deriv (fun u : ℝ ↦ ψ (tx.1, Function.update tx.2 k u)) (tx.2 k)

/-- Definitional unfolding of `boppMomentumOp`. -/
theorem boppMomentumOp_def {D : ℕ} (hbar : ℝ) (k : Fin D) (ψ : ℝ × (Fin D → ℝ) → ℂ)
    (tx : ℝ × (Fin D → ℝ)) :
    boppMomentumOp hbar k ψ tx =
      -Complex.I * (hbar : ℂ) *
        deriv (fun u : ℝ ↦ ψ (tx.1, Function.update tx.2 k u)) (tx.2 k) := by rfl

/-- Action of `boppSpaceOp` on a separable stationary wavefunction `\phi(x) \exp(-i E t / \hbar)`:
the time-derivative shift `-i \theta^j \partial_t` reduces to multiplication by the shifted
coordinate `x^j - \theta^j E / \hbar`. -/
theorem boppSpaceOp_mul_timeHarmonicMode {D : ℕ} (θ : Fin D → ℝ) (j : Fin D) (E : ℝ)
    {hbar : ℝ} (hhbar : hbar ≠ 0) (φ : (Fin D → ℝ) → ℂ) (t : ℝ) (x : Fin D → ℝ) :
    boppSpaceOp θ j (fun tx ↦ φ tx.2 * timeHarmonicMode E hbar tx.1) (t, x) =
      ((x j - θ j * E / hbar : ℝ) : ℂ) * (φ x * timeHarmonicMode E hbar t) := by
  rw [boppSpaceOp_def]; dsimp only
  rw [((hasDerivAt_timeHarmonicMode E hbar t).const_mul (φ x)).deriv]
  have hhc : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  push_cast
  calc
    (x j : ℂ) * (φ x * timeHarmonicMode E hbar t) -
        Complex.I * (θ j : ℂ) *
          (φ x * (timeHarmonicMode E hbar t * (-Complex.I * (E : ℂ) / (hbar : ℂ))))
        = ((x j : ℂ) + (Complex.I * Complex.I) * ((θ j : ℂ) * (E : ℂ) / (hbar : ℂ))) *
            (φ x * timeHarmonicMode E hbar t) := by field_simp [hhc]; ring
    _ = ((x j : ℂ) - (θ j : ℂ) * (E : ℂ) / (hbar : ℂ)) * (φ x * timeHarmonicMode E hbar t) := by
          rw [Complex.I_mul_I]; ring

/-- Space-time noncommutativity relation `[x^0, x^j] \psi = i \theta^j \psi` for `boppSpaceOp` and
`boppTimeOp`. -/
theorem boppShift_time_space_comm {D : ℕ} (θ : Fin D → ℝ) (j : Fin D)
    (ψ : ℝ × (Fin D → ℝ) → ℂ) (t : ℝ) (x : Fin D → ℝ)
    (hψ : DifferentiableAt ℝ (fun s : ℝ ↦ ψ (s, x)) t) :
    boppTimeOp (boppSpaceOp θ j ψ) (t, x) - boppSpaceOp θ j (boppTimeOp ψ) (t, x) =
      Complex.I * (θ j : ℂ) * ψ (t, x) := by
  simp only [boppTimeOp_def, boppSpaceOp_def]
  have hprod : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ψ (s, x))
      (1 * ψ (t, x) + (t : ℂ) * deriv (fun s : ℝ ↦ ψ (s, x)) t) t :=
    (hasDerivAt_ofReal_id t).mul hψ.hasDerivAt
  rw [hprod.deriv]; ring

/-- Spatial coordinate commutativity `[x^j, x^k] \psi = 0` (`\theta^{jk} = 0`) for the space-time
Bopp shift `x^j = x_c^j - i \theta^j \partial_t`. -/
theorem boppShift_space_space_comm {D : ℕ} (θ : Fin D → ℝ) (j k : Fin D)
    (ψ : ℝ × (Fin D → ℝ) → ℂ) (t : ℝ) (x : Fin D → ℝ)
    (hψ₁ : DifferentiableAt ℝ (fun s : ℝ ↦ ψ (s, x)) t)
    (hψ₂ : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ ψ (s, x))) t) :
    boppSpaceOp θ j (boppSpaceOp θ k ψ) (t, x) -
      boppSpaceOp θ k (boppSpaceOp θ j ψ) (t, x) = 0 := by
  have hdk : HasDerivAt
      (fun s : ℝ ↦ (x k : ℂ) * ψ (s, x) - Complex.I * (θ k : ℂ) * deriv (fun u ↦ ψ (u, x)) s)
      ((x k : ℂ) * deriv (fun s ↦ ψ (s, x)) t -
        Complex.I * (θ k : ℂ) * deriv (deriv (fun s ↦ ψ (s, x))) t) t :=
    (hψ₁.hasDerivAt.const_mul (x k : ℂ)).sub
      (hψ₂.hasDerivAt.const_mul (Complex.I * (θ k : ℂ)))
  have hdj : HasDerivAt
      (fun s : ℝ ↦ (x j : ℂ) * ψ (s, x) - Complex.I * (θ j : ℂ) * deriv (fun u ↦ ψ (u, x)) s)
      ((x j : ℂ) * deriv (fun s ↦ ψ (s, x)) t -
        Complex.I * (θ j : ℂ) * deriv (deriv (fun s ↦ ψ (s, x))) t) t :=
    (hψ₁.hasDerivAt.const_mul (x j : ℂ)).sub
      (hψ₂.hasDerivAt.const_mul (Complex.I * (θ j : ℂ)))
  simp only [boppSpaceOp_def]
  rw [hdk.deriv, hdj.deriv]; ring

private lemma deriv_time_eq_fderiv {D : ℕ} {ψ : ℝ × (Fin D → ℝ) → ℂ} (hψ : Differentiable ℝ ψ)
    (s : ℝ) (z : Fin D → ℝ) :
    deriv (fun s' : ℝ ↦ ψ (s', z)) s = fderiv ℝ ψ (s, z) (1, 0) :=
  (((hψ (s, z)).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s z))).deriv

private lemma deriv_space_eq_fderiv {D : ℕ} {ψ : ℝ × (Fin D → ℝ) → ℂ} (hψ : Differentiable ℝ ψ)
    (k : Fin D) (s : ℝ) (z : Fin D → ℝ) :
    deriv (fun u : ℝ ↦ ψ (s, Function.update z k u)) (z k) =
      fderiv ℝ ψ (s, z) (0, Pi.single k 1) := by
  have hpt : (s, Function.update z k (z k)) = (s, z) := by rw [Function.update_eq_self]
  have hc := ((hψ (s, Function.update z k (z k))).hasFDerivAt).comp_hasDerivAt (z k)
    ((hasDerivAt_const (z k) s).prodMk (hasDerivAt_update z k (z k)))
  rw [hpt] at hc
  exact hc.deriv

private lemma hasDerivAt_fderiv_space {D : ℕ} {ψ : ℝ × (Fin D → ℝ) → ℂ}
    (hf' : Differentiable ℝ (fderiv ℝ ψ)) (k : Fin D) (v : ℝ × (Fin D → ℝ))
    (t : ℝ) (x : Fin D → ℝ) :
    HasDerivAt (fun u : ℝ ↦ fderiv ℝ ψ (t, Function.update x k u) v)
      (fderiv ℝ (fderiv ℝ ψ) (t, x) (0, Pi.single k 1) v) (x k) := by
  have hpt : (t, Function.update x k (x k)) = (t, x) := by rw [Function.update_eq_self]
  have hc := (((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp
    (t, Function.update x k (x k))
    (hf' (t, Function.update x k (x k))).hasFDerivAt).comp_hasDerivAt (x k)
    ((hasDerivAt_const (x k) t).prodMk (hasDerivAt_update x k (x k))))
  rwa [hpt] at hc

/-- Canonical Heisenberg commutation relation `[x^j, p^k] \psi = i \hbar \delta^{jk} \psi` for
`boppSpaceOp` and `boppMomentumOp` on `C^2` spacetime wavefunctions. -/
theorem boppShift_space_momentum_comm {D : ℕ} (θ : Fin D → ℝ) (hbar : ℝ) (j k : Fin D)
    {ψ : ℝ × (Fin D → ℝ) → ℂ} (hψ : ContDiff ℝ 2 ψ) (t : ℝ) (x : Fin D → ℝ) :
    boppSpaceOp θ j (boppMomentumOp hbar k ψ) (t, x) -
        boppMomentumOp hbar k (boppSpaceOp θ j ψ) (t, x) =
      Complex.I * (hbar : ℂ) * (if j = k then 1 else 0) * ψ (t, x) := by
  have h1 := contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) ψ from hψ)
  have hψ_diff : Differentiable ℝ ψ := h1.1
  have hf'_diff : Differentiable ℝ (fderiv ℝ ψ) := h1.2.2.differentiable_one
  let et : ℝ × (Fin D → ℝ) := (1, 0)
  let ek : ℝ × (Fin D → ℝ) := (0, Pi.single k 1)
  have hmom_eq : (fun s : ℝ ↦ boppMomentumOp hbar k ψ (s, x)) =
      fun s : ℝ ↦ -Complex.I * (hbar : ℂ) * fderiv ℝ ψ (s, x) ek := by
    ext s; rw [boppMomentumOp_def, deriv_space_eq_fderiv hψ_diff k s x]
  have hd_tk : HasDerivAt (fun s : ℝ ↦ fderiv ℝ ψ (s, x) ek)
      (fderiv ℝ (fderiv ℝ ψ) (t, x) et ek) t := by
    have hc := (((ContinuousLinearMap.apply ℝ ℂ ek).hasFDerivAt.comp (t, x)
      (hf'_diff (t, x)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))
    exact hc
  have hd_mom : deriv (fun s : ℝ ↦ boppMomentumOp hbar k ψ (s, x)) t =
      -Complex.I * (hbar : ℂ) * fderiv ℝ (fderiv ℝ ψ) (t, x) et ek := by
    rw [hmom_eq]; exact (hd_tk.const_mul (-Complex.I * (hbar : ℂ))).deriv
  have hsp_eq : (fun u : ℝ ↦ boppSpaceOp θ j ψ (t, Function.update x k u)) =
      fun u : ℝ ↦ (Function.update x k u j : ℂ) * ψ (t, Function.update x k u) -
        Complex.I * (θ j : ℂ) * fderiv ℝ ψ (t, Function.update x k u) et := by
    ext u; rw [boppSpaceOp_def, deriv_time_eq_fderiv hψ_diff t (Function.update x k u)]
  have hcoord : HasDerivAt (fun u : ℝ ↦ (Function.update x k u j : ℂ))
      (if j = k then (1 : ℂ) else 0) (x k) := by
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x k)
      (hasDerivAt_pi.mp (hasDerivAt_update x k (x k)) j)
    refine hc.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Pi.single_apply]
    split_ifs <;> simp
  have hψ_uk : HasDerivAt (fun u : ℝ ↦ ψ (t, Function.update x k u))
      (fderiv ℝ ψ (t, x) ek) (x k) := by
    have hpt : (t, Function.update x k (x k)) = (t, x) := by rw [Function.update_eq_self]
    have hc := ((hψ_diff (t, Function.update x k (x k))).hasFDerivAt).comp_hasDerivAt (x k)
      ((hasDerivAt_const (x k) t).prodMk (hasDerivAt_update x k (x k)))
    rwa [hpt] at hc
  have hd_sp : deriv (fun u : ℝ ↦ boppSpaceOp θ j ψ (t, Function.update x k u)) (x k) =
      ((if j = k then (1 : ℂ) else 0) * ψ (t, x) + (x j : ℂ) * fderiv ℝ ψ (t, x) ek) -
      Complex.I * (θ j : ℂ) * fderiv ℝ (fderiv ℝ ψ) (t, x) ek et := by
    rw [hsp_eq]
    have hmul := hcoord.mul hψ_uk
    rw [Function.update_eq_self] at hmul
    exact (hmul.sub ((hasDerivAt_fderiv_space hf'_diff k et t x).const_mul
      (Complex.I * (θ j : ℂ)))).deriv
  have hsymm : fderiv ℝ (fderiv ℝ ψ) (t, x) et ek = fderiv ℝ (fderiv ℝ ψ) (t, x) ek et :=
    second_derivative_symmetric (fun y ↦ (hψ_diff y).hasFDerivAt)
      (hf'_diff (t, x)).hasFDerivAt et ek
  simp only [boppSpaceOp_def, boppMomentumOp_def] at hd_mom hd_sp ⊢
  rw [hd_mom, hd_sp, deriv_space_eq_fderiv hψ_diff k t x, hsymm]
  ring

/-- Spatial momentum commutativity `[p^j, p^k] \psi = 0` (`\gamma^{jk} = 0`) on `C^2` spacetime
wavefunctions. -/
theorem boppShift_momentum_momentum_comm {D : ℕ} (hbar : ℝ) (j k : Fin D)
    {ψ : ℝ × (Fin D → ℝ) → ℂ} (hψ : ContDiff ℝ 2 ψ) (t : ℝ) (x : Fin D → ℝ) :
    boppMomentumOp hbar j (boppMomentumOp hbar k ψ) (t, x) -
      boppMomentumOp hbar k (boppMomentumOp hbar j ψ) (t, x) = 0 := by
  have h1 := contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) ψ from hψ)
  have hψ_diff : Differentiable ℝ ψ := h1.1
  have hf'_diff : Differentiable ℝ (fderiv ℝ ψ) := h1.2.2.differentiable_one
  let ej : ℝ × (Fin D → ℝ) := (0, Pi.single j 1)
  let ek : ℝ × (Fin D → ℝ) := (0, Pi.single k 1)
  have heq_jk : (fun u : ℝ ↦ boppMomentumOp hbar k ψ (t, Function.update x j u)) =
      fun u : ℝ ↦ -Complex.I * (hbar : ℂ) * fderiv ℝ ψ (t, Function.update x j u) ek := by
    ext u; rw [boppMomentumOp_def, deriv_space_eq_fderiv hψ_diff k t (Function.update x j u)]
  have heq_kj : (fun u : ℝ ↦ boppMomentumOp hbar j ψ (t, Function.update x k u)) =
      fun u : ℝ ↦ -Complex.I * (hbar : ℂ) * fderiv ℝ ψ (t, Function.update x k u) ej := by
    ext u; rw [boppMomentumOp_def, deriv_space_eq_fderiv hψ_diff j t (Function.update x k u)]
  have hsymm : fderiv ℝ (fderiv ℝ ψ) (t, x) ej ek = fderiv ℝ (fderiv ℝ ψ) (t, x) ek ej :=
    second_derivative_symmetric (fun y ↦ (hψ_diff y).hasFDerivAt)
      (hf'_diff (t, x)).hasFDerivAt ej ek
  rw [boppMomentumOp_def, boppMomentumOp_def]; dsimp only
  rw [heq_jk, heq_kj,
    ((hasDerivAt_fderiv_space hf'_diff j ek t x).const_mul (-Complex.I * (hbar : ℂ))).deriv,
    ((hasDerivAt_fderiv_space hf'_diff k ej t x).const_mul (-Complex.I * (hbar : ℂ))).deriv,
    hsymm]
  ring

/-! ### First-Order Noncommutative Expansions of Coulomb and Yukawa Potentials -/

private lemma hasDerivAt_shift_pow {D : ℕ} (hD : 3 ≤ D) {r : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (r + s) ^ (D - 2)) (((D : ℝ) - 2) * r ^ (D - 3)) 0 := by
  have h2 := ((hasDerivAt_id' (0 : ℝ)).const_add r).pow (D - 2)
  have hcast : ((D - 2 : ℕ) : ℝ) = (D : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ D)]; norm_num
  have hsub : D - 2 - 1 = D - 3 := by omega
  refine h2.congr_deriv ?_
  rw [add_zero, hcast, hsub]; ring

/-- Spatial radial derivative at `s = 0` of the shifted `D`-dimensional Coulomb potential
`s \mapsto -q_e^2 / (r + s)^{D - 2}` for `D \ge 3` and `r \ne 0`. -/
theorem hasDerivAt_coulombPotential_shift (q_e : ℝ) {D : ℕ} (hD : 3 ≤ D) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ coulombPotential q_e D (r + s))
      (((D : ℝ) - 2) * q_e ^ 2 / r ^ (D - 1)) 0 := by
  have hp : HasDerivAt (fun s : ℝ ↦ (r + s) ^ (D - 2)) (((D : ℝ) - 2) * r ^ (D - 3)) 0 :=
    hasDerivAt_shift_pow hD
  have hrpow : (r + 0) ^ (D - 2) ≠ 0 := by rw [add_zero]; exact pow_ne_zero _ hr
  have hfn : (fun s : ℝ ↦ coulombPotential q_e D (r + s)) =
      fun s : ℝ ↦ -q_e ^ 2 / (r + s) ^ (D - 2) := funext fun _ ↦ coulombPotential_def q_e D _
  rw [hfn]
  refine ((hasDerivAt_const (0 : ℝ) (-q_e ^ 2)).div hp hrpow).congr_deriv ?_
  have hpow1 : r ^ (D - 2) = r ^ (D - 3) * r := by rw [← pow_succ]; congr 1; omega
  have hpow2 : r ^ (D - 1) = r ^ (D - 3) * r ^ 2 := by rw [← pow_add]; congr 1; omega
  rw [add_zero, hpow1, hpow2]
  have hr3 : r ^ (D - 3) ≠ 0 := pow_ne_zero _ hr
  field_simp [hr, hr3]; ring

/-- First-order `\theta`-derivative at `\theta = 0` of the noncommutative shifted `D`-dimensional
Coulomb potential `\theta \mapsto -q_e^2 / (r - \theta E / \hbar)^{D - 2}`. -/
theorem hasDerivAt_coulombPotential_ncShift (q_e E hbar : ℝ) {D : ℕ} (hD : 3 ≤ D)
    {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun θ : ℝ ↦ coulombPotential q_e D (r - θ * E / hbar))
      (-((D : ℝ) - 2) * q_e ^ 2 * E / (hbar * r ^ (D - 1))) 0 := by
  have hlin : HasDerivAt (fun θ : ℝ ↦ -θ * E / hbar) (-E / hbar) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).neg.mul_const E).div_const hbar).congr_deriv (by ring)
  have hshift0 : HasDerivAt (fun s : ℝ ↦ coulombPotential q_e D (r + s))
      (((D : ℝ) - 2) * q_e ^ 2 / r ^ (D - 1)) (-0 * E / hbar) := by
    rw [show (-0 * E / hbar : ℝ) = 0 by ring]
    exact hasDerivAt_coulombPotential_shift q_e hD hr
  have hcomp := hshift0.comp (0 : ℝ) hlin
  have heq : ((fun s : ℝ ↦ coulombPotential q_e D (r + s)) ∘ fun θ : ℝ ↦ -θ * E / hbar) =
      fun θ : ℝ ↦ coulombPotential q_e D (r - θ * E / hbar) := by
    ext θ; simp only [Function.comp_apply]; ring_nf
  rw [heq] at hcomp
  exact hcomp.congr_deriv (by ring)

/-- Exact agreement between the first-order Taylor expansion at `\theta = 0` of the shifted
`D`-dimensional Coulomb potential and `ncCoulombPotentialFirstOrder`. -/
theorem coulombPotential_first_order_taylor (q_e θ E hbar : ℝ) {D : ℕ} (hD : 3 ≤ D)
    {r : ℝ} (hr : r ≠ 0) (hhbar : hbar ≠ 0) :
    coulombPotential q_e D r +
        θ * deriv (fun s : ℝ ↦ coulombPotential q_e D (r - s * E / hbar)) 0 =
      ncCoulombPotentialFirstOrder q_e θ E hbar D r := by
  rw [(hasDerivAt_coulombPotential_ncShift q_e E hbar hD hr).deriv,
    coulombPotential_def, ncCoulombPotentialFirstOrder_def]
  have hpow : r ^ (D - 1) = r ^ (D - 2) * r := by rw [← pow_succ]; congr 1; omega
  have hrpow : r ^ (D - 2) ≠ 0 := pow_ne_zero _ hr
  rw [hpow]; field_simp [hr, hhbar, hrpow]; ring

/-- First-order `\theta`-derivative at `\theta = 0` of the noncommutative shifted `D`-dimensional
Yukawa potential `\theta \mapsto -V_0 \exp(-\eta (r - \theta E / \hbar)) /
(r - \theta E / \hbar)^{D - 2}`. -/
theorem hasDerivAt_yukawaPotential_shift (V₀ η E hbar : ℝ) {D : ℕ} (hD : 3 ≤ D)
    {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun θ : ℝ ↦ yukawaPotential V₀ η D (r - θ * E / hbar))
      (-(V₀ * Real.exp (-η * r) / r ^ (D - 2)) * ((η * r + ((D : ℝ) - 2)) * E / (hbar * r))) 0 := by
  have hu : HasDerivAt (fun θ : ℝ ↦ r - θ * E / hbar) (-E / hbar) 0 :=
    ((hasDerivAt_const (0 : ℝ) r).sub
      (((hasDerivAt_id' (0 : ℝ)).mul_const E).div_const hbar)).congr_deriv (by ring)
  have hexp : HasDerivAt (fun θ : ℝ ↦ -V₀ * Real.exp (-η * (r - θ * E / hbar)))
      (-V₀ * Real.exp (-η * r) * (η * E / hbar)) 0 := by
    refine (((hu.const_mul (-η)).exp).const_mul (-V₀)).congr_deriv ?_
    simp only [zero_mul, zero_div, sub_zero]; ring
  have hden : HasDerivAt (fun θ : ℝ ↦ (r - θ * E / hbar) ^ (D - 2))
      (((D : ℝ) - 2) * r ^ (D - 3) * (-E / hbar)) 0 := by
    have hcast : ((D - 2 : ℕ) : ℝ) = (D : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ D)]; norm_num
    have hsub : D - 2 - 1 = D - 3 := by omega
    refine (hu.pow (D - 2)).congr_deriv ?_
    simp only [zero_mul, zero_div, sub_zero, hcast, hsub]
  have hden0 : (r - 0 * E / hbar) ^ (D - 2) ≠ 0 := by
    simp only [zero_mul, zero_div, sub_zero]; exact pow_ne_zero _ hr
  have hfn : (fun θ : ℝ ↦ yukawaPotential V₀ η D (r - θ * E / hbar)) =
      fun θ : ℝ ↦ (-V₀ * Real.exp (-η * (r - θ * E / hbar))) / (r - θ * E / hbar) ^ (D - 2) :=
    funext fun _ ↦ yukawaPotential_def V₀ η D _
  rw [hfn]
  refine (hexp.div hden hden0).congr_deriv ?_
  have hpow1 : r ^ (D - 2) = r ^ (D - 3) * r := by rw [← pow_succ]; congr 1; omega
  have hr3 : r ^ (D - 3) ≠ 0 := pow_ne_zero _ hr
  simp only [zero_mul, zero_div, sub_zero]
  rw [hpow1]; field_simp [hr, hr3]; ring

/-- Exact agreement between the first-order Taylor expansion at `\theta = 0` of the shifted
`D`-dimensional Yukawa potential and `ncYukawaPotentialFirstOrder`. -/
theorem yukawaPotential_first_order_taylor (V₀ η θ E hbar : ℝ) {D : ℕ} (hD : 3 ≤ D)
    {r : ℝ} (hr : r ≠ 0) (hhbar : hbar ≠ 0) :
    yukawaPotential V₀ η D r +
        θ * deriv (fun s : ℝ ↦ yukawaPotential V₀ η D (r - s * E / hbar)) 0 =
      ncYukawaPotentialFirstOrder V₀ η θ E hbar D r := by
  rw [(hasDerivAt_yukawaPotential_shift V₀ η E hbar hD hr).deriv,
    yukawaPotential_def, ncYukawaPotentialFirstOrder_def]
  have hrpow : r ^ (D - 2) ≠ 0 := pow_ne_zero _ hr
  field_simp [hr, hhbar, hrpow]; ring

/-! ### Hyperspherical Harmonics, Polar Laplacian, and Radial Schrödinger Equations -/

/-- Eigenvalue equation `-\Delta_{S^{n}} Y = \lambda_{n + 1} Y` on the unit round `n`-sphere
`S^n \subset \mathbb{R}^{n + 1}` (`D = n + 1`) for any spherical harmonic
`Y \in MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) \ell`. -/
theorem hypersphericalHarmonic_eigenvalue (n ℓ : ℕ)
    {Y : ContinuousMap (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ℝ}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) ℓ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    -TauCeti.Manifold.laplaceBeltrami (𝓡 n)
        (Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) p =
      hypersphericalEigenvalue (n + 1) ℓ * Y p := by
  have h := MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY p
  rw [hypersphericalEigenvalue_def, h]
  push_cast
  ring

private lemma sphere_smul_ne_zero {n : ℕ} {t : ℝ} (ht : t ≠ 0)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    t • (q : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
  intro h0
  have hn : ‖t • (q : EuclideanSpace ℝ (Fin (n + 1)))‖ = 0 := by rw [h0, norm_zero]
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, norm_eq_zero] at hn
  exact ht hn

private lemma inv_norm_smul_eq_sphere {n : ℕ} {t : ℝ} (ht : 0 < t)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖t • (q : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ •
        (t • (q : EuclideanSpace ℝ (Fin (n + 1)))) =
      (q : EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos ht, smul_smul,
    inv_mul_cancel₀ ht.ne', one_smul]

/-- Polar separation of variables for the `(n + 1)`-dimensional Euclidean Laplacian: for a `C^2`
radial profile `\psi` at `r > 0` and a spherical harmonic
`Y \in MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) \ell`, the separated wavefunction
`\Phi(x) = \psi(\|x\|) Y(x / \|x\|)` satisfies
`\Delta \Phi(r p) = (\psi''(r) + (n / r) \psi'(r) - (\lambda_{n + 1} / r^2) \psi(r)) Y(p)`. -/
theorem laplacian_radial_mul_sphericalHarmonic (n ℓ : ℕ)
    {Y : ContinuousMap (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ℝ}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) ℓ)
    (ψ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (hψ : ContDiffAt ℝ 2 ψ r)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let Φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
      if hx : x = 0 then 0
      else ψ ‖x‖ * Y ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    Δ Φ (r • (p : EuclideanSpace ℝ (Fin (n + 1)))) =
      (deriv (deriv ψ) r + ((n : ℝ) / r) * deriv ψ r -
        hypersphericalEigenvalue (n + 1) ℓ / r ^ 2 * ψ r) * Y p := by
  intro Φ
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact n
  obtain ⟨P, -, hPY⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  have hrp_ne : r • (p : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := sphere_smul_ne_zero hr.ne' p
  have hrp_norm : ‖r • (p : EuclideanSpace ℝ (Fin (n + 1)))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hΦ_ev : Φ =ᶠ[𝓝 (r • (p : EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ ψ ‖x‖ * MvPolynomial.eval (‖x‖⁻¹ • x) P := by
    filter_upwards [isOpen_ne.mem_nhds hrp_ne] with x hx
    dsimp only [Φ]
    rw [dite_eq_right hx, ← hPY, MvPolynomial.sphereEval_apply]
  have hnorm_cd : ContDiffAt ℝ 2 (norm : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (r • (p : EuclideanSpace ℝ (Fin (n + 1)))) := contDiffAt_norm ℝ hrp_ne
  have hψ_norm_cd : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ψ ‖x‖)
      (r • (p : EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hψ' : ContDiffAt ℝ 2 ψ ‖r • (p : EuclideanSpace ℝ (Fin (n + 1)))‖ := by
      rwa [hrp_norm]
    exact hψ'.comp _ hnorm_cd
  have hunit_cd : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖⁻¹ • x)
      (r • (p : EuclideanSpace ℝ (Fin (n + 1)))) :=
    (hnorm_cd.inv (norm_ne_zero_iff.mpr hrp_ne)).smul contDiffAt_id
  have hP_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ MvPolynomial.eval x P) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toContinuousLinearMap P).contDiff
  have hΦ_cd : ContDiffAt ℝ 2 Φ (r • (p : EuclideanSpace ℝ (Fin (n + 1)))) :=
    (hψ_norm_cd.mul ((hP_cd.contDiffAt.of_le (by simp)).comp _ hunit_cd)).congr_of_eventuallyEq
      hΦ_ev
  have hpol := TauCeti.laplacian_polar_decomp (n := n) (E := EuclideanSpace ℝ (Fin (n + 1)))
    hr hΦ_cd
  have hrad_ev : (fun t : ℝ ↦ Φ (t • (p : EuclideanSpace ℝ (Fin (n + 1))))) =ᶠ[𝓝 r]
      fun t : ℝ ↦ ψ t * Y p := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have htne : t • (p : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := sphere_smul_ne_zero ht.ne' p
    have htnorm : ‖t • (p : EuclideanSpace ℝ (Fin (n + 1)))‖ = t := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    dsimp only [Φ]
    rw [dite_eq_right htne]
    simp_rw [inv_norm_smul_eq_sphere ht p, htnorm]
  have hderiv1 : deriv (fun t : ℝ ↦ Φ (t • (p : EuclideanSpace ℝ (Fin (n + 1))))) r =
      deriv ψ r * Y p := by
    rw [hrad_ev.deriv_eq, deriv_mul_const_field]
  have hderiv1_ev : deriv (fun t : ℝ ↦ Φ (t • (p : EuclideanSpace ℝ (Fin (n + 1))))) =ᶠ[𝓝 r]
      fun t : ℝ ↦ deriv ψ t * Y p := by
    have hrad_ev2 := hrad_ev.eventually_nhds
    filter_upwards [hrad_ev2] with t ht
    rw [Filter.EventuallyEq.deriv_eq ht, deriv_mul_const_field]
  have hderiv2 : deriv (deriv (fun t : ℝ ↦ Φ (t • (p : EuclideanSpace ℝ (Fin (n + 1)))))) r =
      deriv (deriv ψ) r * Y p := by
    rw [hderiv1_ev.deriv_eq, deriv_mul_const_field]
  have hsph_fn : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        Φ (r • (q : EuclideanSpace ℝ (Fin (n + 1))))) =
      ψ r • (Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) := by
    ext q
    have hrq_ne : r • (q : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := sphere_smul_ne_zero hr.ne' q
    have hrq_norm : ‖r • (q : EuclideanSpace ℝ (Fin (n + 1)))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    dsimp only [Φ, Pi.smul_apply, smul_eq_mul]
    rw [dite_eq_right hrq_ne]
    simp_rw [inv_norm_smul_eq_sphere hr q, hrq_norm]
  have hY_cm : ContMDiff (𝓡 n) 𝓘(ℝ) 2
      (Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :=
    (MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hY).of_le (by simp)
  have hsph_lap : TauCeti.Manifold.laplaceBeltrami (𝓡 n)
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        Φ (r • (q : EuclideanSpace ℝ (Fin (n + 1))))) p =
      -(hypersphericalEigenvalue (n + 1) ℓ * Y p) * ψ r := by
    rw [hsph_fn, TauCeti.Manifold.laplaceBeltrami_smul (𝓡 n) (ψ r) hY_cm p,
      neg_eq_iff_eq_neg.mp (hypersphericalHarmonic_eigenvalue n ℓ hY p), mul_comm]
  rw [hpol, hderiv1, hderiv2, hsph_lap]
  ring

/-- Equivalence on `r > 0` between the full `(D + 1)`-dimensional noncommutative Coulomb
Schrödinger equation (with `D = n + 1 \ge 2`) for the separated ansatz
`\Phi(x) = \psi(\|x\|) Y(x / \|x\|)` and
`radialSchrodingerOp (n + 1) m hbar E q_e \theta \ell \psi r * Y(p) = 0`. -/
theorem radialSchrodingerOp_eq_euclidean_iff {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ)
    {Y : ContinuousMap (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ℝ}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) ℓ)
    {m hbar : ℝ} (hm : m ≠ 0) (hhbar : hbar ≠ 0) (E q_e θ : ℝ)
    (ψ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (hψ : ContDiffAt ℝ 2 ψ r)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let Φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
      if hx : x = 0 then 0
      else ψ ‖x‖ * Y ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    (-hbar ^ 2 / (2 * m) * Δ Φ (r • (p : EuclideanSpace ℝ (Fin (n + 1)))) +
        ncCoulombPotentialFirstOrder q_e θ E hbar (n + 1) r *
          Φ (r • (p : EuclideanSpace ℝ (Fin (n + 1)))) =
      E * Φ (r • (p : EuclideanSpace ℝ (Fin (n + 1))))) ↔
      radialSchrodingerOp (n + 1) m hbar E q_e θ ℓ ψ r * Y p = 0 := by
  intro Φ
  have hrp_ne : r • (p : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := sphere_smul_ne_zero hr.ne' p
  have hrp_norm : ‖r • (p : EuclideanSpace ℝ (Fin (n + 1)))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hΦ_val : Φ (r • (p : EuclideanSpace ℝ (Fin (n + 1)))) = ψ r * Y p := by
    dsimp only [Φ]
    rw [dite_eq_right hrp_ne]
    simp_rw [inv_norm_smul_eq_sphere hr p, hrp_norm]
  have hlap := laplacian_radial_mul_sphericalHarmonic n ℓ hY ψ hr hψ p
  dsimp only at hlap
  rw [hlap, hΦ_val, ncCoulombPotentialFirstOrder_def, radialSchrodingerOp_def]
  have hpow : r ^ (n + 1 - 1) = r ^ (n + 1 - 2) * r := by rw [← pow_succ]; congr 1; omega
  have hrpow : r ^ (n + 1 - 2) ≠ 0 := pow_ne_zero _ hr.ne'
  have hDcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hpow, hDcast]
  constructor
  · intro h
    have hmul := congrArg ((-2 * m / hbar ^ 2) * ·) (sub_eq_zero.mpr h)
    rw [mul_zero] at hmul
    convert hmul using 1
    field_simp [hm, hhbar, hr.ne', hrpow]; ring
  · intro h
    have hmul := congrArg ((-hbar ^ 2 / (2 * m)) * ·) h
    rw [mul_zero] at hmul
    apply sub_eq_zero.mp
    convert hmul using 1
    field_simp [hm, hhbar, hr.ne', hrpow]; ring

/-- Equivalence on `r > 0` between the `(D + 1)`-dimensional noncommutative Coulomb radial
Schrödinger eigenvalue equation and `radialSchrodingerOp D m hbar E q_e \theta \ell \psi r = 0`
for `D \ge 2`. -/
theorem radialSchrodingerOp_eq_zero_iff {D : ℕ} (hD : 2 ≤ D) {m hbar : ℝ} (hm : m ≠ 0)
    (hhbar : hbar ≠ 0) (E q_e θ : ℝ) (ℓ : ℕ) (ψ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    -hbar ^ 2 / (2 * m) *
        (deriv (deriv ψ) r + ((D : ℝ) - 1) / r * deriv ψ r -
          hypersphericalEigenvalue D ℓ / r ^ 2 * ψ r) +
      ncCoulombPotentialFirstOrder q_e θ E hbar D r * ψ r = E * ψ r ↔
    radialSchrodingerOp D m hbar E q_e θ ℓ ψ r = 0 := by
  rw [ncCoulombPotentialFirstOrder_def, radialSchrodingerOp_def]
  have hpow : r ^ (D - 1) = r ^ (D - 2) * r := by rw [← pow_succ]; congr 1; omega
  have hr0 : r ≠ 0 := hr.ne'
  have hrpow : r ^ (D - 2) ≠ 0 := pow_ne_zero _ hr0
  rw [hpow]
  constructor
  · intro h
    have hmul := congrArg ((-2 * m / hbar ^ 2) * ·) (sub_eq_zero.mpr h)
    rw [mul_zero] at hmul
    convert hmul using 1
    field_simp [hm, hhbar, hr0, hrpow]; ring
  · intro h
    have hmul := congrArg ((-hbar ^ 2 / (2 * m)) * ·) h
    rw [mul_zero] at hmul
    apply sub_eq_zero.mp
    convert hmul using 1
    field_simp [hm, hhbar, hr0, hrpow]; ring

/-- Specialization of `radialSchrodingerOp` to `D = 4` spatial dimensions. -/
theorem radialSchrodingerOp_four_eq (m hbar E q_e θ : ℝ) (ℓ : ℕ) (ψ : ℝ → ℝ) (r : ℝ) :
    radialSchrodingerOp 4 m hbar E q_e θ ℓ ψ r =
      radialSchrodingerOp4 m hbar E q_e θ ℓ ψ r := by
  rw [radialSchrodingerOp_def, radialSchrodingerOp4_def]
  norm_num only [Nat.reduceSub, Nat.cast_ofNat]; ring

/-- Equivalence on `r > 0` between the `(D + 1)`-dimensional noncommutative Yukawa radial
Schrödinger eigenvalue equation and `\psi''(r) + ((D - 1) / r) \psi'(r) + s_D(r) \psi(r) = 0`
for `D \ge 2`. -/
theorem yukawaRadialSchrodinger_eq_zero_iff {D : ℕ} (hD : 2 ≤ D) {m hbar : ℝ} (hm : m ≠ 0)
    (hhbar : hbar ≠ 0) (E V₀ η θ : ℝ) (ℓ : ℕ) (ψ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    -hbar ^ 2 / (2 * m) *
        (deriv (deriv ψ) r + ((D : ℝ) - 1) / r * deriv ψ r -
          hypersphericalEigenvalue D ℓ / r ^ 2 * ψ r) +
      ncYukawaPotentialFirstOrder V₀ η θ E hbar D r * ψ r = E * ψ r ↔
    deriv (deriv ψ) r + ((D : ℝ) - 1) / r * deriv ψ r +
      yukawaRadialCoeff D m hbar E V₀ η θ ℓ r * ψ r = 0 := by
  rw [ncYukawaPotentialFirstOrder_def, yukawaRadialCoeff_def]
  have hDcast : (D : ℝ) - 2 = ((D - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hD]; norm_num
  have hr0 : r ≠ 0 := hr.ne'
  have hrpow : r ^ (D - 2) ≠ 0 := pow_ne_zero _ hr0
  rw [hDcast]
  constructor
  · intro h
    have hmul := congrArg ((-2 * m / hbar ^ 2) * ·) (sub_eq_zero.mpr h)
    rw [mul_zero] at hmul
    convert hmul using 1
    field_simp [hm, hhbar, hr0, hrpow]; ring
  · intro h
    have hmul := congrArg ((-hbar ^ 2 / (2 * m)) * ·) h
    rw [mul_zero] at hmul
    apply sub_eq_zero.mp
    convert hmul using 1
    field_simp [hm, hhbar, hr0, hrpow]; ring

/-- Specialization of the noncommutative Yukawa radial Schrödinger equation on `r > 0`
to `D = 4`. -/
theorem yukawaRadialSchrodinger4_eq_zero_iff {m hbar : ℝ} (hm : m ≠ 0) (hhbar : hbar ≠ 0)
    (E V₀ η θ : ℝ) (ℓ : ℕ) (ψ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    -hbar ^ 2 / (2 * m) *
        (deriv (deriv ψ) r + 3 / r * deriv ψ r -
          hypersphericalEigenvalue 4 ℓ / r ^ 2 * ψ r) +
      ncYukawaPotentialFirstOrder V₀ η θ E hbar 4 r * ψ r = E * ψ r ↔
    deriv (deriv ψ) r + 3 / r * deriv ψ r +
      yukawaRadialCoeff 4 m hbar E V₀ η θ ℓ r * ψ r = 0 := by
  have h := yukawaRadialSchrodinger_eq_zero_iff (by norm_num : 2 ≤ 4) hm hhbar E V₀ η θ ℓ ψ hr
  norm_num only [Nat.reduceSub, Nat.cast_ofNat] at h
  exact h

/-! ### Bessel Wronskian and Perturbative Solution in `D = 4` -/

private lemma continuousOn_besselJ (ε : ℝ) :
    ContinuousOn (Real.besselJ ε) (Set.Ioi 0) :=
  fun _ hx ↦ (Real.hasDerivAt_besselJ ε hx).continuousAt.continuousWithinAt

private lemma continuousOn_besselY (ε : ℝ) :
    ContinuousOn (Real.besselY ε) (Set.Ioi 0) :=
  (Real.contDiffOn_besselY_Ioi ε).continuousOn

private lemma differentiableAt_deriv_besselJ (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv (Real.besselJ ε)) x := by
  have hev : deriv (Real.besselJ ε) =ᶠ[𝓝 x]
      fun y : ℝ ↦ ε / y * Real.besselJ ε y - Real.besselJ (ε + 1) y := by
    filter_upwards [eventually_gt_nhds hx] with y hy using (Real.hasDerivAt_besselJ ε hy).deriv
  exact ((((differentiableAt_const ε).div differentiableAt_id hx.ne').mul
    (Real.hasDerivAt_besselJ ε hx).differentiableAt).sub
    (Real.hasDerivAt_besselJ (ε + 1) hx).differentiableAt).congr_of_eventuallyEq hev

private lemma differentiableAt_deriv_besselY (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv (Real.besselY ε)) x := by
  have hev : deriv (Real.besselY ε) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (ε / y) * Real.besselY ε y - Real.besselY (ε + 1) y := by
    filter_upwards [eventually_gt_nhds hx] with y hy using (Real.hasDerivAt_besselY ε hy).deriv
  exact ((((differentiableAt_const ε).div differentiableAt_id hx.ne').mul
    (Real.hasDerivAt_besselY ε hx).differentiableAt).sub
    (Real.hasDerivAt_besselY (ε + 1) hx).differentiableAt).congr_of_eventuallyEq hev

/-- Lommel's Wronskian `J_\varepsilon(x) Y_\varepsilon'(x) - J_\varepsilon'(x) Y_\varepsilon(x) =
2 / (\pi x)` for any real order `\varepsilon` and `x > 0`. -/
theorem besselJY_wronskian (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.besselJ ε x * deriv (Real.besselY ε) x -
      deriv (Real.besselJ ε) x * Real.besselY ε x = 2 / (Real.pi * x) := by
  rw [(Real.hasDerivAt_besselJ ε hx).deriv, (Real.hasDerivAt_besselY ε hx).deriv]
  have hlom := Real.besselJ_mul_besselY_sub ε hx
  linear_combination -hlom

private lemma hasDerivAt_inv_mul_bessel {f : ℝ → ℝ}
    (hf : ∀ {y : ℝ}, 0 < y → DifferentiableAt ℝ f y)
    {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ (1 / s) * f (α * s))
      (-(1 / r ^ 2) * f (α * r) + (α / r) * deriv f (α * r)) r := by
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(1 / r ^ 2)) r :=
    ((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id' r) hr.ne').congr_deriv (by ring)
  have harg : HasDerivAt (fun s : ℝ ↦ α * s) α r :=
    ((hasDerivAt_id' r).const_mul α).congr_deriv (mul_one α)
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (α * s)) (deriv f (α * r) * α) r :=
    ((hf (mul_pos hα hr)).hasDerivAt).comp r harg
  exact (hinv.mul hcomp).congr_deriv (by ring)

private lemma differentiableAt_deriv_inv_mul_bessel {f : ℝ → ℝ}
    (hf1 : ∀ {y : ℝ}, 0 < y → DifferentiableAt ℝ f y)
    (hf2 : ∀ {y : ℝ}, 0 < y → DifferentiableAt ℝ (deriv f) y)
    {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (fun s : ℝ ↦ (1 / s) * f (α * s))) r := by
  have hev : deriv (fun s : ℝ ↦ (1 / s) * f (α * s)) =ᶠ[𝓝 r]
      fun s ↦ -(1 / s ^ 2) * f (α * s) + (α / s) * deriv f (α * s) := by
    filter_upwards [eventually_gt_nhds hr] with s hs using
      (hasDerivAt_inv_mul_bessel hf1 hα hs).deriv
  have harg : DifferentiableAt ℝ (fun s : ℝ ↦ α * s) r := differentiableAt_id.const_mul α
  have hinv2 : DifferentiableAt ℝ (fun s : ℝ ↦ -(1 / s ^ 2)) r :=
    ((differentiableAt_const (1 : ℝ)).div (hasDerivAt_pow 2 r).differentiableAt
      (pow_ne_zero 2 hr.ne')).neg
  exact ((hinv2.mul ((hf1 (mul_pos hα hr)).comp r harg)).add
    (((differentiableAt_const α).div differentiableAt_id hr.ne').mul
      ((hf2 (mul_pos hα hr)).comp r harg))).congr_of_eventuallyEq hev

private lemma differentiableAt_deriv_uJ {α : ℝ} (hα : 0 < α) (ε : ℝ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (fun s : ℝ ↦ (1 / s) * Real.besselJ ε (α * s))) r :=
  differentiableAt_deriv_inv_mul_bessel
    (fun hy ↦ (Real.hasDerivAt_besselJ ε hy).differentiableAt)
    (fun hy ↦ differentiableAt_deriv_besselJ ε hy) hα hr

private lemma differentiableAt_deriv_uY {α : ℝ} (hα : 0 < α) (ε : ℝ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (fun s : ℝ ↦ (1 / s) * Real.besselY ε (α * s))) r :=
  differentiableAt_deriv_inv_mul_bessel
    (fun hy ↦ (Real.hasDerivAt_besselY ε hy).differentiableAt)
    (fun hy ↦ differentiableAt_deriv_besselY ε hy) hα hr

private lemma inv_mul_bessel_solves_reduced_ode {f : ℝ → ℝ} {ε : ℝ}
    (hf1 : ∀ {y : ℝ}, 0 < y → DifferentiableAt ℝ f y)
    (hf2 : ∀ {y : ℝ}, 0 < y → DifferentiableAt ℝ (deriv f) y)
    (hode : ∀ {y : ℝ}, 0 < y →
      y ^ 2 * deriv (deriv f) y + y * deriv f y + (y ^ 2 - ε ^ 2) * f y = 0)
    {α : ℝ} (hα : 0 < α) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun s : ℝ ↦ (1 / s) * f (α * s))) r +
      3 / r * deriv (fun s : ℝ ↦ (1 / s) * f (α * s)) r +
      (α ^ 2 - (ε ^ 2 - 1) / r ^ 2) * ((1 / r) * f (α * r)) = 0 := by
  have hd1 (s : ℝ) (hs : 0 < s) :
      deriv (fun t : ℝ ↦ (1 / t) * f (α * t)) s =
        -(1 / s ^ 2) * f (α * s) + (α / s) * deriv f (α * s) :=
    (hasDerivAt_inv_mul_bessel hf1 hα hs).deriv
  have hev : deriv (fun t : ℝ ↦ (1 / t) * f (α * t)) =ᶠ[𝓝 r]
      fun s : ℝ ↦ -(1 / s ^ 2) * f (α * s) + (α / s) * deriv f (α * s) := by
    filter_upwards [eventually_gt_nhds hr] with s hs using hd1 s hs
  have harg : HasDerivAt (fun s : ℝ ↦ α * s) α r :=
    ((hasDerivAt_id' r).const_mul α).congr_deriv (mul_one α)
  have hf1_at : HasDerivAt (fun s : ℝ ↦ f (α * s)) (deriv f (α * r) * α) r :=
    ((hf1 (mul_pos hα hr)).hasDerivAt).comp r harg
  have hf2_at : HasDerivAt (fun s : ℝ ↦ deriv f (α * s)) (deriv (deriv f) (α * r) * α) r :=
    ((hf2 (mul_pos hα hr)).hasDerivAt).comp r harg
  have hterm1 : HasDerivAt (fun s : ℝ ↦ -(1 / s ^ 2)) (2 / r ^ 3) r :=
    (((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_pow 2 r)
      (pow_ne_zero 2 hr.ne')).neg).congr_deriv (by field_simp [hr.ne']; ring)
  have hterm2 : HasDerivAt (fun s : ℝ ↦ α / s) (-(α / r ^ 2)) r :=
    ((hasDerivAt_const r α).div (hasDerivAt_id' r) hr.ne').congr_deriv
      (by field_simp [hr.ne']; ring)
  have hd2 : HasDerivAt (fun s : ℝ ↦ -(1 / s ^ 2) * f (α * s) + (α / s) * deriv f (α * s))
      ((2 / r ^ 3) * f (α * r) + (-(1 / r ^ 2)) * (deriv f (α * r) * α) +
        ((-(α / r ^ 2)) * deriv f (α * r) + (α / r) * (deriv (deriv f) (α * r) * α))) r :=
    (hterm1.mul hf1_at).add (hterm2.mul hf2_at)
  rw [hev.deriv_eq, hd2.deriv, hd1 r hr]
  have hb := hode (mul_pos hα hr)
  have hcombine :
      ((2 / r ^ 3) * f (α * r) + -(1 / r ^ 2) * (deriv f (α * r) * α) +
          (-(α / r ^ 2) * deriv f (α * r) + (α / r) * (deriv (deriv f) (α * r) * α))) +
        3 / r * (-(1 / r ^ 2) * f (α * r) + (α / r) * deriv f (α * r)) +
        (α ^ 2 - (ε ^ 2 - 1) / r ^ 2) * ((1 / r) * f (α * r)) =
      (1 / r ^ 3) * ((α * r) ^ 2 * deriv (deriv f) (α * r) + (α * r) * deriv f (α * r) +
        ((α * r) ^ 2 - ε ^ 2) * f (α * r)) := by field_simp [hr.ne']; ring
  rw [hcombine, hb, mul_zero]

private lemma homogeneous_bessel_properties {α : ℝ} (hα : 0 < α) (ε c c' : ℝ) {r : ℝ}
    (hr : 0 < r) :
    let u := fun s : ℝ ↦ (c / s) * Real.besselJ ε (α * s) + (c' / s) * Real.besselY ε (α * s)
    DifferentiableAt ℝ u r ∧
      DifferentiableAt ℝ (deriv u) r ∧
      deriv (deriv u) r + 3 / r * deriv u r + (α ^ 2 - (ε ^ 2 - 1) / r ^ 2) * u r = 0 := by
  intro u
  let uJ : ℝ → ℝ := fun s ↦ (1 / s) * Real.besselJ ε (α * s)
  let uY : ℝ → ℝ := fun s ↦ (1 / s) * Real.besselY ε (α * s)
  have hu_eq : u = fun s ↦ c * uJ s + c' * uY s := by ext s; dsimp only [u, uJ, uY]; ring
  have huJ_diff : ∀ {s : ℝ}, 0 < s → DifferentiableAt ℝ uJ s := fun hs ↦
    (hasDerivAt_inv_mul_bessel (fun hy ↦ (Real.hasDerivAt_besselJ ε hy).differentiableAt)
      hα hs).differentiableAt
  have huY_diff : ∀ {s : ℝ}, 0 < s → DifferentiableAt ℝ uY s := fun hs ↦
    (hasDerivAt_inv_mul_bessel (fun hy ↦ (Real.hasDerivAt_besselY ε hy).differentiableAt)
      hα hs).differentiableAt
  have hd1 : ∀ s > 0, deriv u s = c * deriv uJ s + c' * deriv uY s := fun s hs ↦ by
    rw [hu_eq]
    exact (((huJ_diff hs).hasDerivAt.const_mul c).add
      ((huY_diff hs).hasDerivAt.const_mul c')).deriv
  have hev : deriv u =ᶠ[𝓝 r] fun s ↦ c * deriv uJ s + c' * deriv uY s := by
    filter_upwards [eventually_gt_nhds hr] with s hs using hd1 s hs
  have hu_d1 : DifferentiableAt ℝ u r := by
    rw [hu_eq]; exact ((huJ_diff hr).const_mul c).add ((huY_diff hr).const_mul c')
  have hu_d2_at := ((differentiableAt_deriv_uJ hα ε hr).hasDerivAt.const_mul c).add
    ((differentiableAt_deriv_uY hα ε hr).hasDerivAt.const_mul c')
  refine ⟨hu_d1, hu_d2_at.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
  have hd2 : deriv (deriv u) r = c * deriv (deriv uJ) r + c' * deriv (deriv uY) r :=
    hev.deriv_eq.trans hu_d2_at.deriv
  have hodeJ := inv_mul_bessel_solves_reduced_ode
    (fun hy ↦ (Real.hasDerivAt_besselJ ε hy).differentiableAt)
    (fun hy ↦ differentiableAt_deriv_besselJ ε hy)
    (fun hy ↦ Real.sq_mul_deriv_deriv_besselJ_add ε hy) hα hr
  have hodeY := inv_mul_bessel_solves_reduced_ode
    (fun hy ↦ (Real.hasDerivAt_besselY ε hy).differentiableAt)
    (fun hy ↦ differentiableAt_deriv_besselY ε hy)
    (fun hy ↦ Real.sq_mul_deriv_deriv_besselY_add ε hy) hα hr
  have hur : u r = c * uJ r + c' * uY r := by rw [hu_eq]
  rw [hd2, hd1 r hr, hur]
  linear_combination c * hodeJ + c' * hodeY

/-- Zero-order (`\theta = 0`) general solution `\psi_0(r) = (c / r) J_\varepsilon(\alpha r) +
(c' / r) Y_\varepsilon(\alpha r)` of the `(4 + 1)`-dimensional radial Schrödinger equation on
`r > 0`, where `\alpha^2 = 2 m E / \hbar^2` and `\varepsilon^2 = 1 + \lambda_4 - \nu^2`. -/
theorem radialSchrodingerOp4_zero_theta_solution (m hbar E q_e α ε c c' : ℝ) (ℓ : ℕ)
    (hα : 0 < α) (hα_sq : α ^ 2 = 2 * m * E / hbar ^ 2)
    (hε_sq : ε ^ 2 = 1 + hypersphericalEigenvalue 4 ℓ - 2 * m * q_e ^ 2 / hbar ^ 2)
    {r : ℝ} (hr : 0 < r) :
    radialSchrodingerOp4 m hbar E q_e 0 ℓ
      (fun s ↦ (c / s) * Real.besselJ ε (α * s) + (c' / s) * Real.besselY ε (α * s)) r = 0 := by
  have hode := (homogeneous_bessel_properties hα ε c c' hr).2.2
  dsimp only at hode
  rw [radialSchrodingerOp4_def]
  simp only [mul_zero, zero_mul, zero_div, sub_zero]
  have hcoef :
      -((hypersphericalEigenvalue 4 ℓ - 2 * m * q_e ^ 2 / hbar ^ 2) / r ^ 2 -
          2 * m * E / hbar ^ 2) =
        α ^ 2 - (ε ^ 2 - 1) / r ^ 2 := by rw [hα_sq, hε_sq]; field_simp [hr.ne']; ring
  rw [← hcoef] at hode
  linear_combination hode

/-- Exact expansion of `radialSchrodingerOp4` on the first-order perturbative ansatz
`\psi(r, \theta) = \psi_0(r) + \theta \chi(r)` into zeroth-, first-, and second-order terms
in `\theta`. -/
theorem radialSchrodingerOp4_first_order_expansion (m hbar E q_e θ : ℝ) (ℓ : ℕ)
    (ψ₀ χ : ℝ → ℝ) {r : ℝ}
    (hψ₀₁ : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ ψ₀ s)
    (hχ₁ : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ χ s)
    (hψ₀₂ : DifferentiableAt ℝ (deriv ψ₀) r)
    (hχ₂ : DifferentiableAt ℝ (deriv χ) r) :
    radialSchrodingerOp4 m hbar E q_e θ ℓ (fun s ↦ ψ₀ s + θ * χ s) r =
      radialSchrodingerOp4 m hbar E q_e 0 ℓ ψ₀ r +
        θ * (deriv (deriv χ) r + 3 / r * deriv χ r +
          (2 * m * E / hbar ^ 2 -
            (hypersphericalEigenvalue 4 ℓ - 2 * m * q_e ^ 2 / hbar ^ 2) / r ^ 2) * χ r +
          (2 * (2 * m * q_e ^ 2 / hbar ^ 2) * E / (hbar * r ^ 3)) * ψ₀ r) +
        θ ^ 2 * ((2 * (2 * m * q_e ^ 2 / hbar ^ 2) * E / (hbar * r ^ 3)) * χ r) := by
  have hev : deriv (fun s ↦ ψ₀ s + θ * χ s) =ᶠ[𝓝 r] fun s ↦ deriv ψ₀ s + θ * deriv χ s := by
    filter_upwards [hψ₀₁, hχ₁] with s hs1 hs2
    exact (hs1.hasDerivAt.add (hs2.hasDerivAt.const_mul θ)).deriv
  have hd2 : deriv (deriv (fun s ↦ ψ₀ s + θ * χ s)) r =
      deriv (deriv ψ₀) r + θ * deriv (deriv χ) r := by
    rw [hev.deriv_eq]; exact (hψ₀₂.hasDerivAt.add (hχ₂.hasDerivAt.const_mul θ)).deriv
  rw [radialSchrodingerOp4_def, radialSchrodingerOp4_def, hd2, hev.self_of_nhds]; ring

/-- First-order `\theta`-derivative at `\theta = 0` of `radialSchrodingerOp4` evaluated on the
perturbative ansatz `\psi(r, \theta) = \psi_0(r) + \theta \chi(r)`, yielding the inhomogeneous
radial equation for `\chi(r)`. -/
theorem hasDerivAt_radialSchrodingerOp4_perturb (m hbar E q_e : ℝ) (ℓ : ℕ)
    (ψ₀ χ : ℝ → ℝ) {r : ℝ}
    (hψ₀₁ : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ ψ₀ s)
    (hχ₁ : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ χ s)
    (hψ₀₂ : DifferentiableAt ℝ (deriv ψ₀) r)
    (hχ₂ : DifferentiableAt ℝ (deriv χ) r) :
    HasDerivAt (fun θ : ℝ ↦ radialSchrodingerOp4 m hbar E q_e θ ℓ (fun s ↦ ψ₀ s + θ * χ s) r)
      (deriv (deriv χ) r + 3 / r * deriv χ r +
        (2 * m * E / hbar ^ 2 -
          (hypersphericalEigenvalue 4 ℓ - 2 * m * q_e ^ 2 / hbar ^ 2) / r ^ 2) * χ r +
        (2 * (2 * m * q_e ^ 2 / hbar ^ 2) * E / (hbar * r ^ 3)) * ψ₀ r) 0 := by
  let a₀ : ℝ := radialSchrodingerOp4 m hbar E q_e 0 ℓ ψ₀ r
  let a₁ : ℝ := deriv (deriv χ) r + 3 / r * deriv χ r +
    (2 * m * E / hbar ^ 2 -
      (hypersphericalEigenvalue 4 ℓ - 2 * m * q_e ^ 2 / hbar ^ 2) / r ^ 2) * χ r +
    (2 * (2 * m * q_e ^ 2 / hbar ^ 2) * E / (hbar * r ^ 3)) * ψ₀ r
  let a₂ : ℝ := (2 * (2 * m * q_e ^ 2 / hbar ^ 2) * E / (hbar * r ^ 3)) * χ r
  have heq : (fun θ : ℝ ↦ radialSchrodingerOp4 m hbar E q_e θ ℓ (fun s ↦ ψ₀ s + θ * χ s) r) =
      fun θ : ℝ ↦ a₀ + θ * a₁ + θ ^ 2 * a₂ :=
    funext fun θ ↦ radialSchrodingerOp4_first_order_expansion m hbar E q_e θ ℓ ψ₀ χ
      hψ₀₁ hχ₁ hψ₀₂ hχ₂
  rw [heq]
  refine (((hasDerivAt_const (0 : ℝ) a₀).add ((hasDerivAt_id' (0 : ℝ)).mul_const a₁)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const a₂)).congr_deriv ?_
  dsimp only [a₁]; simp

/-- Variation-of-parameters particular integral solution
`\chi_p(r) = -(\pi / (2 r)) J_\varepsilon(\alpha r) \int_1^r x^2 Y_\varepsilon(\alpha x) g(x)\,dx
+ (\pi / (2 r)) Y_\varepsilon(\alpha r) \int_1^r x^2 J_\varepsilon(\alpha x) g(x)\,dx`
of `\chi''(r) + (3 / r) \chi'(r) + (\alpha^2 - (\varepsilon^2 - 1) / r^2) \chi(r) = g(r)`. -/
def wronskianParticularChi (α ε : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(Real.pi / (2 * r)) * Real.besselJ ε (α * r) *
      (∫ x in (1 : ℝ)..r, x ^ 2 * Real.besselY ε (α * x) * g x) +
    (Real.pi / (2 * r)) * Real.besselY ε (α * r) *
      (∫ x in (1 : ℝ)..r, x ^ 2 * Real.besselJ ε (α * x) * g x)

/-- Definitional unfolding of `wronskianParticularChi`. -/
theorem wronskianParticularChi_def (α ε : ℝ) (g : ℝ → ℝ) (r : ℝ) :
    wronskianParticularChi α ε g r =
      -(Real.pi / (2 * r)) * Real.besselJ ε (α * r) *
          (∫ x in (1 : ℝ)..r, x ^ 2 * Real.besselY ε (α * x) * g x) +
        (Real.pi / (2 * r)) * Real.besselY ε (α * r) *
          (∫ x in (1 : ℝ)..r, x ^ 2 * Real.besselJ ε (α * x) * g x) := by rfl

/-- Full general Wronskian variation-of-parameters solution
`\tilde{\chi}(r) = (c / r) J_\varepsilon(\alpha r) + (c' / r) Y_\varepsilon(\alpha r) +
\chi_p(r)` of the inhomogeneous `(4 + 1)`-dimensional radial ODE. -/
def wronskianGeneralChi (α ε c c' : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  (c / r) * Real.besselJ ε (α * r) + (c' / r) * Real.besselY ε (α * r) +
    wronskianParticularChi α ε g r

/-- Definitional unfolding of `wronskianGeneralChi`. -/
theorem wronskianGeneralChi_def (α ε c c' : ℝ) (g : ℝ → ℝ) (r : ℝ) :
    wronskianGeneralChi α ε c c' g r =
      (c / r) * Real.besselJ ε (α * r) + (c' / r) * Real.besselY ε (α * r) +
        wronskianParticularChi α ε g r := by rfl

private lemma uIcc_one_subset_Ioi {r : ℝ} (hr : 0 < r) : Set.uIcc 1 r ⊆ Set.Ioi 0 := by
  intro x hx
  rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨hrx, _⟩ <;> exact Set.mem_Ioi.mpr (by linarith)

private lemma hasDerivAt_integral_Y {α : ℝ} (hα : 0 < α) (ε : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u : ℝ ↦ ∫ x in (1 : ℝ)..u, x ^ 2 * Real.besselY ε (α * x) * g x)
      (r ^ 2 * Real.besselY ε (α * r) * g r) r := by
  have hY : ContinuousOn (fun x : ℝ ↦ Real.besselY ε (α * x)) (Set.Ioi 0) :=
    (continuousOn_besselY ε).comp (continuous_const.mul continuous_id).continuousOn
      fun _ hx ↦ mul_pos hα hx
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2 * Real.besselY ε (α * x) * g x) (Set.Ioi 0) :=
    ((continuous_id.pow 2).continuousOn.mul hY).mul hg
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.mono (uIcc_one_subset_Ioi hr)).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcont r hr)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hr))

private lemma hasDerivAt_integral_J {α : ℝ} (hα : 0 < α) (ε : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u : ℝ ↦ ∫ x in (1 : ℝ)..u, x ^ 2 * Real.besselJ ε (α * x) * g x)
      (r ^ 2 * Real.besselJ ε (α * r) * g r) r := by
  have hJ : ContinuousOn (fun x : ℝ ↦ Real.besselJ ε (α * x)) (Set.Ioi 0) :=
    (continuousOn_besselJ ε).comp (continuous_const.mul continuous_id).continuousOn
      fun _ hx ↦ mul_pos hα hx
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2 * Real.besselJ ε (α * x) * g x) (Set.Ioi 0) :=
    ((continuous_id.pow 2).continuousOn.mul hJ).mul hg
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.mono (uIcc_one_subset_Ioi hr)).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcont r hr)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hr))

/-- First radial derivative of `wronskianParticularChi` on `r > 0`: the integral boundary terms
cancel identically, leaving derivatives only on the homogeneous basis functions. -/
theorem hasDerivAt_wronskianParticularChi {α : ℝ} (hα : 0 < α) (ε : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (wronskianParticularChi α ε g)
      (-(Real.pi / 2) *
          deriv (fun s : ℝ ↦ (1 / s) * Real.besselJ ε (α * s)) r *
          (∫ x in (1 : ℝ)..r, x ^ 2 * Real.besselY ε (α * x) * g x) +
        (Real.pi / 2) *
          deriv (fun s : ℝ ↦ (1 / s) * Real.besselY ε (α * s)) r *
          (∫ x in (1 : ℝ)..r, x ^ 2 * Real.besselJ ε (α * x) * g x)) r := by
  let uJ : ℝ → ℝ := fun s ↦ (1 / s) * Real.besselJ ε (α * s)
  let uY : ℝ → ℝ := fun s ↦ (1 / s) * Real.besselY ε (α * s)
  let IY : ℝ → ℝ := fun u ↦ ∫ x in (1 : ℝ)..u, x ^ 2 * Real.besselY ε (α * x) * g x
  let IJ : ℝ → ℝ := fun u ↦ ∫ x in (1 : ℝ)..u, x ^ 2 * Real.besselJ ε (α * x) * g x
  have heq : wronskianParticularChi α ε g =
      fun s ↦ (-(Real.pi / 2) * uJ s) * IY s + ((Real.pi / 2) * uY s) * IJ s := by
    ext s; rw [wronskianParticularChi_def]; dsimp only [uJ, uY, IY, IJ]; ring
  rw [heq]
  have huJ := (hasDerivAt_inv_mul_bessel
    (fun hy ↦ (Real.hasDerivAt_besselJ ε hy).differentiableAt) hα hr).differentiableAt.hasDerivAt
  have huY := (hasDerivAt_inv_mul_bessel
    (fun hy ↦ (Real.hasDerivAt_besselY ε hy).differentiableAt) hα
      hr).differentiableAt.hasDerivAt
  have hd := ((huJ.const_mul (-(Real.pi / 2))).mul (hasDerivAt_integral_Y hα ε hg hr)).add
    ((huY.const_mul (Real.pi / 2)).mul (hasDerivAt_integral_J hα ε hg hr))
  refine hd.congr_deriv ?_
  have hcancel :
      -(Real.pi / 2) * uJ r * (r ^ 2 * Real.besselY ε (α * r) * g r) +
        (Real.pi / 2) * uY r * (r ^ 2 * Real.besselJ ε (α * r) * g r) = 0 := by
    dsimp only [uJ, uY]; field_simp [hr.ne']; ring
  linear_combination hcancel

private lemma hasDerivAt_deriv_wronskianParticularChi_aux {α : ℝ} (hα : 0 < α) (ε : ℝ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    let uJ : ℝ → ℝ := fun s ↦ (1 / s) * Real.besselJ ε (α * s)
    let uY : ℝ → ℝ := fun s ↦ (1 / s) * Real.besselY ε (α * s)
    let IY : ℝ → ℝ := fun u ↦ ∫ x in (1 : ℝ)..u, x ^ 2 * Real.besselY ε (α * x) * g x
    let IJ : ℝ → ℝ := fun u ↦ ∫ x in (1 : ℝ)..u, x ^ 2 * Real.besselJ ε (α * x) * g x
    DifferentiableAt ℝ (deriv (wronskianParticularChi α ε g)) r ∧
      deriv (deriv (wronskianParticularChi α ε g)) r =
        (-(Real.pi / 2) * deriv (deriv uJ) r) * IY r +
          (-(Real.pi / 2) * deriv uJ r) * (r ^ 2 * Real.besselY ε (α * r) * g r) +
        (((Real.pi / 2) * deriv (deriv uY) r) * IJ r +
          ((Real.pi / 2) * deriv uY r) * (r ^ 2 * Real.besselJ ε (α * r) * g r)) := by
  intro uJ uY IY IJ
  have hev : deriv (wronskianParticularChi α ε g) =ᶠ[𝓝 r]
      fun s ↦ (-(Real.pi / 2) * deriv uJ s) * IY s + ((Real.pi / 2) * deriv uY s) * IJ s := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact (hasDerivAt_wronskianParticularChi hα ε hg hs).deriv
  have hd2_at :=
    (((differentiableAt_deriv_uJ hα ε hr).hasDerivAt.const_mul (-(Real.pi / 2))).mul
      (hasDerivAt_integral_Y hα ε hg hr)).add
    (((differentiableAt_deriv_uY hα ε hr).hasDerivAt.const_mul (Real.pi / 2)).mul
      (hasDerivAt_integral_J hα ε hg hr))
  exact ⟨hd2_at.differentiableAt.congr_of_eventuallyEq hev, hev.deriv_eq.trans hd2_at.deriv⟩

/-- Variation-of-parameters verification: `wronskianParticularChi \alpha \varepsilon g` satisfies
`\chi''(r) + (3 / r) \chi'(r) + (\alpha^2 - (\varepsilon^2 - 1) / r^2) \chi(r) = g(r)` for
every `r > 0` and every `g` continuous on `(0, \infty)`. -/
theorem wronskianParticularChi_solves_inhomogeneous {α : ℝ} (hα : 0 < α) (ε : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (wronskianParticularChi α ε g)) r +
        3 / r * deriv (wronskianParticularChi α ε g) r +
        (α ^ 2 - (ε ^ 2 - 1) / r ^ 2) * wronskianParticularChi α ε g r =
      g r := by
  let uJ : ℝ → ℝ := fun s ↦ (1 / s) * Real.besselJ ε (α * s)
  let uY : ℝ → ℝ := fun s ↦ (1 / s) * Real.besselY ε (α * s)
  let IY : ℝ → ℝ := fun u ↦ ∫ x in (1 : ℝ)..u, x ^ 2 * Real.besselY ε (α * x) * g x
  let IJ : ℝ → ℝ := fun u ↦ ∫ x in (1 : ℝ)..u, x ^ 2 * Real.besselJ ε (α * x) * g x
  have hd2 := (hasDerivAt_deriv_wronskianParticularChi_aux hα ε hg hr).2
  dsimp only at hd2
  have hd1 : deriv (wronskianParticularChi α ε g) r =
      (-(Real.pi / 2) * deriv uJ r) * IY r + ((Real.pi / 2) * deriv uY r) * IJ r :=
    (hasDerivAt_wronskianParticularChi hα ε hg hr).deriv
  have hval : wronskianParticularChi α ε g r =
      (-(Real.pi / 2) * uJ r) * IY r + ((Real.pi / 2) * uY r) * IJ r := by
    rw [wronskianParticularChi_def]; dsimp only [uJ, uY, IY, IJ]; ring
  have hodeJ := inv_mul_bessel_solves_reduced_ode
    (fun hy ↦ (Real.hasDerivAt_besselJ ε hy).differentiableAt)
    (fun hy ↦ differentiableAt_deriv_besselJ ε hy)
    (fun hy ↦ Real.sq_mul_deriv_deriv_besselJ_add ε hy) hα hr
  have hodeY := inv_mul_bessel_solves_reduced_ode
    (fun hy ↦ (Real.hasDerivAt_besselY ε hy).differentiableAt)
    (fun hy ↦ differentiableAt_deriv_besselY ε hy)
    (fun hy ↦ Real.sq_mul_deriv_deriv_besselY_add ε hy) hα hr
  have hduJ := (hasDerivAt_inv_mul_bessel
    (fun hy ↦ (Real.hasDerivAt_besselJ ε hy).differentiableAt) hα hr).deriv
  have hduY := (hasDerivAt_inv_mul_bessel
    (fun hy ↦ (Real.hasDerivAt_besselY ε hy).differentiableAt) hα hr).deriv
  have hrem :
      (-(Real.pi / 2) * deriv uJ r) * (r ^ 2 * Real.besselY ε (α * r) * g r) +
        ((Real.pi / 2) * deriv uY r) * (r ^ 2 * Real.besselJ ε (α * r) * g r) = g r := by
    dsimp only [uJ, uY]
    rw [hduJ, hduY]
    have h1 :
        (-(Real.pi / 2) * (-(1 / r ^ 2) * Real.besselJ ε (α * r) +
            (α / r) * deriv (Real.besselJ ε) (α * r))) *
          (r ^ 2 * Real.besselY ε (α * r) * g r) +
        ((Real.pi / 2) * (-(1 / r ^ 2) * Real.besselY ε (α * r) +
            (α / r) * deriv (Real.besselY ε) (α * r))) *
          (r ^ 2 * Real.besselJ ε (α * r) * g r) =
        (Real.pi * (α * r) / 2 * g r) *
          (Real.besselJ ε (α * r) * deriv (Real.besselY ε) (α * r) -
            deriv (Real.besselJ ε) (α * r) * Real.besselY ε (α * r)) := by
      field_simp [hr.ne']; ring
    rw [h1, besselJY_wronskian ε (mul_pos hα hr)]
    field_simp [Real.pi_ne_zero, hα.ne', hr.ne']
  rw [hd2, hd1, hval]
  dsimp only [uJ, uY] at hrem ⊢
  linear_combination (-(Real.pi / 2) * IY r) * hodeJ + ((Real.pi / 2) * IJ r) * hodeY + hrem

/-- General Wronskian solution verification: for any real constants `c, c'` and any `g` continuous
on `(0, \infty)`, `wronskianGeneralChi \alpha \varepsilon c c' g` solves
`\chi''(r) + (3 / r) \chi'(r) + (\alpha^2 - (\varepsilon^2 - 1) / r^2) \chi(r) = g(r)`
on `r > 0`. -/
theorem wronskianGeneralChi_solves_inhomogeneous {α : ℝ} (hα : 0 < α) (ε c c' : ℝ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0)) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (wronskianGeneralChi α ε c c' g)) r +
        3 / r * deriv (wronskianGeneralChi α ε c c' g) r +
        (α ^ 2 - (ε ^ 2 - 1) / r ^ 2) * wronskianGeneralChi α ε c c' g r =
      g r := by
  let uh : ℝ → ℝ := fun s ↦
    (c / s) * Real.besselJ ε (α * s) + (c' / s) * Real.besselY ε (α * s)
  let up : ℝ → ℝ := wronskianParticularChi α ε g
  have hgen_eq : wronskianGeneralChi α ε c c' g = fun s ↦ uh s + up s :=
    funext (wronskianGeneralChi_def α ε c c' g)
  have hd1 (s : ℝ) (hs : 0 < s) :
      deriv (wronskianGeneralChi α ε c c' g) s = deriv uh s + deriv up s := by
    rw [hgen_eq]
    exact (((homogeneous_bessel_properties hα ε c c' hs).1.hasDerivAt).add
      (hasDerivAt_wronskianParticularChi hα ε hg hs).differentiableAt.hasDerivAt).deriv
  have hev : deriv (wronskianGeneralChi α ε c c' g) =ᶠ[𝓝 r] fun s ↦ deriv uh s + deriv up s := by
    filter_upwards [eventually_gt_nhds hr] with s hs using hd1 s hs
  have hhom := homogeneous_bessel_properties hα ε c c' hr
  have hpart_d2 := (hasDerivAt_deriv_wronskianParticularChi_aux hα ε hg hr).1
  have hd2 : deriv (deriv (wronskianGeneralChi α ε c c' g)) r =
      deriv (deriv uh) r + deriv (deriv up) r :=
    hev.deriv_eq.trans (hhom.2.1.hasDerivAt.add hpart_d2.hasDerivAt).deriv
  have hpart := wronskianParticularChi_solves_inhomogeneous hα ε hg hr
  have hhom_ode := hhom.2.2
  dsimp only [uh, up] at hd1 hd2 hhom_ode ⊢
  rw [hd2, hd1 r hr, wronskianGeneralChi_def]
  linear_combination hhom_ode + hpart

private lemma continuousOn_firstOrder_source (m hbar E q_e α ε c₀ c₀' : ℝ) (hα : 0 < α) :
    ContinuousOn
      (fun x : ℝ ↦ -(2 * (2 * m * q_e ^ 2 / hbar ^ 2) * E / (hbar * x ^ 3)) *
        ((c₀ / x) * Real.besselJ ε (α * x) + (c₀' / x) * Real.besselY ε (α * x)))
      (Set.Ioi 0) := by
  have hpre : ContinuousOn
      (fun x : ℝ ↦ -(2 * (2 * m * q_e ^ 2 / hbar ^ 2) * E / (hbar * x ^ 3))) (Set.Ioi 0) := by
    rw [show (fun x : ℝ ↦ -(2 * (2 * m * q_e ^ 2 / hbar ^ 2) * E / (hbar * x ^ 3))) =
      fun x : ℝ ↦ (-(2 * (2 * m * q_e ^ 2 / hbar ^ 2) * E / hbar)) * (x ^ 3)⁻¹ by ext x; ring]
    exact continuousOn_const.mul ((continuousOn_id.pow 3).inv₀ fun _ hx ↦ pow_ne_zero 3 hx.ne')
  have hJ : ContinuousOn (fun x : ℝ ↦ Real.besselJ ε (α * x)) (Set.Ioi 0) :=
    (continuousOn_besselJ ε).comp (continuous_const.mul continuous_id).continuousOn
      fun _ hx ↦ mul_pos hα hx
  have hY : ContinuousOn (fun x : ℝ ↦ Real.besselY ε (α * x)) (Set.Ioi 0) :=
    (continuousOn_besselY ε).comp (continuous_const.mul continuous_id).continuousOn
      fun _ hx ↦ mul_pos hα hx
  exact hpre.mul
    (((continuousOn_const.div continuousOn_id fun _ (hx : 0 < _) ↦ hx.ne').mul hJ).add
      ((continuousOn_const.div continuousOn_id fun _ (hx : 0 < _) ↦ hx.ne').mul hY))

/-- Specialization of `wronskianGeneralChi` to the first-order inhomogeneous radial Schrödinger
source `g(x) = -(2 \nu^2 E / (\hbar x^3)) \psi_0(x)` in `D = 4`: `g` is continuous on `(0, \infty)`
and `wronskianGeneralChi \alpha \varepsilon c c' g` solves the first-order radial equation on
`r > 0` when `\alpha^2 = 2 m E / \hbar^2` and `\varepsilon^2 = 1 + \lambda_4 - \nu^2`. -/
theorem wronskianGeneralChi_solves_firstOrder_radial (m hbar E q_e α ε c₀ c₀' c c' : ℝ) (ℓ : ℕ)
    (hα : 0 < α) (hα_sq : α ^ 2 = 2 * m * E / hbar ^ 2)
    (hε_sq : ε ^ 2 = 1 + hypersphericalEigenvalue 4 ℓ - 2 * m * q_e ^ 2 / hbar ^ 2) :
    let ψ₀ : ℝ → ℝ := fun x ↦
      (c₀ / x) * Real.besselJ ε (α * x) + (c₀' / x) * Real.besselY ε (α * x)
    let g : ℝ → ℝ := fun x ↦ -(2 * (2 * m * q_e ^ 2 / hbar ^ 2) * E / (hbar * x ^ 3)) * ψ₀ x
    ContinuousOn g (Set.Ioi 0) ∧
      ∀ {r : ℝ}, 0 < r →
        deriv (deriv (wronskianGeneralChi α ε c c' g)) r +
            3 / r * deriv (wronskianGeneralChi α ε c c' g) r +
            (2 * m * E / hbar ^ 2 -
              (hypersphericalEigenvalue 4 ℓ - 2 * m * q_e ^ 2 / hbar ^ 2) / r ^ 2) *
              wronskianGeneralChi α ε c c' g r =
          g r := by
  intro ψ₀ g
  have hg : ContinuousOn g (Set.Ioi 0) :=
    continuousOn_firstOrder_source m hbar E q_e α ε c₀ c₀' hα
  refine ⟨hg, fun {r} hr ↦ ?_⟩
  have hcoef :
      2 * m * E / hbar ^ 2 -
          (hypersphericalEigenvalue 4 ℓ - 2 * m * q_e ^ 2 / hbar ^ 2) / r ^ 2 =
        α ^ 2 - (ε ^ 2 - 1) / r ^ 2 := by rw [hα_sq, hε_sq]; ring
  rw [hcoef]
  exact wronskianGeneralChi_solves_inhomogeneous hα ε c c' hg hr

end Papers.arxiv_1602_04610
