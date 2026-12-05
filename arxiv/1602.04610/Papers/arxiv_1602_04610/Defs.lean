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

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Noncommutative Spherically Symmetric Potentials with a Compactified Dimension

This module defines the physical potentials, radial differential operators, compactified circle
modes, periodic lattice kernels, Fourier coefficients, generalized Laguerre radial wavefunctions,
and energy spectrum expressions studied in Guedezounme, Kanfon, and Samary (`arXiv:1602.04610`).

## Main declarations

* `Papers.arxiv_1602_04610.hypersphericalEigenvalue`: angular momentum eigenvalue
  `\lambda_D = \ell (\ell + D - 2)` of the Laplace-Beltrami operator on the `(D - 1)`-sphere.
* `Papers.arxiv_1602_04610.coulombPotential`,
  `Papers.arxiv_1602_04610.ncCoulombPotentialFirstOrder`: `(D + 1)`-dimensional Coulomb
  potential and its first-order expansion in the space-time noncommutativity parameter `\theta`.
* `Papers.arxiv_1602_04610.yukawaPotential`,
  `Papers.arxiv_1602_04610.ncYukawaPotentialFirstOrder`: `(D + 1)`-dimensional Yukawa
  potential and its first-order noncommutative expansion.
* `Papers.arxiv_1602_04610.radialSchrodingerOp`,
  `Papers.arxiv_1602_04610.radialSchrodingerOp4`,
  `Papers.arxiv_1602_04610.yukawaRadialCoeff`: radial Schrödinger differential operators in
  non-compactified `(D + 1)` and `(4 + 1)` noncommutative spacetimes.
* `Papers.arxiv_1602_04610.circleMode`, `Papers.arxiv_1602_04610.kkEigenvalue`: orthonormal
  Fourier modes on a compactified circle of radius `R` and their Kaluza-Klein eigenvalues.
* `Papers.arxiv_1602_04610.compactifiedCoulombKernel`,
  `Papers.arxiv_1602_04610.compactifiedKernelClosedForm`,
  `Papers.arxiv_1602_04610.compactifiedGradG`,
  `Papers.arxiv_1602_04610.compactifiedGradF`: periodic `4 + 1` Coulomb lattice sum, its closed
  hyperbolic-trigonometric form, and radial derivative components.
* `Papers.arxiv_1602_04610.coulombFourierA`, `Papers.arxiv_1602_04610.coulombFourierB`:
  exact Fourier coefficients of the compactified `4 + 1` noncommutative Coulomb potential.
* `Papers.arxiv_1602_04610.compactifiedRadialWave`,
  `Papers.arxiv_1602_04610.radialQuantumNumber`,
  `Papers.arxiv_1602_04610.energyBranch1`, `Papers.arxiv_1602_04610.energyBranch2`,
  `Papers.arxiv_1602_04610.compactifiedEnergySpectrum`,
  `Papers.arxiv_1602_04610.reducedDimensionEnergy`: generalized Laguerre radial wavefunctions,
  quantization condition, first-order energy branches, and physical energy spectrum.
* `Papers.arxiv_1602_04610.compactifiedCoulomb6ClosedForm`,
  `Papers.arxiv_1602_04610.kgEffectivePotential`,
  `Papers.arxiv_1602_04610.kgTaylorCoeff`: `D = 6` compactified potential and `D = 4`
  Klein-Gordon effective potential and Taylor coefficients.

## Source correspondence

* `DLK-Reponse.tex` (`arXiv:1602.04610`):
  - Line 186: `circleMode`, `kkEigenvalue`.
  - `\label{potent}` (line 198), `\label{intpot}` (line 206): `coulombPotential`,
    `ncCoulombPotentialFirstOrder`.
  - `\label{harmonic}` (line 212): `hypersphericalEigenvalue`.
  - `\label{sch0}` (line 222), `\label{sch1}` (line 232): `radialSchrodingerOp`,
    `radialSchrodingerOp4`.
  - `\label{Yukawa}` (line 261), line 265, line 274: `yukawaPotential`,
    `ncYukawaPotentialFirstOrder`, `yukawaRadialCoeff`.
  - `\label{newphan}` (line 296), lines 300-306, lines 314-316: `compactifiedCoulombKernel`,
    `compactifiedKernelClosedForm`, `compactifiedGradG`, `compactifiedGradF`,
    `coulombFourierA`, `coulombFourierB`.
  - `\label{wave}` (line 337), `\label{zaaa}` (line 346), `\label{e1}` (line 350),
    `\label{e2}` (line 354), `\label{solenergy1}` (line 359), line 368:
    `compactifiedRadialWave`, `radialQuantumNumber`, `energyBranch1`, `energyBranch2`,
    `compactifiedEnergySpectrum`, `reducedDimensionEnergy`.
  - `\label{show}` (line 442), line 509, lines 529-534: `compactifiedCoulomb6ClosedForm`,
    `kgEffectivePotential`, `kgTaylorCoeff`.

## Formalization Notes

* In `DLK-Reponse.tex` lines 242-243 and 253, `\psi(r, 0)` writes Bessel order `\nu` rather than
  `\varepsilon = (1 + \lambda_4 - \nu^2)^{1/2}` and the homogeneous terms in `\tilde{\chi}(r)` omit
  the `1 / r` prefactor; see `NonCompactRadial.lean` and `ErrataCounterexamples.lean`.
* In `DLK-Reponse.tex` lines 300-305, the differentiated lattice sum `G(r) + F(r)` carries the
  sign of `\partial_r A(r, w)` rather than `-\partial_r A(r, w)`; `compactifiedGradG` and
  `compactifiedGradF` define the paper's `G(r)` and `F(r)` verbatim so the corrected identity
  `\sum_{n} 2 r / (r^2 + (w - 2 \pi n R)^2)^2 = -G(r) - F(r)` is stated explicitly.
* In `DLK-Reponse.tex` line 315, `b_n(r)` omits the factor `r / R` multiplying `|n|`;
  `coulombFourierB` includes `1 + |n| r / R` in agreement with `\label{V_{comp}}` (line 320).
* In `DLK-Reponse.tex` lines 346-360, `energyBranch1`, `energyBranch2`, and
  `compactifiedEnergySpectrum` define the paper's expressions verbatim (arising when the quadratic
  discriminant is truncated at `O(\theta)` before dividing by `2 A \propto \theta`), while the
  exact `O(\theta)` implicit-differentiation slope of `radialQuantumNumber` is established in
  `CompactifiedSpectrum.lean` and `ErrataCounterexamples.lean`.
* In `DLK-Reponse.tex` lines 486, 495, 509-510, 529-531, the Klein-Gordon expansion writes
  `3 \theta \partial_r A` instead of `2 \theta \partial_r A`, duplicates `e^{i n w / R}` in
  `\label{malfra1}`, and writes `r / \sinh^2(r / R)` instead of `1 / (R \sinh^2(r / R))`;
  `kgEffectivePotential` and `kgTaylorCoeff` record the repaired expressions while the paper's
  verbatim expressions are tested in `ErrataCounterexamples.lean`.
-/

@[expose] public section

noncomputable section

open Complex Real Polynomial
open scoped Nat

namespace Papers.arxiv_1602_04610

/-! ### Section 1 & 2: Non-compactified Potentials and Radial Schrödinger Operators -/

/-- Eigenvalue `\lambda_D = \ell (\ell + D - 2)` of the Laplace-Beltrami operator
`\mathcal{L}^2(D - 1)` on the `(D - 1)`-sphere for orbital quantum number `\ell`. -/
def hypersphericalEigenvalue (D ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * ((ℓ : ℝ) + (D : ℝ) - 2)

/-- Definitional unfolding of `hypersphericalEigenvalue`. -/
theorem hypersphericalEigenvalue_def (D ℓ : ℕ) :
    hypersphericalEigenvalue D ℓ = (ℓ : ℝ) * ((ℓ : ℝ) + (D : ℝ) - 2) :=
  rfl

/-- Commutative `D`-dimensional Coulomb potential `V(r) = -q_e^2 / r^{D - 2}`. -/
def coulombPotential (q_e : ℝ) (D : ℕ) (r : ℝ) : ℝ :=
  -q_e ^ 2 / r ^ (D - 2)

/-- Definitional unfolding of `coulombPotential`. -/
theorem coulombPotential_def (q_e : ℝ) (D : ℕ) (r : ℝ) :
    coulombPotential q_e D r = -q_e ^ 2 / r ^ (D - 2) :=
  rfl

/-- First-order space-time noncommutative Coulomb potential at energy `E`:
`V^{(1)}(r) = -(q_e^2 / r^{D - 2}) (1 + (D - 2) \theta E / (\hbar r))`. -/
def ncCoulombPotentialFirstOrder (q_e θ E hbar : ℝ) (D : ℕ) (r : ℝ) : ℝ :=
  -(q_e ^ 2 / r ^ (D - 2)) * (1 + ((D : ℝ) - 2) * θ * E / (hbar * r))

/-- Definitional unfolding of `ncCoulombPotentialFirstOrder`. -/
theorem ncCoulombPotentialFirstOrder_def (q_e θ E hbar : ℝ) (D : ℕ) (r : ℝ) :
    ncCoulombPotentialFirstOrder q_e θ E hbar D r =
      -(q_e ^ 2 / r ^ (D - 2)) * (1 + ((D : ℝ) - 2) * θ * E / (hbar * r)) :=
  rfl

/-- Commutative `D`-dimensional Yukawa potential `V(r) = -V_0 e^{-\eta r} / r^{D - 2}`. -/
def yukawaPotential (V₀ η : ℝ) (D : ℕ) (r : ℝ) : ℝ :=
  -V₀ * Real.exp (-η * r) / r ^ (D - 2)

/-- Definitional unfolding of `yukawaPotential`. -/
theorem yukawaPotential_def (V₀ η : ℝ) (D : ℕ) (r : ℝ) :
    yukawaPotential V₀ η D r = -V₀ * Real.exp (-η * r) / r ^ (D - 2) :=
  rfl

/-- First-order space-time noncommutative Yukawa potential at energy `E`:
`V^{(1)}(r) = -(V_0 e^{-\eta r} / r^{D - 2}) (1 + (\eta r + D - 2) \theta E / (\hbar r))`. -/
def ncYukawaPotentialFirstOrder (V₀ η θ E hbar : ℝ) (D : ℕ) (r : ℝ) : ℝ :=
  -(V₀ * Real.exp (-η * r) / r ^ (D - 2)) * (1 + (η * r + ((D : ℝ) - 2)) * θ * E / (hbar * r))

/-- Definitional unfolding of `ncYukawaPotentialFirstOrder`. -/
theorem ncYukawaPotentialFirstOrder_def (V₀ η θ E hbar : ℝ) (D : ℕ) (r : ℝ) :
    ncYukawaPotentialFirstOrder V₀ η θ E hbar D r =
      -(V₀ * Real.exp (-η * r) / r ^ (D - 2)) *
        (1 + (η * r + ((D : ℝ) - 2)) * θ * E / (hbar * r)) :=
  rfl

/-- Reduced radial Schrödinger differential operator in `(D + 1)`-dimensional noncommutative
spacetime: `\psi''(r) + ((D - 1)/r) \psi'(r) - (\lambda_D / r^2 - \nu^2 / r^{D - 2} -
\mu_D / r^{D - 1} - \alpha^2) \psi(r)`, where `\alpha^2 = 2 m E / \hbar^2`,
`\nu^2 = 2 m q_e^2 / \hbar^2`, and `\mu_D = (D - 2) \nu^2 \theta E / \hbar`. -/
def radialSchrodingerOp (D : ℕ) (m hbar E q_e θ : ℝ) (ℓ : ℕ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  let αsq := 2 * m * E / hbar ^ 2
  let νsq := 2 * m * q_e ^ 2 / hbar ^ 2
  let μD := ((D : ℝ) - 2) * νsq * θ * E / hbar
  let lamD := hypersphericalEigenvalue D ℓ
  deriv (deriv ψ) r + ((D : ℝ) - 1) / r * deriv ψ r -
    (lamD / r ^ 2 - νsq / r ^ (D - 2) - μD / r ^ (D - 1) - αsq) * ψ r

/-- Definitional unfolding of `radialSchrodingerOp`. -/
theorem radialSchrodingerOp_def (D : ℕ) (m hbar E q_e θ : ℝ) (ℓ : ℕ) (ψ : ℝ → ℝ) (r : ℝ) :
    radialSchrodingerOp D m hbar E q_e θ ℓ ψ r =
      deriv (deriv ψ) r + ((D : ℝ) - 1) / r * deriv ψ r -
        (hypersphericalEigenvalue D ℓ / r ^ 2 - (2 * m * q_e ^ 2 / hbar ^ 2) / r ^ (D - 2) -
          (((D : ℝ) - 2) * (2 * m * q_e ^ 2 / hbar ^ 2) * θ * E / hbar) / r ^ (D - 1) -
          2 * m * E / hbar ^ 2) * ψ r :=
  rfl

/-- Specialization of the radial Schrödinger differential operator to `D = 4`:
`\psi''(r) + (3 / r) \psi'(r) - ((\lambda_4 - \nu^2) / r^2 - \mu_4 / r^3 - \alpha^2) \psi(r)`. -/
def radialSchrodingerOp4 (m hbar E q_e θ : ℝ) (ℓ : ℕ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  let αsq := 2 * m * E / hbar ^ 2
  let νsq := 2 * m * q_e ^ 2 / hbar ^ 2
  let μ4 := 2 * νsq * θ * E / hbar
  let lam4 := hypersphericalEigenvalue 4 ℓ
  deriv (deriv ψ) r + 3 / r * deriv ψ r -
    ((lam4 - νsq) / r ^ 2 - μ4 / r ^ 3 - αsq) * ψ r

/-- Definitional unfolding of `radialSchrodingerOp4`. -/
theorem radialSchrodingerOp4_def (m hbar E q_e θ : ℝ) (ℓ : ℕ) (ψ : ℝ → ℝ) (r : ℝ) :
    radialSchrodingerOp4 m hbar E q_e θ ℓ ψ r =
      deriv (deriv ψ) r + 3 / r * deriv ψ r -
        ((hypersphericalEigenvalue 4 ℓ - 2 * m * q_e ^ 2 / hbar ^ 2) / r ^ 2 -
          (2 * (2 * m * q_e ^ 2 / hbar ^ 2) * θ * E / hbar) / r ^ 3 -
          2 * m * E / hbar ^ 2) * ψ r :=
  rfl

/-- Potential coefficient `s_D(r)` in the `(D + 1)`-dimensional noncommutative Yukawa radial
Schrödinger equation `\psi''(r) + ((D - 1) / r) \psi'(r) + s_D(r) \psi(r) = 0`. -/
def yukawaRadialCoeff (D : ℕ) (m hbar E V₀ η θ : ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  (2 * m * V₀ * Real.exp (-η * r) / (hbar ^ 3 * r ^ (D - 2))) *
      (((D : ℝ) - 2) + η * r) * (E * θ / r) +
    2 * m * E / hbar ^ 2 - hypersphericalEigenvalue D ℓ / r ^ 2 +
    2 * m * V₀ * Real.exp (-η * r) / (hbar ^ 2 * r ^ (D - 2))

/-- Definitional unfolding of `yukawaRadialCoeff`. -/
theorem yukawaRadialCoeff_def (D : ℕ) (m hbar E V₀ η θ : ℝ) (ℓ : ℕ) (r : ℝ) :
    yukawaRadialCoeff D m hbar E V₀ η θ ℓ r =
      (2 * m * V₀ * Real.exp (-η * r) / (hbar ^ 3 * r ^ (D - 2))) *
          (((D : ℝ) - 2) + η * r) * (E * θ / r) +
        2 * m * E / hbar ^ 2 - hypersphericalEigenvalue D ℓ / r ^ 2 +
        2 * m * V₀ * Real.exp (-η * r) / (hbar ^ 2 * r ^ (D - 2)) :=
  rfl

/-! ### Section 3: Compactified Circle Modes, Lattice Sums, and Energy Spectrum -/

/-- Orthonormal Fourier basis function `e_n(w) = (2 \pi R)^{-1/2} \exp(i n w / R)` on the
compactified extra dimension `[-\pi R, \pi R]` of radius `R`. -/
def circleMode (R : ℝ) (n : ℤ) (w : ℝ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi * R) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))

/-- Definitional unfolding of `circleMode`. -/
theorem circleMode_def (R : ℝ) (n : ℤ) (w : ℝ) :
    circleMode R n w =
      ((1 / Real.sqrt (2 * Real.pi * R) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) :=
  rfl

/-- Kaluza-Klein momentum eigenvalue `E_{n,0} = -n^2 / R^2` of `\partial_{x^4}^2`
on `circleMode`. -/
def kkEigenvalue (R : ℝ) (n : ℤ) : ℝ :=
  -((n : ℝ) ^ 2 / R ^ 2)

/-- Definitional unfolding of `kkEigenvalue`. -/
theorem kkEigenvalue_def (R : ℝ) (n : ℤ) :
    kkEigenvalue R n = -((n : ℝ) ^ 2 / R ^ 2) :=
  rfl

/-- Periodic image sum `\sum_{n \in \mathbb{Z}} (r^2 + (w - 2 \pi n R)^2)^{-1}` for the `D = 4`
Coulomb potential with one extra dimension compactified on a circle of radius `R`. -/
def compactifiedCoulombKernel (R r w : ℝ) : ℝ :=
  ∑' n : ℤ, 1 / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2)

/-- Definitional unfolding of `compactifiedCoulombKernel`. -/
theorem compactifiedCoulombKernel_def (R r w : ℝ) :
    compactifiedCoulombKernel R r w =
      ∑' n : ℤ, 1 / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) :=
  rfl

/-- Closed-form sum `A(r, w) = (2 R r)^{-1} \sinh(r / R) / (\cosh(r / R) - \cos(w / R))`
for the `D = 4` compactified Coulomb kernel. -/
def compactifiedKernelClosedForm (R r w : ℝ) : ℝ :=
  (1 / (2 * R * r)) * (Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R)))

/-- Definitional unfolding of `compactifiedKernelClosedForm`. -/
theorem compactifiedKernelClosedForm_def (R r w : ℝ) :
    compactifiedKernelClosedForm R r w =
      (1 / (2 * R * r)) * (Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R))) :=
  rfl

/-- First radial derivative component `G(r) = -(2 R r^2)^{-1} \sinh(r / R) /
(\cosh(r / R) - \cos(w / R))` from differentiating `compactifiedKernelClosedForm` in `r`. -/
def compactifiedGradG (R r w : ℝ) : ℝ :=
  -(1 / (2 * R * r ^ 2)) * (Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R)))

/-- Definitional unfolding of `compactifiedGradG`. -/
theorem compactifiedGradG_def (R r w : ℝ) :
    compactifiedGradG R r w =
      -(1 / (2 * R * r ^ 2)) * (Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R))) :=
  rfl

/-- Second radial derivative component `F(r) = (2 R^2 r)^{-1} (1 - \cosh(r / R) \cos(w / R)) /
(\cosh(r / R) - \cos(w / R))^2` from differentiating `compactifiedKernelClosedForm` in `r`. -/
def compactifiedGradF (R r w : ℝ) : ℝ :=
  (1 / (2 * R ^ 2 * r)) *
    ((1 - Real.cosh (r / R) * Real.cos (w / R)) / (Real.cosh (r / R) - Real.cos (w / R)) ^ 2)

/-- Definitional unfolding of `compactifiedGradF`. -/
theorem compactifiedGradF_def (R r w : ℝ) :
    compactifiedGradF R r w =
      (1 / (2 * R ^ 2 * r)) *
        ((1 - Real.cosh (r / R) * Real.cos (w / R)) /
          (Real.cosh (r / R) - Real.cos (w / R)) ^ 2) :=
  rfl

/-- Commutative `n`-th Fourier coefficient `a_n(r) = -(q_e^2 / (2 r R)) \exp(-|n| r / R)` of
the compactified `D = 4` Coulomb potential. -/
def coulombFourierA (q_e R r : ℝ) (n : ℤ) : ℝ :=
  -(q_e ^ 2 / (2 * r * R)) * Real.exp (-((|n| : ℝ) * r / R))

/-- Definitional unfolding of `coulombFourierA`. -/
theorem coulombFourierA_def (q_e R r : ℝ) (n : ℤ) :
    coulombFourierA q_e R r n = -(q_e ^ 2 / (2 * r * R)) * Real.exp (-((|n| : ℝ) * r / R)) :=
  rfl

/-- Noncommutative first-order `n`-th Fourier coefficient
`b_n(r) = -(q_e^2 / (2 R r^2)) (1 + |n| r / R) \exp(-|n| r / R)` of the compactified `D = 4`
Coulomb potential. -/
def coulombFourierB (q_e R r : ℝ) (n : ℤ) : ℝ :=
  -(q_e ^ 2 / (2 * R * r ^ 2)) * (1 + (|n| : ℝ) * r / R) * Real.exp (-((|n| : ℝ) * r / R))

/-- Definitional unfolding of `coulombFourierB`. -/
theorem coulombFourierB_def (q_e R r : ℝ) (n : ℤ) :
    coulombFourierB q_e R r n =
      -(q_e ^ 2 / (2 * R * r ^ 2)) * (1 + (|n| : ℝ) * r / R) * Real.exp (-((|n| : ℝ) * r / R)) :=
  rfl

/-- Normalized radial wavefunction `\psi_{n,l}(r)` in compactified `(4 + 1)`-dimensional
noncommutative spacetime expressed via the generalized Laguerre polynomial `L_l^a`:
`((2 \zeta)^{a + 2} l! / ((2 l + 1 + a)^{a + 3} \Gamma(l + 1 + a)))^{1/2} r^{(a - 1)/2}
\exp(-\zeta r / (2 l + a + 1)) L_l^a(2 \zeta r / (2 l + a + 1))`, where
`\zeta = m q_e^2 / (\hbar^2 R)` and `a = \sqrt{4 (\lambda_4 - \zeta E \theta / \hbar) + 1}`. -/
def compactifiedRadialWave (m hbar q_e θ E R : ℝ) (ℓ l : ℕ) (r : ℝ) : ℝ :=
  let νsq := 2 * m * q_e ^ 2 / hbar ^ 2
  let ζ := νsq / (2 * R)
  let νθsq := hypersphericalEigenvalue 4 ℓ - ζ * E * θ / hbar
  let a := Real.sqrt (4 * νθsq + 1)
  let κ := ζ / (2 * (l : ℝ) + a + 1)
  let normConst := Real.sqrt
    ((2 * ζ) ^ (a + 2) * (l ! : ℝ) /
      ((2 * (l : ℝ) + 1 + a) ^ (a + 3) * Real.Gamma ((l : ℝ) + 1 + a)))
  normConst * r ^ ((a - 1) / 2) * Real.exp (-κ * r) * (genLaguerre ℝ a l).eval (2 * κ * r)

/-- Definitional unfolding of `compactifiedRadialWave`. -/
theorem compactifiedRadialWave_def (m hbar q_e θ E R : ℝ) (ℓ l : ℕ) (r : ℝ) :
    compactifiedRadialWave m hbar q_e θ E R ℓ l r =
      let νsq := 2 * m * q_e ^ 2 / hbar ^ 2
      let ζ := νsq / (2 * R)
      let νθsq := hypersphericalEigenvalue 4 ℓ - ζ * E * θ / hbar
      let a := Real.sqrt (4 * νθsq + 1)
      let κ := ζ / (2 * (l : ℝ) + a + 1)
      let normConst := Real.sqrt
        ((2 * ζ) ^ (a + 2) * (l ! : ℝ) /
          ((2 * (l : ℝ) + 1 + a) ^ (a + 3) * Real.Gamma ((l : ℝ) + 1 + a)))
      normConst * r ^ ((a - 1) / 2) * Real.exp (-κ * r) * (genLaguerre ℝ a l).eval (2 * κ * r) :=
  rfl

/-- Radial quantum number expression
`l = -1/2 - (1/2) \sqrt{4 \nu_\theta^2 + 1} + \zeta R / (2 \sqrt{n^2 - \alpha^2 R^2})`
governing bound-state termination of the confluent hypergeometric / Laguerre series. -/
def radialQuantumNumber (m hbar q_e θ E R : ℝ) (ℓ : ℕ) (n : ℤ) : ℝ :=
  let αsq := 2 * m * E / hbar ^ 2
  let νsq := 2 * m * q_e ^ 2 / hbar ^ 2
  let ζ := νsq / (2 * R)
  let νθsq := hypersphericalEigenvalue 4 ℓ - ζ * E * θ / hbar
  (-(1 / 2) - (1 / 2) * Real.sqrt (4 * νθsq + 1) +
    ζ * R / (2 * Real.sqrt ((n : ℝ) ^ 2 - αsq * R ^ 2)))

/-- Definitional unfolding of `radialQuantumNumber`. -/
theorem radialQuantumNumber_def (m hbar q_e θ E R : ℝ) (ℓ : ℕ) (n : ℤ) :
    radialQuantumNumber m hbar q_e θ E R ℓ n =
      let αsq := 2 * m * E / hbar ^ 2
      let νsq := 2 * m * q_e ^ 2 / hbar ^ 2
      let ζ := νsq / (2 * R)
      let νθsq := hypersphericalEigenvalue 4 ℓ - ζ * E * θ / hbar
      (-(1 / 2) - (1 / 2) * Real.sqrt (4 * νθsq + 1) +
        ζ * R / (2 * Real.sqrt ((n : ℝ) ^ 2 - αsq * R ^ 2))) :=
  rfl

/-- First energy branch `E_{n,l}^{(1)}` obtained from the first-order `\theta`-expanded
quantization quadratic equation:
`(\hbar^2 / (2 m)) (n^2 / R^2 - \zeta^2 / (2 l + 1 + \sqrt{1 + 4 \lambda_4})^2)`. -/
def energyBranch1 (m hbar q_e R : ℝ) (ℓ l : ℕ) (n : ℤ) : ℝ :=
  let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
  let lam4 := hypersphericalEigenvalue 4 ℓ
  (hbar ^ 2 / (2 * m)) *
    ((n : ℝ) ^ 2 / R ^ 2 - ζ ^ 2 / (2 * (l : ℝ) + 1 + Real.sqrt (1 + 4 * lam4)) ^ 2)

/-- Definitional unfolding of `energyBranch1`. -/
theorem energyBranch1_def (m hbar q_e R : ℝ) (ℓ l : ℕ) (n : ℤ) :
    energyBranch1 m hbar q_e R ℓ l n =
      let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
      let lam4 := hypersphericalEigenvalue 4 ℓ
      (hbar ^ 2 / (2 * m)) *
        ((n : ℝ) ^ 2 / R ^ 2 - ζ ^ 2 / (2 * (l : ℝ) + 1 + Real.sqrt (1 + 4 * lam4)) ^ 2) :=
  rfl

/-- Second (non-perturbative / singular as `\theta \to 0`) energy branch `E_{n,l}^{(2)}` from
the first-order `\theta`-expanded quantization quadratic equation:
`(\hbar^2 / (2 m)) \zeta^2 / (2 l + 1 + \sqrt{1 + 4 \lambda_4})^2 +
(\hbar \sqrt{1 + 4 \lambda_4} / (4 \theta \zeta)) (2 l + 1 + \sqrt{1 + 4 \lambda_4})`. -/
def energyBranch2 (m hbar q_e θ R : ℝ) (ℓ l : ℕ) : ℝ :=
  let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
  let lam4 := hypersphericalEigenvalue 4 ℓ
  let s := Real.sqrt (1 + 4 * lam4)
  (hbar ^ 2 / (2 * m)) * (ζ ^ 2 / (2 * (l : ℝ) + 1 + s) ^ 2) +
    (hbar * s / (4 * θ * ζ)) * (2 * (l : ℝ) + 1 + s)

/-- Definitional unfolding of `energyBranch2`. -/
theorem energyBranch2_def (m hbar q_e θ R : ℝ) (ℓ l : ℕ) :
    energyBranch2 m hbar q_e θ R ℓ l =
      let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
      let lam4 := hypersphericalEigenvalue 4 ℓ
      let s := Real.sqrt (1 + 4 * lam4)
      (hbar ^ 2 / (2 * m)) * (ζ ^ 2 / (2 * (l : ℝ) + 1 + s) ^ 2) +
        (hbar * s / (4 * θ * ζ)) * (2 * (l : ℝ) + 1 + s) :=
  rfl

/-- Physical first-order noncommutative energy spectrum `E_{n,l}` of the `(4 + 1)`-dimensional
hydrogen atom with one compactified extra dimension (independent of `\theta` at first order). -/
def compactifiedEnergySpectrum (m hbar q_e R : ℝ) (ℓ l : ℕ) (n : ℤ) : ℝ :=
  energyBranch1 m hbar q_e R ℓ l n

/-- Definitional unfolding of `compactifiedEnergySpectrum`. -/
theorem compactifiedEnergySpectrum_def (m hbar q_e R : ℝ) (ℓ l : ℕ) (n : ℤ) :
    compactifiedEnergySpectrum m hbar q_e R ℓ l n = energyBranch1 m hbar q_e R ℓ l n :=
  rfl

/-- Reduced-dimension potential energy contribution
`E'_{n,l} = -\hbar^2 \zeta^2 / (2 m (2 l + 1 + \sqrt{1 + 4 \lambda_4})^2)` in the decomposition
`E_{n,l} = (\hbar^2 / (2 m)) (n^2 / R^2) + E'_{n,l}`. -/
def reducedDimensionEnergy (m hbar q_e R : ℝ) (ℓ l : ℕ) : ℝ :=
  let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
  let lam4 := hypersphericalEigenvalue 4 ℓ
  (-(hbar ^ 2 * ζ ^ 2 / (2 * m * (2 * (l : ℝ) + 1 + Real.sqrt (1 + 4 * lam4)) ^ 2)))

/-- Definitional unfolding of `reducedDimensionEnergy`. -/
theorem reducedDimensionEnergy_def (m hbar q_e R : ℝ) (ℓ l : ℕ) :
    reducedDimensionEnergy m hbar q_e R ℓ l =
      let ζ := (2 * m * q_e ^ 2 / hbar ^ 2) / (2 * R)
      let lam4 := hypersphericalEigenvalue 4 ℓ
      (-(hbar ^ 2 * ζ ^ 2 / (2 * m * (2 * (l : ℝ) + 1 + Real.sqrt (1 + 4 * lam4)) ^ 2))) :=
  rfl

/-! ### Section 4: `D = 6` Compactified Potential and Klein-Gordon Effective Potential -/

/-- Closed-form commutative and first-order noncommutative (`\partial_0`-coefficient) parts of
the `D = 6` compactified Coulomb potential `V_0(r, w) + i \theta V_1(r, w) \partial_0`. -/
def compactifiedCoulomb6ClosedForm (q_e R r w : ℝ) : ℝ × ℝ :=
  let x := r / R
  let y := w / R
  let denom := Real.cosh x - Real.cos y
  let v0 := -(q_e ^ 2 / (2 * R * r) ^ 2) *
    ((R / r) * (Real.sinh x / denom) + (Real.cosh x * Real.cos y - 1) / denom ^ 2)
  let num1 := (r ^ 2 + 3 * R ^ 2) * Real.sinh x * Real.cos (2 * y) +
    Real.cos y * ((r ^ 2 - 6 * R ^ 2) * Real.sinh (2 * x) +
      3 * r * R * (Real.cosh (2 * x) + 3)) +
    3 * Real.sinh x * (R ^ 2 * Real.cosh (2 * x) + 2 * R ^ 2 - r ^ 2) -
    3 * r * R * Real.cosh x * (Real.cos (2 * y) + 3)
  let v1 := (q_e ^ 2 / (8 * r ^ 4 * R ^ 3 * (Real.cos y - Real.cosh x) ^ 3)) * num1
  (v0, v1)

/-- Definitional unfolding of `compactifiedCoulomb6ClosedForm`. -/
theorem compactifiedCoulomb6ClosedForm_def (q_e R r w : ℝ) :
    compactifiedCoulomb6ClosedForm q_e R r w =
      let x := r / R
      let y := w / R
      let denom := Real.cosh x - Real.cos y
      let v0 := -(q_e ^ 2 / (2 * R * r) ^ 2) *
        ((R / r) * (Real.sinh x / denom) + (Real.cosh x * Real.cos y - 1) / denom ^ 2)
      let num1 := (r ^ 2 + 3 * R ^ 2) * Real.sinh x * Real.cos (2 * y) +
        Real.cos y * ((r ^ 2 - 6 * R ^ 2) * Real.sinh (2 * x) +
          3 * r * R * (Real.cosh (2 * x) + 3)) +
        3 * Real.sinh x * (R ^ 2 * Real.cosh (2 * x) + 2 * R ^ 2 - r ^ 2) -
        3 * r * R * Real.cosh x * (Real.cos (2 * y) + 3)
      let v1 := (q_e ^ 2 / (8 * r ^ 4 * R ^ 3 * (Real.cos y - Real.cosh x) ^ 3)) * num1
      (v0, v1) :=
  rfl

/-- Effective radial potential `V_{\mathrm{eff}}(r)` in the `(4 + 1)`-dimensional compactified
noncommutative Klein-Gordon radial equation (with corrected first-order commutator factor `2`
and corrected derivative term `1 / (R \sinh^2(r / R))`). -/
def kgEffectivePotential (hbar c wp E θ R : ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  let lam4 := hypersphericalEigenvalue 4 ℓ
  (-lam4 / r ^ 2 + θ * wp * E ^ 2 / (r ^ 2 * R * hbar ^ 2 * c) + wp * E / (r * R * hbar * c) +
    (wp ^ 2 / (2 * R * r) ^ 2) * Real.coth (r / R) +
    (θ * wp ^ 2 * E / ((2 * R * r) ^ 2 * hbar)) *
      (2 / r * Real.coth (r / R) + 1 / (R * Real.sinh (r / R) ^ 2)))

/-- Definitional unfolding of `kgEffectivePotential`. -/
theorem kgEffectivePotential_def (hbar c wp E θ R : ℝ) (ℓ : ℕ) (r : ℝ) :
    kgEffectivePotential hbar c wp E θ R ℓ r =
      let lam4 := hypersphericalEigenvalue 4 ℓ
      (-lam4 / r ^ 2 + θ * wp * E ^ 2 / (r ^ 2 * R * hbar ^ 2 * c) + wp * E / (r * R * hbar * c) +
        (wp ^ 2 / (2 * R * r) ^ 2) * Real.coth (r / R) +
        (θ * wp ^ 2 * E / ((2 * R * r) ^ 2 * hbar)) *
          (2 / r * Real.coth (r / R) + 1 / (R * Real.sinh (r / R) ^ 2))) :=
  rfl

/-- Inverse-power Taylor coefficients `b_0, b_1, b_2, b_3, b_4` of the small-`r / R` expanded
`(4 + 1)`-dimensional compactified noncommutative Klein-Gordon radial equation. -/
def kgTaylorCoeff (m hbar c wp E θ R : ℝ) (ℓ : ℕ) (n : ℤ) (j : Fin 5) : ℝ :=
  let lam4 := hypersphericalEigenvalue 4 ℓ
  match j with
  | 0 => E ^ 2 / (hbar ^ 2 * c ^ 2) - m ^ 2 * c ^ 2 / hbar ^ 2 - (n : ℝ) ^ 2 / R ^ 2
  | 1 => wp ^ 2 / (12 * R ^ 3) + wp * E / (R * hbar * c)
  | 2 => θ * wp ^ 2 * E / (12 * R ^ 3 * hbar) + θ * wp * E ^ 2 / (R * hbar ^ 2 * c) - lam4
  | 3 => wp ^ 2 / (4 * R)
  | 4 => 3 * θ * wp ^ 2 * E / (4 * R * hbar)

/-- Definitional unfolding of `kgTaylorCoeff`. -/
theorem kgTaylorCoeff_def (m hbar c wp E θ R : ℝ) (ℓ : ℕ) (n : ℤ) (j : Fin 5) :
    kgTaylorCoeff m hbar c wp E θ R ℓ n j =
      let lam4 := hypersphericalEigenvalue 4 ℓ
      match j with
      | 0 => E ^ 2 / (hbar ^ 2 * c ^ 2) - m ^ 2 * c ^ 2 / hbar ^ 2 - (n : ℝ) ^ 2 / R ^ 2
      | 1 => wp ^ 2 / (12 * R ^ 3) + wp * E / (R * hbar * c)
      | 2 => θ * wp ^ 2 * E / (12 * R ^ 3 * hbar) + θ * wp * E ^ 2 / (R * hbar ^ 2 * c) - lam4
      | 3 => wp ^ 2 / (4 * R)
      | 4 => 3 * θ * wp ^ 2 * E / (4 * R * hbar) :=
  rfl

end Papers.arxiv_1602_04610
