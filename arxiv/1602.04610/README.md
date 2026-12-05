# Spherically Symmetric Potential in Noncommutative Spacetime with a Compactified Extra Dimension

Lean 4 formalization of the analytical results of Sêcloka Lazare Guedezounme, Antonin Danvidé
Kanfon, and Dine Ousmane Samary (`arXiv:1602.04610v1`). Every declaration in this directory is
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_1602_04610`, with zero `sorry`s and zero megatheorem axioms or unproved
conjecture hypotheses.

## Formalization Notes

This note records mathematical statement and algebraic discrepancies encountered while formalizing
`DLK-Reponse.tex` (`arXiv:1602.04610v1`) in Lean 4, together with
the corresponding counterexamples in `Papers/arxiv_1602_04610/ErrataCounterexamples.lean` and the
amended statements proved in the main modules.

### 1. Non-Compactified `D = 4` Bessel Order and Homogeneous `1 / r` Prefactor (Section 2)

- **Compiled location**: `DLK-Reponse.tex`, lines 241–244 (unnumbered equation following
  `\label{sol1}`) and lines 252–256.
- **Note**:
  1. Lines 242–243 write the `\theta = 0` radial solution of `\label{sch1}` as
     `\psi(r, 0) = (c / r) J_\nu(\alpha r) + (c' / r) Y_\nu(\alpha r)` with Bessel order `\nu`,
     whereas substituting `u(r) = r^{-1} Z_\varepsilon(\alpha r)` into
     `u'' + (3 / r) u' + (\alpha^2 - (\lambda_4 - \nu^2) / r^2) u = 0` requires
     `\varepsilon^2 - 1 = \lambda_4 - \nu^2`, i.e. `\varepsilon = (1 + \lambda_4 - \nu^2)^{1/2}`
     (consistent with line 251).
  2. Line 253 writes the homogeneous terms of `\tilde{\chi}(r)` in `\label{malade}` as
     `c J_\varepsilon(\alpha r) + c' Y_\varepsilon(\alpha r)` without the `1 / r` prefactor
     present in the particular-integral terms on lines 254–255.
- **Counterexample and formalization**:
  - `Papers.arxiv_1602_04610.counterexample_bessel_order_nu_not_solution` proves at concrete
    parameters (`m = 1, \hbar = 1, E = 1/2, q_e = 1, \ell = 0` and `\ell = 2`, as well as
    `q_e = 1/\sqrt{2}, \ell = 0`) that `r \mapsto (1 / r) J_\nu(\alpha r)` leaves a nonzero
    residual in `radialSchrodingerOp4`, whereas `r \mapsto (1 / r) J_\varepsilon(\alpha r)`
    satisfies `radialSchrodingerOp4 = 0` (`radialSchrodingerOp4_zero_theta_solution`).
  - `Papers.arxiv_1602_04610.counterexample_homogeneous_missing_inv_r` proves at `\alpha = 1`,
    `\varepsilon = 1/2`, `r = 1` that `r \mapsto J_{1/2}(r)` does not satisfy the homogeneous
    radial ODE, whereas `r \mapsto (1 / r) J_{1/2}(r)` does, and `wronskianGeneralChi` /
    `wronskianGeneralChi_solves_firstOrder_radial` establish the repaired general solution.

### 2. Differentiated Periodic Lattice Sum Sign and First-Order Fourier Coefficient `b_n(r)` (Section 3)

- **Compiled location**: `DLK-Reponse.tex`, lines 300–306 and line 315.
- **Note**:
  1. Lines 300–306 state `\sum_{n \in \mathbb{Z}} 2 r (r^2 + (w - 2 \pi n R)^2)^{-2} = G(r) + F(r)`
     with `G(r)` and `F(r)` equal to the components of `+\partial_r A(r, w)`. Because
     `\partial_r (r^2 + c_n)^{-1} = -2 r (r^2 + c_n)^{-2}`, the positive series equals
     `-\partial_r A(r, w) = -(G(r) + F(r))`.
  2. Line 315 writes `b_n(r) = -(q_e^2 / (2 R r^2)) (1 + |n|) e^{-|n| r / R}`, omitting the
     dimensionless factor `r / R` multiplying `|n|` that subsequently appears in `\label{V_{comp}}`
     on line 320 (`1 / r + |n| / R = r^{-1} (1 + |n| r / R)`).
- **Counterexample and formalization**:
  - `Papers.arxiv_1602_04610.counterexample_differentiated_lattice_sum_sign` (and
    `counterexample_differentiated_lattice_sum_sign_unit` at `r = 1, R = 1, w = 0`) shows
    `G(r) + F(r) < 0` at `w = 0` for all `r, R > 0` while the lattice sum is strictly positive;
    `tsum_compactifiedCoulombKernel_sq_eq` proves equality with `-(G(r) + F(r))`.
  - `Papers.arxiv_1602_04610.counterexample_fourier_b_missing_r_div_R` verifies at
    `q_e = 1, R = 2, r = 1, n = 1` that omitting `r / R` gives `-(1/2) e^{-1/2}` rather than the
    exact Fourier coefficient `coulombFourierB 1 2 1 1 = -(3/8) e^{-1/2}` established in
    `compactifiedCoulombFirstOrder_eq_fourier`.

### 3. First-Order `\theta`-Dependence of the Quantization Relation `\label{zaaa}` (Section 3)

- **Compiled location**: `DLK-Reponse.tex`, lines 346–365 (`\label{zaaa}`, and Remark 1).
- **Note**: Expanding the squared quantization relation
  `(2 l + 1 + \sqrt{4 \nu_\theta^2 + 1})^2 (n^2 / R^2 - 2 m E / \hbar^2) = \zeta^2` to `O(\theta)`
  gives the quadratic `A E^2 - (1 + A E_{\mathrm{KK}}) E + E_{n,l}^{(1)} = 0` with
  `A = 4 \zeta \theta / (\hbar s (2 l + 1 + s))` and `s = \sqrt{1 + 4 \lambda_4}`. In solving
  `E = ((1 + A E_{\mathrm{KK}}) \mp \sqrt{(1 + A E_{\mathrm{KK}})^2 - 4 A E_{n,l}^{(1)}}) / (2 A)`,
  truncating the square root at `O(A)` before dividing by `2 A \propto \theta` drops the `O(A^2)`
  discriminant contribution `2 A^2 E_{n,l}^{(1)} \Delta`, which shifts the smooth root at `O(\theta)`
  and produces the `\theta`-independent `E_{n,l}^{(1)}` of `\label{e1}` / `\label{solenergy1}`
  (the exact root of the perturbed quadratic with constant term `E_{n,l}^{(1)} (1 + A \Delta)`).
  Consequently, holding `E = E_{n,l}^{(1)}` independent of `\theta` leaves a nonzero `O(\theta)`
  residual `(\zeta E_{n,l}^{(1)} / (\hbar s)) \theta` in `\label{zaaa}` whenever `E_{n,l}^{(1)} \ne 0`.
- **Counterexample and formalization**:
  - `Papers.arxiv_1602_04610.counterexample_energyBranch1_first_order_theta` proves at
    `m = 1, \hbar = 1, q_e = 1, R = 1, \ell = 0, l = 0, n = 1` (`E_{1,0}^{(1)} = 3/8`) that
    `\theta \mapsto radialQuantumNumber 1 1 1 \theta (3/8) 1 0 1` equals `0` at `\theta = 0`, is
    nonzero (`1/4`) at `\theta = 1/2`, and has `\theta`-derivative `3/8 \ne 0` at `\theta = 0`,
    whereas the repaired linearised energy `E(\theta) = 3/8 - (3/32) \theta` has zero
    `\theta`-derivative at `\theta = 0`.
  - `Papers.arxiv_1602_04610.radialQuantumNumber_at_zero_theta`,
    `hasDerivAt_quantization_dispersion_theta`, and
    `hasDerivAt_radialQuantumNumber_const_and_repaired` prove exactness at `\theta = 0` together
    with the general `O(\theta)` dispersion quadratic and repaired first-order energy slope
    `-4 \zeta \Delta E_{n,l}^{(1)} / (\hbar s (2 l + 1 + s))`.

### 4. Screened Periodic Yukawa Lattice Sum vs. Unscreened Closed Form (Section 3)

- **Compiled location**: `DLK-Reponse.tex`, lines 375–435 (`\label{relationm1}`,
  and the subsequent Yukawa Fourier expansion and radial ODE).
- **Note**: Lines 381–399 treat `z \mapsto ((a - z)^2 + b^2)^{1/2}` as single-valued and
  meromorphic on `\mathbb{C}` with only simple poles at `z = n` and `z = a \pm i b`, concluding
  that `\sum_{n \in \mathbb{Z}} \exp(-c \sqrt{(a - n)^2 + b^2}) / ((a - n)^2 + b^2)` equals the
  `c`-independent Coulomb closed form `(\pi / b) \sinh(2 \pi b) / (\cosh(2 \pi b) - \cos(2 \pi a))`.
  Because `z = a \pm i b` are square-root branch points (and `\exp(-c \sqrt{(a - z)^2 + b^2})`
  grows along the imaginary axis for `c > 0`), equality holds only in the unscreened limit `c = 0`
  (`\eta = 0`), while for every `c > 0` and `b > 0` each summand is strictly smaller than the
  `c = 0` term. Consequently, `\label{relationm1}` (lines 375–379), the resulting Fourier series
  `a_n(r)` / `b_n(r)` (lines 408–430), and the compactified Yukawa radial ODE (lines 431–435)
  omit the screening parameter `\eta` (`\zeta`) and correspond only to the `\eta = 0` limit.
- **Counterexample and formalization**:
  - `Papers.arxiv_1602_04610.yukawaLatticeSum_lt_coulomb`,
    `counterexample_yukawa_lattice_sum`, and `counterexample_yukawa_lattice_sum_unit` prove strict
    inequality for all `c > 0, b > 0, a \in \mathbb{R}` (and explicitly at `a = 0, b = 1, c = 1`),
    while `coulombNormalizedLatticeSum_eq`, `yukawaLatticeSum_zero_eq_closedForm`, and
    `yukawaZeroScreening_eq_fourier` prove the exact `c = 0` (`\eta = 0`) closed-form and Fourier
    identities (`yukawa_compactified_spectrum_correspondence` formalizes the `\eta = 0` ODE
    correspondence on lines 431–435).

### 5. Klein-Gordon Operator Expansion, Duplicate Phase in `\label{malfra1}`, and `V_{\mathrm{eff}}` Taylor Terms (Section 4)

- **Compiled location**: `DLK-Reponse.tex`, line 486, line 495,
  lines 509–510, and lines 529–533.
- **Note**:
  1. In `\label{oui}` (line 486), expanding `(i \hbar \partial_0 + \wp \hbar c A -
     i \wp \hbar c \theta (\partial_r A) \partial_0)^2` on time-dependent wavefunctions gives cross
     term `2 (i \hbar) (-i \wp \hbar c \theta (\partial_r A) \partial_0^2) =
     2 \wp \hbar^2 c \theta (\partial_r A) \partial_0^2` with coefficient `2` rather than `3`
     (propagating `3/2` instead of `1` into line 509 and `b_2` on line 531).
  2. In `\label{malfra1}` (line 495), the Fourier series of `A(r, w)` is printed with a duplicated
     oscillatory factor `e^{i n w / R} e^{i n w / R}` instead of `e^{-|n| r / R} e^{i n w / R}`.
  3. Differentiating `(A^2)_0(r) = (2 R r)^{-2} \coth(r / R)` in `r` yields
     `-(2 R r)^{-2} ((2 / r) \coth(r / R) + (R \sinh^2(r / R))^{-1})`, whereas line 510 writes
     `r / \sinh^2(r / R)` in place of `1 / (R \sinh^2(r / R))`; combined with omitting `-1/3` in
     `\sinh^{-2}(u) = u^{-2} - 1/3 + O(u^2)`, lines 529–531 list `b_4 = \theta \wp^2 E / (2 R \hbar)`,
     `b_3 = \theta \wp^2 E / (4 \hbar) + \wp^2 / (4 R)`, and `b_2` with `1 / (6 R^3)` instead of
     `b_4 = 3 \theta \wp^2 E / (4 R \hbar)`, `b_3 = \wp^2 / (4 R)`, and `1 / (12 R^3)` in `b_2`.
- **Counterexample and formalization**:
  - `Papers.arxiv_1602_04610.kgTimeOperatorSq_harmonic_eigenvalue`,
    `counterexample_kg_commutator_factor_three`, and `kgOperator_first_order_expansion` verify the
    exact factor `2`.
  - `Papers.arxiv_1602_04610.counterexample_malfra1_duplicate_phase` proves non-summability of
    `n \mapsto e^{i n w / R} e^{i n w / R}` and summability/equality for
    `n \mapsto e^{-|n| r / R} e^{i n w / R}`.
  - `Papers.arxiv_1602_04610.counterexample_deriv_inv_r_sq_coth`,
    `counterexample_deriv_inv_r_sq_coth_concrete`, `counterexample_kg_paper_b4_coeff`,
    `kgEffectivePotential_from_zero_mode`, and `kgEffectivePotential_taylor_expansion` prove that
    the repaired `kgEffectivePotential` and `kgTaylorCoeff` cancel all singular poles down to an
    `O(1)` remainder as `r \to 0^+`, whereas the paper's `b_4` leaves an uncanceled `r^{-4}` pole.

## Source & Attribution

- **Title**: *Spherically symmetric potential in noncommutative spacetime with a compactified extra dimensions*
- **Author(s)**: Sêcloka Lazare Guedezounme, Antonin Danvidé Kanfon, Dine Ousmane Samary
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1602.04610 (`arXiv:1602.04610v1`, version `arXiv:1602.04610v1`); DOI: https://doi.org/10.1140/epjc/s10052-016-4359-3; *Eur. Phys. J. C* (2016) 76:505
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Analytical coverage**: All mathematical definitions, operator expansions, radial differential
  equations, periodic image lattice sums, Fourier series, generalized Laguerre radial
  wavefunctions, normalization integrals, bound-state quantization relations, higher-dimensional
  (`D = 6`) closed forms, and `(4 + 1)`-dimensional Klein-Gordon asymptotic reductions in
  `DLK-Reponse.tex` (`arXiv:1602.04610v1`) are formalized under standard Lean axioms on shared
  `Mathlib` and `PaperLib` special-function and orthogonal-polynomial carriers (`Real.besselJ`,
  `Real.besselY`, `Polynomial.genLaguerre`, `Polynomial.genLaguerreRadialProfile`,
  `Polynomial.genLaguerreRadialEigenfunction`, `Real.periodicCylinderKernel`,
  `Real.periodicCylinderClosedForm`, `Real.coth`, `Complex.coth`, `Real.Gamma`).
- **Statement discrepancies**: Several algebraic, sign, and series-truncation discrepancies in
  `DLK-Reponse.tex` are documented in [Formalization Notes](#formalization-notes), paired with compiling
  counterexamples in `ErrataCounterexamples.lean` and amended identities in the main modules.
- **Dimensional radial-operator conventions**: In `DLK-Reponse.tex` (Section 3 lines 326, 330,
  433–435 and Section 4 lines 462, 502–504), the compactified `D = 4` and `D = 6` radial equations
  retain the `3`-dimensional radial term `(2 / r) d/dr` together with the `S^3` angular
  eigenvalue symbol `\lambda_4 = \ell(\ell + 2)`. The Lean statements
  (`compactifiedCoulomb4_radial_ode_zero_mode`, `compactifiedRadialWave_solves_radialSchrodinger`,
  `compactifiedCoulomb6_radial_ode_zero_mode`, and `kgEffectivePotential_from_zero_mode`) follow
  those compiled operator coefficients verbatim.
- **Illustrative figure**: Figure 1 (`\label{fignew}`, `DLK-Reponse.tex` lines 512–517) is an
  illustrative plot of $V_{\mathrm{eff}}(r)$ for parameters $R = 0.01$, $\theta = 0.01$,
  $\hbar = c = 1$, $\wp = 1/137$, $E = 1$, $\ell = 1$ (showing a smooth negative curve ascending
  toward $0^-$ as $r$ increases); the analytical definition `kgEffectivePotential`, its small-$r/R$
  asymptotic expansion, and its $r \to \infty$ vanishing limit are formalized in `Defs.lean` and
  `KleinGordon.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1602_04610.lean` | Top-level umbrella re-exporting all modules for `arXiv:1602.04610v1`. |
| `Papers/arxiv_1602_04610/Defs.lean` | Core potentials, radial Schrödinger operators, compactified circle modes, lattice kernels, Fourier coefficients, Laguerre radial wavefunctions, energy branches, `D = 6` closed forms, and Klein-Gordon effective potential and Taylor coefficients. |
| `Papers/arxiv_1602_04610/NonCompactRadial.lean` | Section 1–2 Bopp-shift commutation relations, stationary time-harmonic modes, first-order `\theta` expansions of Coulomb and Yukawa potentials, `(D + 1)` and `(4 + 1)` radial Schrödinger equations, Bessel Wronskian, and Wronskian variation-of-parameters solutions. |
| `Papers/arxiv_1602_04610/CompactifiedLattice.lean` | Section 1 & 3 orthonormal circle Fourier modes, `(D + 1)` periodic image-term `\theta`-expansions, exact `D = 4` periodic Coulomb sum and radial derivative, Fourier series, circle-average zero-mode extraction, and Yukawa periodic lattice-sum bounds and zero-screening Fourier series. |
| `Papers/arxiv_1602_04610/CompactifiedSpectrum.lean` | Section 3 zero-mode radial Schrödinger reduction, generalized Laguerre radial eigenfunctions, spherical `L^2` normalization, quantization at `\theta = 0` and at `O(\theta)`, `\theta \to 0` branch behavior, non-degenerate `\theta \neq 0` bound-state existence, and Yukawa parameter correspondence. |
| `Papers/arxiv_1602_04610/HigherDimension.lean` | Section 4 `D = 6` compactified Coulomb potential closed-form radial-derivative identities, periodic `ℤ`-lattice sums, `ℤ`-Fourier series, and zero-mode radial Schrödinger equation. |
| `Papers/arxiv_1602_04610/KleinGordon.lean` | Section 4 `(4 + 1)`-dimensional compactified noncommutative Klein-Gordon operator expansion, discrete convolution Fourier series for `A(r, w)^2`, zero-mode effective potential, `r \to \infty` limit and asymptotic solution, small-`r / R` asymptotic error bound, and reduced `U(r)` ODE. |
| `Papers/arxiv_1602_04610/ErrataCounterexamples.lean` | Compiling counterexamples and repaired comparisons for the source discrepancies documented in `## Formalization Notes`. |
