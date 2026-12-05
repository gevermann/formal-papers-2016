# An Improved Non-linear Weights for Seventh-Order WENO Scheme (`arXiv:1611.06755v1`)

Formalization in Lean 4 of the seventh-order weighted essentially non-oscillatory finite-difference scheme (`WENO-NS7`) introduced by Samala Rathan and G Naga Raju (`arXiv:1611.06755v1`).

## Formalization Notes

The following typographical and coefficient discrepancies appear in the compiled LaTeX source `arxiv.tex` (`arXiv:1611.06755v1`) and are resolved in the Lean 4 formalization:

1. **Coefficient of $f_{j-2}$ in $L_{2,1} f$ (Section 3, Eq. (12), `arxiv.tex:426`)**:
   - *Source text*: Displays $L_{2,1} f = \frac{1}{2}(-3 f_{j-2} + 5 f_{j-1} - 7 f_j + 3 f_{j+1})$.
   - *Discrepancy*: With `-3` on $f_{j-2}$, evaluating $L_{2,1}$ on the constant function $f \equiv 1$ gives $\frac{1}{2}(-3 + 5 - 7 + 3) = -1 \neq 0$, failing the zeroth-order Vandermonde condition Eq. (12), Theorem 3.1 (`arxiv.tex:444-450`), and the Taylor expansion on `arxiv.tex:460`.
   - *Resolution & counterexample*: `wenoNS7_printed_L21_fails_const` in [`SmoothnessOperators.lean`](Papers/arxiv_1611_06755/SmoothnessOperators.lean) verifies `(-3 * 1 + 5 * 1 - 7 * 1 + 3 * 1) / 2 ≠ 0`, while `wenoNS7DiffCoeff_vandermonde_eq` proves that the unique Vandermonde solution is $L_{2,1} f = \frac{1}{2}(-f_{j-2} + 5 f_{j-1} - 7 f_j + 3 f_{j+1})$.

2. **Sign of the $\Delta x^4 f^{(4)}_{j+1/2}$ term in $L_{3,3} f$ (Section 3, `arxiv.tex:469`)**:
   - *Source text*: Displays $L_{3,3} f = \Delta x^3 f^{(3)}_{j+1/2} - \Delta x^4 f^{(4)}_{j+1/2} + O(\Delta x^5)$.
   - *Discrepancy*: For $L_{3,3} f = -f_j + 3 f_{j+1} - 3 f_{j+2} + f_{j+3}$ on stencil offsets $(-1/2, 1/2, 3/2, 5/2) \Delta x$, the fourth-derivative coefficient is $\frac{1}{24 \cdot 16}(-(-1)^4 + 3 \cdot 1^4 - 3 \cdot 3^4 + 5^4) = \frac{384}{384} = +1$, not $-1$.
   - *Resolution*: `wenoNS7DiffOpFourthCoeff` and `wenoNS7DiffOp_taylor_isBigO_five` in [`SmoothnessOperators.lean`](Papers/arxiv_1611_06755/SmoothnessOperators.lean) establish $L_{3,3} f = \Delta x^3 f^{(3)}_{j+1/2} + \Delta x^4 f^{(4)}_{j+1/2} + O(\Delta x^5)$.

3. **Leading constant in the smooth expansion of $\zeta = |\beta_0 - \beta_3|^2$ (Section 3.1, Eq. (16), `arxiv.tex:501`)**:
   - *Source text*: Writes $\zeta = \left[\frac{81}{24} \Delta x^4 f^{(4)}_{j+1/2} + O(\Delta x^5)\right]^2$ for general non-critical smooth profiles.
   - *Discrepancy*: Because $\beta_k = \xi_1 |L_{1,k} f| + \xi_2 |L_{2,k} f| + |L_{3,k} f|$ and $L_{3,3} f$ has $+1 \cdot \Delta x^4 f^{(4)}_{j+1/2}$ rather than $-1 \cdot \Delta x^4 f^{(4)}_{j+1/2}$, when $f^{(1)}, f^{(2)}, f^{(3)} > 0$ at $x_{j+1/2}$ and $\Delta x \to 0^+$, $\beta_0 - \beta_3 = -\frac{21 \xi_1 + 36 \xi_2 + 72}{24} \Delta x^4 f^{(4)}_{j+1/2} + O(\Delta x^5)$ (which equals $-\frac{129}{24}$ at $\xi_1 = \xi_2 = 1$, rather than $-\frac{81}{24}$, and depends on $\xi_1, \xi_2 \in (0, 1]$).
   - *Resolution*: `wenoNS7GlobalZeta_isBigO` and `wenoNS7GlobalZeta_same_sign_coeff` in [`ConvergenceAnalysis.lean`](Papers/arxiv_1611_06755/ConvergenceAnalysis.lean) formalize both the unconditional $\zeta = O(\Delta x^8)$ bound and the exact leading coefficient $((21 \xi_1 + 36 \xi_2 + 72) / 24)^2$, confirming that all critical-point convergence rates in Eqs. (17)–(20) hold intact.

4. **Typographical `\Delta u^n` in `SSPRK(5,4)` stages (Section 4, `arxiv.tex:592-593`)**:
   - *Source text*: Prints `0.444370494 \Delta u^{n}` and `0.62010185 \Delta u^{n}` in the formulas for $u^{(2)}$ and $u^{(3)}$.
   - *Resolution*: `ssprk54Step` in [`Defs.lean`](Papers/arxiv_1611_06755/Defs.lean) uses the state $u^n$ (`0.444370494 • u₀` and `0.62010185 • u₀`), matching the five-stage fourth-order SSPRK scheme of Spiteri–Ruuth / Gottlieb (`arxiv.tex:566`).

5. **Normalization factor and index typo in Appendix `WENO-BS` indicators (Appendix 6.1, Eq. (37), `arxiv.tex:1078-1095`)**:
   - *Source text*: Omits the factor $\frac{1}{240}$ in the explicit quadratic forms for $\beta_0, \dots, \beta_3$ relative to the $L_2$ integral definition Eq. (37) (`arxiv.tex:1073`), and prints `f_{j-3}(547 f_{j-2} - 3882 f_{j-2} + ...)` in $\beta_0$ (`arxiv.tex:1078`).
   - *Resolution & counterexample*: `wenoBSBeta_printed_k0_ne_integral` in [`TimeIntegrationAndTests.lean`](Papers/arxiv_1611_06755/TimeIntegrationAndTests.lean) verifies that the unnormalized expression with `547 f_{j-2}` evaluates to `0` on `![1, 0, 0, 0, 0, 0, 0]` instead of `547 / 240`, while `wenoBSBeta_eq_integral` proves equality with the exact $L_2$ derivative integral $\sum_{q=1}^3 \int_{-1/2}^{1/2} (d^q \hat{f}^k / d\eta^q)^2\,d\eta$ for all $k \in \{0, 1, 2, 3\}$.

## Source & Attribution

- **Title**: *An Improved Non-linear Weights for Seventh-Order WENO Scheme*
- **Author(s)**: Samala Rathan, G Naga Raju
- **Copyright**: Copyright © 2016 Samala Rathan, G Naga Raju (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1611.06755 (`arXiv:1611.06755v1`); arXiv math.NA (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, constructions, asymptotic Taylor expansions, critical-point weight estimates, seventh-order spatial convergence theorems, strong stability preserving Runge–Kutta (`lSSPRK(8,7)` and `SSPRK(5,4)`) properties, benchmark initial-profile / Euler equation-of-state identities, and `WENO-BS` / `WENO-Z` comparison properties are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms. Numerical plots and empirical simulation tables from Section 4 are outside the scope of formal proof; all analytical definitions and properties of the Section 4 test problems are formalized.

## Module Map

All declarations live in `namespace Papers.arxiv_1611_06755`:

- [`Papers/arxiv_1611_06755/Defs.lean`](Papers/arxiv_1611_06755/Defs.lean): Seven-point stencils, four-point sub-stencils, degree-3 cell-average reconstruction polynomials, candidate fluxes, ideal weights `(1/35, 12/35, 18/35, 4/35)`, Vandermonde stencil matrices, generalized undivided difference operators `L_{s,k}`, `L_1`-norm local smoothness indicators `β_k`, global smoothness indicator `ζ = |β_0 - β_3|^2`, `WENO-NS7` nonlinear weights, `lSSPRK(8,7)` / `SSPRK(5,4)` time-marching steps, Section 4 benchmark profiles and 1D/2D Euler fluxes, and Appendix `WENO-BS` / `WENO-Z` definitions.
- [`Papers/arxiv_1611_06755/SeventhOrderReconstruction.lean`](Papers/arxiv_1611_06755/SeventhOrderReconstruction.lean): Section 2 and Subsection 2.1 — cell-average sliding reconstruction identity (Eq. (4)), cubic cell-average interpolation and interface evaluation (Eq. (6)), ideal-weight flux combination (Eqs. (7)–(8)), exact seventh-degree polynomial differentiation, `O(Δx^5)` and `O(Δx^8)` cell-average Taylor expansions, seventh-order linear flux accuracy, and the sufficient condition `ω_k^± - d_k = O(Δx^4)` (Eq. (9)).
- [`Papers/arxiv_1611_06755/SmoothnessOperators.lean`](Papers/arxiv_1611_06755/SmoothnessOperators.lean): Section 3 — Vandermonde matrix invertibility (Eq. (12)), verification that `L_{s,k}` solves the local Vandermonde system (Eq. (11)), positivity/partition-of-unity/perturbation bounds for `β_k`, `ζ`, and `ω_k^{NS7}` (Eqs. (10), (13)–(14)), Theorem 3.1 (`L_{s,k} f = f^{(s)} Δx^s + O(Δx^4)`), and the twelve `O(Δx^5)` Taylor expansions (`arxiv.tex:458-470`).
- [`Papers/arxiv_1611_06755/ConvergenceAnalysis.lean`](Papers/arxiv_1611_06755/ConvergenceAnalysis.lean): Subsection 3.1 — asymptotic Taylor expansions of `β_k` (Eq. (15)) and `ζ = O(Δx^8)` (Eq. (16)), lower bounds on `β_k` at non-critical points (Eq. (17)), first-order critical points (Eq. (18)), and second-order critical points (Eq. (19)), nonlinear weight convergence rates `O(Δx^{6s})`, `O(Δx^{4s})`, `O(Δx^{2s})` (Eq. (20)), and the full seventh-order spatial accuracy theorem for `WENO-NS7`.
- [`Papers/arxiv_1611_06755/TimeIntegrationAndTests.lean`](Papers/arxiv_1611_06755/TimeIntegrationAndTests.lean): Section 4 and Appendix — `lSSPRK(8,7)` strong stability (via Gottlieb–Shu–Osher SSP under `Δt ≤ 2 τ_FE`) and exact seventh-order linear exponential Taylor reproduction, `SSPRK(5,4)` stage combination checks, Section 4 scalar periodicity/critical-point/jump/composite profile properties and 1D/2D Euler equation-of-state inversions, and Appendix `WENO-BS` (`L_2` integral identity Eq. (37)) and `WENO-Z` (Eqs. (38)–(40)) weight properties.
- `## Formalization Notes`: Statement discrepancies and typographical formulas in the source preprint documented with compiling counterexamples.
