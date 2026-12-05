# On the Study of Stochastic Fractional-Order Differential Equation Systems

- **Authors**: Guang-an Zou, Bo Wang
- **Source**: `arXiv:1611.07618v1` (`SFOCS.tex`, licensed under CC BY 4.0)
- **Lean namespace**: `Papers.arxiv_1611_07618`
- **Module root**: `Papers/arxiv_1611_07618/`

## Formalization Notes

The notes below record mathematical discrepancies and scope/hypothesis adjustments identified in the compiled LaTeX source of Guang-an Zou and Bo Wang, *"On the study of stochastic fractional-order differential equation systems"*, `arXiv:1611.07618v1` (`SFOCS.tex`), together with Lean 4 counterexamples and amended statements inside `namespace Papers.arxiv_1611_07618`.

### 1. Initial-Value Summation Limit in Eq. (2.9), Deterministic Scope of Lemma 2.1, and Grünwald–Letnikov Step Count in Eq. (2.5)

- **Source location**: `arXiv:1611.07618v1`, Section 2, Definition 3 Eq. (2.5) (`SFOCS.tex`, lines 133–134) and Eqs. (2.7), (2.9), Lemma 2.1 (`SFOCS.tex`, lines 148–169).
- **Note**: For non-integer order $n - 1 < \alpha < n$ ($n = [\alpha] + 1$), Eq. (2.9) writes the initial-value polynomial in the Volterra integral representation with upper summation limit $k = [\alpha] - 1$ rather than $k = n - 1 = [\alpha]$. When $\alpha = 1/2 \in (0, 1)$, $[\alpha] = 0$, so the sum up to $[\alpha] - 1$ is empty and drops the initial value $y(0) = y_0$ (which the paper itself restores in Eq. (2.10)). Similarly, Definition 3 Eq. (2.5) prints the upper summation limit in the Grünwald–Letnikov difference quotient as $[(t - \alpha)/h]$ instead of $[t/h]$ (for basepoint $a = 0$, with the right-hand limit $h \to 0^+$). In addition, because white noise $\dot{W}(t) = \mathrm{d}W/\mathrm{d}t$ in Eq. (2.7) is not classically a pointwise function, Lemma 2.1 (`caputo_ivp_iff_volterra_contDiffOn` and `caputo_ivp_iff_volterra_Icc`) formalizes the classical deterministic ($\sigma = 0$, $C^n([0, T])$) Caputo–Volterra equivalence; in the stochastic case ($\sigma \neq 0$), Section 3 works directly with the mild Volterra integral formulation Eq. (2.10) (`IsStochasticFractionalVolterraSolution`).
- **Lean counterexample**: `Papers.arxiv_1611_07618.errata_eq_2_9_floor_sum_counterexample` (`Papers/arxiv_1611_07618/Preliminaries.lean`).
- **Formalized statements**: `Papers.arxiv_1611_07618.grunwaldLetnikovDeriv`, `Papers.arxiv_1611_07618.caputo_ivp_iff_volterra_contDiffOn`, and `Papers.arxiv_1611_07618.caputo_ivp_iff_volterra_Icc` (`Papers/arxiv_1611_07618/Preliminaries.lean`), summing over $0 \le k < n$ (`Finset.range n`).

### 2. Omission of the Osgood Reciprocal Divergence Condition in Lemma 3.2

- **Source location**: `arXiv:1611.07618v1`, Section 3, Lemma 3.2 (`SFOCS.tex`, lines 215–222).
- **Note**: Lemma 3.2 states that if $z : [0, T] \to [0, \infty)$ is continuous with $z(0) = 0$ and satisfies $z(t) \le \gamma \int_0^t K(s, z(s))\,\mathrm{d}s$ where $K(t, u)$ is locally integrable in $t$, continuous non-decreasing in $u$, and $K(t, 0) = 0$, then $z \equiv 0$ on $[0, T]$. Without the Osgood condition $\int_{0^+} \rho(u)^{-1}\,\mathrm{d}u = \infty$, this fails: for $K(t, u) = \sqrt{\min(\max(u, 0), 1)}$ and $\gamma = 1$, $z(t) = t^2 / 4$ satisfies $z(0) = 0$, $z(t) \le \int_0^t K(s, z(s))\,\mathrm{d}s$ on $[0, 1]$, and $z(1) = 1/4 \neq 0$.
- **Lean counterexample**: `Papers.arxiv_1611_07618.errata_lemma_3_2_non_osgood_counterexample` (`Papers/arxiv_1611_07618/ComparisonLemmas.lean`).
- **Formalized statement**: `Papers.arxiv_1611_07618.eq_zero_of_volterra_osgood_bound` (`Papers/arxiv_1611_07618/ComparisonLemmas.lean`), explicitly assuming `ODE.IsOsgoodModulus ρ`.

### 3. Singular Volterra Kernel Bound in Eq. (3.11), Fractional Order $\alpha > 1/2$, and Osgood Uniqueness for $\alpha \in (1/2, 1)$

- **Source location**: `arXiv:1611.07618v1`, Section 3, Eqs. (3.6), (3.10)–(3.11), and Eqs. (3.16)–(3.20) (`SFOCS.tex`, lines 225–230, 252–265, and 298–329).
- **Note**:
  1. **Fractional-order restriction $\alpha > 1/2$**: Although Eq. (2.10) states $\alpha \in (0, 1)$, the stochastic Itô Volterra integral $\int_0^t (t - s)^{\alpha - 1} \sigma(s, y(s))\,\mathrm{d}W(s)$ requires $(t - s)^{2\alpha - 2}$ to be integrable on $(0, t)$, i.e., $\alpha > 1/2$ (which the paper itself assumes in the proofs of Eqs. (3.10)–(3.11) at `SFOCS.tex`, lines 252 and 260). Accordingly, `picardIter_L2_bounded` (Lemma 3.3), `picardIter_cauchySeq_L2` (Lemma 3.4), `exists_unique_stochastic_fractional_volterra` (Theorem 3.1), and the Section 4 well-posedness results assume `1 / 2 < α` (excluding `0 < α ≤ 1/2`). In addition, the Picard recursion in Eq. (3.6) prints $n \ge 1$ rather than $n \ge 0$, which is repaired to $n \ge 0$ in `picardIter`.
  2. **Eq. (3.11) singular kernel factorization**: In Eq. (3.11), Cauchy–Schwarz is applied to the stochastic Itô integral in a way that factors out $t^{2\alpha - 1} / (2\alpha - 1)$ while removing $(t - s)^{2\alpha - 2}$ from the integrand; for $\alpha \in (1/2, 1)$, $(t - s)^{2\alpha - 2}$ blows up as $s \to t^-$, so the inequality does not hold with constant $t^{2\alpha - 1} / (2\alpha - 1)$ (refuted at $\alpha = 3/4$ with $\sigma(s, x) = \max(0, 16s - 15)$).
  3. **Singular Volterra Osgood comparison for $\alpha \in (1/2, 1)$**: In Eqs. (3.16)–(3.20), applying a first-order Osgood comparison lemma directly to $z(t) \le C \int_0^t (t - s)^{2\alpha - 2} \rho(z(s))\,\mathrm{d}s$ fails when $\alpha \in (1/2, 1)$ without higher-order integrability on $\rho$: for $\alpha = 3/4$ (so $2\alpha - 2 = -1/2$), the Lean counterexample `errata_singular_osgood_volterra_counterexample` proves that `logPowModulus 1` ($\theta = 1$, i.e., $\rho(u) = u(-\log u)$ near $0$, which is a valid Osgood modulus) admits the strictly positive solution $z(t) = e^{-4/t}$ on $(0, 1]$ (more generally, moduli $\rho_\theta(u) = u(-\log u)^\theta$ with $\theta > \alpha - 1/2$, such as $\theta = 3/4$, fail the $q(\alpha)$-power Osgood criterion).
- **Lean counterexamples**: `Papers.arxiv_1611_07618.errata_eq_3_11_singular_kernel_counterexample` and `Papers.arxiv_1611_07618.errata_singular_osgood_volterra_counterexample` (`Papers/arxiv_1611_07618/ComparisonLemmas.lean`).
- **Amended theorems**: `Papers.arxiv_1611_07618.singular_volterra_rpow_le` (`Papers/arxiv_1611_07618/ComparisonLemmas.lean`), `Papers.arxiv_1611_07618.IsAdmissibleVolterraModulus`, `Papers.arxiv_1611_07618.isAdmissibleVolterraModulus_of_logPowModulus`, and `Papers.arxiv_1611_07618.volterra_osgood_comparison_zero` (`Papers/arxiv_1611_07618/PicardOperators.lean`), using $L^{q(\alpha)}$ Hölder bounds with $q(\alpha) = 2 / (2\alpha - 1)$ and requiring the $q(\alpha)$-power Osgood condition $\theta \cdot q(\alpha) \le 1$ when $\alpha \in (1/2, 1)$.

### 4. Sign in Interior Fractional Adams Corrector Weight in Eq. (4.3)

- **Source location**: `arXiv:1611.07618v1`, Section 4, Eq. (4.3) (`SFOCS.tex`, line 353).
- **Note**: The interior trapezoidal quadrature weight $a_{j, n+1}$ for $1 \le j \le n$ is printed as $(n - j + 2)^{\alpha + 1} - (n - j)^{\alpha + 1} - 2(n - j + 1)^{\alpha + 1}$ with a minus sign before $(n - j)^{\alpha + 1}$; the exact integral of piecewise linear hat basis functions against $(t_{n+1} - s)^{\alpha - 1}$ has $+(n - j)^{\alpha + 1}$, which is required for the corrector weights to satisfy the exact quadrature consistency identity $1 + \sum_{j=0}^{n} a_{j, n+1} = (\alpha + 1)(n + 1)^\alpha$ on constant functions (yielding $\frac{h^\alpha}{\Gamma(\alpha + 2)}\bigl(1 + \sum_{j=0}^{n} a_{j, n+1}\bigr) = \frac{((n + 1)h)^\alpha}{\Gamma(\alpha + 1)}$ in Eq. (4.2)).
- **Lean counterexample**: `Papers.arxiv_1611_07618.errata_eq_4_3_adams_weight_counterexample` (`Papers/arxiv_1611_07618/WellPosedness.lean`).
- **Amended definition and theorems**: `Papers.arxiv_1611_07618.adamsCorrectorWeight`, `Papers.arxiv_1611_07618.one_add_sum_adamsCorrectorWeight`, and `Papers.arxiv_1611_07618.adamsCorrectorStep_const_zero_noise` (`Papers/arxiv_1611_07618/ChaoticModels.lean`).

### 5. Global Growth/Lipschitz Conditions, Noise Scaling, Matrix Entry, and Scalar Noise Driver in Sections 4.1–4.2

- **Source location**: `arXiv:1611.07618v1`, Sections 4.1–4.2, Eqs. (4.5)–(4.10) (`SFOCS.tex`, lines 371–429 and 458–517).
- **Discrepancies and modeling notes**:
  1. **Unbounded quadratic drift and noise on $\mathbb{R}^3$**: The un-clamped Newton–Leipnik and Lorenz systems have quadratic nonlinearities ($+10 y z$, $5 x z$, $-5 x y$ in Eq. (4.5) and $-x z$, $x y$, $\mu x^2$, $\mu y^2$, $\mu z^2$ in Eq. (4.8)), so $\|f(x)\|^2 + \|\sigma(x)\|^2$ grows quartically ($\sim R^4$) rather than quadratically ($\sim R^2$) as $\|x\| = R \to \infty$, violating global hypotheses `(A1)` and `(A2)` on all of $\mathbb{R}^3$.
  2. **Noise intensity scaling in Eqs. (4.7) and (4.10)**: When bounding $\|\sigma(x) - \sigma(y)\|^2$, the scalar noise coefficient $\mu$ is factored outside the squared norm as $3\mu$ rather than quadratically in $\mu^2$ (for $\mu = 2$, $\mu^2 = 4 > 2 = \mu$).
  3. **Matrix entry in Eq. (4.6)**: Entry $(3, 1)$ of the Newton–Leipnik matrix $B$ in Eq. (4.6) (`SFOCS.tex`, line 399) is printed as $5$ rather than $-5$ to match the third component $\rho z - 5 x y$ in Eq. (4.5) (`SFOCS.tex`, line 374).
  4. **Common scalar Brownian motion driver**: While Eqs. (4.5)–(4.6) and (4.8)–(4.9) write a three-component noise vector $\dot{W}(t) = (\dot{w}_1, \dot{w}_2, \dot{w}_3)^T$, Section 3 establishes Theorem 3.1 for a scalar Brownian motion `W` (`IsNormalScalarBrownian`), and accordingly `newtonLeipnik_ballClamped_wellPosed` and `lorenz_ballClamped_wellPosed` instantiate Theorem 3.1 with a single common scalar Brownian motion $W$ driving all three coordinates ($w_1 = w_2 = w_3 = W$).
- **Lean counterexample**: `Papers.arxiv_1611_07618.errata_section_4_unbounded_quadratic_counterexample` (`Papers/arxiv_1611_07618/ChaoticModels.lean`).
- **Amended definitions and theorems**: `Papers.arxiv_1611_07618.newtonLeipnikDrift_eq_matrix_mulVec`, `Papers.arxiv_1611_07618.newtonLeipnikDiffConst`, `Papers.arxiv_1611_07618.lorenzDiffConst`, `Papers.arxiv_1611_07618.newtonLeipnik_ballClamped_admissible`, `Papers.arxiv_1611_07618.lorenz_ballClamped_admissible` (`Papers/arxiv_1611_07618/ChaoticModels.lean`), and `Papers.arxiv_1611_07618.newtonLeipnik_ballClamped_wellPosed`, `Papers.arxiv_1611_07618.lorenz_ballClamped_wellPosed` (`Papers/arxiv_1611_07618/WellPosedness.lean`), establishing global `(A1)`–`(A2)` admissibility and global well-posedness for the radius-$R$ ball-clamped systems via `ProbabilityTheory.clampBall` for every radius $R > 0$.

## Source & Attribution

- **Title**: *On the study of stochastic fractional-order differential equation systems*
- **Author(s)**: Guang-an Zou, Bo Wang
- **Copyright**: Copyright © 2016 Guang-an Zou, Bo Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1611.07618 (`arXiv:1611.07618v1`); arXiv math.NA (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This Lean 4 formalization covers the analytical definitions, lemmas, propositions, and theorems in Sections 2–4 of `arXiv:1611.07618v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Preliminaries and Volterra Integral Equivalence)**:
  - The bi-infinite sequence Hilbert space $\ell^2(\mathbb{Z})$ modeled on `lp (fun _ : ℤ ↦ ℝ) 2`, Hilbert-valued scalar-noise Itô stochastic integration and Itô isometry via cylindrical Hilbert–Schmidt Wiener integrals, Grünwald–Letnikov, Riemann–Liouville, and Caputo fractional derivatives, and Lemma 2.1 equivalence between the deterministic Caputo initial value problem and the weakly singular Volterra integral equation.
- **Section 3 (Existence and Uniqueness under Non-Lipschitz Osgood Conditions)**:
  - Carathéodory regularity, mean-square growth `(A1)` and difference `(A2)` predicates, Jensen transfer for concave Osgood moduli, and clamped logarithmic-power moduli $\rho_\theta(u) = u (-\log u)^\theta$ (`Remark 3.1`).
  - Global solvability of the comparison Volterra integral equation (`Lemma 3.1`), the Osgood Volterra comparison zero lemma (`Lemma 3.2`), uniform second-moment boundedness of Picard approximations (`Lemma 3.3`), uniform $L^2(\Omega, H)$ Cauchy convergence of Picard approximations (`Lemma 3.4`), and global existence and pathwise uniqueness of $L^2$-continuous strongly progressive mild Volterra solutions for order $\alpha > 1/2$ (`Theorem 3.1`), including instantiation on infinite-dimensional $\ell^2(\mathbb{Z})$ with non-Lipschitz logarithmic-power moduli.
- **Section 4 (Modified Fractional Adams Predictor–Corrector Scheme and Chaotic Systems)**:
  - Predictor–corrector weights and time-stepping formulas (`Eqs. (4.1)–(4.4)`), matrix representations, and global existence and uniqueness on `EuclideanSpace ℝ (Fin 3)` for the radius-$R$ ball-clamped stochastic fractional-order Newton–Leipnik (`Section 4.1`) and Lorenz (`Section 4.2`) systems driven by a common scalar Brownian motion $W$.
  - Numerical trajectory simulations and phase portraits (Figs. 1–4) in Section 4 are out of scope.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_1611_07618/Preliminaries.lean` | Section 2, Lemma 2.1 | `ell2Z`, `IsNormalScalarBrownian`, `exists_hilbert_itoIntegral_and_isometry`, `grunwaldLetnikovDeriv`, `caputo_ivp_iff_volterra_contDiffOn`, `errata_eq_2_9_floor_sum_counterexample` |
| `Papers/arxiv_1611_07618/ComparisonModuli.lean` | Section 3, `(A1)`–`(A2)`, Remark 3.1 | `IsScalarCaratheodoryPairOn`, `IsScalarMomentGrowthBoundOn`, `IsScalarMomentDiffBoundOn`, `isScalarMomentDiffBoundOn_mul_of_concaveOn_osgood`, `logPowModulus`, `isOsgoodModulus_logPowModulus` |
| `Papers/arxiv_1611_07618/ComparisonLemmas.lean` | Section 3, Lemmas 3.1–3.2, Eq. (3.11) | `exists_global_comparison_solution`, `eq_zero_of_volterra_osgood_bound`, `singular_volterra_rpow_le`, `errata_lemma_3_2_non_osgood_counterexample`, `errata_eq_3_11_singular_kernel_counterexample`, `errata_singular_osgood_volterra_counterexample` |
| `Papers/arxiv_1611_07618/ChaoticModels.lean` | Section 4, Sections 4.1–4.2 | `adamsPredictorStep`, `adamsCorrectorStep`, `one_add_sum_adamsCorrectorWeight`, `newtonLeipnik_ballClamped_admissible`, `lorenz_ballClamped_admissible`, `errata_section_4_unbounded_quadratic_counterexample` |
| `Papers/arxiv_1611_07618/VolterraOperators.lean` | Section 2–3 | `IsL2ProgressiveOn`, `limProcess`, `limProcess_tendsto_L2`, `volterraKernel`, `tendsto_kernel_diff_sq_integral`, `driftVolterra` |
| `Papers/arxiv_1611_07618/ExistenceUniqueness.lean` | Section 3 | `wienerIntegral_sub_isometry`, `caratheodory_comp_moment_props`, `driftVolterra_props`, `exists_noiseVolterra_props` |
| `Papers/arxiv_1611_07618/PicardOperators.lean` | Section 3, Eqs. (3.16)–(3.20) | `driftVolterra_sub_norm_sq_le`, `noiseVolterra_sub_norm_sq_le`, `IsAdmissibleVolterraModulus`, `volterra_osgood_comparison_zero` |
| `Papers/arxiv_1611_07618/PicardIteration.lean` | Section 3, Lemma 3.3 | `IsStochasticFractionalVolterraSolution`, `picardIter`, `picardIter_L2_bounded`, `picardIter_l2_equicontinuous` |
| `Papers/arxiv_1611_07618/WellPosedness.lean` | Section 3, Lemma 3.4, Theorem 3.1 & Section 4 | `picardIter_cauchySeq_L2`, `exists_unique_stochastic_fractional_volterra`, `exists_unique_nonlipschitz_ell2Z`, `newtonLeipnik_ballClamped_wellPosed`, `lorenz_ballClamped_wellPosed` |
