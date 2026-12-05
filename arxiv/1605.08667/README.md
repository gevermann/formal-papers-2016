# Formalization of `arXiv:1605.08667v1` in Lean 4

Lean 4 formalization of Daniel Kucharczyk, Agnieszka Wyłomańska, and Radosław Zimroz, *"Structural
break detection method based on the Adaptive Regression Splines technique"* (`arXiv:1605.08667v1`,
`kucharczyk_wylomanska_zimroz.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Structural break detection method based on the Adaptive Regression Splines technique*
- **Author(s)**: Daniel Kucharczyk, Agnieszka Wyłomańska, Radosław Zimroz
- **Copyright**: Copyright © 2016 Daniel Kucharczyk, Agnieszka Wyłomańska, Radosław Zimroz
  (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/1605.08667> (`arXiv:1605.08667v1`, submitted 2016-05-27;
  arXiv `math.ST`, `stat.TH`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical models, diagnostic statistics, piecewise-linear spline
equivalences, change-point identifiability criteria, nonparametric dispersion hypothesis tests,
asymptotic distribution results, and benchmark distributional configurations in Sections 1–3 of
`arXiv:1605.08667v1`:

1. **Two-Regime Scale-Break Model and Median-Deviation Process (`RegimeModel.lean`)**: formalizes
   the single-change-point time-series model $X_i = T$ ($i \le l$) and $X_i = Y$ ($i > l$),
   homogeneous null samples, scale-parameter distribution families $F(x; s, \theta) =
   F(x / s; 1, \theta)$, the cumulative absolute deviation process $V_j = \sum_{i=1}^j |X_i -
   \tilde{X}|$ about the sample median and its population-centered counterpart $V_j^{(0)}$, exact
   broken-line expectation identities, and $L^1$ integrability across heavy-tailed Lévy
   $\alpha$-stable regimes ($\alpha \in (1, 2)$) whose second moments diverge.
2. **Adaptive Regression Splines and Change-Point Identifiability (`MarsSpline.lean`)**: formalizes
   the reflected hockey-stick basis $(x - j)_+$ and $(j - x)_+$, the single-knot linear spline
   model and its equivalence with continuous two-piece affine regressions, the multivariate MARS
   basis dictionary $\mathcal{C}$, additive basis-product expansions, stepwise
   orthogonal-projection residual sums of squares, generalized cross-validation ($\mathrm{GCV}$),
   and unique integer knot identifiability for $\mathbb{E}[V_j^{(0)}]$.
3. **Cumulative Second-Moment Baseline and Quantile Variance Test (`QuantileVariance.lean`)**:
   formalizes the Gajda–Sikora–Wyłomańska empirical second-moment process $C_j = \sum_{i=1}^j
   X_i^2$, its broken-line expectation under finite second moments versus non-integrability for
   Lévy $\alpha$-stable regimes ($\alpha \in (1, 2)$), the two-segment ordinary least-squares
   break-point estimator, and the squared-observation quantile band $[q_{\alpha/2},
   q_{1 - \alpha/2}]$ with exact $\mathrm{Binomial}(n - l, 1 - \alpha)$ null law.
4. **End-to-End Scale-Break Test and Section 3 Benchmarks (`ScaleBreakTest.lean`)**: connects the
   two-regime sample model with the reusable two-sample linear rank and Ansari–Bradley dispersion
   theory (`PaperLib.Statistics.Nonparametric.LinearRank.*` and
   `PaperLib.Statistics.Nonparametric.AnsariBradley.*`), establishing exact null moments,
   nonzero-scale invariance, null asymptotic standard normality $\mathcal{N}(0, 1)$, Pólya
   uniform CDF convergence, asymptotic Type I error calibration as $l \to \infty$ and $n - l \to
   \infty$, unified scale-break synthesis, and verification on the Section 3 Gaussian and
   permuted Lévy $\alpha$-stable benchmark configurations.
5. **Statement Discrepancies and Counterexamples (`Errata.lean`, `## Formalization Notes`)**:
   formalizes five statement discrepancies in the printed preprint together with
   standing-assumption counterexamples on Gaussian and Lévy $\alpha$-stable product probability
   spaces (`n = 1800`, `l = 800`, $\alpha = 0.05$).

Empirical Monte Carlo simulation tables (Section 3, Tables 1–2) and mineral-crusher vibration
time-series measurements (Section 4, Tables 3–4, analyzing an external vibration dataset not
included in the arXiv source archive) are empirical numerical experiments rather than mathematical
theorems; the underlying distributional models and test procedures are formalized in
`ScaleBreakTest.lean` and `Errata.lean`.

## Formalization Notes

The notes below record five mathematical statement discrepancies (and two convention
clarifications) identified during the Lean 4 formalization of `arXiv:1605.08667v1`
(`kucharczyk_wylomanska_zimroz.tex`), together with their standing-assumption counterexamples in
`Papers/arxiv_1605_08667/Errata.lean` and their amended theorems under standard Lean axioms.

---

### Summary Table

| # | Source location (`kucharczyk_wylomanska_zimroz.tex`) | Discrepancy summary | Counterexample in `Errata.lean` | Amended formulation |
|---|---|---|---|---|
| 1 | Section 2.1, Eqs. (3)–(4) (lines 248–260) | Pre-knot and post-knot affine branches transposed in piecewise expansion Eq. (4) of Eq. (3) | `integral_cumAbsDevCenter_gaussian_1800_800_ne_printedBrokenLineMars` | `marsKnotModel_of_le`, `marsKnotModel_of_ge`, `IsTwoRegimeSample.integral_cumAbsDevCenter_eq_marsKnotModel`, `marsKnotMinRSS_eq_zero_iff` |
| 2a | Section 2.1, Eq. (8) (lines 274–281) | Sample sizes $(m, n)$ swapped in numerator centering constant $\mu_{\mathrm{AB}}(n, m)$ for first-sample rank sum $W$ | `printedAnsariBradleyZStat_gaussian_null_800_1000`, `not_tendstoInDistribution_printedAnsariBradleyZStat_gaussian` | `ansariBradleyZStat`, `integral_ansariBradleyZStat_of_iIndepFun_noAtoms`, `tendstoInDistribution_ansariBradleyZStat_of_iIndepFun_noAtoms`, `tendstoInDistribution_twoRegimeAnsariBradleyZStat` |
| 2b | Section 2.1, line 282 | Standard normal limit stated as $m \to \infty$ without requiring $n \to \infty$ | `not_tendstoInDistribution_ansariBradleyZStat_odd_one_gaussian` | `tendstoInDistribution_ansariBradleyZStat_of_iIndepFun_noAtoms`, `tendstoInDistribution_twoRegimeAnsariBradleyZStat` (requiring $m_k \to \infty$ and $n_k \to \infty$) |
| 2c | Section 2.1, line 283 | Lower-tail $p$-value $\Phi(W^*)$ exceeds $1/2$ under scale increases $\sigma_T < \sigma_Y$ ($W^* > 0$) | `ansariBradleyLeftPValue_vs_twoSided_gaussian_8_2`, `measureReal_ansariBradleyLeftPValue_le_lt_one_half_of_large_scale` | `ansariBradleyTwoSidedPValue`, `tendsto_measureReal_ansariBradleyTwoSidedPValue_le_of_iIndepFun_noAtoms`, `tendsto_measureReal_twoRegimeAnsariBradleyTwoSidedPValue_le` |
| 3 | Section 2.2, Eq. (15) & line 342 (lines 332–342) | Post-break expectation omits pre-break intercept $l(\sigma_T^2 - \sigma_Y^2)$; line 342 claims similar behaviour of $E(C_j)$ under infinite second moments | `integral_cumSqStat_gaussian_1800_800_ne_printed`, `not_integrable_cumSqStat_stable_1800_800` | `IsTwoRegimeSample.integral_cumSqStat_of_break_le`, `IsTwoRegimeSample.integral_cumSqStat_eq_hockeyStick`, `IsTwoRegimeSample.integrable_cumAbsDevMedian_and_not_integrable_cumSqStat_stableMeasure` |
| 4 | Section 2.2, Eq. (16) (lines 344–346) | Prefix and suffix residual sums of squares subtracted rather than summed | `printedGswDiffRSS_mono`, `printedGswDiffRSS_expectedCumSqVec_1800_800` | `gswTotalRSS`, `gswTotalRSS_expectedCumSqVec_eq_zero_iff` |
| 5 | Section 2.2, Eqs. (17)–(18) (lines 348–359) | Upper threshold written $1 - q_{\alpha/2}$ instead of upper quantile $q_{1 - \alpha/2}$ of $X_i^2$; exact unconditional binomial null law holds for population quantiles | `measureReal_printedGswBand_gaussian_1800_800_lt_one_half`, `not_hasLaw_printedGswQuantileStat_binomial_1800_800` | `sqUpperQuantile`, `measureReal_sq_mem_Icc_sqLowerQuantile_sqUpperQuantile`, `IsHomogeneousSample.hasLaw_gswQuantileStat`, `IsTwoRegimeSample.hasLaw_gswQuantileStat_of_forall_cdf_eq` |

---

### Detailed Analysis

#### 1. Transposed Piecewise-Affine Spline Branches (Section 2.1, Eqs. (3)–(4), lines 248–260)

##### Source location and printed text

In Section 2.1, Eq. (3) (lines 248–250) writes the single-knot regression spline model

$$V_j = \beta_0 + \beta_1 \max(0, j - l) + \beta_2 \max(0, l - j),$$

and Eq. (4) (lines 252–260) expands it piecewise as

$$V_j = \begin{cases} a_1 + b_1 j, & j \le l, \\ a_2 + b_2 j, & j > l, \end{cases} = \begin{cases} \beta_0 - \beta_1 l + \beta_1 j, & j \le l, \\ \beta_0 + \beta_2 l - \beta_2 j, & j > l. \end{cases}$$

##### Mathematical discrepancy and standing-assumption witness

For $j \le l$, $\max(0, j - l) = 0$ and $\max(0, l - j) = l - j$, so Eq. (3) evaluates to
$(\beta_0 + \beta_2 l) - \beta_2 j$. For $j > l$, $\max(0, j - l) = j - l$ and
$\max(0, l - j) = 0$, so Eq. (3) evaluates to $(\beta_0 - \beta_1 l) + \beta_1 j$.
Equation (4) interchanges the pre-knot and post-knot affine branches, and matching general
piecewise-linear coefficients $(a_1, b_1), (a_2, b_2)$ to $(\beta_0, \beta_1, \beta_2)$ additionally
requires continuity at the knot $a_1 + b_1 l = a_2 + b_2 l$. Subtracting the printed piecewise
function (`Papers.arxiv_1605_08667.printedBrokenLineMars`) from Eq. (3)
(`Papers.arxiv_1605_08667.marsKnotModel`) gives

$$\mathrm{marsKnotModel}(\beta_0, \beta_1, \beta_2, l, x) - \mathrm{printedBrokenLineMars}(\beta_0, \beta_1, \beta_2, l, x) = (\beta_1 + \beta_2)\,|x - l|,$$

so at every $x \ne l$ the two expressions agree if and only if $\beta_1 + \beta_2 = 0$
(`marsKnotModel_eq_printedBrokenLineMars_iff`).

On the Gaussian two-regime benchmark `P := twoRegimeProductLaw 1800 800 (gaussianReal 0 4) (gaussianReal 0 16)`
($n = 1800$, $l = 800$, scale ratio $2$), the true hinge parameters for $\mathbb{E}[V_j^{(0)}]$ are
$\beta_0 = 800\,\mathbb{E}|T|$, $\beta_1 = \mathbb{E}|Y| = \sqrt{32/\pi}$, and
$\beta_2 = -\mathbb{E}|T| = -\sqrt{8/\pi}$, with $\beta_1 + \beta_2 > 0$. Theorem
`integral_cumAbsDevCenter_gaussian_1800_800_ne_printedBrokenLineMars` proves that
$\mathbb{E}[V_j^{(0)}] = \mathrm{marsKnotModel}(\beta_0, \beta_1, \beta_2, 800, j)$ for all
$j \le 1800$, while $\mathbb{E}[V_j^{(0)}] \ne \mathrm{printedBrokenLineMars}(\beta_0, \beta_1, \beta_2, 800, j)$
for every $j < 800$ and every $800 < j \le 1800$.

##### Amended formulation

`marsKnotModel_of_le`, `marsKnotModel_of_ge`, `marsKnotModel_eq_brokenLineEval`,
`IsContinuousAtKnot`, `continuous_brokenLineEval_iff`, `marsKnotParamEquiv`, and
`IsTwoRegimeSample.integral_cumAbsDevCenter_eq_marsKnotModel` in
`Papers/arxiv_1605_08667/MarsSpline.lean` establish the exact branch formulas
$(\beta_0 + \beta_2 l) - \beta_2 j$ for $j \le l$ and $(\beta_0 - \beta_1 l) + \beta_1 j$ for
$j \ge l$ and the knot-continuity bijection, while `marsKnotMinRSS_eq_zero_iff` and
`IsTwoRegimeSample.marsKnotMinRSS_integral_cumAbsDevCenter_eq_zero_iff` prove unique integer knot
identifiability for $2 \le l < n$ when $\beta_1 + \beta_2 \ne 0$.

---

#### 2. Ansari–Bradley Standardization, Single-Sample Limit, and One-Sided $p$-Value (Section 2.1, Eq. (8) & lines 274–283)

##### (2a) Sample-size swap in the numerator of $W^*$

- **Source location and printed text**: Line 274 defines $W$ as the sum of the ranks in Eqs. (6) or
  (7) associated with sample $T$ of size $m$ pooled with sample $Y$ of size $n$ (line 262).
  Equation (8) (lines 275–281) standardizes $W$ as
  $$W^* = \begin{cases} \dfrac{W - \frac{n(n+m+2)}{4}}{\sqrt{\frac{nm(n+m+2)(n+m-2)}{48(n+m-1)}}}, & n + m = 2k, \\[10pt] \dfrac{W - \frac{n(n+m+1)^2}{4(n+m)}}{\sqrt{\frac{nm(n+m+1)(3+(n+m)^2)}{48(n+m)^2}}}, & n + m = 2k + 1, \end{cases} \quad k \in \mathbb{Z}.$$
- **Mathematical discrepancy and standing-assumption witness**: Under an atomless null distribution,
  each observation in the pooled sample of size $N = m + n$ has average folded rank $(N + 2)/4$
  (even $N$) or $(N + 1)^2 / (4N)$ (odd $N$). Summing over $m$ elements of $T$ gives
  $\mathbb{E}[W] = \mu_{\mathrm{AB}}(m, n)$, whereas Eq. (8) subtracts $\mu_{\mathrm{AB}}(n, m)$
  (`printedAnsariBradleyZStat`, `printedAnsariBradleyZStat_of_even`,
  `printedAnsariBradleyZStat_of_odd`). Whenever $m \ne n$, the centering shift is nonzero. On the
  Section 3 null benchmark ($m = 800$, $n = 1000$, common law `gaussianReal 0 4`),
  `printedAnsariBradleyZStat_gaussian_null_800_1000` shows $\mathbb{E}[W] = 360400 \ne 450500 =
  \mu_{\mathrm{AB}}(1000, 800)$, so $\mathbb{E}[W_{\mathrm{printed}}^*] < 0$. Along the proportional
  null sequence $m_k = 2(k+1)$, $n_k = 4(k+1)$ under i.i.d. `gaussianReal 0 4` laws,
  `not_tendstoInDistribution_printedAnsariBradleyZStat_gaussian` proves
  $\mathbb{P}(W_{\mathrm{printed}}^* \le 0) \ge 3/4$ for all $k$, preventing convergence in
  distribution to $\mathcal{N}(0, 1)$.
- **Formalized statement**: `ProbabilityTheory.ansariBradleyZStat` in
  `PaperLib/Statistics/Nonparametric/AnsariBradley/Basic.lean` centers $W$ by
  `ProbabilityTheory.ansariBradleyMean m n`, achieving exact zero mean
  (`ProbabilityTheory.integral_ansariBradleyZStat_of_iIndepFun_noAtoms`), unit variance
  (`ProbabilityTheory.variance_ansariBradleyZStat_of_iIndepFun_noAtoms`), and standard normal
  convergence (`ProbabilityTheory.tendstoInDistribution_ansariBradleyZStat_of_iIndepFun_noAtoms` in
  `PaperLib/Statistics/Nonparametric/AnsariBradley/Asymptotic.lean`, lifted to two-regime samples in
  `Papers.arxiv_1605_08667.tendstoInDistribution_twoRegimeAnsariBradleyZStat`).

##### (2b) Asymptotic normality stated with $m \to \infty$ alone

- **Source location and printed text**: Line 282 states that under $G(u) \equiv H(u)$, as $m \to
  \infty$, the limiting distribution of $W^*$ is $\mathcal{N}(0, 1)$, without requiring $n \to
  \infty$.
- **Mathematical discrepancy and standing-assumption witness**: When $n = 1$ is held fixed and
  $m = 2k - 1 \to \infty$, the single second-sample score $R_{2k}(\pi_z(m))$ is bounded between $1$
  and $k$, which restricts $|W_{2k-1, 1}^*| < \sqrt{3}$ deterministically for every configuration.
  Theorem `not_tendstoInDistribution_ansariBradleyZStat_odd_one_gaussian` instantiates this uniform
  support bound on i.i.d. `gaussianReal 0 4` product spaces and proves that $W_{2k-1, 1}^*$ does
  not converge in distribution to `gaussianReal 0 1` as $k \to \infty$.
- **Formalized statement**: `ProbabilityTheory.tendstoInDistribution_ansariBradleyZStat_of_iIndepFun_noAtoms`
  and `Papers.arxiv_1605_08667.tendstoInDistribution_twoRegimeAnsariBradleyZStat` prove weak
  convergence to `gaussianReal 0 1` under the joint divergence condition $m_k \to \infty$ and
  $n_k \to \infty$.

##### (2c) One-sided normal $p$-value $\Phi(W^*)$ under scale increases

- **Source location and printed text**: Section 2.1 prose (line 262) formulates the two-sided
  scale-shift test of $G(u) \equiv H(u)$ against alternatives $G(u) \equiv F(\theta u)$ for
  $\theta \ne 1$ (restated in line 283 as $\mathcal{H}_1$: at least two regimes with different scale
  parameters), and line 283 defines the test $p$-value as $\Phi(W^*)$, rejecting $\mathcal{H}_0$
  when the $p$-value is $\le \alpha$.
- **Mathematical discrepancy and standing-assumption witness**: Because Eqs. (6)–(7) assign smaller
  scores to extreme outer ranks and larger scores to central ranks, a post-break scale increase
  ($\sigma_T < \sigma_Y$, as in Section 3 where $\sigma_T = 2 < 4 = \sigma_Y$) concentrates sample
  $T$ near the center of the pooled sample, producing $W > \mu_{\mathrm{AB}}(m, n)$ and $W^* > 0$.
  Whenever $W^* > 0$, $\Phi(W^*) > 1/2$ (`one_half_lt_ansariBradleyLeftPValue_of_pos`), so the
  one-sided rule $\Phi(W^*) \le \alpha$ never rejects at any level $\alpha \le 1/2$
  (`not_ansariBradleyLeftPValue_le_of_pos`). On `twoRegimeProductLaw 8 2 (gaussianReal 0 4) (gaussianReal 0 16)`
  at $\alpha = 1/20$, `ansariBradleyLeftPValue_vs_twoSided_gaussian_8_2` exhibits an explicit
  positive-probability open cylinder event on which `ansariBradleyTwoSidedPValue 2 6 ω ≤ 1 / 20`
  rejects $\mathcal{H}_0$ while `ansariBradleyLeftPValue 2 6 ω > 19 / 20`. Moreover,
  `measureReal_ansariBradleyLeftPValue_le_lt_one_half_of_large_scale` proves that for all post-break
  variances $v \ge 6400$ on `twoRegimeProductLaw 8 2 (gaussianReal 0 1) (gaussianReal 0 v)`, the
  one-sided rejection probability remains strictly below $1/2$.
- **Formalized statement**: `ProbabilityTheory.ansariBradleyTwoSidedPValue` (and
  `Papers.arxiv_1605_08667.twoRegimeAnsariBradleyTwoSidedPValue`) defines the symmetric two-sided
  $p$-value $2(1 - \Phi(|W^*|))$, with exact asymptotic size $\alpha$ proved in
  `ProbabilityTheory.tendsto_measureReal_ansariBradleyTwoSidedPValue_le_of_iIndepFun_noAtoms` and
  `Papers.arxiv_1605_08667.tendsto_measureReal_twoRegimeAnsariBradleyTwoSidedPValue_le`.

---

#### 3. Post-Break Second-Moment Intercept and Infinite-Moment Remark (Section 2.2, Eq. (15) & line 342, lines 332–342)

##### Source location and printed text

For $C_j = \sum_{i=1}^j X_i^2$ (Eq. (14), lines 328–330), Eq. (15) (lines 332–341) writes

$$E(C_j) = \begin{cases} j\sigma_T^2, & j \le l, \\ j\sigma_Y^2, & j > l, \end{cases}$$

and line 342 states: *"Similar behaviour of $E(C_j)$ is also observed under the milder assumption
that the corresponding random variables $T$ and $Y$ given in (1) have distributions with infinite
second moments."*

##### Mathematical discrepancy and standing-assumption witness

1. **Missing pre-break intercept**: For $j > l$, the sum $C_j = \sum_{i=1}^l X_i^2 + \sum_{i=l+1}^j X_i^2$
   contains $l$ pre-break squares of mean $\sigma_T^2$ and $j - l$ post-break squares of mean
   $\sigma_Y^2$, so $\mathbb{E}[C_j] = l\sigma_T^2 + (j - l)\sigma_Y^2 = j\sigma_Y^2 + l(\sigma_T^2 - \sigma_Y^2)$.
   When $l > 0$ and $\sigma_T^2 \ne \sigma_Y^2$, this differs from $j\sigma_Y^2$ at every $j > l$.
   On `twoRegimeProductLaw 1800 800 (gaussianReal 0 4) (gaussianReal 0 16)`,
   `integral_cumSqStat_gaussian_1800_800_ne_printed` proves $\mathbb{E}[C_j] = 800 \cdot 4 + (j - 800)\cdot 16 \ne 16 j$
   for every $800 < j \le 1800$.
2. **Non-integrability of $C_j$ under infinite second moments**: While the finite sample sum
   $C_j(\omega) = \sum_{i < j} X_i(\omega)^2$ is measurable on any real sample, its expectation
   $E(C_j)$ does not exist in $L^1$ when the second moment is infinite. On the Section 3 Lévy
   $\alpha$-stable benchmark
   `twoRegimeProductLaw 1800 800 (stableMeasure 1.9 0 2 0) (stableMeasure 1.9 0 4 0)` ($\alpha = 1.9 \in (1, 2)$),
   `not_integrable_cumSqStat_stable_1800_800` proves that `cumSqStat ω j` is not integrable for any
   $1 \le j \le 1800$, whereas the absolute-deviation statistic `cumAbsDevMedian ω j` is integrable
   for every $j$.

##### Amended formulation

`IsTwoRegimeSample.integral_cumSqStat_of_break_le`,
`IsTwoRegimeSample.integral_cumSqStat_of_break_le_eq_add_shift`, and
`IsTwoRegimeSample.integral_cumSqStat_eq_hockeyStick` in
`Papers/arxiv_1605_08667/QuantileVariance.lean` give the continuous broken-line expectation
$l m_T^{(2)} + (j - l) m_Y^{(2)}$ for $j \ge l$, and
`IsTwoRegimeSample.integrable_cumAbsDevMedian_and_not_integrable_cumSqStat_stableMeasure` separates
finite-mean $L^1$ integrability of $V_j$ from $L^1$ non-integrability of $C_j$ across $\alpha \in (1, 2)$.

---

#### 4. Subtracted vs Summed Two-Segment Least-Squares Criterion (Section 2.2, Eq. (16), lines 344–346)

##### Source location and printed text

Equation (16) (lines 344–346) writes the Gajda–Sikora–Wyłomańska break-point estimator as

$$\hat{l} = \arg\min_{1 \le k \le n} \left[ \sum_{j=1}^k \bigl(C_j - y_j^1(k)\bigr)^2 - \sum_{j=k+1}^n \bigl(C_j - y_j^2(k)\bigr)^2 \right],$$

where $y_j^1(k)$ and $y_j^2(k)$ denote the values of the ordinary least-squares linear regression
lines fitted to $\{C_j : j = 1, 2, \dots, k\}$ and $\{C_j : j = k+1, k+2, \dots, n\}$,
respectively (lines 343 and 347).

##### Mathematical discrepancy and standing-assumption witness

Writing `prefixLineMinRSS c k` and `suffixLineMinRSS c k` for the minimized prefix and suffix
residual sums of squares $\min_{a_1, b_1} \sum_{j=1}^k (C_j - (a_1 + b_1 j))^2$ and
$\min_{a_2, b_2} \sum_{j=k+1}^n (C_j - (a_2 + b_2 j))^2$, $k \mapsto \mathrm{prefixLineMinRSS}(c, k)$
is nondecreasing while $k \mapsto \mathrm{suffixLineMinRSS}(c, k)$ is nonincreasing. Consequently,
the printed difference `printedGswDiffRSS c k = prefixLineMinRSS c k - suffixLineMinRSS c k` is
globally monotone in $k$ for every trajectory $c$ (`printedGswDiffRSS_mono`), so $k = 1$ always
attains its minimum over $1 \le k \le n$ (`printedGswDiffRSS_one_le`). On the noiseless Gaussian
expectation trajectory `c := expectedCumSqVec 1800 800 4 16`,
`printedGswDiffRSS_expectedCumSqVec_1800_800` proves `printedGswDiffRSS c 1 < printedGswDiffRSS c 800`
(and `< printedGswDiffRSS c 799`), so $k = 800$ does not minimize the printed difference.

##### Amended formulation

`Papers.arxiv_1605_08667.gswTotalRSS` in `Papers/arxiv_1605_08667/QuantileVariance.lean` sums the
two segment residual sums of squares (`prefixLineMinRSS c k + suffixLineMinRSS c k`). Theorem
`gswTotalRSS_expectedCumSqVec_eq_zero_iff` proves that for any two-regime expectation trajectory
with $2 \le l \le n - 2$ and $m_T^{(2)} \ne m_Y^{(2)}$, `gswTotalRSS c k = 0` holds if and only if
$k \in \{l - 1, l\}$ (reflecting the discrete integer-grid ambiguity of a continuous hinge across
$[l - 1, l]$).

---

#### 5. Printed Upper Endpoint $1 - q_{\alpha/2}$ vs Upper Quantile $q_{1 - \alpha/2}$ and Population Quantile Scope (Section 2.2, Eqs. (17)–(18), lines 348–359)

##### Source location and printed text

Line 348 splits $X_1, \dots, X_n$ into $W_1 = [X_1^2, \dots, X_l^2]$ and
$W_2 = [X_{l+1}^2, \dots, X_n^2]$ and introduces quantiles $q_{\alpha/2}$ and $q_{1 - \alpha/2}$
from the distribution of squared observations in $W_1$, while Eq. (17) (lines 349–351) writes

$$P\bigl(q_{\alpha / 2} \leqslant X_i^2 \leqslant 1 - q_{\alpha / 2}\bigr) = 1 - \alpha, \qquad i = 1, 2, \dots, l,$$

and Eq. (18) (lines 355–359) states that under $\mathcal{H}_0$ the quantiles can be determined from
the empirical cumulative distribution function and that

$$B = \#\bigl\{q_{\alpha / 2} \leqslant W_2 \leqslant 1 - q_{\alpha / 2}\bigr\}$$

has a binomial distribution with parameters $n - l$ and $p = 1 - \alpha$.

##### Mathematical discrepancy, population-quantile clarification, and witness

1. **Upper endpoint typo ($1 - q_{\alpha/2}$ vs. $q_{1 - \alpha/2}$)**: In Eqs. (17)–(18), the
   probability level $1 - \alpha/2 \in (0, 1)$ is placed outside the quantile symbol as
   $1 - q_{\alpha/2}$ rather than inside the subscript as the $(1 - \alpha/2)$-quantile
   $q_{1 - \alpha/2}$ of $X_i^2$. Since $X_i^2 \ge 0$, its lower quantile satisfies $q_{\alpha/2} \ge 0$
   (`sqLowerQuantile_nonneg`), so $1 - q_{\alpha/2} \le 1$; hence $X_i^2 \le 1 - q_{\alpha/2}$ forces
   $|X_i| \le 1$ regardless of the scale of $T$ and $Y$.

   On the Section 3 Table 1 null benchmark `P := twoRegimeProductLaw 1800 800 (gaussianReal 0 4) (gaussianReal 0 4)`
   at $\alpha = 1/20$:
   - `measureReal_printedGswBand_gaussian_1800_800_lt_one_half` proves that for every $i \in \mathrm{Fin}\,1800$,
     $\mathbb{P}(q_{0.025} \le X_i^2 \le 1 - q_{0.025}) \le \mathbb{P}(|X_i| \le 1) \le 2 / \sqrt{8\pi} < 1/2 \ne 19/20$.
   - `not_hasLaw_printedGswQuantileStat_binomial_1800_800` proves that the printed post-break count
     `printedGswQuantileStat 800 _ (gaussianReal 0 4) (1 / 20)` does not have law
     `ProbabilityTheory.binomial 1000 (19 / 20)`.
2. **Population vs. empirical quantiles for Eq. (18)**: Line 355 notes that under $\mathcal{H}_0$
   the quantiles can be estimated from the empirical cumulative distribution function of $W_1$. The
   exact unconditional $\mathrm{Binomial}(n - l, 1 - \alpha)$ law requires the **population**
   quantiles $q_{\alpha/2}$ and $q_{1 - \alpha/2}$ of the common atomless marginal law $\mu$
   (plugging in data-dependent empirical quantiles from $W_1$ introduces dependence through $W_1$
   and yields a binomial distribution only conditionally given $W_1$, with random success
   probability rather than deterministic parameter $1 - \alpha$).

##### Amended formulation

`sqUpperQuantile μ α` in `Papers/arxiv_1605_08667/QuantileVariance.lean` models the population upper
quantile $q_{1 - \alpha/2}$ via `MeasureTheory.Measure.quantile` as `(sqLaw μ).quantile (1 - α / 2)`.
For any atomless probability law `μ` and `α ∈ (0, 1)`,
`measureReal_sq_mem_Icc_sqLowerQuantile_sqUpperQuantile` proves exact single-observation coverage
$1 - \alpha$, `IsTwoRegimeSample.hasLaw_gswQuantileStat` gives the general two-regime binomial law
of `gswQuantileStat`, and `IsHomogeneousSample.hasLaw_gswQuantileStat` together with
`IsTwoRegimeSample.hasLaw_gswQuantileStat_of_forall_cdf_eq` prove that the repaired count
`gswQuantileStat` follows the exact unconditional $\mathrm{Binomial}(n - l, 1 - \alpha)$ null law.

---

### Formalization Notes on Conventions

1. **Gaussian parameterization in Section 3**: Section 3 (line 383) writes $\mathcal{N}(0, 2)$ and
   $\mathcal{N}(0, 4)$ for the pre-break and post-break Gaussian regimes in the second simulation
   scenario. In Mathlib, `ProbabilityTheory.gaussianReal μ v` is parameterized by mean `μ : ℝ` and
   variance `v : ℝ≥0`. Interpreting the second argument in Section 3 as standard deviation
   $\sigma \in \{2, 4\}$ corresponds to `gaussianReal 0 4` and `gaussianReal 0 16`
   (`scaleLaw 2 (gaussianReal 0 4) = gaussianReal 0 16`); all general theorems in
   `RegimeModel.lean`, `MarsSpline.lean`, and `QuantileVariance.lean` are parameterized over
   arbitrary variance `v : ℝ≥0` and arbitrary atomless probability measures, and the coverage bound
   in Discrepancy 5 already applies at `v = 4` (as well as any larger variance).
2. **Sample indexing**: The source paper indexes observations $1$-based as $X_1, \dots, X_n$ with
   break index $l \in \{1, \dots, n\}$ ($T = (X_1, \dots, X_l)$, $Y = (X_{l+1}, \dots, X_n)$). The
   Lean formalization indexes samples $0$-based on `Fin n` (`i.val < l` for the pre-break regime of
   cardinality $l$, `l ≤ i.val` for the post-break regime of cardinality $n - l$), with cumulative
   sums `cumAbsDevMedian`, `cumAbsDevCenter`, and `cumSqStat` indexed over $j \in \{0, \dots, n\}$
   (`cumSqVec` restricting to the $n$ nonempty prefixes $j = 1, \dots, n$).

## Module Map

### Paper Modules (`Papers.arxiv_1605_08667`)

- `Papers/arxiv_1605_08667/RegimeModel.lean`: single-change-point two-regime time-series model,
  homogeneous null model, scale-parameter families, cumulative absolute deviation process $V_j$,
  and Gaussian / Lévy $\alpha$-stable bridges.
- `Papers/arxiv_1605_08667/MarsSpline.lean`: univariate reflected hockey-stick basis, single-knot
  spline continuity equivalence, multivariate MARS dictionary, stepwise least-squares RSS, GCV,
  and unique change-point knot identifiability.
- `Papers/arxiv_1605_08667/QuantileVariance.lean`: cumulative empirical second-moment process
  $C_j$, heavy-tailed $L^1$ contrast with $V_j$, two-segment OLS break-point criterion, and
  squared-observation quantile band binomial null law.
- `Papers/arxiv_1605_08667/ScaleBreakTest.lean`: two-regime Ansari–Bradley dispersion statistics,
  exact null moments, scale invariance, asymptotic normality and Type I error calibration,
  unified synthesis, and Section 3 benchmark models.
- `Papers/arxiv_1605_08667/Errata.lean`: printed-vs-amended formula comparisons and
  standing-assumption counterexamples documented in `## Formalization Notes`.

### Supporting Reusable Library Modules (`PaperLib.Statistics.Nonparametric`)

- `PaperLib/Statistics/Nonparametric/LinearRank/Basic.lean`: 0-based tuple rank permutations,
  subset and two-sample linear rank statistics, exact finite-population null moments, and uniform
  rank laws under exchangeability and independent atomless marginals.
- `PaperLib/Statistics/Nonparametric/LinearRank/Projection.lean`: continuum score profile
  moments, Riemann-sum variance scaling, uniform cube rank-to-coordinate $L^2$ bounds, and
  Hájek's $L^2$ projection remainder bounds.
- `PaperLib/Statistics/Nonparametric/LinearRank/HajekCLT.lean`: Hájek's projection central
  limit theorem, Pólya uniform CDF convergence, and the Wilcoxon rank-sum witness.
- `PaperLib/Statistics/Nonparametric/AnsariBradley/Basic.lean`: folded Ansari–Bradley
  dispersion scores, continuum tent profile, closed-form even/odd parity moments, nonzero-scale
  invariance, finite-sample witnesses, and fixed-$n$ $\sqrt{3}$ non-Gaussianity sharpness.
- `PaperLib/Statistics/Nonparametric/AnsariBradley/Asymptotic.lean`: continuum tent moments,
  null asymptotic standard normality, uniform CDF convergence, and asymptotic Type I error
  calibration for lower-tail, upper-tail, and two-sided $p$-values.
