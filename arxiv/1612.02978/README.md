# Multivariate Compounds with Equal Number of Summands (`arXiv:1612.02978v1`)

## Source & Attribution

- **Title**: *Multivariate compounds with equal number of summands*
- **Author(s)**: Pavlina K. Jordanova
- **Copyright**: Copyright © 2016 Pavlina K. Jordanova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1612.02978 (`arXiv:1612.02978v1`); arXiv math.PR (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers every mathematical definition, theorem, corollary, note, and comparative-statics remark in Pavlina K. Jordanova, *"Multivariate compounds with equal number of summands"* (`arXiv:1612.02978v1`, `Pliska2016.tex`, Sections 1–4); empirical scatter-plot simulations (Figures 1–4) are outside the formalization scope. All theorems, comparative-statics inequalities, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1612_02978`.

The formalization is built directly on canonical probability and statistics carriers:
- `TauCeti.Probability.pgf`, `TauCeti.Probability.convolutionPower`, `TauCeti.Probability.binomial`, `TauCeti.Probability.negativeBinomialMeasure`, `TauCeti.Probability.multinomialMeasure`, and `TauCeti.Probability.negativeMultinomialMeasure`;
- `ProbabilityTheory.variance`, `ProbabilityTheory.covariance`, `ProbabilityTheory.HasLaw`, and `ProbabilityTheory.cond`.

## Module Map

| Source Section (`Pliska2016.tex`) | Lean Module | Contents |
| :--- | :--- | :--- |
| Section 1 (Eq. (1), line 74) | `Papers/arxiv_1612_02978/Defs.lean` | Fisher index (`fisherIndex`), coefficient of variation (`coeffVar`), joint coefficient of variation (`jointCoeffVar`), Pearson correlation (`pearsonCorr`), compound random sum (`equalCompoundSum`), compound mixture measure (`compoundMeasure`), multivariate PGF (`vecPgf`), coordinate specializations (`singleOnes`, `pairOnes`, `diagUpdate`, `embedOnes`), iterated coordinate slice derivatives (`multiSliceDeriv`), and left-derivative of univariate PGF at `1`. |
| Section 1 (Eq. (2)), Section 2 (Theorem 1, Items 3 & 5, Eqs. (11)–(14) & (18), Notes 1–2), Section 4 | `Papers/arxiv_1612_02978/GeneralMoments.lean` | Integrability and $L^2$ preservation, unconditional and count-conditioned Wald expectations, marginal variance and Fisher index additivity, coordinate-to-count covariance and correlation, pairwise coordinate covariance and repaired correlation formulas, monotonicity of `FI(X_{iN})` and `cor(X_{iN}, N)`, and counterexamples for Eq. (18) and Note 2. |
| Section 2 (Theorem 1, Items 1–4 & 6–7, Eqs. (3)–(10), (15)–(17), (19)–(21)) | `Papers/arxiv_1612_02978/GeneralPgf.lean` | Joint PGF composition (Eq. (3)), joint PMF at `0` (Eq. (4)), derivative and convolution-sum joint PMFs (Eqs. (5)–(6)), subset PGF/PMF (Eqs. (7)–(8)), marginal PGF/PMF (Eqs. (9)–(10)), bivariate conditional PMF, PGF, and expectation (Eqs. (15)–(17)), total-sum PGF/PMF (Eqs. (19)–(20)), sum-conditioned PMF and PGF (Eq. (21) and Item 7), and counterexamples for Eq. (15) and Item 7. |
| Section 3.1 (Theorem 2, Items 1–3, 7–8, Eqs. (23)–(25) & Note 3) | `Papers/arxiv_1612_02978/MultinomialPgf.lean` | Joint PGF (Theorem 2, Item 1), joint PMF on multiples of `s` and at `0` (Eq. (23)), subset PGF/PMF and complement-augmented multinomial compound law (Eqs. (24)–(25)), total-sum PGF/PMF, conditional binomial law given total sum, and binomial convolution identity (Note 3). |
| Section 3.1 (Theorem 2, Items 4–5, Eqs. (26)–(28), (32)–(33)) & Section 4 | `Papers/arxiv_1612_02978/MultinomialMoments.lean` | Univariate coordinate PMFs (Eqs. (26)–(27)), mean, variance, Fisher index (Eq. (28)), pairwise covariance and correlation (Eq. (32)), signed repair and subdispersion counterexample for Eq. (33), and monotonicity of `FI(X_{iN})` in `FI(N)` and `s`. |
| Section 3.1 (Theorem 2, Items 5–6, Eqs. (29)–(31), (34)) | `Papers/arxiv_1612_02978/MultinomialConditionals.lean` | Bivariate conditional PMF (Eq. (29)), conditional PGF (Eq. (30)), unconditional conditional integrability (`integrable_cond_equalCompoundSum_multinomial_coord`), conditional expectation (Eq. (31)), and mean square regression (Eq. (34)) under `0 < p_j`. |
| Section 3.2 (Eq. (35); Theorem 3, Items 1–3, 8–9, Eqs. (36)–(39)) | `Papers/arxiv_1612_02978/NegativeMultinomialPgf.lean` | Joint PGF (Eq. (36)), joint PMF at `0` and nonzero vectors (Eq. (37)), subset NMn law (Eq. (35)), subset PGF (Eq. (38)), subset PMF (Eq. (39)), total-sum compound negative binomial law, and conditional binomial law given total sum. |
| Section 3.2 (Theorem 3, Items 4–5, Eqs. (40)–(41)), Note 2 & Section 4 | `Papers/arxiv_1612_02978/NegativeMultinomialMoments.lean` | Coordinate mean, variance, Fisher index (Eq. (40)), pairwise covariance and positive correlation (Eq. (41)), and monotonicity of `FI(X_{iN})` in `FI(N)`, `s`, `p₀` (decreasing), and `p_i`. |
| Section 3.2 (Theorem 3, Items 6–7, Eqs. (42)–(43)) | `Papers/arxiv_1612_02978/NegativeMultinomialConditionals.lean` | Bivariate conditional PMFs (Eq. (42)) for `x_j ≠ 0` and `x_j = 0` (`x_i ≥ 1` and `x_i = 0`), and mean square regression (Eq. (43)). |

## Formalization Notes

All references below are to the compiled LaTeX source `Pliska2016.tex` (`arXiv:1612.02978v1`).

### 1. Differentiation Variable in Conditional PMF Denominator (Section 2, Theorem 1, Item 4, Eq. (15), line 175)

- **Source statement**: Display Eq. (15) writes
  $$P(X_{iN} = x_i \mid X_{jN} = x_j) = \frac{1}{x_i!} \frac{\left.\frac{\partial^{x_i + x_j} G_N(G_Y(\vec{z}_{ij\overline{ij}}))}{\partial z_i^{x_i}\partial z_j^{x_j}}\right|_{(z_i, z_j) = (0, 0)}}{\left.\frac{\partial^{x_j} G_N(G_Y(1, \dots, z_j, \dots, 1))}{\partial z_i^{x_i}}\right|_{z_j = 0}},$$
  differentiating a function of $z_j$ alone with respect to $z_i^{x_i}$ in the denominator.
- **Discrepancy**: For $x_i \ge 1$, differentiating a function independent of $z_i$ with respect to $z_i$ yields $0$, making the literal denominator vanish. The denominator should differentiate with respect to $z_j^{x_j}$ (recovering $x_j! \, P(X_{jN} = x_j)$).
- **Lean counterexample & repair**:
  - Counterexample: `Papers.arxiv_1612_02978.conditionals_printed_denom_counterexample` (`Papers/arxiv_1612_02978/GeneralPgf.lean`), instantiated on `N ~ Bin(2, 1/2)` and i.i.d. `Mn(1; 1/2, 1/2)` summands at `(x_i, x_j) = (1, 1)`.
  - Repaired theorem: `Papers.arxiv_1612_02978.cond_prob_equalCompoundSum_coord` (`Papers/arxiv_1612_02978/GeneralPgf.lean`).

### 2. Summand Index and Sign in Pairwise Coordinate Correlation (Section 2, Theorem 1, Item 5, Eq. (18), lines 190–193)

- **Source statement**: Display Eq. (18) writes
  $$\mathrm{cor}(X_{iN}, X_{jN}) = \frac{E N \, \mathrm{cov}(Y_{i1}, Y_{i2}) + E Y_{i1} E Y_{j1} \, \mathrm{Var}\, N}{\sqrt{[\mathrm{Var}\, N \, (E Y_{i1})^2 + E N \, \mathrm{Var}\, Y_{i1}][\mathrm{Var}\, N \, (E Y_{j1})^2 + E N \, \mathrm{Var}\, Y_{j1}]}} = \frac{[\mathrm{CV}(Y_{i1}, Y_{i2})]^2 + \mathrm{FI}\, N}{\sqrt{[(\mathrm{CV}\, Y_{i1})^2 + \mathrm{FI}\, N][(\mathrm{CV}\, Y_{j1})^2 + \mathrm{FI}\, N]}}.$$
- **Discrepancy**:
  1. Both displays write $(Y_{i1}, Y_{i2})$ (comparing independent first and second summands, whose covariance is $0$) instead of $(Y_{i1}, Y_{j1})$ (distinct coordinates of the same summand vector).
  2. Even after correcting $(Y_{i1}, Y_{i2})$ to $(Y_{i1}, Y_{j1})$, the second display replaces $\frac{\mathrm{cov}(Y_{i1}, Y_{j1})}{E Y_{i1}\, E Y_{j1}}$ by $[\mathrm{CV}(Y_{i1}, Y_{j1})]^2$, which drops the negative sign whenever $\mathrm{cov}(Y_{i1}, Y_{j1}) < 0$ (e.g., for multinomial summands).
- **Lean counterexamples & repairs**:
  - Counterexamples: `Papers.arxiv_1612_02978.corelationX_printed_second_summand_counterexample` and `Papers.arxiv_1612_02978.corelationX_printed_jointCoeffVar_counterexample` (`Papers/arxiv_1612_02978/GeneralMoments.lean`).
  - Repaired theorems: `Papers.arxiv_1612_02978.pearsonCorr_equalCompoundSum_coords` and `Papers.arxiv_1612_02978.pearsonCorr_equalCompoundSum_coords_eq_jointCoeffVar` (`Papers/arxiv_1612_02978/GeneralMoments.lean`).

### 3. Binomial Coefficient Placement in Conditional PGF Given Coordinate Sum (Section 2, Theorem 1, Item 7, lines 215–220)

- **Source statement**: The second display of Item 7 writes
  $$G_{X_{iN}}(z_i \mid X_{1N} + \dots + X_{kN} = s) = \binom{s}{m} \frac{\sum_{m=0}^s z_i^m \left.\frac{\partial^s G_N(G_Y(z, \dots, z_i, \dots, z))}{\partial z^{s-m}\partial z_i^m}\right|_{(z, z_i) = (0, 0)}}{\left.\frac{\partial^s G_N(G_Y(z, \dots, z))}{\partial z^s}\right|_{z = 0}},$$
  placing $\binom{s}{m}$ outside $\sum_{m=0}^s$.
- **Discrepancy**: Placing $\binom{s}{m}$ outside $\sum_{m=0}^s$ leaves $m$ unbound outside the summation and omits the $m$-dependent binomial weight from each summand.
- **Lean counterexample & repair**:
  - Counterexample: `Papers.arxiv_1612_02978.cond_pgf_given_sum_printed_choose_counterexample` (`Papers/arxiv_1612_02978/GeneralPgf.lean`).
  - Repaired theorem: `Papers.arxiv_1612_02978.cond_pgf_equalCompoundSum_given_sum` (`Papers/arxiv_1612_02978/GeneralPgf.lean`).

### 4. Direction of Monotonicity in `FI N` for Coordinate-to-Count Correlation (Section 2, Note 2, line 270)

- **Source statement**: Note 2 states that the strength of linear dependence between $X_{iN}$ and $N$, expressed in Eq. (14) as $\mathrm{cor}(X_{iN}, N) = \sqrt{\frac{\mathrm{FI}\, N}{\mathrm{FI}\, N + (\mathrm{CV}\, Y_{i1})^2}}$, "decreases with the increments of $\mathrm{FI}\, N$ or $\mathrm{CV}\, Y_{i1}$".
- **Discrepancy**: While $\mathrm{cor}(X_{iN}, N)$ strictly decreases as $\mathrm{CV}\, Y_{i1}$ increases (when $\mathrm{FI}\, N > 0$), for $\mathrm{CV}\, Y_{i1} > 0$ the ratio $\frac{\mathrm{FI}\, N}{\mathrm{FI}\, N + (\mathrm{CV}\, Y_{i1})^2}$ strictly *increases* as $\mathrm{FI}\, N$ increases.
- **Lean counterexample & repairs**:
  - Counterexample: `Papers.arxiv_1612_02978.note2_fisherIndex_count_counterexample` (`Papers/arxiv_1612_02978/GeneralMoments.lean`).
  - Repaired theorems: `Papers.arxiv_1612_02978.pearsonCorr_equalCompoundSum_coord_count_lt_of_coeffVar_lt` and `Papers.arxiv_1612_02978.pearsonCorr_equalCompoundSum_coord_count_lt_of_fisherIndex_lt` (`Papers/arxiv_1612_02978/GeneralMoments.lean`).

### 5. Sign Factor in Multinomial Compound Correlation Formula (Section 3.1, Theorem 2, Item 5, Eq. (33), line 373)

- **Source statement**: Display Eq. (33) writes
  $$\mathrm{cor}(X_{iN}, X_{jN}) = \sqrt{\frac{(\mathrm{FI}\, X_{iN} - 1)(\mathrm{FI}\, X_{jN} - 1)}{\mathrm{FI}\, X_{iN} \, \mathrm{FI}\, X_{jN}}}.$$
- **Discrepancy**: By Eq. (28), $\mathrm{FI}\, X_{iN} - 1 = p_i (s\,\mathrm{FI}\, N - 1)$ and $\mathrm{FI}\, X_{jN} - 1 = p_j (s\,\mathrm{FI}\, N - 1)$, so the product under the square root equals $p_i p_j (s\,\mathrm{FI}\, N - 1)^2 \ge 0$. Taking the nonnegative square root loses the sign of $s\,\mathrm{FI}\, N - 1$: the printed equation holds when $s\,\mathrm{FI}\, N \ge 1$, but when $s\,\mathrm{FI}\, N < 1$ (underdispersed $sN$), $\mathrm{cor}(X_{iN}, X_{jN}) < 0$ while the right-hand side is strictly positive.
- **Lean counterexample & repairs**:
  - Counterexample: `Papers.arxiv_1612_02978.correlationCMnFI_subdispersion_counterexample` (`Papers/arxiv_1612_02978/MultinomialMoments.lean`), instantiated on `N ~ Bin(2, 1/2)` and `Mn(1; 1/2, 1/2)` summands (`s * FI N = 1/2 < 1`, giving `cor = -1/3 < 0 < 1/3`).
  - Repaired theorems: `Papers.arxiv_1612_02978.pearsonCorr_equalCompoundSum_multinomial_coords_eq_fisherIndex_of_one_le` (for $1 \le s\,\mathrm{FI}\,N$) and `Papers.arxiv_1612_02978.pearsonCorr_equalCompoundSum_multinomial_coords_eq_sign_fisherIndex` (general signed formula, `Papers/arxiv_1612_02978/MultinomialMoments.lean`).

### 6. Direction of Monotonicity in $p_0$ for Negative Multinomial Fisher Index (Section 3.2, Note 2 & Section 4, lines 694 & 703)

- **Source statement**: The comparative-statics remarks in Section 3.2 (Note 2, line 694) and Section 4 (line 703) list $p_0$ alongside $\mathrm{FI}\, N$, $s$, and $p_i$ as increasing $\mathrm{FI}\, X_{iN}$.
- **Discrepancy**: In Eq. (40), $\mathrm{FI}\, X_{iN} = 1 + \frac{p_i}{p_0}[s\,\mathrm{FI}\, N + 1]$ (line 594), $p_0$ appears in the denominator, so $\mathrm{FI}\, X_{iN}$ strictly *decreases* as $p_0$ increases (equivalently, strictly increases as $p_0$ decreases).
- **Lean repair**:
  - `Papers.arxiv_1612_02978.fisherIndex_equalCompoundSum_negativeMultinomial_coord_lt_of_p0_lt` (`Papers/arxiv_1612_02978/NegativeMultinomialMoments.lean`).

### 7. Minor Typographical Notes in Proofs of Theorem 3 (Statements Exact)

- **Summation variable in proof of Theorem 3, Item 7 (`Pliska2016.tex`, lines 638 & 641)**: Two intermediate sums over $x_i = 1, 2, \dots$ are typeset with summation index $\sum_{x_j = 1}^\infty$; the theorem statement Eq. (43) (line 612) is unaffected and formalized in `Papers.arxiv_1612_02978.cond_integral_equalCompoundSum_negativeMultinomial_coord_eq_ratio`.
- **Exponent in proof of Theorem 3, Item 9 (`Pliska2016.tex`, line 663)**: The final binomial probability display in the proof prints $(1 - \frac{p_i}{1 - p_0})^j$ instead of $(1 - \frac{p_i}{1 - p_0})^{j - m}$; the theorem statement $\mathrm{Bi}(j; \frac{p_i}{1 - p_0})$ (line 615) is exact and formalized in `Papers.arxiv_1612_02978.map_cond_equalCompoundSum_negativeMultinomial_given_sum`.
