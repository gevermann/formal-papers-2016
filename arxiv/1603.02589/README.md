# Formalization of `arXiv:1603.02589v1`: *Applications of Information Theory: Statistics and Statistical Mechanics*

## Formalization Notes

The notes below record minor typographical discrepancies, clarified hypotheses, and notation conventions observed in the compiled source (`Information_Theory_20151115-copy.tex`, `arXiv:1603.02589v1`) during formalization in Lean 4. All theorem, lemma, corollary, and equation numbers follow the compiled LaTeX counters (where `lemma` and `cor` share the `theorem` counter).

### 1. Type II Error Distribution Subscript in Equation (1)

- **Source location**: `Information_Theory_20151115-copy.tex`, Section *Hypothesis Testing*, Eq. (1) (line 80).
- **Source statement**: Writes $\beta = P(g(x) = 1 \mid H_2 \text{ true}) = P_1^n(A)$.
- **Formalization note**: Under $H_2 : Q = P_2$, the probability of accepting $H_1$ (region $A$) is $P_2^n(A)$ rather than $P_1^n(A)$, as written in Eq. (2) (line 92, $\beta_n = P_2^n(A_n)$). `Papers.arxiv_1603_02589.errata_eq1_typeII_ne_P1` constructs an explicit acceptance region $A$ with $P_1^{n+1}(A) \ne P_2^{n+1}(A)$ whenever $P_1 \ne P_2$, and `Papers.arxiv_1603_02589.typeIIError` uses $P_2$.

### 2. Omitted Type I Error Constraint in Equation (3)

- **Source location**: `Information_Theory_20151115-copy.tex`, Section *Hypothesis Testing / Stein's Lemma*, Theorem 1, Eq. (3) (line 97).
- **Source statement**: Defines $\beta_n^\epsilon = \min_{A_n \subseteq X^n} \beta_n$ without writing the Type I error constraint $\alpha_n = P_1^n(A_n^c) \le \epsilon$ beneath the minimum.
- **Formalization note**: Without the constraint $\alpha_n \le \epsilon$, choosing $A_n = \emptyset$ yields $\beta_{n+1}(\emptyset) = P_2^{n+1}(\emptyset) = 0$ for every $n$, so $\inf_{A \subseteq \alpha^{n+1}} \beta_{n+1}(A) = 0$ and mathematically $\frac{1}{n+1}\log \inf_A \beta_{n+1}(A) = -\infty \ne -D(P_1 \Vert P_2)$ whenever $D(P_1 \Vert P_2) < \infty$. Under Lean's totalized real logarithm (`Real.log 0 = 0`), the real-valued expression evaluates to `((n + 1 : ℝ))⁻¹ * Real.log 0 = 0 ≠ -(TauCeti.Probability.sanovRate P₂ P₁).toReal` whenever $P_1 \ne P_2$ and $D(P_1 \Vert P_2) < \infty$ (proved in `Papers.arxiv_1603_02589.errata_eq3_unconstrained_minTypeII_eq_zero`). The intended level constraint $\alpha_n \le \epsilon$ is stated in the surrounding text (line 110: *"setting $\alpha \leq \epsilon$ achieved $\beta_n = 2^{-nD}$"*; line 394: *"such that $A_n < \epsilon$"*, an informal shorthand in the proof text for $\alpha_n < \epsilon$). `Papers.arxiv_1603_02589.minTypeIIError` includes the constraint `typeIError n P₁ A ≤ ε`.

### 3. Chernoff Bound Minimization Placement, Priors, and Support Conditions in Theorem 2 (Equations (6) and (8))

- **Source location**: `Information_Theory_20151115-copy.tex`, Section *Hypothesis Testing / Chernoff Bound*, Theorem 2, Eqs. (6)–(8) (lines 116–128).
- **Source statement**: Eq. (6) writes $D^* = \lim_{n \to \infty} \min_{A_n \subseteq \mathcal{H}^n} -\frac{1}{n} \log P_\epsilon^n = D(P_{\lambda^*} \Vert P_1) = D(P_{\lambda^*} \Vert P_2)$ without specifying positivity of the priors $\pi_1, \pi_2$ or distinctness and full support of $P_1, P_2$ for Eq. (8)'s equality $D(P_{\lambda^*} \Vert P_1) = D(P_{\lambda^*} \Vert P_2)$.
- **Formalization note**: Since $t \mapsto -\frac{1}{n}\log t$ is decreasing, minimizing the Bayesian error probability $P_\epsilon^n(A_n)$ places the minimum inside the logarithm as $-\frac{1}{n}\log \min_{A_n \subseteq \alpha^n} P_\epsilon^n(A_n)$ (equivalently $\max_{A_n} \bigl(-\frac{1}{n}\log P_\epsilon^n(A_n)\bigr)$). In addition, `Papers.arxiv_1603_02589.chernoff_bound_tendsto` assumes positive priors $\pi_1, \pi_2 > 0$ (generalizing $\pi_1 + \pi_2 = 1$ while avoiding the degenerate zero-prior case where $P_\epsilon^n = 0$ identically), and both `Papers.arxiv_1603_02589.exists_chernoff_saddle` and `Papers.arxiv_1603_02589.chernoff_bound_tendsto` assume distinct strictly positive distributions ($P_1 \ne P_2$ and $P_i(\{a\}) > 0$ for all $a \in \alpha$) so that an interior saddle-point parameter $\lambda^* \in (0, 1)$ satisfying Eq. (8)'s equality $D(P_{\lambda^*} \Vert P_1) = D(P_{\lambda^*} \Vert P_2) = D^*(P_1, P_2)$ exists (for example, when $P_1 = \delta_{\mathrm{true}}$ and $P_2 = \mathrm{Bernoulli}(1/2)$ on `Bool`, $P_\lambda = P_1$ for every $\lambda \in (0, 1)$, so $D(P_\lambda \Vert P_1) = 0 \ne \log 2 = D(P_\lambda \Vert P_2)$).

### 4. Complementary Error Function (`erfc` vs. `erf`) in Equation (24)

- **Source location**: `Information_Theory_20151115-copy.tex`, Section *Simulation: Asymptotic Hypothesis Testing / Example: Binary Detection*, Eq. (24) (line 248).
- **Source statement**: Writes $Q(x) = \frac{1}{\sqrt{2\pi}} \int_x^\infty \exp(-t^2 / 2)\,dt = \frac{1}{2} \mathrm{erf}(x / \sqrt{2})$.
- **Formalization note**: The upper tail integral equals $\frac{1}{2} \mathrm{erfc}(x / \sqrt{2}) = \frac{1}{2}(1 - \mathrm{erf}(x / \sqrt{2}))$ rather than $\frac{1}{2}\mathrm{erf}(x / \sqrt{2})$; `Papers.arxiv_1603_02589.errata_eq24_gaussianQ_ne_half_erf` verifies at $x = 0$ that $Q(0) = \frac{1}{2} \ne 0 = \frac{1}{2}\mathrm{erf}(0 / \sqrt{2})$. `Papers.arxiv_1603_02589.gaussianQ_eq_erfc_half` formalizes the identity using `TauCeti.Real.erfc` via `ProbabilityTheory.gaussianQ_eq_erfc_div_two`.

### 5. Dangling `erf` Token and Sign Domain in Equation (26)

- **Source location**: `Information_Theory_20151115-copy.tex`, Section *Simulation: Asymptotic Hypothesis Testing / Example: Binary Detection*, Eq. (26) (line 257).
- **Source statement**: Prints $Q(x) \le \exp(-x^2 / 2)\mathrm{erf}$.
- **Formalization note**: The trailing `\text{erf}` token is a typesetting artifact, and the Chernoff upper bound $Q(x) \le \exp(-x^2 / 2)$ holds for $x \ge 0$; `Papers.arxiv_1603_02589.errata_eq26_not_gaussianQ_le_exp_of_neg` proves that at $x = -2$, $Q(-2) > \frac{1}{2} > e^{-2} = \exp(-(-2)^2 / 2)$. `Papers.arxiv_1603_02589.gaussianQ_le_exp_neg_half_sq` states the bound for `0 ≤ x`.

### 6. Type-Class Distribution Subscript in Lemma 5, Equation (36)

- **Source location**: `Information_Theory_20151115-copy.tex`, Section *Large Deviation Theory*, Lemma 5, Eq. (36) (lines 333–338).
- **Source statement**: Writes $\binom{n + |A| - 1}{|A| - 1}^{-1} 2^{-n D(Q \Vert P)} \le P(\mathcal{T}_p^n) \le 2^{-n D(Q \Vert P)}$.
- **Formalization note**: The middle term $P(\mathcal{T}_p^n)$ refers to the $n$-fold product probability $P^n(\mathcal{T}_Q^n)$ of the type class of the $n$-type $Q$, as shown in the proof on lines 342–350. `Papers.arxiv_1603_02589.pi_typeClass_choose_bounds` states the inequality for `Measure.pi (fun _ ↦ (P : Measure α)) (TauCeti.Probability.typeClass n Q)`.

### 7. Logarithm Base Convention

- **Source location**: `Information_Theory_20151115-copy.tex`, throughout (Eqs. (4), (6), (9), (11), (13)–(14), (16), (18)–(20), (22), (24), (26)–(27), (31)–(32), and (35)–(41)).
- **Formalization note**: Sections *Physical Chemistry* and *Binary Detection* use natural base $e$ (`exp`, `log`), whereas Section *Large Deviation Theory* writes $2^{nH}$ and $2^{-nD}$ alongside $\log$. To interoperate directly with Mathlib's `InformationTheory.klDiv` and `TauCeti.Probability.sanovRate`, all entropies, relative entropies, and error exponents are formalized uniformly in natural units (`Real.log` and `Real.exp`).

## Source & Attribution

- **Title**: *Applications of Information Theory: Statistics and Statistical Mechanics*
- **Author(s)**: Khizar Qureshi
- **Copyright**: Copyright © 2016 Khizar Qureshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1603.02589 (`arXiv:1603.02589v1`); arXiv math.ST (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and corollaries of Khizar Qureshi's *Applications of Information Theory: Statistics and Statistical Mechanics* (`arXiv:1603.02589v1`, compiled source `Information_Theory_20151115-copy.tex`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

### Module Structure

1. **[`MethodOfTypes.lean`](Papers/arxiv_1603_02589/MethodOfTypes.lean)** — *Appendix: The Method of Types and Large Deviation Theory* (Eqs. (28)–(41)):
   - Bridges empirical distributions and type classes (Eq. (28)) to `TauCeti.Probability.empiricalMeasureOfFintype`, `TauCeti.Probability.empiricalTypes`, `TauCeti.Probability.typeClass`, `TauCeti.Probability.finiteShannonEntropy`, and `TauCeti.Probability.sanovRate`.
   - **`ncard_empiricalTypes_eq_choose`** (Lemma 3, Eq. (29)): exact stars-and-bars count $|\mathcal{P}_{n+1}(\alpha)| = \binom{(n + 1) + |\alpha| - 1}{|\alpha| - 1}$ on a nonempty finite alphabet $\alpha$.
   - **`typeClass_ncard_bounds`** (Lemma 4, Eq. (31)): combinatorial type-class size bounds $\binom{(n + 1) + |\alpha| - 1}{|\alpha| - 1}^{-1} \exp((n + 1) H(P)) \le |T_{n+1}(P)| \le \exp((n + 1) H(P))$.
   - **`pi_singleton_ratio_eq_exp_neg_sanovRate` & `pi_typeClass_choose_bounds`** (Lemma 5, Eq. (36)): exact singleton likelihood ratio $P^{n+1}(\{x\}) / Q^{n+1}(\{x\}) = \exp(-(n + 1) D(Q \Vert P))$ on $T_{n+1}(Q)$ and sharp two-sided type-class probability bounds under $P^{n+1}$.
   - **`prob_sanovRate_ge_le`** (Corollary 6, Eq. (38)): non-asymptotic empirical divergence tail bound $P^{\otimes(n+1)}(D(\hat{P}_{n+1} \Vert P) \ge \delta) \le \binom{(n + 1) + |\alpha| - 1}{|\alpha| - 1} \exp(-(n + 1)\delta)$.
   - **`sanov_theorem_of_closure_interior`** (Theorem 7, Sanov's Theorem, Eq. (40)): large deviation limit $-\frac{1}{n + 1} \log P^{\otimes(n+1)}(\hat{P}_{n+1} \in \Pi) \to \inf_{Q \in \Pi} D(Q \Vert P)$ whenever $\overline{\Pi} = \overline{\operatorname{int}(\Pi)}$ and $P$ is strictly positive on $\alpha$.

2. **[`HypothesisTesting.lean`](Papers/arxiv_1603_02589/HypothesisTesting.lean)** — *Hypothesis Testing: Stein's Lemma and Chernoff Bound* (Eqs. (1)–(8), proofs Eqs. (42)–(51)):
   - **`typeIError`, `typeIIError`, `minTypeIIError`** (Eqs. (1)–(3)): Type I error $\alpha_{n+1}(A) = P_1^{\otimes(n+1)}(A^c)$, Type II error $\beta_{n+1}(A) = P_2^{\otimes(n+1)}(A)$, and level-$\epsilon$ minimax Type II error $\beta_{n+1}^\epsilon$.
   - **`steins_lemma_tendsto` & `steins_lemma_double_limit`** (Theorem 1, Stein's Lemma, Eq. (4)): proves $\lim_{n \to \infty} \frac{1}{n + 1} \log \beta_{n+1}^\epsilon = -D(P_1 \Vert P_2)$ for every $\epsilon \in (0, 1)$ (in particular $0 < \epsilon < 1/2$), and hence $\lim_{\epsilon \to 0^+} \lim_{n \to \infty} \frac{1}{n + 1} \log \beta_{n+1}^\epsilon = -D(P_1 \Vert P_2)$.
   - **`bayesianError`, `minBayesianError`, `tiltedMix`, `chernoffInfo`, `exists_chernoff_saddle`, `chernoff_bound_tendsto`** (Theorem 2, Chernoff Bound, Eqs. (5)–(8)): proves existence of the Chernoff saddle-point parameter $\lambda^* \in (0, 1)$ with $D(P_{\lambda^*} \Vert P_1) = D(P_{\lambda^*} \Vert P_2) = D^*(P_1, P_2)$ and establishes the exact Bayesian error exponent $\lim_{n \to \infty} \left(-\frac{1}{n + 1} \log \min_{A \subseteq \alpha^{n+1}} P_e^{n+1}(A)\right) = D^*(P_1, P_2)$.

3. **[`BoltzmannDistribution.lean`](Papers/arxiv_1603_02589/BoltzmannDistribution.lean)** — *Physical Chemistry: The Boltzmann Distribution* (Eqs. (9)–(22)):
   - **`hartleyEntropy` & `microstateMultiplicity`** (Eqs. (9), (12)): Hartley/Boltzmann logarithmic uncertainty $U(W) = \log W$ and multinomial microstate multiplicity $W(c) = N! / \prod_j c_j!$.
   - **`stirling_log_multiplicity_identity` & `tendsto_inv_mul_log_microstateMultiplicity`** (Eqs. (13)–(14)): exact Stirling algebraic identity $N \log N - \sum_j c_j \log c_j = N H(P)$ and rigorous convergence $\frac{1}{N_k} \log W(c^{(k)}) \to H(P)$ via Stirling's formula.
   - **`boltzmannPartition`, `boltzmannProb`, `inverseTemp`, `boltzmannProbTemp`, `boltzmann_lagrange_stationarity`, `boltzmann_gibbs_variational_le`, `boltzmann_maximizes_entropy_of_meanEnergy`, `boltzmann_maximizes_entropy_eq_iff`** (Key Result, Eqs. (15)–(22)): derives the canonical Boltzmann distribution $P_\beta^*(j) = \exp(-\beta \epsilon_j) / \sum_k \exp(-\beta \epsilon_k)$ ($\beta = (k_B T)^{-1}$, Eq. (21)) and proves that it uniquely maximizes Shannon entropy among all distributions with fixed expected energy.
   - **`tendsto_boltzmannProbTemp_atTop` & `tendsto_entropy_boltzmannProbTemp_atTop`**: proves convergence to the uniform distribution and maximum entropy $\log |\alpha|$ as temperature $T \to \infty$.

4. **[`BinaryGaussianDetection.lean`](Papers/arxiv_1603_02589/BinaryGaussianDetection.lean)** — *Simulation: Asymptotic Hypothesis Testing (Example: Binary Detection)* (Eqs. (23)–(27)):
   - **`gaussianQ_eq_erfc_half` & `gaussianQ_le_exp_neg_half_sq`** (Eqs. (24), (26)): complementary error-function identity $Q(x) = \frac{1}{2} \operatorname{erfc}(x / \sqrt{2})$ and Chernoff upper bound $Q(x) \le \exp(-x^2 / 2)$ for $x \ge 0$.
   - **`sum_iid_std_normal_hasLaw` & `binaryGaussianBayesError_eq_gaussianQ`** (Eqs. (23), (25)): derives the sufficient-statistic distribution $\mathcal{N}(0, N)$ for $N$-dimensional AWGN detection between $s_1 = (m, \dots, m)$ and $s_2 = (0, \dots, 0)$ and proves $P_e(N, m) = Q(\sqrt{N}\, m / 2)$.
   - **`binaryGaussianBayesError_le_chernoff` & `tendsto_binaryGaussianBayesError_exponent`** (Eq. (27)): proves the Chernoff upper bound $P_e(N, m) \le \exp(-m^2 N / 8)$ and the exact asymptotic Gaussian Chernoff exponent $-\frac{1}{N} \log P_e(N, m) \to m^2 / 8$ as $N \to \infty$.
   - **`binaryGaussianBayesError_one`, `binaryGaussianBayesError_four`, `binaryGaussianBayesError_four_lt_one`, `binaryGaussianBayesError_strictAnti_m`**: concrete evaluations and strict monotonicity for $N \in \{1, 4\}$ and $m \in \{1, 2, 3, 4, 5, 6\}$.
