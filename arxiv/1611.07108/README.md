# On the Existence of Pareto Solutions for Polynomial Vector Optimization Problems (`arXiv:1611.07108`)

Lean 4 formalization under standard Lean axioms of Do Sang Kim, Tien-Son Pham, and Nguyen Van
Tuyen, *"On the existence of Pareto solutions for polynomial vector optimization problems"*,
`arXiv:1611.07108` (`https://arxiv.org/abs/1611.07108`, DOI: `10.1007/s10107-018-1271-7`).

## Scope

- **Carriers**: Formulated on canonical upstream carriers across `Mathlib`, `TauCeti`, and
  `PaperLib`, including `EuclideanSpace ℝ (Fin n)`, `MvPolynomial (Fin n) ℝ`, `gradient`,
  `ProperCone.nonnegOrthant`, `TauCeti.IsRegularValue`, `TauCeti.IsSemialgebraic`,
  `TauCeti.semialgebraicDim`, `Real.semialgebraicOMinimalStructure`, `Real.IsPuiseuxAtZero`,
  `Multiobjective.IsEfficient`, `Multiobjective.IsWeaklyEfficient`,
  `MvPolynomial.newtonPolytope`, and `_root_.IsProperMap`.
- **Formalization notes**: Two statement discrepancies in the source paper — the omitted nonemptiness condition
  $\bar t \in f(\mathbb{R}^n)$ in the final Frank–Wolfe type corollary for $m \ge 2$, and the quadrant
  condition $t_1 \ge 0 \vee t_2 \ge 0$ for unbounded sections in Example 4.3 — are documented with
  verified counterexamples and amended statements in `## Formalization Notes`. (In addition,
  Example 4.1 contains a minor typographical repetition of $(-1, 1)$ in the four-point zero set
  $M^{-1}(0) = \{(\pm 1, \pm 1)\}$, and in the unconstrained linear corollary on $\mathbb{R}^n$,
  row linear independence of $a_1, \ldots, a_m$ for $m \ge 1$ makes $f$ surjective so no bounded
  section exists, making the verbatim implication vacuously true while the natural unconstrained
  variant without linear independence is also proved in `ParetoExistence.lean`.)

## Module Map

All modules live under `namespace Papers.arxiv_1611_07108`.

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1611_07108/Preliminaries.lean` | Section 2 | Semi-algebraic sets/maps on $\mathbb{R}^n$, Tarski–Seidenberg theorem, Remark 2.1, Proposition 2.1 (dimension), Curve Selection at infinity (Lemma 2.1), Growth Dichotomy (Lemma 2.2), Monotonicity (Lemma 2.3) |
| `Papers/arxiv_1611_07108/ParetoValues.lean` | Subsection 3.1 | Pareto & weak Pareto values/solutions (Definition 3.1), Remark 3.1(i)–(iii), Example 3.1(i)–(ii) (including the Fernando–Gamboa–Ueno open-quadrant polynomial map), Remark 3.2 (semi-algebraicity and finite connected components without continuity) |
| `Papers/arxiv_1611_07108/TangencyVariety.lean` | Subsection 3.2 (Part 1) | Regular/critical values, tangency variety $\Gamma(f)$ and $T_\infty(f)$ (Definition 3.2), sphere-sublevel Fritz–John multipliers, Lemma 3.1 ($\Gamma(f)$ is unbounded, nonempty, semi-algebraic) |
| `Papers/arxiv_1611_07108/ParetoTangency.lean` | Subsection 3.2 (Part 2) | Proposition 3.1 ($T_\infty(f)$ is closed, semi-algebraic, $\dim T_\infty(f) \le m - 1$) and Theorem 3.1 ($\mathrm{val}(\mathrm{VP}) \subseteq \mathrm{val}^w(\mathrm{VP}) \subseteq K_0(f) \cup T_\infty(f)$, $\dim \mathrm{val}^w(\mathrm{VP}) \le m - 1$) |
| `Papers/arxiv_1611_07108/PalaisSmaleProperness.lean` | Subsection 3.3 | Rabier function $\nu_f(x)$, extended-sublevel sets $\widetilde{K}_{\infty, \le \bar t}(f)$, $K_{\infty, \le \bar t}(f)$, $T_{\infty, \le \bar t}(f)$, Proposition 3.2, Remark 3.5(ii), bounded sections (Definition 3.3, Remark 3.6, Example 3.2), sublevel/global properness (Definition 3.4, Remark 3.7), Theorem 3.2 |
| `Papers/arxiv_1611_07108/PaunescuZaharia.lean` | Subsection 3.3 (Remarks 3.5(i) & 3.7) | Equivalence bridge to Mathlib `_root_.IsProperMap`, and the Păunescu–Zaharia family $f_{d,q}$ proving $T_\infty(f_{d,q}) = \emptyset$ and $K_\infty(f_{d,q}) = \emptyset \iff d \le q$ |
| `Papers/arxiv_1611_07108/NewtonKhovanskii.lean` | Section 4 (Defs) | Newton polyhedra at infinity, convenience, Minkowski-sum face decomposition (Đinh–Hà–Phạm 2012, Lemma 2.1), Newton boundaries, Khovanskii non-degeneracy at infinity |
| `Papers/arxiv_1611_07108/KhovanskiiPalaisSmale.lean` | Section 4 (Pillar) | Proof of Đinh–Hà–Phạm (2014, Theorem 3.2): convenient Khovanskii non-degenerate polynomial maps satisfy $\widetilde{K}_\infty(f) = \emptyset$ |
| `Papers/arxiv_1611_07108/ParetoExistence.lean` | Section 4 | Theorem 4.1, Corollary 4.1, Remark 4.1 (boundedness, quasiboundedness, `(RSPS)`), Corollary 4.2 (affine vector optimization), Corollary 4.3 (Frank–Wolfe type theorem, scalar case, counterexample, and non-degenerate witness) |
| `Papers/arxiv_1611_07108/MotzkinExamples.lean` | Section 4 (Examples) | Example 4.1 (Motzkin polynomial topology and $1 \in T_\infty(M)$), Example 4.2, and Example 4.3 |

## Formalization Notes

Source: Do Sang Kim, Tien-Son Pham, and Nguyen Van Tuyen, *"On the existence of Pareto solutions
for polynomial vector optimization problems"*, `arXiv:1611.07108`
(`MAPR-D-17-00181_R2.tex`, DOI: `10.1007/s10107-018-1271-7`).

### 1. Empty-Section Hypothesis in the Frank–Wolfe Type Corollary (`MAPR-D-17-00181_R2.tex`, lines 742–747)

- **Source statement**: The final corollary of Section 4 (labeled *"Corollary (Frank–Wolfe type
  theorem)"*, lines 742–744) states:
  > *Let $f \colon \mathbb{R}^n \to \mathbb{R}^m$ be a polynomial map. Suppose that $f$ is
  > convenient and Khovanskii non-degenerate at infinity. If $f(\mathbb{R}^n)$ has a bounded
  > section, then $\mathrm{sol}(\mathrm{VP})$ is nonempty.*

  Its three-line proof (lines 745–747) deduces $\widetilde{K}_\infty(f) = \emptyset$ from
  Đinh–Hà–Phạm (2014, Theorem 3.2) and applies Theorem 4.1 directly.

- **Statement discrepancy for $m \ge 2$**: By Definition 3.3 (lines 498–501), for any
  $\bar t \in \mathbb{R}^m$, the section $[f(\mathbb{R}^n)]_{\bar t} = f(\mathbb{R}^n) \cap
  (\bar t - \mathbb{R}^m_+)$ is bounded whenever $[f(\mathbb{R}^n)]_{\bar t} \subseteq a +
  \mathbb{R}^m_+$ for some $a \in \mathbb{R}^m$. Theorem 4.1 (lines 601–612) explicitly requires
  $\bar t \in f(\mathbb{R}^n)$, ensuring $[f(\mathbb{R}^n)]_{\bar t} \neq \emptyset$. When $m = 1$,
  an empty section $[f(\mathbb{R}^n)]_{\bar t} = \emptyset$ implies $f(x) > \bar t$ for all
  $x \in \mathbb{R}^n$, so $[f(\mathbb{R}^n)]_{f(0)}$ is a nonempty bounded section and the
  corollary holds as written (`Papers.arxiv_1611_07108.corollary_4_3_dim_one`). When $m \ge 2$,
  however, an empty section $[f(\mathbb{R}^n)]_{\bar t} = \emptyset$ is vacuously bounded if a
  single coordinate of $f$ is bounded from below, while another coordinate can decrease to $-\infty$
  along fibers of the first coordinate so that no Pareto solution exists.

- **Counterexample (`Papers.arxiv_1611_07108.frankWolfeCounterexampleSys`,
  `Papers.arxiv_1611_07108.corollary_4_3_empty_section_counterexample`)**: Take $n = 2$, $m = 2$,
  and $f \colon \mathbb{R}^2 \to \mathbb{R}^2$ given by
  $$f(x_1, x_2) = \bigl((x_1 - x_2)^2,\; x_1 + 2 x_2\bigr).$$
  Both components are convenient polynomials
  (`Papers.arxiv_1611_07108.isConvenientSystem_frankWolfeCounterexampleSys`), the system is
  Khovanskii non-degenerate at infinity
  (`Papers.arxiv_1611_07108.isKhovanskiiNondegenerateInf_frankWolfeCounterexampleSys`), and at
  $\bar t = (-1, 0) \in \mathbb{R}^2$ the section $[f(\mathbb{R}^2)]_{(-1, 0)}$ is empty (since
  $(x_1 - x_2)^2 \ge 0 > -1$) and hence bounded
  (`Papers.arxiv_1611_07108.isBoundedSection_frankWolfeCounterexampleSys`), yet
  $f(\mathbb{R}^2) = [0, \infty) \times \mathbb{R}$ has $\mathrm{val}(\mathrm{VP}) = \emptyset$ and
  $\mathrm{sol}(\mathrm{VP}) = \emptyset$.

- **Amended statement (`Papers.arxiv_1611_07108.corollary_4_3_of_mem_range`,
  `Papers.arxiv_1611_07108.corollary_4_3_of_nonempty_section`)**: Requiring a bounded section at
  some $\bar t \in f(\mathbb{R}^n)$ (equivalently, a nonempty bounded section of $f(\mathbb{R}^n)$,
  matching Theorem 4.1) yields $\mathrm{sol}(\mathrm{VP}) \neq \emptyset$ for all $m \ge 1$.

### 2. Characterization of Unbounded Sections in Example 4.3 (`MAPR-D-17-00181_R2.tex`, lines 686–695)

- **Source statement**: For the polynomial map $f \colon \mathbb{R}^3 \to \mathbb{R}^3$,
  $f(x_1, x_2, x_3) = (x_1, x_2, M(x_1, x_2) + x_3^2)$ where
  $M(x_1, x_2) = x_1^2 x_2^4 + x_1^4 x_2^2 - 3 x_1^2 x_2^2 + 1$ is the Motzkin polynomial, line 692
  states that *"$[f(\mathbb{R}^3)]_t$ is unbounded for all $t = (t_1, t_2, t_3) \in \mathbb{R}^3$
  with $t_3 \ge 1$"*.

- **Statement discrepancy when $t_1 < 0$ and $t_2 < 0$**: Any $y = f(x) \in [f(\mathbb{R}^3)]_t$
  satisfies $x_1 = y_1 \le t_1$, $x_2 = y_2 \le t_2$, and $M(x_1, x_2) \le y_3 \le t_3$. The
  unbounded branches of $\{M \le t_3\}$ ($t_3 \ge 1$) approach the coordinate axes $\{x_1 = 0\} \cup
  \{x_2 = 0\}$. When $t_1 < 0$ and $t_2 < 0$, both $x_1 \le t_1 < 0$ and $x_2 \le t_2 < 0$ are
  bounded away from $0$, so $x_1^2 \ge t_1^2 > 0$ and $x_2^2 \ge t_2^2 > 0$, which forces
  $t_1^2 t_2^2 (x_1^2 + x_2^2 - 3) \le x_1^2 x_2^2 (x_1^2 + x_2^2 - 3) = M(x_1, x_2) - 1 \le
  t_3 - 1$ and bounds $x_1$, $x_2$, and $y_3 \ge 0$ from below.

- **Counterexample and sharp characterization
  (`Papers.arxiv_1611_07108.example43_bounded_section_ge_one_counterexample`,
  `Papers.arxiv_1611_07108.not_isBoundedSection_range_example43Map_iff`)**: At
  $t = (-2, -2, 81) = f(-2, -2, 0) \in f(\mathbb{R}^3)$, we have $t_3 = 81 \ge 1$, yet the
  nonempty section $[f(\mathbb{R}^3)]_t$ is bounded. In general, $[f(\mathbb{R}^3)]_t$ is
  unbounded if and only if $t_3 \ge 1 \wedge (t_1 \ge 0 \vee t_2 \ge 0)$. This does not affect
  the example's main conclusion at $\bar t = (1, 1, 0)$.

## Source & Attribution

- **Title**: *On the existence of Pareto solutions for polynomial vector optimization problems*
- **Author(s)**: Do Sang Kim, Tien-Son Pham, Nguyen Van Tuyen
- **Copyright**: Copyright © 2016 Do Sang Kim, Tien-Son Pham, Nguyen Van Tuyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1611.07108 (`arXiv:1611.07108`); DOI: https://doi.org/10.1007/s10107-018-1271-7; Published (math.OC, DOI 10.1007/s10107-018-1271-7)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
