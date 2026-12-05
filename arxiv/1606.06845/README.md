# Means Refinements via Convexity (`arXiv:1606.06845v1`)

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Mohammad Sababheh, *Means refinements via convexity* (`arXiv:1606.06845v1`, 2016-06-22, `arxiv.tex`). Each entry cites the exact location in the compiled LaTeX source, summarizes a compiling Lean counterexample satisfying every standing paper assumption, and identifies the sharp amended theorem in `namespace Papers.arxiv_1606_06845`.

---

### 1. Lemma 2.1: Boundary Behavior at $\nu = 1$ under Remark 2.2

- **Source location:** `arxiv.tex` (`arXiv:1606.06845v1`), Subsection 2.1, Lemma 2.1 (lines 126–128) and Remark 2.2 (lines 134–136):
  > If $f \colon [a, b] \to \mathbb{R}$ is convex, then $\Delta_j f(\nu; a, b) \ge 0$ for $j \in \mathbb{N}$ and $0 \le \nu \le 1$.
  >
  > *Remark 2.2:* When $f \colon [a, b] \to \mathbb{R}$, we adopt the convention that $f(x) = 0$ for $x \notin [a, b]$.
- **Statement discrepancy:** At the right endpoint $\nu = 1$ and any $j \ge 1$, $k_j(1) = \lfloor 2^{j-1} \rfloor = 2^{j-1}$, so for $a < b$ the nodes $y_j(1) = a + (1 + 2^{1-j})(b - a)$ and $z_j(1) = a + (1 + 2^{-j})(b - a)$ lie strictly to the right of $b$. Under Remark 2.2's explicit extension $f(x) = 0$ for $x \notin [a, b]$, one obtains $\Delta_j f(1; a, b) = f(b) + 0 - 0 = f(b)$, which is strictly negative whenever $f(b) < 0$. (Because $A_j(1) = 0$ for all $j \ge 1$, Lemma 2.3, Corollary 2.4, and Theorem 2.5 remain valid on the full closed interval $0 \le \nu \le 1$.)
- **Counterexample (`ConvexRefinements.lean`):** `Papers.arxiv_1606_06845.exists_convexOn_Icc_sababhehDelta_one_neg` exhibits a strictly convex function on $[0, 1]$ ($f(x) = x^2 - 2$ on $[0, 1]$, extended by $0$ outside $[0, 1]$) and proves `sababhehDelta f 1 1 0 1 < 0` at $j = 1$ (for this witness, the same evaluation gives $\Delta_j f(1; 0, 1) = f(1) = -1 < 0$ for every $j \ge 1$).
- **Sharp amended statements (`ConvexRefinements.lean`):**
  - `Papers.arxiv_1606_06845.sababhehDelta_nonneg`: proves $0 \le \Delta_j f(\nu; a, b)$ for all $j \ge 1$ and $0 \le \nu < 1$ when $f$ is convex on $[a, b]$.
  - `Papers.arxiv_1606_06845.sababhehDelta_nonneg_of_convexOn_univ`: proves $0 \le \Delta_j f(\nu; a, b)$ for all $j \ge 1$ and all $\nu \in \mathbb{R}$ when $f \colon \mathbb{R} \to \mathbb{R}$ is convex on $\mathbb{R}$.

---

### 2. Theorem 2.7: Right Endpoint $\nu = 1$ under Remark 2.2

- **Source location:** `arxiv.tex` (`arXiv:1606.06845v1`), Subsection 2.1, Theorem 2.7 (lines 222–226):
  > On the other hand, if $\frac{1}{2} \le \nu \le 1$, we have
  > $$f((1 - \nu)a + \nu b) + (1 - A_1(\nu))\Delta_1 f(\nu; a, b) \ge (1 - \nu)f(a) + \nu f(b) + \sum_{j=1}^N A_j(2 - 2\nu)\Delta_j f\left(2 - 2\nu; a, \frac{a+b}{2}\right).$$
- **Statement discrepancy:** Unlike Theorem 2.5, the coefficient $1 - A_1(\nu)$ multiplying $\Delta_1 f(\nu; a, b)$ equals $1$ at $\nu = 1$, while $A_j(0) = 0$ on the right-hand side. Under Remark 2.2 ($f(x) = 0$ for $x \notin [a, b]$), the inequality at $\nu = 1$ reduces to $f(b) + f(b) \ge f(b)$, which fails whenever $f(b) < 0$.
- **Counterexample (`ConvexRefinements.lean`):** `Papers.arxiv_1606_06845.exists_convexOn_Icc_secant_reverse_at_one_false` proves that for a convex function on $[0, 1]$ extended by $0$ outside $[0, 1]$ with $f(1) < 0$, the literal inequality fails at $a = 0, b = 1, \nu = 1$ for every $N \in \mathbb{N}$.
- **Sharp amended statements (`ConvexRefinements.lean`):**
  - `Papers.arxiv_1606_06845.convex_secant_reverse_half_le_lt_one`: proves the literal $\Delta_1 f(\nu; a, b)$ inequality across $\frac{1}{2} \le \nu < 1$.
  - `Papers.arxiv_1606_06845.convex_secant_reverse_half_le_midpoint`: proves the inequality across the full closed interval $\frac{1}{2} \le \nu \le 1$ when $\Delta_1 f(\nu; a, b)$ is written explicitly as the midpoint second difference $f(a) + f(b) - 2 f\bigl(\frac{a+b}{2}\bigr)$.

---

### 3. Corollary 3.6: Typographical Function Choice $x \#_t y$ vs. $x !_t y$

- **Source location:** `arxiv.tex` (`arXiv:1606.06845v1`), Subsection 3.2, Corollary 3.6 (lines 560–572):
  > For $x, y > 0$, let $f(t) = x \#_t y$ and let $N \in \mathbb{N}$. If $0 \le \nu \le \frac{1}{2}$, we have $x !_\nu y + (1 - \nu)(x + y - 2 x ! y) \ge x \nabla_\nu y + \sum_{j=1}^N A_j(1 - 2\nu)\Delta_j f(1 - 2\nu; \frac{1}{2}, 1)$.
- **Statement discrepancy:** Line 560 introduces Corollary 3.6 as applying Theorem 2.7 to the weighted harmonic mean $t \mapsto x !_t y$, whereas line 564 writes `let f(t) = x #_t y` (carried over from Corollary 3.5). Evaluating $\Delta_j f$ on $f(t) = x \#_t y$ makes the $[0, \frac{1}{2}]$ inequality fail at $x = 81, y = 1, \nu = \frac{3}{8}, N = 1$: since $x !_{3/8} y = \frac{81}{31}$, $x ! y = \frac{81}{41}$, $x \nabla_{3/8} y = 51$, and $A_1(\frac{1}{4})\,\Delta_1(t \mapsto x \#_t y)(\frac{1}{4}; \frac{1}{2}, 1) = \frac{1}{4} \cdot 4 = 1$, we obtain $\text{LHS} = \frac{81}{31} + \frac{5}{8}\bigl(82 - \frac{162}{41}\bigr) = \frac{65321}{1271} \approx 51.393 < 52 = \text{RHS}$.
- **Counterexample (`LogConvexAndMeans.lean`):** `Papers.arxiv_1606_06845.exists_reversed_arith_harm_literal_false`.
- **Sharp amended statements (`LogConvexAndMeans.lean`):** `Papers.arxiv_1606_06845.arith_harm_reverse_le_half` and `Papers.arxiv_1606_06845.arith_harm_reverse_half_le` (with $f(t) = x !_t y$).

---

### 4. Corollary 3.7: Typographical Parameter Range and Second-Difference Argument

- **Source location:** `arxiv.tex` (`arXiv:1606.06845v1`), Subsection 3.2, Corollary 3.7, lines 578–587.
- **Statement discrepancy:** Compared against Theorem 2.14 (lines 387 and 397), line 579 writes `If 0 ≤ ν ≤ 1` instead of `If 0 ≤ ν ≤ 1 / 2` for the first inequality, and line 585 writes $\Delta_j f^2(1 - 2\nu; 0, \frac{1}{2})$ instead of $\Delta_j f^2(2 - 2\nu; 0, \frac{1}{2})$ in the second inequality.
- **Counterexamples (`LogConvexAndMeans.lean`):**
  - `Papers.arxiv_1606_06845.exists_young_sq_reverse_first_gt_half_false`: refutes the first inequality on $[0, 1]$ at $x = 1, y = 4, \nu = \frac{3}{4}, N = 1$ (both for $t \mapsto (x \#_t y)^2$ and its $[0, 1]$-indicator extension).
  - `Papers.arxiv_1606_06845.exists_young_sq_reverse_second_literal_false`: provides a counterexample to the literal $1 - 2\nu$ second inequality on $[\frac{1}{2}, 1]$ at $x = 16, y = 1, \nu = \frac{3}{4}, N = 1$ (both with and without $[0, 1]$-indicator extension).
- **Sharp amended statements (`LogConvexAndMeans.lean`):** `Papers.arxiv_1606_06845.young_sq_reverse_le_half` (on $[0, \frac{1}{2}]$) and `Papers.arxiv_1606_06845.young_sq_reverse_half_le` (on $[\frac{1}{2}, 1]$ with $2 - 2\nu$).

---

### 5. Corollary 3.8: Typographical Parameter Range and Second-Difference Argument

- **Source location:** `arxiv.tex` (`arXiv:1606.06845v1`), Subsection 3.2, Corollary 3.8, lines 592–603.
- **Statement discrepancy:** Parallel to Corollary 3.7, line 593 writes `If 0 ≤ ν ≤ 1` instead of `If 0 ≤ ν ≤ 1 / 2`, and line 601 writes $\Delta_j g^2(1 - 2\nu; 0, \frac{1}{2})$ instead of $\Delta_j g^2(2 - 2\nu; 0, \frac{1}{2})$.
- **Counterexamples (`LogConvexAndMeans.lean`):**
  - `Papers.arxiv_1606_06845.exists_arith_harm_sq_reverse_first_gt_half_false`: refutes the first inequality on $[0, 1]$ at $x = 1, y = 4, \nu = \frac{3}{4}, N = 1$ (both with and without $[0, 1]$-indicator extension).
  - `Papers.arxiv_1606_06845.exists_arith_harm_sq_reverse_second_literal_false`: provides a counterexample to the literal $1 - 2\nu$ second inequality on $[\frac{1}{2}, 1]$ at $x = 100, y = 1, \nu = \frac{5}{8}, N = 2$ (both with and without $[0, 1]$-indicator extension).
- **Sharp amended statements (`LogConvexAndMeans.lean`):** `Papers.arxiv_1606_06845.arith_harm_sq_reverse_le_half` and `Papers.arxiv_1606_06845.arith_harm_sq_reverse_half_le`.

---

### 6. Lemma 3.11 and Proposition 3.12: Omitted Vertical-Strip Boundedness

- **Source location:** `arxiv.tex` (`arXiv:1606.06845v1`), Subsection 3.3, Lemma 3.11 (lines 676–678) and Proposition 3.12 (lines 682–686):
  > Let $\mathbb{D} = \{z \in \mathbb{C} : 0 \le \Re z \le 1\}$ and let $\varphi \colon \mathbb{D} \to \mathbb{C}$ be continuous on $\mathbb{D}$ and analytic in the interior of $\mathbb{D}$. Then the function $f \colon [0, 1] \to \mathbb{R}$ defined by $f(x) = \sup_y |\varphi(x + iy)|$ is log-convex.
- **Statement discrepancy:** Hadamard's three-lines lemma requires $\varphi$ to be bounded (or satisfy Phragmén–Lindelöf sub-double-exponential growth) on the closed vertical strip $\mathbb{D}$. Without strip boundedness, the entire function $\varphi(z) = \exp\bigl(\cos(\pi(z - \frac{1}{2}))\bigr)$ satisfies $|\varphi(iy)| = |\varphi(1 + iy)| = 1$ for every $y \in \mathbb{R}$, whereas $|\varphi(\frac{1}{2} + iy)| = \exp(\cosh(\pi y))$ is unbounded above on $\mathbb{R}$ (with $|\varphi(\frac{1}{2})| = e > 1$).
- **Counterexample (`LpAndThreeLines.lean`):** `Papers.arxiv_1606_06845.exists_unbounded_strip_three_lines_counterexample`.
- **Sharp amended statements (`LpAndThreeLines.lean`):** `Papers.arxiv_1606_06845.hadamard_three_lines_logConvexOn`, `Papers.arxiv_1606_06845.hadamard_three_lines_le_of_le_half`, `Papers.arxiv_1606_06845.hadamard_three_lines_ge_of_le_half`, `Papers.arxiv_1606_06845.hadamard_three_lines_le_of_half_le`, and `Papers.arxiv_1606_06845.hadamard_three_lines_ge_of_half_le` (under `BddAbove ((norm ∘ φ) '' HadamardThreeLines.verticalClosedStrip 0 1)`).

---

### 7. Corollary 3.15: Squared Midpoint Coefficient in the Hilbert–Schmidt Heinz Inequality

- **Source location:** `arxiv.tex` (`arXiv:1606.06845v1`), Subsection 3.4, Corollary 3.15, lines 728–734:
  > $\|A^\nu X B^{1-\nu} + A^{1-\nu} X B^\nu\|_2^2 + 2 A_1^2(\nu)\bigl(\|A X + X B\|_2^2 - 2\|A^{1/2} X B^{1/2}\|_2^2\bigr) + \sum_{j=2}^N A_j(\nu)\Delta_j f^2(\nu; 0, 1) \le \|A X + X B\|_2^2$.
- **Statement discrepancy:** For $f(\nu) = \|A^\nu X B^{1-\nu} + A^{1-\nu} X B^\nu\|_2$, the midpoint value is $f(\frac{1}{2}) = 2\|A^{1/2} X B^{1/2}\|_2$, so its square is $f^2(\frac{1}{2}) = 4\|A^{1/2} X B^{1/2}\|_2^2$ and $\Delta_1 f^2(\nu; 0, 1) = f^2(0) + f^2(1) - 2 f^2(\frac{1}{2}) = 2\bigl(\|A X + X B\|_2^2 - 4\|A^{1/2} X B^{1/2}\|_2^2\bigr)$. Writing $-2\|A^{1/2} X B^{1/2}\|_2^2$ instead of $-4\|A^{1/2} X B^{1/2}\|_2^2$ makes the inequality fail even for $A = B = X = I_2$ at $\nu = \frac{1}{2}, N = 2$ ($\text{LHS} = 8 + 2 \cdot \frac{1}{4}(8 - 4) + 0 = 10 > 8 = \text{RHS}$). *(Note: in Theorem 3.13, lines 701 and 706, omitting the factor $2$ before $\||\sqrt{A} X \sqrt{B}\||$ weakens the reversed inequality while leaving it valid; both the literal inequality and the sharp midpoint-doubled inequality are formalized.)*
- **Counterexample (`OperatorInequalities.lean`):** `Papers.arxiv_1606_06845.exists_heinz_frobenius_sq_literal_false`.
- **Sharp amended statement (`OperatorInequalities.lean`):** `Papers.arxiv_1606_06845.heinz_frobenius_sq_refinement` (with $-4\|A^{1/2} X B^{1/2}\|_2^2$).

---

### 8. Proposition 3.18: Parameter Range and $[0, \frac{1}{2}]$ Dyadic Denominator

- **Source location:** `arxiv.tex` (`arXiv:1606.06845v1`), Subsection 3.4, Proposition 3.18, lines 760–773.
- **Statement discrepancy:** Two typographical slips appear when lifting Corollary 3.6 to positive definite matrices $A, B \in \mathbb{M}_n^{++}$:
  1. Line 761 states `If 0 ≤ ν ≤ 1` instead of `If 0 ≤ ν ≤ 1 / 2` for the first reversed inequality.
  2. Line 772 defines the $[0, \frac{1}{2}]$ dyadic weights as $\alpha_j(\nu) = \frac{k_j(2 - 2\nu)}{2^{j-1}}$ and $\beta_j(\nu) = \frac{k_j(2 - 2\nu) + 1}{2^{j-1}}$ instead of $\frac{k_j(2 - 2\nu)}{2^j}$ and $\frac{k_j(2 - 2\nu) + 1}{2^j}$ (omitting the endpoint factor $b = \frac{1}{2}$ from $\Delta_j f(2 - 2\nu; 0, \frac{1}{2})$).
- **Counterexamples (`OperatorInequalities.lean`):**
  - `Papers.arxiv_1606_06845.exists_operator_arith_harm_reverse_first_gt_half_false`: refutes the first inequality on $2 \times 2$ positive definite matrices $A = I_2, B = 3 I_2$ at $\nu = \frac{3}{4} \in [0, 1], N = 1$ (where all harmonic weights $0, \frac{1}{2}, \frac{1}{4}$ lie in $[0, 1]$).
  - `Papers.arxiv_1606_06845.exists_operator_arith_harm_reverse_second_literal_false`: provides a counterexample to the literal $2^{j-1}$ second inequality on $A = I_2, B = 3 I_2$ at $\nu = \frac{3}{4} \in [\frac{1}{2}, 1], N = 1$ (where all literal harmonic weights $0, 1, \frac{1}{2}$ lie in $[0, 1]$).
- **Sharp amended statements (`OperatorInequalities.lean`):** `Papers.arxiv_1606_06845.operator_arith_harm_reverse_le_half` (on $[0, \frac{1}{2}]$) and `Papers.arxiv_1606_06845.operator_arith_harm_reverse_half_le` (on $[\frac{1}{2}, 1]$ with denominator $2^j$).

## Source & Attribution

- **Title:** *Means refinements via convexity*
- **Author:** Mohammad Sababheh
- **Copyright / Public-Domain Dedication:** Dedicated to the public domain under the Creative Commons CC0 1.0 Universal Public Domain Dedication (`CC0 1.0`, 2016).
- **Source:** https://arxiv.org/abs/1606.06845 (`arXiv:1606.06845v1`, 2016-06-22, `math.FA`)
- **Source Paper License:** Creative Commons CC0 1.0 Universal Public Domain Dedication (`CC0 1.0`), https://creativecommons.org/publicdomain/zero/1.0/ (legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties:** Provided without warranties of any kind (see Section 4(b) of CC0 1.0, https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv_1606_06845/` and `README.md` constitute an AI-generated mathematical formalization adapted from `arXiv:1606.06845v1` (translating the definitions, theorems, proofs, and statement-discrepancy repairs into Lean 4). No endorsement by or affiliation with the original author is implied.

## Scope and Axiom Footprint

Every formalizable definition, lemma, proposition, theorem, corollary, and mathematical remark in Sections 1–3 of `arXiv:1606.06845v1` (stopping strictly at `\end{document}`) is formalized and verified in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no custom axioms, and no external `megatheorem` or open-conjecture assumptions. Eight statement discrepancies identified in the compiled LaTeX source are documented with compiling counterexamples and sharp amended formulations in `## Formalization Notes`.

## Module Organization

Reusable mathematical foundations developed for this formalization:

- `PaperLib.Analysis.Convex.LogConvex` — logarithmically convex real-valued functions (`Convex.LogConvexOn`) on convex subsets of real vector spaces, logarithmic equivalence on positive profiles, unconditional convexity via the weighted arithmetic–geometric mean inequality, Artin's additive closure theorem (`Convex.LogConvexOn.add`, `Convex.LogConvexOn.sum`), power/product/affine/limit closure, and sharpness benchmarks.
- `PaperLib.Analysis.Matrix.Heinz` — positive semidefinite Schur multiplier contractions in Ky Fan and unitarily invariant seminorms, Bhatia's operator arithmetic–geometric mean norm inequality, convexity and two-sided norm bounds for `Matrix.heinzMean`, Hilbert–Schmidt multiplicative convexity (`Matrix.PosSemidef.frobenius_heinzMean_geom_le`), the weighted matrix harmonic mean (`Matrix.weightedHarmonicMean`), Lagrange primary real matrix powers (`Matrix.primaryRpow`), similarity equivariance, and non-commuting $2 \times 2$ witnesses.

Paper-specific modules (`Papers.arxiv_1606_06845.*`, all declarations inside `namespace Papers.arxiv_1606_06845`):

- `Papers/arxiv_1606_06845/Defs.lean` — Section 1 weighted and unweighted scalar means (`weightedArithMean`, `arithMean`, `weightedGeomMean`, `geomMean`, `weightedHarmMean`, `harmMean`), Lemma 1.1 spectral monotonicity of the continuous functional calculus on Hermitian matrices, and Section 2 dyadic indices, sawtooth weights (`sababhehWeight_eq_distToInt`), nodes, and midpoint second differences.
- `Papers/arxiv_1606_06845/ConvexRefinements.lean` — Subsection 2.1 ("Convex functions"): Lemma 2.1, Remark 2.2, Lemma 2.3, Corollary 2.4, Theorem 2.5, Remark 2.6, Theorem 2.7, Proposition 2.8, Proposition 2.9, and Proposition 2.10, plus boundary counterexamples at $\nu = 1$.
- `Papers/arxiv_1606_06845/LogConvexAndMeans.lean` — Subsection 2.2 ("Log-Convex function": Corollaries 2.11–2.12, Theorems 2.13–2.14), Subsection 3.1 ("Refinements of means inequalities": Corollaries 3.1–3.4 and Kantorovich bounds), and Subsection 3.2 ("Reversed Version": Corollaries 3.5–3.8 and typographical counterexamples).
- `Papers/arxiv_1606_06845/LpAndThreeLines.lean` — Subsection 3.3 ("Some $L^p$ inequalities"): $L^p$ log-convexity (`t ↦ ‖f‖_{1/t}` and `t ↦ ‖f‖_t^t`), Propositions 3.9–3.10, Lemma 3.11, Proposition 3.12, unbounded-strip counterexample, and concrete intended-domain non-vacuity witnesses (`nonvacuity_lpNorm_refinements_volume`, `nonvacuity_hadamard_three_lines_exp`).
- `Papers/arxiv_1606_06845/OperatorInequalities.lean` — Subsection 3.4 ("Operator versions"): Theorem 3.13 (both literal and sharp midpoint-doubled reversals), Proposition 3.14, Corollary 3.15 (repaired + counterexample), Propositions 3.16–3.17, Proposition 3.18 (repaired + counterexamples), Theorem 3.19 (via `Matrix.primaryRpow`), and a joint non-commuting $2 \times 2$ positive definite witness.

## Source-to-Lean Correspondence

All paper-specific declarations below reside in `namespace Papers.arxiv_1606_06845`.

| Source Item (`arxiv.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Sec. 1 scalar means (L50–51) | `weightedArithMean`, `arithMean`, `weightedGeomMean`, `geomMean`, `weightedHarmMean`, `harmMean`, `weightedHarmMean_le_weightedGeomMean`, `weightedGeomMean_le_weightedArithMean` | Faithful |
| Lemma 1.1 (L58–60) | `cfc_le_cfc_of_le_on_spectrum`, `cfc_le_cfc_of_forall_spectrum` | Generalizes |
| Sec. 2 dyadic notations (L115–124) | `sababhehK`, `sababhehR`, `sababhehWeight`, `sababhehAlpha`, `sababhehBeta`, `sababhehGamma`, `sababhehNodeX`, `sababhehNodeY`, `sababhehNodeZ`, `sababhehDelta`, `sababhehWeight_eq_distToInt` | Faithful |
| Lemma 2.1 (L126–128) & Remark 2.2 (L134–136) | `sababhehDelta_nonneg`, `sababhehDelta_nonneg_of_convexOn_univ`, `exists_convexOn_Icc_sababhehDelta_one_neg` | Repaired (see `## Formalization Notes`) |
| Lemma 2.3 (L137–144) | `exact_difference_unit_interval` | Faithful |
| Corollary 2.4 (L181–186) | `convex_refinement_unit_interval` | Faithful |
| Theorem 2.5 (L198–203) | `convex_secant_refinement` | Faithful |
| Remark 2.6 (L207–214) | `convex_exterior_secant_refinement`, `convex_exterior_secant_refinement_of_convexOn_Icc` | Generalizes |
| Theorem 2.7 (L216–227) | `convex_secant_reverse_le_half`, `convex_secant_reverse_half_le_lt_one`, `convex_secant_reverse_half_le_midpoint`, `exists_convexOn_Icc_secant_reverse_at_one_false` | Repaired (see `## Formalization Notes`) |
| Proposition 2.8 (L248–254) | `convexOn_of_secant_reverse`, `convexOn_of_secant_reverse_Ico` | Faithful |
| Proposition 2.9 (L273–278) | `dyadic_partition_equality` | Faithful |
| Proposition 2.10 (L292–298) | `tendstoUniformlyOn_secant_refinement`, `tendstoUniformlyOn_sum_sababhehWeight_mul_sababhehDelta` | Faithful |
| Corollary 2.11 (L329–335) | `logConvex_multiplicative_refinement` | Faithful |
| Corollary 2.12 (L338–351) | `logConvex_multiplicative_reverse_le_half`, `logConvex_multiplicative_reverse_half_le` | Faithful |
| Theorem 2.13 (L357–363) | `logConvex_sq_refinement` | Generalizes |
| Theorem 2.14 (L386–399) | `logConvex_sq_reverse_le_half`, `logConvex_sq_reverse_half_le`, `logConvex_sq_reverse_half_le_lt_one`, `logConvex_sq_reverse_half_le_midpoint` | Faithful |
| Corollary 3.1 (Eq. (3.1), L502–507) | `young_refinement` | Faithful |
| Corollary 3.2 (L514–520) | `arith_harm_refinement` | Faithful |
| Corollary 3.3 (L524–530) | `geom_harm_multiplicative_refinement`, `geom_harm_kantorovich_le_half`, `geom_harm_kantorovich_half_le` | Faithful |
| Corollary 3.4 (L533–546) | `young_sq_refinement`, `arith_harm_sq_refinement` | Generalizes |
| Corollary 3.5 (L549–558) | `young_reverse_le_half`, `young_reverse_half_le` | Faithful |
| Corollary 3.6 (L563–572) | `arith_harm_reverse_le_half`, `arith_harm_reverse_half_le`, `exists_reversed_arith_harm_literal_false` | Repaired (see `## Formalization Notes`) |
| Corollary 3.7 (L578–587) | `young_sq_reverse_le_half`, `young_sq_reverse_half_le`, `exists_young_sq_reverse_first_gt_half_false`, `exists_young_sq_reverse_second_literal_false` | Repaired (see `## Formalization Notes`) |
| Corollary 3.8 (L592–603) | `arith_harm_sq_reverse_le_half`, `arith_harm_sq_reverse_half_le`, `exists_arith_harm_sq_reverse_first_gt_half_false`, `exists_arith_harm_sq_reverse_second_literal_false` | Repaired (see `## Formalization Notes`) |
| Proposition 3.9 (L651–661) | `logConvexOn_lpNorm_inv`, `logConvexOn_lpNorm_rpow`, `lpNorm_interpolation_le`, `lpNorm_multiplicative_refinement`, `lpNorm_refinement_one_ge_harmonic`, `lpNorm_refinement_one_le_harmonic` | Generalizes |
| Proposition 3.10 (L664–670) | `lpNorm_multiplicative_reverse_ge_harmonic`, `lpNorm_multiplicative_reverse_le_harmonic` | Generalizes |
| Lemma 3.11 (L676–678) | `hadamard_three_lines_logConvexOn`, `exists_unbounded_strip_three_lines_counterexample` | Repaired (see `## Formalization Notes`) |
| Proposition 3.12 (L682–686) | `hadamard_three_lines_le_of_le_half`, `hadamard_three_lines_ge_of_le_half`, `hadamard_three_lines_le_of_half_le`, `hadamard_three_lines_ge_of_half_le` | Repaired (see `## Formalization Notes`) |
| Theorem 3.13 (L692–709) | `heinz_unitarilyInvariant_refinement`, `heinz_unitarilyInvariant_reverse_le_half`, `heinz_unitarilyInvariant_reverse_le_half_sharp`, `heinz_unitarilyInvariant_reverse_half_le`, `heinz_unitarilyInvariant_reverse_half_le_sharp` | Generalizes |
| Proposition 3.14 (L715–717) | `heinz_frobenius_logConvexOn` | Generalizes |
| Corollary 3.15 (L728–734) | `heinz_frobenius_sq_refinement`, `exists_heinz_frobenius_sq_literal_false` | Repaired (see `## Formalization Notes`) |
| Proposition 3.16 (L742–747) | `operator_young_refinement` | Generalizes |
| Proposition 3.17 (L752–757) | `operator_arith_harm_refinement` | Generalizes |
| Proposition 3.18 (L760–773) | `operator_arith_harm_reverse_le_half`, `operator_arith_harm_reverse_half_le`, `exists_operator_arith_harm_reverse_first_gt_half_false`, `exists_operator_arith_harm_reverse_second_literal_false` | Repaired (see `## Formalization Notes`) |
| Theorem 3.19 (L775–781) | `isHermitian_operator_harm_mul_kantorovich_primaryRpow`, `operator_geom_harm_kantorovich_refinement` | Generalizes |
