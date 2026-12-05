# Formalization of `arXiv:1610.05871`

**Title:** *One Example about the Relationship between the CD Inequality and CDE' Inequality*
**Author:** Yijin Gao (2016)
**Source:** [arXiv:1610.05871v1](https://arxiv.org/abs/1610.05871v1) (`arXiv:1610.05871v1`)
**Lean modules:** `Papers.arxiv_1610_05871.CurvatureOperators`, `Papers.arxiv_1610_05871.CounterexampleGraph`

## Formalization Notes

**Paper:** Yijin Gao, *"One Example about the Relationship between the CD Inequality and CDE'
Inequality"*, `arXiv:1610.05871v1` (2016), `main.tex`.

The main theorem (Theorem 3.3) and Section 3 counterexample of `arXiv:1610.05871v1` hold as stated.
Below we record one coefficient omission in the statement of Lemma 2.10 (the second lemma of
Section 2), together with a compiling Lean 4 counterexample on the connected locally finite path
graph `SimpleGraph.pathGraph 3` and the sharp amended identity.

---

### 1. Missing factor of $1/2$ before the double sum in Lemma 2.10 (Section 2)

- **Source location (`arXiv:1610.05871v1`)**: `main.tex`, Section 2,
  line 155 (Lemma 2.10, second lemma of Section 2; compare line 185 at the end of its proof).
- **Note**: Line 155 states
  $$\Gamma_2(f)(x) = \frac{1}{2}(\Delta f)^2(x) + \mu_x \sum_{y \in N_x} \mu_y \sum_{z \in N_y} \left(f(y, z)^2 - \frac{1}{2} f(x, z)^2\right),$$
  omitting the factor $\frac{1}{2}$ in front of $\mu_x \sum_{y \in N_x} \mu_y \sum_{z \in N_y} (\cdots)$
  (whereas the final display of the proof on line 185 retains the factor $\frac{1}{2}$ while writing
  $\mu_y$ in place of the outer $\mu_x$, and Section 3, line 228 uses the intended factor
  $\frac{1}{2} \mu_x \mu_y = \frac{1}{2} \cdot 1 \cdot \frac{1}{2} = \frac{1}{4}$ on $EG = P_3$).
  Concretely, on the connected locally finite three-vertex path graph $P_3$ (`SimpleGraph.pathGraph 3`,
  where $d_0 = 1$, $d_1 = 2$, $d_2 = 1$, so $\mu_0 = 1$ and $\mu_1 = \frac{1}{2}$) with the strictly
  positive vertex function $f = (2, 1, 1)$ at vertex $x = 0$, one has $\Delta f(0) = -1$ and
  $\Gamma_2(f)(0) = \frac{5}{8}$, whereas the un-halved right-hand side on line 155 evaluates to
  $$\frac{1}{2}(-1)^2 + 1 \cdot \frac{1}{2}\left((2 - 1)^2 - \frac{1}{2}(2 - 2)^2 + (1 - 1)^2 - \frac{1}{2}(1 - 2)^2\right) = \frac{1}{2} + \frac{1}{4} = \frac{3}{4} \neq \frac{5}{8}.$$
- **Counterexample in Lean**: `Papers.arxiv_1610_05871.gammaTwo_unhalved_ne_on_pathGraph_three`
  (`Papers/arxiv_1610_05871/CurvatureOperators.lean`).
- **Amended statement in Lean**: `Papers.arxiv_1610_05871.gammaTwo_eq_half_sq_add_double_sum`
  (`Papers/arxiv_1610_05871/CurvatureOperators.lean`), proving
  $$\Gamma_2(f)(x) = \frac{1}{2}(\Delta f(x))^2 + \frac{1}{2}\mu_x \sum_{y \in N_x} \mu_y \sum_{z \in N_y} \left(f(y, z)^2 - \frac{1}{2} f(x, z)^2\right)$$
  for every locally finite simple graph $G$, every function $f : V \to \mathbb{R}$, and every vertex
  $x \in V$.

## Source & Attribution

- **Title**: *One Example about the Relationship between the CD Inequality and CDE' Inequality*
- **Author(s)**: Yijin Gao
- **Source**: [https://arxiv.org/abs/1610.05871v1](https://arxiv.org/abs/1610.05871v1) (`arXiv:1610.05871v1`, 2016-10-19)
- **Copyright**: Copyright © 2016 Yijin Gao (retained by the original author under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed under CC BY 4.0 without warranties of any kind and subject to the disclaimer of warranties and limitation of liability in Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1610_05871/CurvatureOperators.lean` and `Papers/arxiv_1610_05871/CounterexampleGraph.lean`) and accompanying `README.md` documentation are an AI-generated formalization adapted from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (with one statement-level coefficient note recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original author.

## Mathematical Scope

This directory provides a complete, `sorry`-free Lean 4 formalization of `arXiv:1610.05871v1` in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external pillar
axioms and zero conditional conjecture hypotheses.

Given a locally finite simple graph $G = (V, E)$ (`(G : SimpleGraph V) [G.LocallyFinite]`) equipped
with inverse-degree vertex weights $\mu_x = 1 / d_x$ (`Papers.arxiv_1610_05871.invDegWeight`), the
paper studies the normalized discrete Laplacian
$$\Delta f(x) = \mu_x \sum_{y \in N_x} (f(y) - f(x)),$$
its iterated Leibniz gradient operators $\Gamma$, $\Gamma_i$, and $\Gamma_2$, and the relationship
between the Bakry–Émery curvature-dimension condition $CD(K, n)$, the exponential curvature
condition $CDE(K, n)$, and Münch's modified exponential curvature condition $CDE'(K, n)$:

- **Section 2 (`CurvatureOperators.lean`)**: formalizes valuation differences, walk connectedness,
  the normalized Laplacian $\Delta$, the recursive gradient operators $\Gamma_i$ and $\Gamma_2$,
  the conditions $CD(K, n)$, $CDE(K, n)$, and $CDE'(K, n)$, the sum-of-squares formula for
  $\Gamma(f)$ (Lemma 2.9), the amended double-sum formula for $\Gamma_2(f)$ together with a
  counterexample on $P_3$ to the un-halved coefficient on line 155 (Lemma 2.10), the implication
  $CDE'(K, n) \implies CDE(K, n)$ for $0 < n$ (Lemma 2.11), and a full proof of Münch's converse
  implication $CDE'(K, n) \implies CD(K, n)$ via $2$-ball perturbations (Lemma 2.12).
- **Section 3 (`CounterexampleGraph.lean`)**: models the three-vertex path graph $EG = P_3$
  (Remark 3.1) as `SimpleGraph.pathGraph 3` (`Papers.arxiv_1610_05871.exampleGraph`), proves that
  $P_3$ satisfies $CD(0, m)$ ($0 < m$) if and only if $m \ge 2$ (Lemma 3.2; in particular
  $CD(0, 2)$ holds globally across all three vertices), derives the exact minimization
  $\tilde{\Gamma}_2(![1, y, y^2])(0) = \frac{1}{8}(y^3 - 2y + 1/y)$ along with the Case I ($y \ge 1$)
  and Case II ($0 < y < 1$) algebraic identities, and evaluates the positive witness
  $f = (1, 1/10, 1/100)$ to show that $P_3$ violates $CDE'(0, 2)$ at endpoint $0$ (Theorem 3.3).
  Consequently, $CD(K, n)$ does not imply $CDE'(K, n)$ on connected finite graphs.

## Build

```bash
lake build Papers.arxiv_1610_05871.CurvatureOperators Papers.arxiv_1610_05871.CounterexampleGraph
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `Papers/arxiv_1610_05871/CurvatureOperators.lean` | Section 2 definitions ($\mu_x$, $f(x, y)$, $\Delta$, $\Gamma$, $\Gamma_i$, $\Gamma_2$, $CD(K, n)$, $CDE(K, n)$, $CDE'(K, n)$), sum-of-squares and double-sum operator expansions (Lemmas 2.9–2.10), $P_3$ counterexample for the un-halved double sum, $CDE'(K, n) \implies CDE(K, n)$ (Lemma 2.11), and Münch's implication $CDE'(K, n) \implies CD(K, n)$ (Lemma 2.12). |
| `Papers/arxiv_1610_05871/CounterexampleGraph.lean` | Section 3 analysis on `exampleGraph` (`SimpleGraph.pathGraph 3`, Remark 3.1): sharp characterization $CD(0, m) \iff m \ge 2$ for $0 < m$ and global $CD(0, 2)$ verification (Lemma 3.2), exact $\tilde{\Gamma}_2$ minimization at $z = y^2$, Case I and Case II rational identities, witness `counterexampleFn` (`![1, 1/10, 1/100]`), and refutation of $CD(0, 2) \implies CDE'(0, 2)$ (Theorem 3.3). |
| `## Formalization Notes` | Statement note and compiling `pathGraph 3` counterexample for the omitted factor $1/2$ in Lemma 2.10 (`main.tex`, line 155). |

## Source Correspondence

| Source item (`arXiv:1610.05871v1`, `main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Sec. 2, lines 123–125 (Def. 2.1): $\mu_x = 1/d_x$ and valuation difference $f(x, y) = f(y) - f(x)$ | `Papers.arxiv_1610_05871.invDegWeight`, `Papers.arxiv_1610_05871.valDiff` | `CurvatureOperators.lean` |
| Sec. 2, line 126 (Def. 2.2): locally finite and connected graphs | `SimpleGraph.LocallyFinite`, `SimpleGraph.Connected`, `Papers.arxiv_1610_05871.connected_iff_nonempty_and_exists_adj_seq` | `CurvatureOperators.lean` |
| Sec. 2, line 127 (Def. 2.3): normalized Laplacian $\Delta f(x)$ | `Papers.arxiv_1610_05871.normLaplacian` | `CurvatureOperators.lean` |
| Sec. 2, lines 128–131 (Defs. 2.4–2.5): gradient operators $\Gamma$, $\Gamma_i$, $\Gamma_2$ | `Papers.arxiv_1610_05871.gammaLeibniz`, `Papers.arxiv_1610_05871.gammaSq`, `Papers.arxiv_1610_05871.gammaIter`, `Papers.arxiv_1610_05871.gammaTwo`, `Papers.arxiv_1610_05871.gammaTwo_eq_half_normLaplacian_sub` | `CurvatureOperators.lean` |
| Sec. 2, lines 133–136 (Defs. 2.6–2.8): $CD(K, n)$, $CDE(K, n)$, and $CDE'(K, n)$ conditions | `Papers.arxiv_1610_05871.SatisfiesCD`, `Papers.arxiv_1610_05871.SatisfiesCDE`, `Papers.arxiv_1610_05871.SatisfiesCDEPrime` | `CurvatureOperators.lean` |
| Sec. 2, lines 138–152 (Lemma 2.9): $\Gamma(f)(x) = \frac{1}{2} \mu_x \sum_{y \in N_x} f(x, y)^2$ | `Papers.arxiv_1610_05871.gammaSq_eq_half_sum_valDiff_sq` | `CurvatureOperators.lean` |
| Sec. 2, lines 155–191 (Lemma 2.10): double-sum expansion of $\Gamma_2(f)(x)$ | `Papers.arxiv_1610_05871.gammaTwo_eq_half_sq_add_double_sum` (plus `Papers.arxiv_1610_05871.gammaTwo_unhalved_ne_on_pathGraph_three` in `## Formalization Notes`) | `CurvatureOperators.lean` |
| Sec. 2, lines 193–201 (Lemma 2.11): $CDE'(K, n) \implies CDE(K, n)$ | `Papers.arxiv_1610_05871.normLaplacian_sq_le_mul_normLaplacian_log_sq`, `Papers.arxiv_1610_05871.SatisfiesCDEPrimeAt.satisfiesCDEAt`, `Papers.arxiv_1610_05871.SatisfiesCDEPrime.satisfiesCDE` | `CurvatureOperators.lean` |
| Sec. 2, lines 203–206 (Lemma 2.12, Münch [3]): $CDE'(K, n) \implies CD(K, n)$ | `Papers.arxiv_1610_05871.satisfiesCDAt_of_satisfiesCDEPrimeAt`, `Papers.arxiv_1610_05871.satisfiesCD_of_satisfiesCDEPrime` | `CurvatureOperators.lean` |
| Sec. 3, lines 216–217 (Remark 3.1): 3-vertex path graph $EG$ | `Papers.arxiv_1610_05871.exampleGraph` (`SimpleGraph.pathGraph 3`), `Papers.arxiv_1610_05871.exampleGraph_connected` | `CounterexampleGraph.lean` |
| Sec. 3, lines 219–248 (Lemma 3.2): $CD(0, m)$ on $EG$ implies $m \ge 2$ (and $EG$ satisfies $CD(0, 2)$) | `Papers.arxiv_1610_05871.gammaTwo_exampleGraph_zero_eq_half_sq_add`, `Papers.arxiv_1610_05871.two_le_of_satisfiesCD_exampleGraph`, `Papers.arxiv_1610_05871.satisfiesCD_exampleGraph_zero_two`, `Papers.arxiv_1610_05871.satisfiesCD_exampleGraph_zero_iff` | `CounterexampleGraph.lean` |
| Sec. 3, lines 252–378 (Theorem 3.3): $EG$ satisfies $CD(0, 2)$ but fails $CDE'(0, 2)$ at $y = 1/10$ | `Papers.arxiv_1610_05871.tildeGammaTwo_exampleGraph_zero_normalized`, `Papers.arxiv_1610_05871.caseI_log_sq_le`, `Papers.arxiv_1610_05871.caseII_aux_factor`, `Papers.arxiv_1610_05871.caseII_aux_neg`, `Papers.arxiv_1610_05871.counterexampleFn`, `Papers.arxiv_1610_05871.tildeGammaTwo_counterexampleFn_lt`, `Papers.arxiv_1610_05871.not_satisfiesCDEPrime_exampleGraph_zero_two`, `Papers.arxiv_1610_05871.exampleGraph_satisfiesCD_and_not_satisfiesCDEPrime`, `Papers.arxiv_1610_05871.not_forall_satisfiesCD_imp_satisfiesCDEPrime` | `CounterexampleGraph.lean` |
