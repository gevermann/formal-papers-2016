# Some Aspects of the Wiener Index for Sun Graphs

Lean 4 formalization of **Mohamed Amine Boutiche**, *"Some Aspects of the Wiener Index for Sun Graphs"*, `arXiv:1603.06099v1` (`arXiv:1603.06099v1`, 2016).

## Formalization Notes

The notes below record statement discrepancies identified in Mohamed Amine Boutiche, *"Some Aspects of the Wiener Index for Sun Graphs"*, `arXiv:1603.06099v1` (`main.tex`), together with compiling counterexamples on finite connected simple graphs and the corresponding amended statements proved in `Papers/arxiv_1603_06099/`.

### 1. Omitted $\{C_3, C_4\}$-Freeness Hypothesis in Lemma 3 and Corollary 4

- **Source location**: `arXiv:1603.06099v1`, Section 3 (`main.tex`, lines 279–288), Lemma 3 and Corollary 4 (citing A. Behmaram and H. Yousefi-Azari, *"Further Results on Wiener Polarity Index of Graphs"*, Iranian J. Math. Chem. **2(1)** (2011), 67–70).
- **Description**: Lemma 3 states that any finite connected graph $G$ of order $n$ satisfies
  $$W_P(G) \le \frac{n(n - 1)}{2} - \frac{1}{2} M_1(G),$$
  with equality if $\mathrm{diam}(G) = 3$, and Corollary 4 states that if $\mathrm{diam}(G) \le 3$ and $G$ has $m$ edges, then
  $$W(G) = \frac{3n(n - 1)}{2} - \frac{1}{2} M_1(G) - m.$$
  In Behmaram and Yousefi-Azari (2011), these identities rely on $W_2(G) = \frac{1}{2}M_1(G) - m$, which holds when $G$ is $\{C_3, C_4\}$-free (girth at least $5$), so that no two incident edges are closed by a triangle and no non-adjacent vertex pair shares more than one common neighbor. When either triangle-freeness or $C_4$-freeness is omitted, $\frac{1}{2}M_1(G) - m$ exceeds $W_2(G)$ by $3t(G) + \sum_{d_G(u,v)=2} (|N(u) \cap N(v)| - 1)$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_1603_06099.sunGraph_three_zagreb_counterexample` (`ZagrebPolarity.lean`): on the connected $3$-sun graph `sunGraph 3` ($n = 6$, $m = 9$, $\mathrm{diam} = 2 \le 3$), $M_1 = 60$, $W_P = 0 > -15 = \frac{n(n-1)}{2} - \frac{1}{2}M_1$, and $W = 21 \ne 6 = \frac{3n(n-1)}{2} - \frac{1}{2}M_1 - m$.
  - `Papers.arxiv_1603_06099.sunGraph_four_zagreb_counterexample` (`ZagrebPolarity.lean`): on the connected $4$-sun graph `sunGraph 4` ($n = 8$, $m = 14$, $\mathrm{diam} = 3$), $M_1 = 116$, $W_P = 2 \ne -30 = \frac{n(n-1)}{2} - \frac{1}{2}M_1$ (with $2 > -30$, giving a counterexample to both the inequality and the $\mathrm{diam}(G) = 3$ equality clause of Lemma 3), and $W = 44 \ne 12$.
  - `Papers.arxiv_1603_06099.cycleGraph_three_counterexample` and `Papers.arxiv_1603_06099.cycleGraph_four_counterexample` (`ZagrebPolarity.lean`): on the connected graphs `cycleGraph 3` ($C_4$-free, containing $C_3$) and `cycleGraph 4` ($C_3$-free, containing $C_4$), both Lemma 3 and Corollary 4 fail, showing that both freeness hypotheses are individually necessary.
- **Amended statements in Lean**:
  - `Papers.arxiv_1603_06099.wienerPolarityIndex_le_of_cliqueFree_three_of_cycleGraph_four_free`, `Papers.arxiv_1603_06099.wienerPolarityIndex_eq_of_ediam_le_three`, `Papers.arxiv_1603_06099.wienerPolarityIndex_eq_of_connected_of_diam_le_three`, and `Papers.arxiv_1603_06099.wienerPolarityIndex_eq_of_diam_eq_three` (`ZagrebPolarity.lean`): prove the Lemma 3 inequality and diameter-$3$ equality under `G.CliqueFree 3` and `(SimpleGraph.cycleGraph 4).Free G`.
  - `Papers.arxiv_1603_06099.wienerIndex_eq_zagreb_of_ediam_le_three` and `Papers.arxiv_1603_06099.wienerIndex_eq_zagreb_of_connected_of_diam_le_three` (`ZagrebPolarity.lean`): prove Corollary 4 under `G.CliqueFree 3` and `(SimpleGraph.cycleGraph 4).Free G`, verified on both `pathGraph 4` (`pathGraph_four_zagreb_witness`) and `cycleGraph 6` (`cycleGraph_six_zagreb_witness`).

### 2. Zagreb–Wiener Formula on Sun Graphs in Corollary 5

- **Source location**: `arXiv:1603.06099v1`, Section 3 (`main.tex`, lines 290–296), Corollary 5 (and intermediate algebra in the proof of Proposition 6, lines 303–312).
- **Description**: Corollary 5 specializes Corollary 4 to sun graphs, stating $W(G) = \frac{3n(n - 1)}{2} - \frac{1}{2}M_1(G) - m$. For any $k$-sun graph ($k \ge 3$), $n = 2k$, $m = \frac{k(k + 3)}{2}$, $M_1(G) = k(k^2 + 2k + 5)$, and $W(G) = k(4k - 5)$, whereas
  $$\frac{3n(n - 1)}{2} - \frac{1}{2}M_1(G) - m = \frac{k(-k^2 + 9k - 14)}{2},$$
  which differs from $W(G)$ by $\frac{k(k^2 - k + 4)}{2} = \frac{n(n^2 - 2n + 16)}{16} > 0$ for every $k \ge 3$ because $k$-sun graphs contain $\binom{k}{3} + k$ triangles and $k(k - 2)$ non-adjacent pairs with two common neighbors. Note that Proposition 6 itself ($W(G) = n(n - 1) + W_P(G) - m$, lines 298–301) holds unconditionally for every connected graph of diameter at most $3$ and hence for every sun graph (`IsSunGraph.wienerIndex_eq`, `IsSunGraph.wienerIndex_real_eq`).
- **Counterexamples in Lean**:
  - `Papers.arxiv_1603_06099.IsSunGraph.wienerIndex_ne_unrepaired_zagreb` (`ZagrebPolarity.lean`): proves that $W(G) \ne \frac{3n(n - 1)}{2} - \frac{1}{2}M_1(G) - m$ for every sun graph $G$ (with concrete evaluations $21 \ne 6$ on `sunGraph 3` and $44 \ne 12$ on `sunGraph 4`).
- **Amended statements in Lean**:
  - `Papers.arxiv_1603_06099.IsKSunGraph.wienerIndex_eq_zagreb_corrected` and `Papers.arxiv_1603_06099.IsSunGraph.wienerIndex_eq_zagreb_corrected` (`ZagrebPolarity.lean`): prove
    $$W(G) = \frac{3n(n - 1)}{2} - \frac{1}{2}M_1(G) - m + \frac{k(k^2 - k + 4)}{2} = \frac{3n(n - 1)}{2} - \frac{1}{2}M_1(G) - m + \frac{n(n^2 - 2n + 16)}{16}.$$

### 3. Typographical Omissions in Displayed Distance-Layer Sums (Sections 3 and 4)

- **Compiled source locations**: `arXiv:1603.06099v1`, Section 3 (`main.tex`, line 276) and Section 4 (`main.tex`, line 325).
- **Description**:
  1. Line 276 writes $W(G) = \sum_{d=1}^{\mathrm{diam}(G)} W_d(G)$, omitting the distance weight $d$; the unweighted sum counts all unordered vertex pairs and equals $\frac{n(n - 1)}{2}$.
  2. Line 325 writes $W(G) = \sum_{k=1}^{D} k \cdot t^k$ when describing $W(G)$ as the first derivative of $H(G, t) = \sum_{k=1}^{D} d(G, k) t^k$ at $t = 1$, omitting the coefficient $d(G, k)$ and leaving $t^k$ unevaluated at $t = 1$ (Remark 8 on lines 358–359 subsequently applies the intended formula $H'(G, 1) = \sum_{k=1}^{3} k \, d(G, k)$).
- **Counterexamples in Lean**:
  - `Papers.arxiv_1603_06099.wienerIndex_sunGraph_three_ne_sum_distPairCount` (`SunGraph.lean`): on the connected graph `sunGraph 3`, $W(\mathrm{sunGraph}\ 3) = 21$ whereas $\sum_{d=1}^{\mathrm{diam}} W_d = 15$.
  - `Papers.arxiv_1603_06099.wienerIndex_sunGraph_three_ne_sum_index_pow_one` (`HosoyaPolynomial.lean`): on `sunGraph 3` at $t = 1$, $W(\mathrm{sunGraph}\ 3) = H'(\mathrm{sunGraph}\ 3, 1) = 21$ whereas $\sum_{k=1}^{\mathrm{diam}} k \cdot 1^k = 3$.
- **Amended statements in Lean**:
  - `Papers.arxiv_1603_06099.sum_distPairCount_Icc_diam` and `Papers.arxiv_1603_06099.wienerIndex_eq_sum_mul_distPairCount` (`SunGraph.lean`).
  - `Papers.arxiv_1603_06099.derivative_hosoyaPolynomial_eval_one`, `Papers.arxiv_1603_06099.deriv_hosoyaPolynomial_eval_one`, and `Papers.arxiv_1603_06099.derivative_hosoyaPolynomial_eval_one_eq_sum_diam` (`HosoyaPolynomial.lean`).

## Source & Attribution

- **Title**: *Some Aspects of the Wiener Index for Sun Graphs*
- **Author(s)**: Mohamed Amine Boutiche
- **Copyright**: Copyright © 2016 Mohamed Amine Boutiche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1603.06099 (`arXiv:1603.06099v1`, version `arXiv:1603.06099v1`); arXiv math.CO (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Summary

All definitions, theorems, propositions, lemmas, corollaries, remarks, and figure benchmarks in `arXiv:1603.06099v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical `SimpleGraph` carriers (`SimpleGraph.wienerIndex`, `SimpleGraph.firstZagrebIndex`, `SimpleGraph.secondZagrebIndex`, `SimpleGraph.CliqueFree`, `SimpleGraph.Free`, `SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, and `Polynomial ℝ`). No external megatheorems or open-conjecture hypotheses are used.

Where statements in Section 3 (`Lemma 3`, `Corollary 4`, and `Corollary 5`) and two displayed distance-sum formulas (`main.tex`, lines 276 and 325) contain mathematical or typographical discrepancies in `arXiv:1603.06099v1`, each discrepancy is documented in `## Formalization Notes` alongside compiling counterexamples on finite connected simple graphs and sharp amended theorems. In particular, Proposition 6 ($W(G) = n(n - 1) + W_P(G) - m$) holds unconditionally as stated in the paper for every sun graph (and more generally for every finite connected graph of diameter at most $3$).

## Section-to-Module Mapping

| Paper Section (`arXiv:1603.06099v1`) | Lean Module | Principal Declarations (`namespace Papers.arxiv_1603_06099`) |
|:--- |:--- |:--- |
| Section 1 (Introduction, definitions, and Figure 1) | `Papers/arxiv_1603_06099/SunGraph.lean` | `distPairCount`, `wienerPolarityIndex`, `sunGraph`, `IsKSunGraph`, `isKSunGraph_iff_exists_clique_indep`, `IsSunGraph`, `wienerIndex_eq_sum_sym2`, `sunGraph_five_benchmark` |
| Section 2 (Theorem 1 & Theorem 2: exact $W(G)$ and $W_P(G)$ of $k$-sun graphs) | `Papers/arxiv_1603_06099/SunGraph.lean` | `transmission_sunGraph_inr`, `transmission_sunGraph_inl`, `wienerIndex_sunGraph`, `IsKSunGraph.wienerIndex_eq`, `IsKSunGraph.wienerIndex_real_eq`, `wienerPolarityIndex_sunGraph`, `IsKSunGraph.wienerPolarityIndex_eq`, `IsKSunGraph.wienerPolarityIndex_real_eq` |
| Section 3 (Zagreb indices, Lemma 3, Corollaries 4 & 5, Proposition 6) | `Papers/arxiv_1603_06099/ZagrebPolarity.lean` | `firstZagrebIndex_sunGraph`, `IsKSunGraph.firstZagrebIndex_eq`, `secondZagrebIndex_sunGraph`, `IsKSunGraph.secondZagrebIndex_eq`, `IsSunGraph.wienerIndex_eq`, `IsSunGraph.wienerIndex_real_eq`, `wienerPolarityIndex_le_of_cliqueFree_three_of_cycleGraph_four_free`, `wienerPolarityIndex_eq_of_diam_eq_three`, `wienerIndex_eq_zagreb_of_connected_of_diam_le_three`, `IsSunGraph.wienerIndex_ne_unrepaired_zagreb`, `IsKSunGraph.wienerIndex_eq_zagreb_corrected`, `IsSunGraph.wienerIndex_eq_zagreb_corrected` |
| Section 4 (Theorem 7, Remark 8, Corollary 9: Hosoya polynomial of sun graphs) | `Papers/arxiv_1603_06099/HosoyaPolynomial.lean` | `hosoyaPolynomial`, `coeff_hosoyaPolynomial`, `hosoyaPolynomial_eq_sum_Icc_diam`, `derivative_hosoyaPolynomial_eval_one`, `deriv_hosoyaPolynomial_eval_one`, `hosoyaPolynomial_sunGraph`, `IsKSunGraph.hosoyaPolynomial_eq`, `IsKSunGraph.hosoyaPolynomial_eval`, `IsKSunGraph.wienerIndex_via_hosoyaPolynomial_deriv`, `hosoyaPolynomial_sunGraph_three`, `IsKSunGraph.hosoyaPolynomial_three` |

## Highlights of Formalized Results

1. **Exact Wiener and Wiener polarity indices of $k$-sun graphs ($k \ge 3$)**:
   - A graph $G$ satisfies `IsKSunGraph k G` if and only if $k \ge 3$ and $V(G)$ partitions into a $k$-clique $\{c_1, \dots, c_k\}$ and a $k$-independent set $\{s_1, \dots, s_k\}$ with $s_i$ adjacent to $c_i$ and $c_{(i+1) \bmod k}$ (`isKSunGraph_iff_exists_clique_indep`).
   - Every independent vertex has transmission $5k - 7$ (`transmission_sunGraph_inr`) and every clique vertex has transmission $3k - 3$ (`transmission_sunGraph_inl`), yielding $W(G) = k(4k - 5)$ (`IsKSunGraph.wienerIndex_eq`) and $W_P(G) = \frac{k(k - 3)}{2}$ (`IsKSunGraph.wienerPolarityIndex_eq`).
2. **Wiener–polarity and Zagreb relations**:
   - Every finite connected graph $G$ of order $n$, size $m$, and diameter at most $3$ (and hence every sun graph) satisfies $W(G) = n(n - 1) + W_P(G) - m$ (`wienerIndex_eq_of_connected_of_diam_le_three`, `IsSunGraph.wienerIndex_eq`).
   - Every $\{C_3, C_4\}$-free finite graph satisfies $W_P(G) \le \frac{n(n - 1)}{2} - \frac{1}{2}M_1(G)$ (`wienerPolarityIndex_le_of_cliqueFree_three_of_cycleGraph_four_free`), with equality when $\mathrm{diam}(G) = 3$ (`wienerPolarityIndex_eq_of_diam_eq_three`), and $W(G) = \frac{3n(n - 1)}{2} - \frac{1}{2}M_1(G) - m$ when connected of diameter at most $3$ (`wienerIndex_eq_zagreb_of_connected_of_diam_le_three`).
   - Every $k$-sun graph ($k \ge 3$, $n = 2k$) has $M_1(G) = k(k^2 + 2k + 5)$, $M_2(G) = \frac{k(k + 1)(k^2 + 7)}{2}$, and exact Zagreb–Wiener relation $W(G) = \frac{3n(n - 1)}{2} - \frac{1}{2}M_1(G) - m + \frac{k(k^2 - k + 4)}{2}$ (`IsKSunGraph.wienerIndex_eq_zagreb_corrected`, `IsSunGraph.wienerIndex_eq_zagreb_corrected`).
3. **Hosoya (Wiener) polynomial**:
   - For every finite graph $G$, $\left.\frac{d}{dt} H(G, t)\right|_{t=1} = W(G)$ (`deriv_hosoyaPolynomial_eval_one`), and for every $k$-sun graph ($k \ge 3$),
     $$H(G, t) = \frac{1}{2} k(k + 3) t + k(k - 1) t^2 + \frac{k(k - 3)}{2} t^3$$
     (`IsKSunGraph.hosoyaPolynomial_eq`, `IsKSunGraph.hosoyaPolynomial_eval`), specializing at $k = 3$ to $H(S_3, t) = 9t + 6t^2$ (`IsKSunGraph.hosoyaPolynomial_three`).
