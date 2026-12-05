# Formalization of *Coloring Sums of Extensions of Certain Graphs* (`arXiv:1602.03735v1`)

This Lean 4 formalization covers Johan Kok and Saptarshi Bej, *Coloring Sums of Extensions of Certain Graphs* (`arXiv:1602.03735v1`), strictly inside `namespace Papers.arxiv_1602_03735` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All sound definitions, lemmas, and theorems in Sections 2–4 are proved on canonical `SimpleGraph` carriers; seven repairable statement discrepancies are recorded with counterexamples and sharp repairs in [Formalization Notes](#formalization-notes), while two irreparably false equality claims—Theorem 3.6 (`main.tex:190-198`, Lean prefix `thm3_10_*`) and Corollary 3.7(ii) (`main.tex:218`, Lean prefix `cor3_12_*`)—are formally refuted under all standing and local hypotheses below and in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Coloring Sums of Extensions of Certain Graphs*
- **Author(s)**: Johan Kok, Saptarshi Bej
- **Copyright**: Copyright © 2016 Johan Kok, Saptarshi Bej (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1602.03735 (`arXiv:1602.03735v1`); arXiv math.GM (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Two compiled claims in `arXiv:1602.03735v1` are mathematically false under all standing (§1) and local hypotheses and cannot be rescued without replacing their statements (note: in `main.tex`, `definition` uses its own section counter separately from `theorem`/`lemma`/`corollary`, so Lean declarations prefixed `thm2_3_*`, `thm3_4_*`, `thm3_8_*`, `thm3_9_*`, `thm3_10_*`, and `cor3_12_*` correspond to compiled Theorem 2.2, Theorem 3.2, Theorem 3.4, Theorem 3.5, Theorem 3.6, and Corollary 3.7):

- **Theorem 3.6 (`main.tex:190-198`, `arXiv:1602.03735v1`)**: Claims four parity-dependent closed-form formulas for $\chi'(G^x_c)$ in terms of $(n, m, \ell)$ on balanced bipartite graphs. All four cases are formally disproved under standard Lean axioms by `Papers.arxiv_1602_03735.thm3_10_case1_i_refuted`, `Papers.arxiv_1602_03735.thm3_10_case1_ii_refuted`, `Papers.arxiv_1602_03735.thm3_10_case2_i_refuted`, and `Papers.arxiv_1602_03735.thm3_10_case2_ii_refuted`, with joint standing-hypothesis non-vacuity verified in `Papers.arxiv_1602_03735.thm3_10_standing_nonvacuity` on $P_6$ (see [Formalization Notes](#formalization-notes)).
- **Corollary 3.7(ii) (`main.tex:218`, `arXiv:1602.03735v1`)**: Claims $\chi^+(G^x_c) = 5n/2 - 3$ under Hall's condition $|N^c(S)| \ge |S|$ on even-order bipartite graphs with $|X| = |Y|$. Formally disproved under standard Lean axioms on $P_6$ ($\chi^+(P^x_{6,c}) = 14 \neq 12$) by `Papers.arxiv_1602_03735.cor3_12_ii_refuted`, while the valid lower bound $5n/2 - 3 \le \chi^+(G^x_c)$ for $n \ge 6$ is proved in `Papers.arxiv_1602_03735.cor3_12_ii_lower_bound` (see [Formalization Notes](#formalization-notes)).
Downstream results not formalized (depend on refuted Theorem 3.6 and Corollary 3.7(ii)): None. Corollary 3.7(i) ($\chi'(G^x_c) = 3n/2$) is proved unconditionally via Hall's marriage theorem in `Papers.arxiv_1602_03735.extMinChromaticSum_of_hall_compl`, and all Section 4 results are logically independent and formally proved.

## Module Map

| File | Contents |
| :--- | :--- |
| [Papers/arxiv_1602_03735.lean](Papers/arxiv_1602_03735/) | Root module importing all paper components |
| [Defs.lean](Papers/arxiv_1602_03735/Defs.lean) | Degree-extensions (`IsCompleteDegreeExtension`, `IsIncompleteDegreeExtension`), chromatic sums (`minChromaticSum`, `maxChromaticSum`, `extMinChromaticSum`, `extMaxChromaticSum`), equivalence & $1$-factor bounds |
| [DegreeExtensions.lean](Papers/arxiv_1602_03735/DegreeExtensions.lean) | Section 2: degree identities (Cor 2.1), Thm 2.2 (`thm2_3_*`) disproof and Dirac/Tutte repairs, spanning-path criteria (Thm 2.3, Cor 2.4), unique $P^x_{4,c}$ |
| [ChromaticSumPathsCycles.lean](Papers/arxiv_1602_03735/ChromaticSumPathsCycles.lean) | Section 3.1: chromatic sums of $P_n$ (Thm 3.1), $C_n$ (Thm 3.2 / `thm3_4_*` + even-$n$ repair), $P^x_{n,c}$ (Thm 3.3), and $C^x_{n,c}$ (Thm 3.4 / `thm3_8_*` + even-$n/2$ repair) |
| [BipartiteExtensions.lean](Papers/arxiv_1602_03735/BipartiteExtensions.lean) | Section 3.2: Thm 3.5 (`thm3_9_*`) disproof & iff repair, Thm 3.6 (`thm3_10_*`) refutations & non-vacuity, Def 3.5, Cor 3.7(i) (`extMinChromaticSum_of_hall_compl`), and Cor 3.7(ii) (`cor3_12_ii_*`) refutation & lower bound |
| [SpecificClasses.lean](Papers/arxiv_1602_03735/SpecificClasses.lean) | Section 4: Lem 4.1 ($\delta > n/2 \implies \mathrm{diam} \le 2$), Thm 4.2 vacuity & $\delta \ge n/2$ characterization, Lem 4.3 color-swap lemmas, Thm 4.4 multi-edge counterexample & `IsHTreelike` proof |
| [Formalization Notes](#formalization-notes) | Detailed mathematical notes on refuted claims and sharp repairs |

## Verification

Every module is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system Papers.arxiv_1602_03735`, and `lake exe axioms --module Papers.arxiv_1602_03735`.

## Formalization Notes

This note documents mathematical discrepancies identified during the Lean 4 formalization of Johan Kok and Saptarshi Bej, *Coloring Sums of Extensions of Certain Graphs* (`arXiv:1602.03735v1`, `main.tex`). All counterexamples, refutations, and sharp repairs are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_1602_03735`. (In `main.tex`, `\newtheorem{definition}` uses a separate counter from `\newtheorem{theorem}`, so compiled Theorem 2.2, Theorem 3.2, Theorem 3.3, Theorem 3.4, Theorem 3.5, Theorem 3.6, and Corollary 3.7 correspond to Lean declaration prefixes `thm2_3_*`, `thm3_4_*`, `extMin/MaxChromaticSum_pathGraph_*`, `thm3_8_*`, `thm3_9_*`, `thm3_10_*`, and `cor3_12_*`.)

### Refuted Key Claims (Irreparable Without Replacing the Statement)

### 1. Theorem 3.6 (`main.tex:190-198`, `arXiv:1602.03735v1`; Lean prefix `thm3_10_*`)

- **Claimed statement**: Closed-form expressions for $\chi'(G^x_c)$ solely in terms of $(n, m, \ell)$ across the four parity cases of $(n, m, \ell)$, where $G$ is a balanced bipartite graph with parts $X, Y$ ($|X| = n \ge m = |Y|$) and maximum bi-distinct non-adjacent matching size $\ell$.
- **Why it fails**: Even on connected finite balanced bipartite graphs admitting complete degree-extensions, $\chi'(G^x_c)$ is not determined by $(n, m, \ell)$ alone, and all four literal parity formulas fail:
  1. **Case 1(i)** (`n, m, \ell` even, `main.tex:193`): For $G = K_{4,2} - \{x_0 y_1, x_1 y_0\}$ ($n = 4, m = 2, \ell = 2$), the formula predicts $9$, whereas every complete degree-extension has $\chi' \ge 10$. Formally refuted in `Papers.arxiv_1602_03735.thm3_10_case1_i_refuted`.
  2. **Case 1(ii)** (`n, m` even, `\ell` odd, `main.tex:194`): For $P_4$ ($n = 2, m = 2, \ell = 1$), the formula predicts $12$, whereas $\chi'(P^x_{4,c}) = 7$. Formally refuted in `Papers.arxiv_1602_03735.thm3_10_case1_ii_refuted`.
  3. **Case 2(i)** (`n, m` odd, `\ell` even, `main.tex:196`): For $G = K_{3,3} - \{x_0 y_0, x_1 y_1\}$ ($n = 3, m = 3, \ell = 2$), the formula predicts $15$, whereas $G$ admits a complete degree-extension with $3$-coloring sum $12$ ($\chi'(G^x_c) \le 12$). Formally refuted in `Papers.arxiv_1602_03735.thm3_10_case2_i_refuted`.
  4. **Case 2(ii)** (`n, m, \ell` odd, `main.tex:197`): For $G = K_{5,3} - \{x_0 y_0\}$ ($n = 5, m = 3, \ell = 1$), the formula predicts $16$, whereas every complete degree-extension forces two $K_4$ subgraphs sharing the remaining $Y$-edge, giving $\chi = 4$ and $\chi'(G^x_c) \ge 17$. Formally refuted in `Papers.arxiv_1602_03735.thm3_10_case2_ii_refuted`.
- **Non-vacuity & minor wording note**: Joint satisfiability of all standing and balanced-bipartite hypotheses is witnessed on $P_6$ in `Papers.arxiv_1602_03735.thm3_10_standing_nonvacuity`. In `main.tex:191`, the word "non-adjacent" is also omitted when referring back to the bi-distinct non-adjacent pairs defined at `main.tex:182, 201`; the formalization uses the intended non-adjacent definition (`maxBiDistinctNonAdj`).

### 2. Corollary 3.7(ii) (`main.tex:218`, `arXiv:1602.03735v1`; Lean prefix `cor3_12_ii_*`)

- **Claimed statement**: Under Hall's condition $|N^c(S)| \ge |S|$ for all $S \subseteq X$ on an even-order bipartite graph with $|X| = |Y|$, $\chi^+(G^x_c) = 5n/2 - 3$.
- **Why it fails**: The construction in the proof (`main.tex:222`) yields a valid lower bound $5n/2 - 3 \le \chi^+(G^x_c)$ for $n \ge 6$ (`Papers.arxiv_1602_03735.cor3_12_ii_lower_bound`), but equality does not hold in general: $P_6$ satisfies every standing and local hypothesis (with $n = 6$), yet $\chi^+(P^x_{6,c}) = 14 \neq 12 = 5(6)/2 - 3$ (`Papers.arxiv_1602_03735.cor3_12_ii_refuted`). Note that Corollary 3.7(i) ($\chi'(G^x_c) = 3n/2$) holds unconditionally via Hall's marriage theorem and is proved in `Papers.arxiv_1602_03735.extMinChromaticSum_of_hall_compl`.

### Repairable Statement Discrepancies (Counterexamples and Sharp Repairs Proved)

### 3. Theorem 2.2 (`main.tex:67-74`, `arXiv:1602.03735v1`; Lean prefix `thm2_3_*`)

- **Literal statement omission**: The theorem statement asserts that $\Delta(G) < n/2$ implies $G$ has a *complete* degree-extension $G^x_c$ without assuming $n$ is even; for odd $n$, $G^x_c$ cannot exist, as witnessed on $C_5$ (`Papers.arxiv_1602_03735.thm2_3_literal_counterexample_cycle5`).
- **Proof inequality slip in Case (ii)**: `main.tex:73` asserts $\Delta(G - u) < (n - 1)/2$ after deleting a maximum-degree vertex $u$; on $C_5$ ($n = 5$, $\Delta(C_5) = 2 < 5/2$), $C_5 - u \cong P_4$ has $\Delta(P_4) = 2 \nless 2 = (5-1)/2$ (`Papers.arxiv_1602_03735.thm2_3_proof_subcase_counterexample_cycle5`). (Additionally, `main.tex:89` writes "Theorem 2.2" when applying Theorem 2.3 `main.tex:77-79` to $P_4$.)
- **Sharp repairs**:
  - Even order $n \ge 2$ (`Papers.arxiv_1602_03735.exists_two_completeDegreeExtensions_of_two_mul_maxDegree_lt`): using connectedness and $\Delta(G) < n/2$ to get $n \ge 4$, Dirac's theorem on $G^c$ gives at least two distinct complete degree-extensions.
  - Odd order $n \ge 3$ (`Papers.arxiv_1602_03735.hasIncompleteDegreeExtension_of_odd_two_mul_maxDegree_lt`): Tutte's $1$-factor theorem applied to $(G - u)^c$ together with connectedness of $G$ guarantees an incomplete degree-extension $G^x_{ic}$.

### 4. Theorem 3.2(ii), Even Case (`main.tex:128`, `arXiv:1602.03735v1`; Lean prefix `thm3_4_*`)

- **Discrepancy**: Claims $\chi^+(C_n) = 5n/2$ for even $n$. For even $n \ge 2$, $\chi(C_n) = 2$, so every minimum proper coloring uses only colors $\{1, 2\}$, giving $\chi^+(C_n) = 3n/2$.
- **Counterexample & repair**: `Papers.arxiv_1602_03735.thm3_4_even_counterexample_cycle4` proves $\chi^+(C_4) = 6 \neq 10$, and `Papers.arxiv_1602_03735.maxChromaticSum_cycleGraph_of_even` proves $\chi^+(C_n) = 3n/2$ for all even $n \ge 2$.

### 5. Theorem 3.3 Proof Index Typo (`main.tex:148-149`, `arXiv:1602.03735v1`)

- **Discrepancy**: The proof constructs a bipartite extension using edges $v_{1+i} v_{n-i}$ for $1 \le i \le \frac{n}{2} - 1$; at $i = \frac{n}{2} - 1$ this connects $v_{n/2}$ and $v_{n/2+1}$, which are already adjacent in $P_n$. The theorem statement itself ($\chi'(P^x_{n,c}) = 3n/2$) is true and is proved in `Papers.arxiv_1602_03735.extMinChromaticSum_pathGraph_of_even` using the bipartite matching $(2j, (2j + 3) \bmod n)$.

### 6. Theorem 3.4(ii), Even $t = n/2$ Case (`main.tex:161`, `arXiv:1602.03735v1`; Lean prefix `thm3_8_*`)

- **Discrepancy**: Claims $\chi^+(C^x_{n,c}) = 5n/2 - 1$ when $t = n/2 \ge 3$ is even ($n \ge 6$). In fact, any independent set of size $t$ in $C_{2t}$ must be either the even vertices or the odd vertices, forcing any perfect matching disjoint from that color class to preserve the bipartition and make $C^x_{2t,c}$ bipartite ($\chi = 2$). Hence every $3$-chromatic extension has every color class of size at most $t - 1$, bounding every $3$-coloring sum by $5t - 3 = 5n/2 - 3$.
- **Counterexample & repair**: `Papers.arxiv_1602_03735.thm3_8_even_t_counterexample_cycle8` proves $\chi^+(C^x_{8,c}) = 17 \neq 19$, and `Papers.arxiv_1602_03735.extMaxChromaticSum_cycleGraph_of_even` proves $\chi^+(C^x_{n,c}) = 5n/2 - 3$ for all even $n \ge 6$ (both even and odd $t$).

### 7. Theorem 3.5 (`main.tex:178-188`, `arXiv:1602.03735v1`; Lean prefix `thm3_9_*`)

- **Discrepancy**: Claims every balanced bipartite graph (both parts of equal parity) has a complete degree-extension. When both parts have odd size and no edges are missing between the parts ($G \cong K_{n,m}$ with $n, m$ odd), $G^c = K_n \sqcup K_m$ consists of two odd cliques and admits no perfect matching. (In `main.tex:186-187`, both subcases 2(i) and 2(ii) also print "If $\ell$ is even", where 2(ii) intends $\ell$ odd.)
- **Counterexample & repair**: `Papers.arxiv_1602_03735.thm3_9_counterexample_k33` disproves the universal statement on $K_{3,3}$, and `Papers.arxiv_1602_03735.hasCompleteDegreeExtension_of_isBipartiteWith_iff` proves that $G$ admits $G^x_c$ iff $|X|$ is even or $G$ has at least one non-edge between $X$ and $Y$.

### 8. Theorem 4.2 (`main.tex:233-240`, `arXiv:1602.03735v1`)

- **Discrepancy**: Under the strict inequality $\delta(G) > n/2$, every finite nonempty graph contains a triangle (and hence is neither triangle-free nor bipartite), making the equivalence `isBipartite ↔ triangleFree` vacuous (`False ↔ False`), while $K_{r,r}$ has $\delta(K_{r,r}) = r = n/2 \ngtr n/2$.
- **Counterexample & repair**: `Papers.arxiv_1602_03735.thm4_2_vacuous_equiv_of_card_lt_two_mul_minDegree` and `thm4_2_counterexample_completeBipartite` establish the vacuity and $K_{r,r}$ failure; `isBipartite_iff_cliqueFree_three_of_card_le_two_mul_minDegree` and `isBipartite_iff_iso_completeBipartite_of_card_le_two_mul_minDegree` prove the sharp characterization under $\delta(G) \ge n/2$ ($n \ge 2$).

### 9. Theorem 4.4 (`main.tex:247-258`, `arXiv:1602.03735v1`)

- **Discrepancy**: The definition of $H$-gridlike cluster (`main.tex:247`) allows two copies of $H$ to *"merge at least one edge ... to share at least one common edge"*. Allowing two or more edges to be merged simultaneously can create odd cycles: merging two copies of $P_4$ along both $(0,1)$ and $(2,3)$ yields a graph containing $K_3$, increasing the chromatic number from $2$ to $3$.
- **Counterexample & repair**: `Papers.arxiv_1602_03735.thm4_4_multiEdge_counterexample` verifies this counterexample on $P_4$, while `Papers.arxiv_1602_03735.chromaticNumber_eq_of_isHTreelike` establishes $\chi(G^*) = \chi(H)$ for the inductive family `IsHTreelike H` built via single-vertex joins, single-edge joins, finite path bridges, and isomorphisms (matching the paper's proof).
