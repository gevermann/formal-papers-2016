# Sumsets as Unions of Sumsets of Subsets (`arXiv:1612.01929`)

Lean 4 formalization of Jordan S. Ellenberg's paper *"Sumsets as Unions of Sumsets of Subsets"* (`arXiv:1612.01929`, *Discrete Analysis* 2017:14).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Jordan S. Ellenberg, *"Sumsets as Unions of Sumsets of Subsets"* (`arXiv:1612.01929`, *Discrete Analysis* 2017:14; compiled source `ellenberg2017.tex`). All counterexamples below are formalized and machine-checked in `Papers/arxiv_1612_01929/Errata.lean`, and the amended statements are proved in `Papers/arxiv_1612_01929/MainTheorem.lean` and `Papers/arxiv_1612_01929/Corollaries.lean`.

### 1. Small-Dimension Exponential Upper Bounds (Lines 219, 231–234)

- **Source statement**: The Abstract (line 219) asserts that for any subsets $S, T \subseteq \mathbb{F}_q^n$, there exist $S' \subseteq S$ and $T' \subseteq T$ with $|S'| + |T'| < c_q^n$ for some $c_q < q$ and $(S' + T) \cup (S + T') = S + T$. Similarly, the Introduction display (lines 231–234) states that $M(\mathbb{F}_q^n) = 3 m_{(q-1)n/3}$ is bounded above by $c^n$ for some $c < q$.
- **Note**: Because $M(\mathbb{F}_q^n)$ carries the leading factor $3$, the unprefactored inequality $M(\mathbb{F}_q^n) \le c^n$ with $c < q$ fails at small dimensions:
  - At $n = 0$, $M(\mathbb{F}_q^0) = 3 > 1 = c^0$ for every $c \in \mathbb{R}$, and taking $S = T = \mathbb{F}_2^0 = \{0\}$ forces $|S'| + |T'| \ge 1 = c^0$ for any cover $(S' + T) \cup (S + T') = S + T$.
  - At $(q, n) = (2, 1)$, $M(\mathbb{F}_2^1) = 3 > 2 > c^1$ for all $c < 2$.
  - At $(q, n) = (3, 3)$, $M(\mathbb{F}_3^3) = 3 \cdot 10 = 30 > 27 > c^3$ for all $c < 3$.
- **Formalization**:
  - Counterexamples: `erratum_sumset_cover_zero_dim_counterexample` and `erratum_ellenbergGijswijtBound_small_dim_counterexamples` (`Papers/arxiv_1612_01929/Errata.lean`).
  - Amended statements (`Papers/arxiv_1612_01929/MainTheorem.lean`): both the uniform all-`n` bound with factor `3` (`exists_sumsetBound_le_three_mul_pow`, `exists_sumset_union_cover_le_three_mul_pow`) and the eventual strict bound for sufficiently large `n` (`exists_eventually_sumsetBound_lt_pow`, `exists_eventually_sumset_union_cover_lt_pow`) are proved unconditionally.

### 2. Characteristic-`2` Boundary Case in the 3-AP-Free Corollary (Lines 256–261)

- **Source statement**: Corollary 3 (lines 256–261, citing Ellenberg–Gijswijt) states that a subset $S \subseteq \mathbb{F}_q^n$ containing no three-term arithmetic progression has size at most $M(\mathbb{F}_q^n)$, arguing that for every proper subset $S' \subsetneq S$ and $s \in S \setminus S'$, $S' + S$ fails to contain $2s$.
- **Note**: In additive combinatorics, "no three-term arithmetic progression" can mean either (a) no solution to $x + z = 2y$ with $x \neq y$ (`ThreeAPFree`), or (b) no solution to $x + z = 2y$ with $x, y, z$ pairwise distinct. Under interpretation (b) when $\operatorname{char}(\mathbb{F}_q) = 2$:
  - Since $2y = 0$, $x + z = 2y \iff x = z$, so every subset $S \subseteq \mathbb{F}_2^n$ trivially contains no three pairwise distinct elements with $x + z = 2y$. Yet for $S = \mathbb{F}_2^4$, $|S| = 16 > 15 = M(\mathbb{F}_2^4)$.
  - Likewise, the proof claim that $2s \notin S' + S$ for $s \in S \setminus S'$ fails in characteristic $2$: in $\mathbb{F}_2^1$, taking $S = \{0, 1\}$, $S' = \{1\} \subsetneq S$, and $s = 0 \in S \setminus S'$, one has $2s = 0 = 1 + 1 \in S' + S$ and $S' + S = S + S$.
- **Formalization**:
  - Counterexamples: `erratum_cor3_char_two_counterexample` and `erratum_cor3_proof_double_counterexample` (`Papers/arxiv_1612_01929/Errata.lean`).
  - Amended statements (`Papers/arxiv_1612_01929/Corollaries.lean`): `ssubset_add_self_of_threeAPFree` and `card_le_sumsetBound_of_threeAPFree` hold over every finite field (including characteristic `2`) for `ThreeAPFree`; the distinct-triple versions `card_le_sumsetBound_of_distinct_threeAPFree` and `card_le_sumsetBound_of_distinct_threeAPFree_ringChar` include the sharp guard `(2 : F) ≠ 0` (respectively `ringChar F ≠ 2`).

### 3. Dimension Typo $M(\mathbb{F}_q^3)$ vs. $M(\mathbb{F}_q^n)$ in Question 7 (Lines 332–336)

- **Source statement**: Question 7 (lines 332–336) restates the multi-colored sum-free bound symmetrically: if $S, T, U \subseteq \mathbb{F}_q^n$ are such that $\{(s, t, u) \in S \times T \times U : s + t + u = 0\}$ forms a perfect matching between the three sets, then $|S| = |T| = |U|$ is printed as being at most $M(\mathbb{F}_q^3)$.
- **Note**: $M(\mathbb{F}_q^3)$ is a typographical slip for $M(\mathbb{F}_q^n)$ (the ambient dimension of $\mathbb{F}_q^n$, matching $\mathbb{F}_q^n \otimes \mathbb{F}_q^n \otimes \mathbb{F}_q^n$ on the same line). For $q = 2$ and $n = 26$, taking $S = \{e_0, \dots, e_{12}\}$, $T = \{e_{13}, \dots, e_{25}\}$, and $U = \{e_0 + e_{13}, \dots, e_{12} + e_{25}\}$ yields a zero-sum perfect matching of cardinality $13 > 12 = M(\mathbb{F}_2^3)$, while $13 \le M(\mathbb{F}_2^{26})$.
- **Formalization**:
  - Counterexample: `erratum_question7_dim_three_counterexample` (`Papers/arxiv_1612_01929/Errata.lean`).
  - Amended statement: `card_le_sumsetBound_of_zeroSum_perfectMatching` (`Papers/arxiv_1612_01929/Corollaries.lean`) proves `S.card = T.card ∧ T.card = U.card ∧ S.card ≤ sumsetBound F n`.

## Source & Attribution

- **Title**: *Sumsets as Unions of Sumsets of Subsets*
- **Author(s)**: Jordan S. Ellenberg
- **Copyright**: Copyright © 2016 Jordan S. Ellenberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1612.01929 (`arXiv:1612.01929`, submitted 2016-12-06, updated 2017-09-07); *Discrete Analysis* 2017:14 (published 2017-09-06), DOI `10.19086/da.2103`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All declarations in `Papers/arxiv_1612_01929/` and their supporting prerequisites in `PaperLib/LinearAlgebra/Matrix/Meshulam.lean` and `PaperLib/Combinatorics/Additive/CrootLevPach.lean` are proved **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Every formalizable mathematical statement in the compiled source `ellenberg2017.tex` (up to `\end{document}`) is formalized: the paper-specific results live inside `namespace Papers.arxiv_1612_01929`, while Theorem 5 (Meshulam's line-cover theorem) and the Croot–Lev–Pach polynomial rank machinery live in the shared `PaperLib` library (`namespace PaperLib.Matrix` and `namespace PaperLib.MvPolynomial`).

## Contents & Source Correspondence

All line numbers refer to `ellenberg2017.tex`:

| Source item (`ellenberg2017.tex`) | Lean declarations | Module |
|:--- |:--- |:--- |
| Intro ($M(\mathbb{F}_q^n) = 3m_{(q-1)n/3}$ and decay, lines 230–234) & Abstract (line 219) | `sumsetBound`, `sumsetBound_eq`, `exists_sumsetBound_le_three_mul_pow`, `exists_eventually_sumsetBound_lt_pow`, `exists_sumset_union_cover_le_three_mul_pow`, `exists_eventually_sumset_union_cover_lt_pow` | `Papers/arxiv_1612_01929/MainTheorem.lean` |
| Theorem 1 (lines 236–242, proof lines 277–319) | `exists_sumset_union_cover` | `Papers/arxiv_1612_01929/MainTheorem.lean` |
| Theorem 5 (Meshulam, lines 295–298; formalized in `PaperLib`) | `PaperLib.Matrix.exists_lexPivotFinset_lineCover`, `PaperLib.Matrix.exists_lexPivot_mem_lineCover_fin` | `PaperLib/LinearAlgebra/Matrix/Meshulam.lean` |
| Croot–Lev–Pach rank bound & truncated polynomial space (lines 277–283; formalized in `PaperLib`) | `PaperLib.MvPolynomial.vanishingTruncatedSpace`, `PaperLib.MvPolynomial.rank_matrix_eval_add_le`, `PaperLib.MvPolynomial.two_mul_truncatedMonomialCount_add_sub_le` | `PaperLib/Combinatorics/Additive/CrootLevPach.lean` |
| Corollary 2 (lines 246–251) | `exists_subset_add_self_eq` | `Papers/arxiv_1612_01929/Corollaries.lean` |
| Corollary 3 (3-AP-free bound, lines 256–261) | `ssubset_add_self_of_threeAPFree`, `card_le_sumsetBound_of_threeAPFree`, `card_le_sumsetBound_of_distinct_threeAPFree`, `card_le_sumsetBound_of_distinct_threeAPFree_ringChar` | `Papers/arxiv_1612_01929/Corollaries.lean` |
| Corollary 4 (lines 265–272) | `card_le_sumsetBound_of_unique_add`, `card_le_sumsetBound_of_ordered_unique_add` | `Papers/arxiv_1612_01929/Corollaries.lean` |
| Question 7 (symmetric zero-sum perfect matching, lines 332–336) | `card_le_sumsetBound_of_zeroSum_perfectMatching` (repaired to `sumsetBound F n`) | `Papers/arxiv_1612_01929/Corollaries.lean` |
| Question 8 (`g(N)` in `ZMod N`, Behrend lower bound, Fox–Sawin `o(N)` bound, line 341) | `cyclicSumsetCoverNumber`, `rothNumberNat_le_cyclicSumsetCoverNumber`, `eventually_rpow_le_cyclicSumsetCoverNumber`, `addCommGroup_triangle_removal`, `tendsto_cyclicSumsetCoverNumber_div_atTop`, `cyclicSumsetCoverNumber_isLittleO_id` | `Papers/arxiv_1612_01929/CyclicAnalogue.lean` |
| Formalization notes witnesses (lines 219, 231–234, 256–261, 332–336) | `erratum_sumset_cover_zero_dim_counterexample`, `erratum_ellenbergGijswijtBound_small_dim_counterexamples`, `erratum_cor3_char_two_counterexample`, `erratum_cor3_proof_double_counterexample`, `erratum_question7_dim_three_counterexample` | `Papers/arxiv_1612_01929/Errata.lean` |

See `## Formalization Notes` for details on the three statement discrepancies between the informal TeX statements and their precise hypotheses/bounds.
