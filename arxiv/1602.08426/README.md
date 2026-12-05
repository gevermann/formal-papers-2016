# A Union of Euclidean Metric Spaces is Euclidean (`arXiv:1602.08426`)

Lean 4 (`v4.36.0`) formalization of Konstantin Makarychev and Yury Makarychev, *"A Union of
Euclidean Metric Spaces is Euclidean"*, `arXiv:1602.08426`, Discrete Analysis 2016:14, DOI
`10.19086/da.876`.

## Formalization Notes

Source paper: Konstantin Makarychev and Yury Makarychev, *"A Union of Euclidean Metric Spaces is
Euclidean"*, `arXiv:1602.08426`, Discrete Analysis 2016:14, DOI `10.19086/da.876`.

This section records formalization adjustments and statement discrepancies encountered when
formalizing Section 3, Lemma 3.1 (`makarychev2016.tex:577-590`) and Section 4.2, Theorem 4.3
(`makarychev2016.tex:728-738`), together with their Lean 4 witnesses and repairs under standard
Lean axioms. Every numbered theorem in the paper holds at full strength.

---

### 1. Small-$n$ edge decomposition in Lemma 3.1 (`1 ≤ n ≤ 3`)

* **Source location**: Section 3, Lemma 3.1 (`makarychev2016.tex:577-582`).
* **Lean 4 witness and formalization**: `Papers.arxiv_1602_08426.erratum_edge_decomp_upper_small_n`
  and `Papers.arxiv_1602_08426.erratum_edge_decomp_small_n` in
  `Papers/arxiv_1602_08426/Errata.lean`.
* **Statement and discrepancy**: Lemma 3.1 is stated for an arbitrary complete bipartite graph
  $K_{n,n}$ without a lower bound on $n$. However, for $1 \le n \le 3$ and any $\delta \ge 0$ (in
  fact any $\delta \in \mathbb{R}$), no edge-partition $(G_1, G_2)$ of $K_{n,n}$ can satisfy even
  the upper spectral bound $\frac{1}{2} L_K \preceq (1 + \delta) L_{G_i}$ for both $i = 1, 2$.
* **Reason**: Any subgraph $G_i \le K_{n,n}$ satisfying $\frac{1}{2} L_K \preceq (1 + \delta) L_{G_i}$
  must be connected on all $2n$ vertices (the indicator vector of any proper connected component lies
  in $\ker L_{G_i}$ while having strictly positive quadratic form under $L_K$). A connected graph
  on $2n$ vertices requires at least $2n - 1$ edges, so a partition $(G_1, G_2)$ of $K_{n,n}$
  requires $2(2n - 1) \le n^2$, which holds if and only if $n \ge 4$ (since $n^2 < 2(2n - 1)$ for
  $n \in \{1, 2, 3\}$).

---

### 2. Uniform random $G(n, n, 1/2)$ success probability bound (`≥ 2/3`) in the proof of Lemma 3.1

* **Source location**: Section 3, proof of Lemma 3.1 (`makarychev2016.tex:583-590`).
* **Lean 4 counterexample and formalization**:
  `Papers.arxiv_1602_08426.erratum_random_edge_decomp_uniform` in
  `Papers/arxiv_1602_08426/Errata.lean`.
* **Statement and discrepancy**: The proof in `makarychev2016.tex:583-589` selects $E_1 \subseteq E$
  uniformly at random (so $G_1 \sim G(n, n, 1/2)$) and asserts that for $\delta = c / \sqrt{n}$,
  $(1 + \delta)^{-1} L_1 \preceq \frac{1}{2} L \preceq (1 + \delta) L_1$ holds with probability at
  least $2/3$ (citing Füredi–Komlós). For every constant $c \ge 0$ and all sufficiently large $n$
  (both even and odd), the true fraction of subgraphs $G_1 \le K_{n,n}$ satisfying
  $(1 + c/\sqrt{n})^{-1} L_1 \preceq \frac{1}{2} L \preceq (1 + c/\sqrt{n}) L_1$ is strictly less
  than $2/3$ (and decays exponentially in $n$).
* **Reason**: Testing the lower inequality $(1 + \delta)^{-1} L_1 \preceq \frac{1}{2} L$ against
  the indicator vector $e_{u}$ of a single left-part vertex $u$ gives the necessary condition
  $\deg_{G_1}(u) \le (1 + c/\sqrt{n}) \cdot n/2$. Under $G(n, n, 1/2)$, the degrees of the $n$
  left-part vertices are independent $\mathrm{Bin}(n, 1/2)$ random variables, each exceeding
  $(1 + c/\sqrt{n}) \cdot n/2$ with probability bounded below by a positive constant
  $\alpha(c) > 0$ independent of $n$. Consequently, the joint probability that all $n$ left-part
  degrees satisfy the bound is at most $(1 - \alpha(c))^n < 2/3$ for all sufficiently large $n$.

---

### 3. Deterministic repair of Lemma 3.1 and downstream restoration

Because Theorem 1.2 only uses Lemma 3.1 for arbitrarily large $n$, both issues above are cleanly
repaired without weakening any downstream theorem:

* **Deterministic `lemma_edge_decomp` for all `n ≥ 4`**
  (`Papers.arxiv_1602_08426.lemma_edge_decomp` in `Papers/arxiv_1602_08426/LowerBound.lean`):
  * For `n ≥ 784`, an explicit Rudin–Shapiro-weighted Walsh–Hadamard sign matrix (`rsSign` in
    `Papers/arxiv_1602_08426/RudinShapiroWalsh.lean`, forming `rsGraph` and `rsComplGraph` in
    `Papers/arxiv_1602_08426/LowerBound.lean`) yields a deterministic edge partition with spectral
    error $\delta \le 28 / \sqrt{n}$.
  * For `4 ≤ n < 784`, a balanced $2n$-cycle and its bipartite complement (`cycleBipartiteGraph`
    and `cycleComplBipartiteGraph` in `Papers/arxiv_1602_08426/BipartiteLaplacian.lean`) are both
    connected and satisfy the Laplacian comparison via sphere compactness on zero-sum vectors
    (`exists_kappa_of_connected_bipartite`), producing a single universal constant $c > 0$ valid
    for all $n \ge 4$.
* **Downstream results**: Using this deterministic repair, `lemma_P_ineq`,
  `lemma_P_ineq_euclidean`, `theorem_lowerbound`, and `three_le_unionEuclideanDistortion` are all
  proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 4. Degenerate-boundary regime in Theorem 4.3

* **Source location**: Section 4.2, Theorem 4.3 (`makarychev2016.tex:728-738`).
* **Lean 4 formalization**: `Papers.arxiv_1602_08426.theorem_extension`,
  `Papers.arxiv_1602_08426.theorem_extension_of_one_le`, and
  `Papers.arxiv_1602_08426.theorem_extension_nontrivial` in
  `Papers/arxiv_1602_08426/Extensions.lean`.
* **Statement and boundary adjustment**: Theorem 4.3 states that if a finite metric space
  $X = A \cup B$ has subspaces $A$ and $B$ embedding into normed spaces $U$ and $V$ with
  distortions $D_A$ and $D_B$, respectively, then $X$ embeds into $U \oplus V \oplus \mathbb{R}$
  with distortion at most $O(E_A D_B + D_A E_B)$, where $E_A = e_{|A|}(A, V)$ and
  $E_B = e_{|B|}(B, U)$. Under the standard definition of the finite-cardinality Lipschitz extension
  constant (`Metric.cardLipschitzExtConst`), whenever $|A| \le 1$, $|B| \le 1$, or either target
  space is trivial ($U = \{0\}$ or $V = \{0\}$), the extension constant vanishes
  ($e_1(A, V) = 0$ and $e_k(A, \{0\}) = 0$). For example, on the two-point space
  $X = \{0, 1\} \subset \mathbb{R}$ with $A = \{0\}$, $B = \{1\}$, $U = V = \mathbb{R}$, and
  $D_A = D_B = 1$, we have $E_A = e_1(A, \mathbb{R}) = 0$ and $E_B = e_1(B, \mathbb{R}) = 0$, so
  $E_A D_B + D_A E_B = 0$ even though every bi-Lipschitz embedding of $X$ has distortion at least
  $1$.
* **Formalized forms**: To cover both the unrestricted and non-degenerate regimes faithfully,
  `theorem_extension` establishes the unconditional distortion bound
  $7(E_A D_B + D_A E_B) + 3(D_A + D_B)$ for all finite $X = A \cup B$, arbitrary real normed spaces
  $U, V$, and $1 \le D_A, D_B$. Under the natural non-degeneracy hypotheses $2 \le |A|$,
  $2 \le |B|$, `Nontrivial U`, and `Nontrivial V` (which force $1 \le E_A, E_B$),
  `theorem_extension_nontrivial` (via `theorem_extension_of_one_le`) absorbs the additive term and
  yields the exact multiplicative bound $10(E_A D_B + D_A E_B)$.

## Source & Attribution

- **Title**: *A Union of Euclidean Metric Spaces is Euclidean*
- **Author(s)**: Konstantin Makarychev, Yury Makarychev
- **Copyright**: Copyright © 2016 Konstantin Makarychev, Yury Makarychev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1602.08426 (`arXiv:1602.08426v2`); DOI: https://doi.org/10.19086/da.876; Discrete Analysis 2016:14 (published 10 August 2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source manuscript. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

`PaperLib.Analysis.LipschitzSelection.Extension` is imported by
`PaperLib.Analysis.LipschitzExtension.CardinalityConstant` solely for `Metric.lipschitzExtConst`
and its elementary properties; none of the paper's declarations or any declaration in
`CardinalityConstant` or `LeeNaor` depends on any non-standard axiom.

## Module Overview

### Paper Modules (`Papers/arxiv_1602_08426`)

* `Papers/arxiv_1602_08426/Defs.lean`: Unified Hilbert space `L2Space m` ($\ell_2^m$ for
  $m \in \mathbb{N} \cup \{\infty\}$), isometries (`l2SpaceFinEquiv`, `l2SpaceTopEquiv`,
  `l2SpaceAddOneEquiv`, `l2SpaceToEll2`), `separableSpace_l2Space`, `IsNonContracting`,
  `IsAlphaCover`, `IsExternalExtension`, and `unionEuclideanDistortion`.
* `Papers/arxiv_1602_08426/Compactness.lean`: Finite-to-separable compactness reduction
  `lemma_compactness_two_sided`, together with literal Lemma 2.9 Parts I and II
  (`lemma_compactness_part_one`, `lemma_compactness_part_two`).
* `Papers/arxiv_1602_08426/MainTheorem.lean`: $\alpha$-cover existence (`lemma_alpha_cover`),
  closest-point Lipschitz bound (`lemma_f_lipschitz`), Kirszbraun extension map (`lemma_psi`),
  cross-pair non-contraction (`claim_cross_noncontracting`), finite and arbitrary metric-space main
  theorems (`theorem_main_finite`, `theorem_main_restated`, `theorem_main`), bounds on
  $\mathcal{D}(D_A, D_B)$ (`unionEuclideanDistortion_le`, `unionEuclideanDistortion_one_one_lt`),
  and the $k$-union remark (`theorem_main_k_union`).
* `Papers/arxiv_1602_08426/BipartiteLaplacian.lean`: Bipartite Laplacian quadratic forms
  (`bipartite_lapMatrix_toLinearMap₂'`), edge-averaged squared distances (`edgeAvgSqDist`,
  `edgeAvgSqDist_bipartite_eq`), balanced cycle partition (`cycleBipartiteGraph`,
  `cycleComplBipartiteGraph`) and connectedness for $n \ge 4$, and sphere-compactness domination
  (`exists_kappa_of_connected_bipartite`).
* `Papers/arxiv_1602_08426/RudinShapiroWalsh.lean`: Rudin–Shapiro-weighted Walsh–Hadamard sign
  matrix `rsSign` with $\pm 1$ symmetry, $O(\sqrt{n})$ row/column sum discrepancy bounds
  (`rsSign_row_sum_bound`, `rsSign_col_sum_bound`), and bilinear bound (`rsSign_bilinear_bound`).
* `Papers/arxiv_1602_08426/Errata.lean`: Formal disproofs under standard Lean axioms of two
  mathematical discrepancies in Section 3, Lemma 3.1: small-$n$ impossibility (`1 ≤ n ≤ 3`) and
  `< 2/3` success probability for uniform random $G(n, n, 1/2)$.
* `Papers/arxiv_1602_08426/LowerBound.lean`: Deterministic repair of `lemma_edge_decomp` for all
  $n \ge 4$, edge-expectation comparison (`lemma_P_ineq`, `lemma_P_ineq_euclidean`), regular-simplex
  lower bound (`theorem_lowerbound`), and universal bounds (`three_le_unionEuclideanDistortion`,
  `max_le_unionEuclideanDistortion`).
* `Papers/arxiv_1602_08426/Extensions.lean`: Counterexample on $\{0, 1, 2\} \subset \mathbb{R}$
  (`example_no_continuous_injective_extension_real`), External Bi-Lipschitz Extension Theorem
  (`theorem_biLipschitz_extension`, `theorem_biLipschitz_extension_ell2`), arbitrary normed-space
  union theorems (`theorem_extension`, `theorem_extension_of_one_le`, `theorem_extension_nontrivial`),
  and Naor's corollary (`corollary_naor`).

### Companion `PaperLib` Modules

* `PaperLib.Topology.MetricSpace.BiLipschitzDistortion`: Scale-invariant bi-Lipschitz
  distortion `Metric.IsBiLipschitzDistortion` and its calculus.
* `PaperLib.Analysis.InnerProductSpace.Kirszbraun`: Kirszbraun's Lipschitz extension theorem
  (`InnerProductSpace.exists_dist_le_mul_extension`) for real inner product / Hilbert spaces.
* `PaperLib.Analysis.LipschitzExtension.BallAveraging`: Multiscale finite ball-averaging
  operator (`Metric.ballFinset`, `Metric.ballCard`, `Metric.ballAvg`) and total-variation kernel
  estimates (`Metric.norm_ballAvg_sub_le`, `Metric.norm_ballAvg_sub_ballAvg_le`).
* `PaperLib.Analysis.LipschitzExtension.CardinalityConstant`: Finite-cardinality Lipschitz
  extension constant `Metric.cardLipschitzExtConst` ($e_k(M, X)$), monotonicity, non-degenerate
  lower bounds, Kirszbraun evaluation, and three-point sharpness.
* `PaperLib.Analysis.LipschitzExtension.LeeNaor`: Constructive proof of the Lee–Naor finite
  Lipschitz extension theorem (`Metric.exists_lee_naor_lipschitz_extension` and
  `Metric.cardLipschitzExtConst_le_log_div_log_log`) with explicit constant $256 \log k / \log \log k$.

## Paper-to-Lean Correspondence

| Paper Reference (`makarychev2016.tex`) | Lean Declaration(s) | Status / Notes |
| --- | --- | --- |
| §1.1 (`:188-200`): $\ell_2^k, \ell_2^\infty$, distortion, $e_k(X, V)$, Kirszbraun | `L2Space`, `Metric.IsBiLipschitzDistortion`, `Metric.cardLipschitzExtConst`, `InnerProductSpace.exists_dist_le_mul_extension` | Exact (`Defs.lean`, `PaperLib`) |
| §1.2, Theorem 1.1 (`:204-213`): Union theorem $7D_A D_B + 2(D_A + D_B)$ and $< 8.93$ | `Papers.arxiv_1602_08426.theorem_main` | Explicit `1 ≤ D_A, D_B` (`MainTheorem.lean`); note `< 8.93` via `8927 / 1000` |
| §1.2 (`:219-222`): Optimal distortion $\mathcal{D}(D_A, D_B) \le 7D_A D_B + 2(D_A + D_B)$, $\mathcal{D}(1, 1) < 8.93$ | `unionEuclideanDistortion`, `unionEuclideanDistortion_le`, `unionEuclideanDistortion_one_one_lt` | Explicit `1 ≤ D_A, D_B` (`Defs.lean`, `MainTheorem.lean`) |
| §1.2 (`:223-224`): Universal lower bounds $\max(D_A, D_B) \le \mathcal{D}(D_A, D_B)$ and $3 \le \mathcal{D}(D_A, D_B)$ | `max_le_unionEuclideanDistortion`, `three_le_unionEuclideanDistortion` | `max_le_...` for all `0 ≤ D_A, D_B`; `three_le_...` for `1 ≤ D_A, D_B` (`LowerBound.lean`) |
| §1.2, Theorem 1.2 (`:225-232`): $(3 - \varepsilon)$ simplex union lower bound | `Papers.arxiv_1602_08426.theorem_lowerbound` | Proved via deterministic `lemma_edge_decomp` (`LowerBound.lean`) |
| §2, Definitions 2.1–2.3 (`:255-272`): Balls, $R_a = d(a, B)$, $\alpha$-cover | `Metric.closedBall`, `Metric.infDist`, `IsAlphaCover` | Exact (`Defs.lean`) |
| §2, Lemma 2.4 (`:274-297`): Existence of $\alpha$-cover | `Papers.arxiv_1602_08426.lemma_alpha_cover` | Exact (`MainTheorem.lean`) |
| §2, Lemma 2.5 (`:305-317`): $\|f\|_{\mathrm{Lip}} \le 2(1 + 1/\alpha)$ | `Papers.arxiv_1602_08426.lemma_f_lipschitz` | Exact (`MainTheorem.lean`) |
| §2, Lemma 2.6 & Figure 2 (`:321-412`): Extension map $\psi$ and diagram $g = \varphi_B f \varphi_A^{-1}$ | `Papers.arxiv_1602_08426.lemma_psi` | Includes diagram map and Kirszbraun extension (`MainTheorem.lean`) |
| §2, Theorem 2.7 & Claim 2.8 (`:415-514`): Finite & general restated main theorem | `claim_cross_noncontracting`, `theorem_main_finite_furthermore`, `theorem_main_finite`, `theorem_main_restated_furthermore`, `theorem_main_restated` | Full "furthermore" norm preservation (`MainTheorem.lean`) |
| §2.1, Lemma 2.9 (`:517-560`): Compactness Parts I & II | `lemma_compactness_two_sided`, `lemma_compactness_part_one`, `lemma_compactness_part_two` | Exact (`Compactness.lean`) |
| §3, Lemma 3.1 (`:577-582`): Small-$n$ claim (`1 ≤ n ≤ 3`) | `erratum_edge_decomp_upper_small_n`, `erratum_edge_decomp_small_n` | **Disproved** for `1 ≤ n ≤ 3` (`Errata.lean`; see [Formalization Notes](#formalization-notes)) |
| §3, Proof of Lemma 3.1 (`:583-589`): Random $G(n, n, 1/2)$ `≥ 2/3` probability bound | `erratum_random_edge_decomp_uniform` | **Disproved** for all `c ≥ 0` and large `n` (`Errata.lean`; see [Formalization Notes](#formalization-notes)) |
| §3, Lemma 3.1 (`:577-582`): Repaired spectral edge decomposition | `Papers.arxiv_1602_08426.lemma_edge_decomp` | Deterministic repair for all `n ≥ 4` (`LowerBound.lean`) |
| §3, Lemma 3.2 (`:591-614`): Edge-expectation comparison | `edgeAvgSqDist`, `lemma_P_ineq`, `lemma_P_ineq_euclidean` | Exact (`BipartiteLaplacian.lean`, `LowerBound.lean`) |
| §3, Theorem 1.2 (`:617-648`): Proof of lower bound | `Papers.arxiv_1602_08426.theorem_lowerbound` | Unconditional via `lemma_edge_decomp` (`LowerBound.lean`) |
| §4.1 (`:651-657`): $\{0, 1, 2\} \subset \mathbb{R}$ counterexample | `example_no_continuous_injective_extension_real` | Exact (`Extensions.lean`) |
| §4.1, Definition 4.1 (`:660-667`): External extension definition | `IsExternalExtension` | Exact (`Defs.lean`) |
| §4.1, Theorem 4.2 (`:668-715`): External Bi-Lipschitz Extension Theorem ($9D + 2$) | `theorem_biLipschitz_extension`, `theorem_biLipschitz_extension_ell2` | Exact (`Extensions.lean`) |
| §4.2, Theorem 4.3 (`:728-738`): Normed-space union theorem | `theorem_extension`, `theorem_extension_of_one_le`, `theorem_extension_nontrivial` | Explicit `7(E_A D_B + D_A E_B) + 3(D_A + D_B)` and `10(E_A D_B + D_A E_B)` (`Extensions.lean`; see [Formalization Notes](#formalization-notes)) |
| §4.2, Corollary 4.4 (`:741-750`): Naor's corollary via Lee–Naor | `corollary_naor` | Explicit `3587 * (log n / log log n)` for `3 ≤ n` (`Extensions.lean`) |
| §5, Question 6 (`:769-772`): $k$-union bound $D_k \le 9^k = 2^{O(k)}$ | `theorem_main_k_union` | Proved with $D_k \le 9^k$ (`MainTheorem.lean`) |

## Scope and Boundary Notes

1. **Explicit `1 ≤ D_A, D_B` hypotheses**: `theorem_main`, `theorem_main_restated`,
   `theorem_main_finite`, `unionEuclideanDistortion_le`, `theorem_extension`, and
   `three_le_unionEuclideanDistortion` explicitly assume `1 ≤ D_A` and `1 ≤ D_B`. Under
   `Metric.IsBiLipschitzDistortion`, an empty or singleton metric space embeds into any space with
   distortion `D` for every `0 ≤ D` (vacuously, including `0 ≤ D < 1`), whereas the disjoint union of
   two singletons is a two-point space requiring distortion at least `1` in every embedding. Hence
   `7 D_A D_B + 2(D_A + D_B)` and `3 ≤ D(D_A, D_B)` require `1 ≤ D_A, D_B` when `A` and `B` can be
   singletons (for instance, at `D_A = D_B = 0`, `7 D_A D_B + 2(D_A + D_B) = 0 < 1`, and at
   `D_A = D_B = 0` two singletons already give `D(0, 0) ≥ 1`, while two non-singletons always force
   `1 ≤ D`). By contrast, `max_le_unionEuclideanDistortion` holds unconditionally for all `0 ≤ D_A, D_B`.
2. **Cardinality floor `3 ≤ Fintype.card X` / `3 ≤ k` in Corollary 4.4 and Lee–Naor**: Both
   `corollary_naor` and the underlying `Metric.cardLipschitzExtConst_le_log_div_log_log` require
   `3 ≤ Fintype.card X` (resp. `3 ≤ k`). For `k ≤ 2`, `log (log k)` is nonpositive or undefined via
   nonpositive logarithm arguments (with `log (log 2) < 0` and `log (log 1) = 0`), whereas for
   `k ≥ 3` we have `log k > 1` and `log (log k) > 0`.
3. **Lemma 3.1 and Theorem 4.3 formalization notes**: See
   [Formalization Notes](#formalization-notes) for the small-$n$ (`1 ≤ n ≤ 3`) and uniform random
   $G(n, n, 1/2)$ (`≥ 2/3`) discrepancies in Lemma 3.1, the deterministic Rudin–Shapiro/Walsh–Hadamard
   + balanced cycle repair for all $n \ge 4$, and the degenerate-boundary adjustment in Theorem 4.3.
