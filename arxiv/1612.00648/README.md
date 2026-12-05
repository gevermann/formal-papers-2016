# Spectrum of a Class of Matrices and Its Applications (`arXiv:1612.00648v1`)

## Formalization Notes

The following four statement discrepancies appear in the compiled LaTeX source
`main.tex` (`arXiv:1612.00648v1`). Each entry cites the exact
compiled location, provides a compiling Lean 4 counterexample on genuine domain objects satisfying
the paper's hypotheses, and identifies the amended theorem in `Papers/arxiv_1612_00648/`.

### 1. Converse of Theorem 3.1 (`main.tex:656–660`)

- **Compiled statement (`arXiv:1612.00648v1`, line 659)**: Let `M` be a symmetric `n × n` matrix in
  block form `(3.1)` with quotient matrix `B = B(M)` and eigenvalues `μ₁ ≥ … ≥ μ_m`. The paper
  states that `μ₁, …, μ_m` are eigenvalues of `M` if and only if `B` is the equitable quotient matrix
  of `M`.
- **Note**: While the backward direction (equitable ⇒ `B(M).charpoly ∣ M.charpoly` and every
  `μ_i ∈ σ(M)`) holds (`IsEquitableBlockPartition.quotientEigenvaluesDesc_mem_spectrum`), the literal
  converse fails: eigenvalue inclusion `σ(B(M)) ⊆ σ(M)` (even with multiplicity, `B(M).charpoly ∣
  M.charpoly`) does not imply equitability, either for symmetric real matrices or for adjacency
  matrices of connected simple graphs.
- **Counterexamples**:
  - `QuotientSpectrum.lean`: `exists_isSymm_quotient_eigenvalues_mem_not_equitable` uses `M =
    diag(2, 0, -2, 3)` partitioned into `{0, 1, 2}` and `{3}` (`B(M) = diag(0, 3)`, whose
    eigenvalues `{0, 3}` are eigenvalues of `M`, while row sums of block `(1, 1)` are `2, 0, -2`).
  - `QuotientSpectrum.lean`: `exists_connected_simpleGraph_quotient_eigenvalues_mem_not_equitable`
    uses the connected `6`-cycle `C_6` partitioned into `{0, 2}` and `{1, 3, 4, 5}` (`B(A) = [[0,
    2], [1, 1]]` has characteristic polynomial `(λ - 2)(λ + 1) ∣ A(C_6).charpoly`, while block
    `(2, 1)` has row sums `2, 0, 0, 2`).
- **Amended characterizations (`QuotientSpectrum.lean`)**: Exact necessary and sufficient conditions
  are proved in `isEquitableBlockPartition_iff_mul_normalizedCharMatrix`,
  `isEquitableBlockPartition_iff_trace_sq_eq`, and
  `isEquitableBlockPartition_iff_exists_blockConst_eigenvectors` (requiring eigenvectors of `M`
  with eigenvalues `μ_i` to be constant on every block, as noted in Brouwer–Haemers).

### 2. Example 3.3 `(2)`, `(3)`, and `(5)` (`main.tex:609, 613, 620`)

- **Compiled statements (`arXiv:1612.00648v1`)**:
  - Line 613 (`(3)`): Prints `P_Q(λ) = ∏_{i=2}^{k+1} (λ - n_i + 2)^{n_i - 2} [λ ∏_{i=2}^{k+1} (λ - 2n_i + 3) - ∑_{i=2}^{k+1} (n_i - 1) ∏_{j ≠ i} (λ - 2n_j + 3)]`.
  - Lines 609 (`(2)`) and 620 (`(5)`): Print `(λ - n_i)^{n_i - 2}` and `(λ - 2n + n_i)^{n_i - 2}`
    without the product `∏_{i=2}^{k+1}` (although the spectrum summary at lines 629–630 lists `i ∈ {2, …, k+1}` for all blocks).
- **Note**:
  - In `(3)`, the `(1, 1)`-entry of `B(Q)` (line 577) is `n - 1`, so the leading factor inside the
    bracket is `λ - n + 1` (matching `P_{Q_D}(λ)` in `(6)`) rather than `λ`.
  - In `(2)` and `(5)`, omitting `∏_{i=2}^{k+1}` drops factors whenever multiple petals have `n_i ≥ 3`.
- **Counterexamples (`CliqueStar.lean`)**:
  - `cliqueStar_signlessLap_charpoly_paper_formula_counterexample`: on `k = 2` with `c = ![2, 3]`
    (`n = 4`), evaluating `P_Q(λ)` at `λ = 0` gives `3 ≠ 0`, giving a counterexample to the leading factor `λ`.
  - `cliqueStar_lap_charpoly_paper_formula_counterexample` and
    `cliqueStar_distLap_charpoly_paper_formula_counterexample`: on `k = 2` with `c = ![3, 3]`
    (`n = 5`), evaluating at `λ = 2` and `λ = 6` refutes the single-factor expressions for every
    `i : Fin 2`.
- **Amended theorems (`CliqueStar.lean`)**: `cliqueStar_charpoly_signlessLap`,
  `cliqueStar_charpoly_lap`, and `cliqueStar_charpoly_distLap`.

### 3. Proposition 4.1 (`main.tex:699–701`)

- **Compiled statement (`arXiv:1612.00648v1`, line 700)**: For the strongly connected components
  `\vec{G}_1, …, \vec{G}_t` of `\vec{G} - S`, there exists an ordering such that for `1 ≤ i ≤ t`
  and `v ∈ V(\vec{G}_i)`, "every tail of `v` is in `⋃_{j=1}^{i-1} \vec{G}_j`".
- **Note**: In any strongly connected component `\vec{G}_i` of size `≥ 2`, every vertex
  `v ∈ V(\vec{G}_i)` has at least one in-neighbor (tail) inside `\vec{G}_i` itself (as well as
  possible in-neighbors in `S`); the intended acyclic-condensation property restricts only to
  in-neighbors of `v` in `\vec{G} - S` lying outside `\vec{G}_i` (i.e. `j < i` for inter-component
  arcs `(u, v)` in `\vec{G} - S`).
- **Counterexample (`DigraphConnectivity.lean`)**:
  `not_exists_strict_scc_ordering_digraphK_four_one_two` verifies that
  `\vec{K}(4, 1, 2) ∈ Ω(4, 1)` (`1 ≤ k ≤ n - 2`, `1 ≤ p ≤ n - k - 1`) with its unique `1`-vertex
  cut `S` has a strongly connected component of size `2` in `\vec{G} - S`, so no ordering of SCCs
  satisfies the literal condition.
- **Amended theorem (`DigraphConnectivity.lean`)**: `scc_topological_ordering_induce_compl` proves
  the condensation topological ordering (inter-component arcs inside `\vec{G} - S` satisfy `j < i`),
  which is all Remark 4.2 (`exists_le_iso_digraphK_of_inOmega`) uses.

### 4. Equation `(5.4)` Coefficient (`main.tex:918`)

- **Compiled statement (`arXiv:1612.00648v1`, line 918)**: For `G ∈ \mathcal{C}(n, k)` (`1 ≤ k ≤ n - 2`),
  `q^D(K(n, k, 1))` is stated to be the largest root of
  `λ^3 - (5n - k - 6)λ^2 + (8n^2 - 19kn - 24n + 8k + 16)λ - 4n^3 + 2(k + 10)n^2 - 2(5k + 16)n + 12k + 16 = 0`.
- **Note**: Substituting `p = 1`, `q = n - k - 1` into the expanded cubic on lines 995–998
  yields the linear coefficient `8n^2 - 3kn - 24n + 8k + 16` rather than `8n^2 - 19kn - 24n + 8k + 16`.
- **Counterexample (`GraphConnectivity.lean`)**: `not_isRoot_literal_eq54_graphK_three_one_one`
  shows that `K(3, 1, 1) ∈ \mathcal{C}(3, 1)` (`P_3`) has
  `q^D(K(3, 1, 1)) = (7 + √17) / 2`, which evaluates the literal `-19kn` polynomial to
  `-48 · (7 + √17) / 2 ≠ 0`.
- **Amended theorems (`GraphConnectivity.lean`)**:
  `charpoly_quotientMatrix_distSignlessLapMatrix_graphK_one`,
  `distSignlessLapSpectralRadius_ge_of_inConnClass`, and `graph_connectivity_spectral_bounds`.

## Source & Attribution

- **Title**: *Spectrum of a class of matrices and its applications*
- **Author(s)**: Lihua You, Man Yang, Jinxi Li, Liyong Ren
- **Copyright**: Copyright © 2016 Lihua You, Man Yang, Jinxi Li, Liyong Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1612.00648 (`arXiv:1612.00648`); arXiv math.CO (2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, examples, conjecture resolution, and
theorems in `main.tex` (version `arXiv:1612.00648v1`). All proofs
are complete with zero `sorry`s and hold unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no extra axioms or unproven conjecture hypotheses.

Four compiled statement discrepancies in `arXiv:1612.00648v1` (Theorem 3.1 converse, Example 3.3
`(2)`/`(3)`/`(5)`, Proposition 4.1 SCC tail ordering, and eq. `(5.4)` coefficient) are documented
in `## Formalization Notes`, proved false by concrete compiling Lean counterexamples, and replaced by
their sharp amended forms.

## Module Structure & Source Mapping

| Source Section / Label | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (`defn21`, `lem22`, `cor23`, `lem24`) | `Preliminaries.lean` | `matrixLe`, `matrixLt`, `realSpectralRadius_mono`, `realSpectralRadius_lt_of_matrixLt`, `inf_matrixRowSum_le_realSpectralRadius`, `realSpectralRadius_le_sup_matrixRowSum`, `graphAdjSpectralRadius`, `graph_adj_signlessLap_mono`, `graph_dist_distSignlessLap_anti` |
| Sec. 1 & `cor23` (digraphs) | `DigraphSpectra.lean` | `digraphSignlessLapMatrix`, `digraphLapMatrix`, `digraphDistMatrix`, `digraphDistSignlessLapMatrix`, `digraphDistLapMatrix`, `digraph_perron_frobenius`, `digraph_adj_signlessLap_mono`, `digraph_dist_distSignlessLap_anti` |
| Sec. 2 (`cor25`, `cor26`) | `DigraphExtremal.lean` | `spectralRadii_top_loopless`, `digraph_complete_bounds`, `spectralRadii_directedCycle`, `digraph_cycle_bounds` |
| Sec. 3 (`defn31`, `lem32`, `lem34`, `con31`, `lem33`, `thm34`) | `QuotientSpectrum.lean` | `quotientMatrix`, `IsEquitableBlockPartition`, `IsEquitableBlockPartition.charpoly_quotientMatrix_dvd`, `affineOnesBlockMatrix`, `charpoly_affineOnesBlockMatrix`, `EquitableQuotientSpectralRadiusConjecture`, `equitableQuotientSpectralRadiusConjecture_holds`, `InterlacesDesc`, `TightlyInterlacesDesc`, `isEquitableBlockPartition_of_tightlyInterlacesDesc`, `isEquitableBlockPartition_iff_exists_blockConst_eigenvectors`, `exists_connected_simpleGraph_quotient_eigenvalues_mem_not_equitable` |
| Sec. 3 (`exam33`, `exam35`) | `Examples.lean` | `petersenGraph`, `petersenPartition`, `petersen_quotientMatrices`, `petersen_quotient_spectralRadii`, `petersen_spectralRadii`, `petersen_laplacian_quotient_ne`, `completeMultipartite_affineOnesBlockMatrices`, `completeMultipartite_charpoly_*`, `completeMultipartite_roots_lap`, `completeMultipartite_roots_distLap` |
| Sec. 3 (`exam36`) | `CliqueStar.lean` | `cliqueStarGraph`, `connected_cliqueStarGraph`, `cliqueStar_affineOnesBlockMatrices`, `cliqueStar_quotientMatrices`, `cliqueStar_charpoly_*`, `cliqueStar_roots_lap`, `cliqueStar_roots_distLap`, `cliqueStar_*_charpoly_paper_formula_counterexample` |
| Sec. 4 (`prop41`, `rem42`, `eq41`–`eq44`, `prop44`) | `DigraphConnectivity.lean` | `InOmega`, `digraphJoin`, `digraphK`, `inOmega_digraphK`, `scc_topological_ordering_induce_compl`, `not_exists_strict_scc_ordering_digraphK_four_one_two`, `exists_le_iso_digraphK_of_inOmega`, `digraph_connectivity_spectral_bounds`, `roots_charpoly_lapMatrix_digraphK`, `roots_charpoly_distLapMatrix_digraphK` |
| Sec. 5 (`rem51`) | `GraphK.lean` | `InConnClass`, `graphK`, `graphKJoinForm`, `inConnClass_graphK`, `graphKSymmIso`, `quotientMatrix_*_graphK`, `exists_le_iso_graphK_of_inConnClass` |
| Sec. 5 (`eq51`–`eq54`, `prop52`) | `GraphConnectivity.lean` | `graph_connectivity_spectral_bounds`, `distSignlessLapSpectralRadius_graphK_three_one_one`, `not_isRoot_literal_eq54_graphK_three_one_one`, `roots_charpoly_lapMatrix_graphK`, `roots_charpoly_distLapMatrix_graphK` |

## Umbrella Import

`Papers/arxiv_1612_00648.lean` exports all nine modules inside `namespace Papers.arxiv_1612_00648`.
