# Notes on Approximation Algorithms for Polynomial-Expansion and Low-Density Graphs

Lean 4 formalization of Sariel Har-Peled and Kent Quanrud, *Notes on Approximation Algorithms for
Polynomial-Expansion and Low-Density Graphs* (`arXiv:1603.03098`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Notes on Approximation Algorithms for Polynomial-Expansion and Low-Density Graphs*
- **Author(s)**: Sariel Har-Peled, Kent Quanrud
- **Copyright**: Copyright © 2016 Sariel Har-Peled, Kent Quanrud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1603.03098 (`arXiv:1603.03098`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every compiled definition, observation, lemma, theorem, and corollary in `main.tex` is formalized in `namespace Papers.arxiv_1603_03098` and proved unconditionally under standard Lean axioms, including the cited foundational results restated and proved in the paper (Plotkin–Rao–Smith Theorem 1.2, Nešetřil–Ossona de Mendez Theorem 1.3, and Henzinger–Klein–Rao–Subramanian Lemma 2.2). Three compiled statements in `arXiv:1603.03098` require minor precision adjustments as written; for each, we formalize and prove a compiling counterexample to the literal wording together with the sharp repaired theorem (see `## Formalization Notes` below).

## Modules

- `Papers/arxiv_1603_03098.lean` — public umbrella re-exporting all six submodules.
- `Papers/arxiv_1603_03098/Defs.lean` — core definitions and API lemmas for Sections 1–3 (`AreSeparate`, `IsBalancedSeparator`, `IsShallowMinor`, `HasShallowCliqueMinor`, `grad`, `HasPolyExpansionBound`, `IsVertexCover`, `totalExcess`, `IsStrictLambdaDivision`, `IsLambdaDivision`, `HasHereditarySeparator`, `Shadows`, `IsExposed`, `IsKExposed`, `density`, `IsSegment`, `SegmentAngleLe`).
- `Papers/arxiv_1603_03098/ShallowMinorBFS.lean` — balanced piece partitioning, giant-component dichotomy, induced BFS layers, and distance-preserving shallow branch-set builder (`exists_shallow_branch_set`).
- `Papers/arxiv_1603_03098/PolyExpansionSeparator.lean` — Section 1: unconditional proofs of Theorem 1.2 (`excluded_shallow_minor_separator`, `excluded_shallow_minor_separator_rounds`), Theorem 1.3 (`poly_expansion_separator`), and forest non-vacuity (`hasPolyExpansionBound_of_isAcyclic`, `poly_expansion_separator_nonvacuous`).
- `Papers/arxiv_1603_03098/Divisions.lean` — Section 2: cover excess identities, weak hyperfiniteness, counterexamples to literal Definition 2.1(i) and Lemma 2.2 (`not_strictLambdaDivision_pathGraph6_separatorTree`, `not_exists_strictLambdaDivision_completeAryTree`), Jordan centroid separators (`acyclic_exists_balanced_separator_le_one`, `hasHereditarySeparator_of_isAcyclic`), and repaired Lemma 2.2 (`hereditary_separator_exists_lambda_division`, `hereditary_separator_exists_lambda_division_of_pos`).
- `Papers/arxiv_1603_03098/ExposedIntervals.lean` — Section 3 (Part A): Observation 3.1 (`containing_sets_shadow`), segment/interval diameter and translation primitives, counterexample and sharp repair for Lemma 3.2 (`not_literal_overlapping_intervals_exposed_bound`, `overlapping_intervals_exposed_bound`, `overlapping_intervals_exposed_bound_symm`), and Lemma 3.3 (`exposed_intervals_common_point_card_le`, `exposed_intervals_common_point_card_le_sq`).
- `Papers/arxiv_1603_03098/ExposedSegments.lean` — Section 3 (Part B): Lemmas 3.4–3.8 (`exposed_segments_small_angles_card_le`, `exposed_segments_through_point_card_le`, `exposed_large_segments_intersecting_ball_card_le`, `exposed_segments_density_le`, `k_exposed_density_le`), counterexample to the literal `O(k σ^(-4))` wording of Corollary 3.9 (`not_literal_k_exposed_segments_density_pow_four`), repaired Corollary 3.9 (`k_exposed_segments_density_le`), and a nontrivial witness in `ℝ^2` (`exposed_segments_nonvacuous_R2`).

## Formalization Notes

All observations below refer to the compiled source `main.tex` (`arXiv:1603.03098`), and every counterexample and repaired theorem is proved under standard Lean axioms.

1. **Section 2 — Definition 2.1(i) and Lemma 2.2 (`main.tex:1400-1416`, `main.tex:1436-1446`, `arXiv:1603.03098`):**
   - *Observation:* Literal Definition 2.1(i) (`Papers.arxiv_1603_03098.IsStrictLambdaDivision`) requires that for *all* pairs of clusters `C, C' ∈ 𝒲`, the sets `C \ C'` and `C' \ C` have no edge between them. Even for `SimpleGraph.pathGraph 6`, the natural separator-tree cover `{{0, 1, 2}, {2, 3}, {3, 4, 5}}` built by the proof of Lemma 2.2 (`main.tex:1448-1476`) violates this pairwise condition on `{0, 1, 2}` and `{3, 4, 5}` across edge `2 - 3` (proved in `Papers.arxiv_1603_03098.not_strictLambdaDivision_pathGraph6_separatorTree`). More strongly, for every integer `λ : ℕ`, the finite rooted complete `(λ + 1)`-ary tree of height `λ` (`Papers.arxiv_1603_03098.completeAryTree (λ + 1) λ`) is acyclic (`completeAryTree_isAcyclic`) and hence has hereditary balanced separators of size `≤ 1` (`HasHereditarySeparator _ 1 0 0` via `hasHereditarySeparator_of_isAcyclic`), yet admits *no* `IsStrictLambdaDivision` of cluster size `≤ λ` regardless of total excess (proved in `Papers.arxiv_1603_03098.not_exists_strictLambdaDivision_completeAryTree`).
   - *Repair:* Replacing clause (i) with the standard edge-covering condition of Frederickson [F87] and Henzinger–Klein–Rao–Subramanian [HKRS97] (`∀ u v, G.Adj u v → ∃ C ∈ 𝒲, u ∈ C ∧ v ∈ C`, formalized as `Papers.arxiv_1603_03098.IsLambdaDivision`) preserves both interior-vertex neighborhood containment (`IsLambdaDivision.adj_mem_of_isInteriorVertex`) and weak hyperfiniteness (`IsLambdaDivision.interior_component_closedNhd_subset_cluster`), matches the recursive separator-tree construction in `main.tex:1448-1552`, and yields the full repaired Lemma 2.2 (`Papers.arxiv_1603_03098.hereditary_separator_exists_lambda_division`, valid for all `c > 0`, `α < 1`, `β ≥ 0`, `ε ∈ (0, 1/2]`, with all-`ε > 0` companion `hereditary_separator_exists_lambda_division_of_pos`).

2. **Section 3 — Lemma 3.2 (`\lemlab{n:s:intervals}`, `main.tex:1633-1641`, `arXiv:1603.03098`):**
   - *Observation:* The statement asserts `|l' - l| ≥ σ ‖I‖` and `|r' - r| ≥ σ ‖I'‖` for two overlapping mutually `σ`-exposed intervals `I = [l, r]` and `I' = [l', r']` without assuming `l ≤ l'`. Although the proof assumes `l ≤ l'` without loss of generality (`main.tex:1648`), the conclusion is asymmetric in `I` and `I'`: for `σ = 1/2`, `I = [10, 100]`, and `I' = [0, 11]`, the intervals overlap and mutually `(1/2)`-expose each other, yet `|0 - 10| = 10 < 45 = (1/2) * ‖I‖` (proved in `Papers.arxiv_1603_03098.not_literal_overlapping_intervals_exposed_bound`).
   - *Repair:* Adding the ordering hypothesis `l ≤ l'` yields the strict bounds `σ * (r - l) < l' - l` and `σ * (r' - l') < r' - r` (`Papers.arxiv_1603_03098.overlapping_intervals_exposed_bound`), together with the symmetric unordered disjunction (`Papers.arxiv_1603_03098.overlapping_intervals_exposed_bound_symm`). In Lemma 3.3 (`main.tex:1691`), using `‖I'_i‖` in place of the typographical index `‖I'_{i-1}‖` (and noting that no two-element decreasing right-endpoint pair can occur by Observation 3.1) yields both the sharp bound `2 * (⌈1 / σ⌉₊ + 1)` (`exposed_intervals_common_point_card_le`) and the `O(1 / σ^2)` form (`exposed_intervals_common_point_card_le_sq`).

3. **Section 3 — Corollary 3.9 (`main.tex:1901-1905`, `arXiv:1603.03098`):**
   - *Observation:* The statement writes a dimension-independent density bound `O(k σ^(-4))` for `(σ, k)`-exposed line segments in `ℝ^d` (matching `d = 1` from Lemma 3.7 with exponent `-2d - 2 = -4`). In dimension `d = 6`, for every constant `C > 0` and every `k : ℕ`, there exist `σ ∈ (0, 1)` and a `σ`-exposed (hence `(σ, k)`-exposed) finite family of parallel length-2 segments intersecting the unit ball whose density strictly exceeds `⌈C * max k 1 / σ^4⌉₊` (proved in `Papers.arxiv_1603_03098.not_literal_k_exposed_segments_density_pow_four`).
   - *Repair:* Combining Lemma 3.7 (`exposed_segments_density_le`) and Lemma 3.8 (`k_exposed_density_le`) gives the dimension-dependent bound `density ℒ ≤ (2k + 1) * ⌈(576^d * 96) / σ^(2d + 2)⌉₊` for every `d : ℕ`, `σ ∈ (0, 1)`, and `k : ℕ` (`Papers.arxiv_1603_03098.k_exposed_segments_density_le`).

## Statement Inventory

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1603_03098` | Status |
| :--- | :--- | :--- |
| Def. 1.1 (`\deflab{separator}`, L1285–1305) | `AreSeparate`, `IsBalancedSeparatorFor`, `IsBalancedSeparator` | Faithful |
| Shallow minors & grad (L1316–1348) | `IsShallowMinorModel`, `IsShallowMinor`, `HasShallowCliqueMinor`, `grad`, `HasPolyExpansionBound` | Faithful |
| Thm. 1.2 (`\thmlab{excluded-shallow-minor-separator}`, L1309–1321) | `excluded_shallow_minor_separator`, `excluded_shallow_minor_separator_rounds` | Faithful |
| Thm. 1.3 (`\TheoremDefExt{p:e:separator}`, L1324–1384) | `poly_expansion_separator`, `poly_expansion_separator_nonvacuous` | Faithful |
| Def. 2.1 (L1391–1416) & weak hyperfiniteness (L1419–1426) | `IsVertexCover`, `totalExcess`, `IsInteriorVertex`, `IsBoundaryVertex`, `IsStrictLambdaDivision`, `IsLambdaDivision`, `IsLambdaDivision.interior_component_closedNhd_subset_cluster` | Repaired (see Note 1) |
| Lem. 2.2 (L1436–1552) | `not_strictLambdaDivision_pathGraph6_separatorTree`, `not_exists_strictLambdaDivision_completeAryTree`, `hereditary_separator_exists_lambda_division`, `hereditary_separator_exists_lambda_division_of_pos` | Repaired (see Note 1) |
| Shadowing & `σ`-exposure (L1560–1587) | `Shadows`, `shadows_iff_forall_infDist_le`, `IsExposed` | Faithful |
| Obs. 3.1 (`\obslab{containing-sets-shadow}`, L1590–1595) | `containing_sets_shadow` | Faithful |
| Lem. 3.2 (`\lemlab{n:s:intervals}`, L1633–1657) | `not_literal_overlapping_intervals_exposed_bound`, `overlapping_intervals_exposed_bound`, `overlapping_intervals_exposed_bound_symm` | Repaired (see Note 2) |
| Lem. 3.3 (`\lemlab{int:low:density}`, L1659–1708) | `exposed_intervals_common_point_card_le`, `exposed_intervals_common_point_card_le_sq` | Faithful (sharpens `O(1/σ^2)` to `O(1/σ)`) |
| Lem. 3.4 (`\lemlab{small:angles}`, L1713–1803) | `exposed_segments_small_angles_card_le`, `exposed_segments_small_angles_card_le_sq` | Generalizes (arbitrary real inner product space) |
| Lem. 3.5 (`\lemlab{segs:through:p}`, L1805–1821) | `exposed_segments_through_point_card_le` | Faithful |
| Lem. 3.6 (`\lemlab{large:segments}`, L1825–1858) | `exposed_large_segments_intersecting_ball_card_le` | Faithful |
| Lem. 3.7 (L1862–1872) | `exposed_segments_density_le` | Faithful |
| `(σ, k)`-exposure & Lem. 3.8 (L1876–1899) | `IsKExposed`, `k_exposed_density_le` | Faithful |
| Cor. 3.9 (L1901–1905) | `not_literal_k_exposed_segments_density_pow_four`, `k_exposed_segments_density_le`, `exposed_segments_nonvacuous_R2` | Repaired (see Note 3) |

## Upstream Library Reuse

- `PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor`: `SimpleGraph.IsMinorModel`, `SimpleGraph.IsMinor`
- `PaperLib.Combinatorics.GraphMinor.Contraction`: `SimpleGraph.IsMinorModel.ncard_edgeSet_add_sum_branch_excess_le`
- `PaperLib.Combinatorics.SimpleGraph.Degeneracy`: `SimpleGraph.IsSubgraphDegenerate`, `SimpleGraph.IsSubgraphDegenerate.colorable_of_finite`, `SimpleGraph.IsAcyclic.isSubgraphDegenerate_one`, `SimpleGraph.IsSubgraphDegenerate.card_edgeFinset_induce_le`
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric`: `SimpleGraph.Adj.edist_le_edist_add_one`, `SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one`
- `CslibFrontier.Foundations.Analysis.Normed.CoveringNumber`: `Cslib.Metric.coveringNumber`, `Cslib.Metric.exists_cover_of_coveringNumber_lt_top`, `Cslib.Metric.coveringNumber_closedBall_toNat_le_three_pow`, `Cslib.Metric.packingNumber_closedBall_lt_top`
- `Mathlib`: `SimpleGraph`, `SimpleGraph.IsAcyclic`, `SimpleGraph.isAcyclic_iff_forall_isBridge`, `SimpleGraph.pathGraph`, `EuclideanSpace`, `InnerProductGeometry.angle`, `segment`, `Metric.diam`, `Metric.closedBall`, `Metric.infDist`, `Real.rpow`, `Real.log`, `Real.arcsin`
