# Formalization of `arXiv:1606.08193v2` — *From Chio Pivotal Condensation to the Matrix-Tree theorem*

- **Paper**: Darij Grinberg, Karthik Karnik, and Anya Zhang, *From Chio Pivotal Condensation to the Matrix-Tree theorem* ([arXiv:1606.08193](https://arxiv.org/abs/1606.08193), `arXiv:1606.08193v2`, revised May 7, 2026)
- **Source**: `kazh-gen.tex`
- **Lean module root**: `Papers.arxiv_1606_08193` (5 leaf modules under `Papers/arxiv_1606_08193/`)
- **Scope**: Complete, `sorry`-free formalization of all compiled definitions, theorems, propositions, lemmas, corollaries, remarks, and examples under standard Lean axioms. No external conjectures are assumed.

## Formalization Notes

All definitions, theorems, propositions, lemmas, corollaries, remarks, examples, and displayed identities in `kazh-gen.tex` (`arXiv:1606.08193v2`, revised May 7, 2026) hold verbatim as written with no statement discrepancies.

- **Indexing convention**: The paper's 1-based vertex/matrix index set `{1, ..., n}` (`1 ≤ n`) is modeled in Lean 4 by `Fin n`, with root index `n` represented by `lastIdx hn : Fin n` and the non-root indices `{1, ..., n - 1}` embedded via `castPredIdx : Fin (n - 1) → Fin n`.
- **Generality**: All algebraic identities are formalized over arbitrary commutative rings `K` (and rings / commutative monoids where weaker assumptions suffice), matching the paper's standing assumption, with the lifting step in Section 3.5 proved via the method of universal identities over `FractionRing (MvPolynomial (Fin n × Fin n) ℤ)`.

## Source & Attribution

- **Title**: *From Chio Pivotal Condensation to the Matrix-Tree theorem*
- **Author(s)**: Darij Grinberg, Karthik Karnik, Anya Zhang
- **Public Domain Dedication**: Dedicated to the public domain by the authors under CC0 1.0 Universal (no copyright restrictions are claimed in the source preprint).
- **Source**: [https://arxiv.org/abs/1606.08193](https://arxiv.org/abs/1606.08193) (`arXiv:1606.08193v2`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), legalcode: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind (see Section 4(b) of [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1606_08193/` and `README.md` are an AI-generated formalization adapted from the source preprint, translating its mathematical statements, definitions, and proofs into Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors is implied.

## Mathematical Overview

All public declarations live in `namespace Papers.arxiv_1606_08193`:

1. **Combinatorics of `n`-Potent Maps, Trees, and In-Arborescences (`NPotent.lean`)**:
   - Models `{1, ..., n}` (`1 ≤ n`) via `Fin n` with root `lastIdx hn` and predecessor inclusion `castPredIdx : Fin (n - 1) → Fin n`, together with `finSuccEquiv : Fin ((n - 1) + 1) ≃ Fin n`.
   - Defines `IsNPotent`, proves the pigeonhole iterate bound (`iterate_mem_image_range_lt`), finite stabilization (`iterate_sub_one_eq_lastIdx_iff`, `isNPotent_iff_image_iterate_sub_one`), computable enumeration (`nPotentFinset`), permutation separation (`IsNPotent.exists_perm_ne_and_ne`), and preimage cardinality `≥ 2` (`IsNPotent.two_le_card_filter_eq_lastIdx`).
   - Establishes the explicit bijections between `n`-potent maps, labeled trees (`nPotentEquivTree`), and rooted in-arborescences (`nPotentEquivInArborescence`), plus the `n = 3` classification examples.
2. **Kronecker Delta and Determinant Preliminaries (`DetPrelims.lean`)**:
   - Develops `kroneckerDelta` with simplification and weighted-sum APIs, the adjugate kernel lemma (`det_smul_eq_zero_of_mulVec_eq_zero`, `det_smul_eq_zero_of_mul_eq_zero`), last-column cofactor reduction (`det_eq_last_mul_det_castSucc`), row scaling (`det_mul_row_fn`), and multilinear row-sum determinant expansions (`det_row_sum_mul_eq_sum`, `det_row_sum_mul_eq_sum_fixed_last_succ`).
3. **Weights, Abutments, and the Auxiliary Matrix `Z_f` (`MatrixWeights.lean`)**:
   - Transports the cofactor and row-sum identities to `lastIdx` / `castPredIdx`, proves Kronecker delta stabilization (`kroneckerDelta_iterate_sub_one_eq`), defines `nPotentWeight` and `nPotentAbut` (proving both unit-inverse and erased-product forms), and defines `matZ` and `vecV` (`matZ_mulVec_vecV`), showing `(matZ hn f).det = 1` for `n`-potent maps and `0` for non-`n`-potent maps fixing `lastIdx`.
4. **Generalized and Classical Chio Pivotal Condensation (`ChioCondensation.lean`)**:
   - Proves the invertible-entry reduction over arbitrary fields and lifts via the method of universal identities over `FractionRing (MvPolynomial (Fin n × Fin n) ℤ)` to any commutative ring (`det_genChioMatrix_eq_zero` and `det_genChioMatrix_eq_nPotentAbut_mul_det`).
   - Specializes to classical Chio condensation (`det_chioMatrix_eq_pow_mul_det`), proves consistency with `TauCeti`'s `Matrix.mul_det_condensation_eq_pow_mul_det` under index reversal (`det_chioMatrix_eq_condensation`), formalizes the `3 × 3` examples, and states the signed Leibniz permutation-sum expansion (`det_genChioMatrix_leibniz`, Section 3.5, Footnote 11, Equation (17)).
5. **Super-Generalization and the Matrix-Tree Theorem (`MatrixTree.lean`)**:
   - Proves the two-matrix super-generalization (`det_supergenMatrix`, `det_supergenMatrix_subtype`), recovers the generalized Chio theorem (`det_genChioMatrix_of_det_supergenMatrix`), verifies the `n = 3` expansion (`example_supergen_fin3`), and deduces the directed Matrix-Tree Theorem (`det_groundedOutLaplacian`).
   - Bridges directly to `DirectedMultigraph.outLaplacianMatrix`, `DirectedMultigraph.arborescenceWeightSum` (`det_groundedOutLaplacian_eq_arborescenceWeightSum`), and labeled trees (`det_groundedOutLaplacian_eq_sum_trees`, `det_groundedOutLaplacian_eq_sum_trees_symm`), along with concrete joint non-vacuity witnesses over `ℤ` (`witness_mtt_fin3_int`) and `ZMod 6` (`witness_supergen_zmod6`).

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_1606_08193`:

| Paper Item (`kazh-gen.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1, Theorem 2.1 & Example 2.2 (lines 168–207) | `ChioCondensation.lean` | `chioMatrix`, `det_chioMatrix_eq_pow_mul_det`, `det_chioMatrix_eq_condensation`, `example_chio_fin3` |
| Sec. 2.2, Definition 2.3 & Example 2.4 (lines 246–272) | `NPotent.lean` | `IsNPotent`, `example_not_isNPotent_fin3_swap`, `example_not_isNPotent_fin3_nonfixed`, `example_isNPotent_fin3` |
| Sec. 2.2, Remark 2.5 (lines 274–284) | `NPotent.lean` | `nPotentEquivTree`, `nPotentEquivTree_apply_edgeFinset`, `completeDigraph`, `nPotentEquivInArborescence` |
| Sec. 2.2 & Sec. 4, Remark 2.6 (lines 286–295, 1714–1737) | `NPotent.lean` | `IsNPotent.exists_castPredIdx_eq_lastIdx`, `IsNPotent.two_le_card_filter_eq_lastIdx` |
| Sec. 2.2 & Sec. 4, Definition 2.7 & Remark 2.8 (lines 300–342, 1739–1806) | `MatrixWeights.lean` | `nPotentWeight`, `nPotentAbut`, `nPotentAbut_eq_unit_inv_mul_prod`, `mul_nPotentAbut_eq_prod`, `nPotentAbut_eq_prod_erase` |
| Sec. 2.2, Theorem 2.9 & Example 2.10 (lines 349–407) | `ChioCondensation.lean` | `genChioMatrix`, `det_genChioMatrix_eq_zero`, `det_genChioMatrix_eq_nPotentAbut_mul_det`, `example_genChio_fin3_isNPotent`, `example_genChio_fin3_not_isNPotent` |
| Sec. 2.3, Definition 2.11 (lines 421–429) | `DetPrelims.lean` | `kroneckerDelta`, `kroneckerDelta_self`, `kroneckerDelta_of_ne`, `sum_kroneckerDelta_mul` |
| Sec. 2.3 & 3.2, Theorem 2.12, Equation (1) & tree equivalence (lines 439–495, 740–887) | `MatrixTree.lean` | `outDeg`, `groundedOutLaplacian`, `det_groundedOutLaplacian`, `det_groundedOutLaplacian_eq_arborescenceWeightSum`, `det_groundedOutLaplacian_eq_sum_trees`, `det_groundedOutLaplacian_eq_sum_trees_symm`, `witness_mtt_fin3_int` |
| Sec. 2.4 & 3.1, Theorem 2.13, recovery & Example 2.14 (lines 506–571, 643–734) | `MatrixTree.lean` | `supergenMatrix`, `det_supergenMatrix`, `det_supergenMatrix_subtype`, `det_genChioMatrix_of_det_supergenMatrix`, `example_supergen_fin3`, `witness_supergen_zmod6` |
| Sec. 3.1 & Sec. 4, Lemma 3.1 & Lemma 3.2 (lines 581–641, 1808–1842) | `DetPrelims.lean`, `MatrixWeights.lean` | `det_row_sum_mul_eq_sum`, `det_row_sum_mul_eq_sum_fixed_last_succ`, `det_row_sum_mul_eq_sum_fixed_lastIdx` |
| Sec. 3.3 & Sec. 4, Propositions 3.3, 3.4, 3.5 & Lemma 3.7 (lines 895–1012, 1844–2010) | `NPotent.lean` | `iterate_mem_image_range_lt`, `iterate_sub_one_eq_lastIdx_iff`, `isNPotent_iff_image_iterate_sub_one`, `nPotentFinset`, `IsNPotent.exists_perm_ne_and_ne` |
| Sec. 3.3 & Sec. 4, Corollary 3.6 (lines 929–935, 2012–2041) | `MatrixWeights.lean` | `kroneckerDelta_iterate_sub_one_eq` |
| Sec. 3.4, Definition 3.8, Example 3.9, Propositions 3.10 & 3.13 (lines 1019–1138, 1165–1323) | `MatrixWeights.lean` | `matZ`, `example_matZ_fin4`, `vecV`, `vecVCol`, `matZ_mulVec_vecV`, `det_matZ_eq_one`, `det_matZ_eq_zero` |
| Sec. 3.4, Lemma 3.11 & Lemma 3.12, Equation (11) (lines 1145–1161) | `DetPrelims.lean`, `MatrixWeights.lean` | `det_smul_eq_zero_of_mulVec_eq_zero`, `det_smul_eq_zero_of_mul_eq_zero`, `det_eq_last_mul_det_castSucc`, `det_eq_lastIdx_mul_det_castPredIdx` |
| Sec. 3.5 & Sec. 4, Lemma 3.14 & Footnote 11 Equation (17) (lines 1329–1443, 2043–2063) | `DetPrelims.lean`, `ChioCondensation.lean` | `det_mul_row_fn`, `det_genChioMatrix_leibniz` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_1606_08193/NPotent.lean` | 646 |
| `Papers/arxiv_1606_08193/DetPrelims.lean` | 282 |
| `Papers/arxiv_1606_08193/MatrixWeights.lean` | 477 |
| `Papers/arxiv_1606_08193/ChioCondensation.lean` | 580 |
| `Papers/arxiv_1606_08193/MatrixTree.lean` | 835 |
| **Total (`Papers/arxiv_1606_08193/`)** | **2,820** |
