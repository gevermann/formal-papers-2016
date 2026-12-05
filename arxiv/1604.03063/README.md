# Generalized Whitney Formulas for Broken Circuits in Ambigraphs and Matroids (`arXiv:1604.03063v3`)

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries,
and examples across all 8 sections of Darij Grinberg, *Generalized Whitney formulas for broken
circuits in ambigraphs and matroids* (`arXiv:1604.03063v3`, `chromatic.tex`, active `vershort`
configuration).

## Source & Attribution

- **Title**: *Generalized Whitney formulas for broken circuits in ambigraphs and matroids*
- **Author(s)**: Darij Grinberg
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/1604.03063 (`arXiv:1604.03063v3`, `chromatic.tex`, arXiv
  `math.CO`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Status

- **Formalized arXiv version**: `arXiv:1604.03063v3` (pinned to `chromatic.tex` in its active
  `vershort` configuration, Sections 1–8).
- **Axioms**: Every declaration in `Papers.arxiv_1604_03063` is proved unconditionally under
  **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Zero external axioms and
  zero `sorry`s are used.

## Formalization Notes

- **Abstract topological module setting (Section 6.4, Definition 6.33)**: The paper assumes that
  the family $(\alpha_f)_{f : V \to Y}$ in a topological $\mathbf{k}$-module $M$ is summable so
  that $\sum_{f : V \to Y} \alpha_f$ and every subsum are well-defined. The formalization encodes
  this directly via `∀ S : Set (V → Y), Summable (fun f : S ↦ α f.1)` in a Hausdorff topological
  `k`-module (`[T2Space M] [ContinuousAdd M] [ContinuousConstSMul k M]`), and proves via
  `MvPowerSeries.WithPiTopology` (`hasSum_formalSum_of_isCoeffFinite`) that every coefficientwise
  locally finite power-series sum satisfies this hypothesis.
- **Matroids with loops (Section 8, Definitions 8.17 and 8.19)**: Both the flat-lattice
  characteristic polynomial `tildeFlatCharPoly M` ($\widetilde{\chi}_M$, equal to `0` whenever
  `M.closure ∅ ≠ ∅`) and Mathlib's `Matroid.charPoly M` are proved equal on every finite matroid
  (loopless or loopy), and all generalized Whitney and Dahlberg–van Willigenburg theorems in
  Section 8 are stated and proved for both.

## Shared Mathematical Carriers

All main results are stated on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers inside
`namespace Papers.arxiv_1604_03063`:

- **Undirected simple graphs & chromatic polynomials**: `SimpleGraph V`, `SimpleGraph.Coloring`,
  `SimpleGraph.ConnectedComponent`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.IsAcyclic`,
  `SimpleGraph.deleteEdges`, and `SimpleGraph.chromaticPolynomial`
  (`PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial`).
- **Symmetric functions & formal power series**: `TauCeti.SymmetricFunction k`,
  `TauCeti.stableSymmetricSubmodule k n`, `TauCeti.stablePsum`, and `TauCeti.stablePsumPart`
  (`TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra`,
  `TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators`,
  `PaperLib.Combinatorics.SymmetricFunction.Bases`), bridged via `symmetricFunctionsAlgEquiv` to
  `MvPowerSeries ℕ+ k` (with `MvPowerSeries.WithPiTopology`) and `Nat.Partition`.
- **Directed graphs & transitive orientations**: `Digraph V`, `Digraph.arcSet`,
  `Digraph.IsLoopless`, `Digraph.IsTransitive`, and `Digraph.toSimpleGraphInclusive`
  (`PaperLib.Combinatorics.Digraph.Basic`,
  `PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation`).
- **Set partitions & noncommutative series**: `Setoid.IsPartition`, `Setoid.Partitions`,
  `Setoid.classes`, and `Setoid.mkClasses` (`Mathlib.Order.Setoid.Partition`), together with
  `NCPowerSeries k` and `ncSymmetricFunctions k` ($\Lambda_{\mathrm{NC}}$).
- **Matroids, deletions, flat lattices & cycle matroids**: `Matroid α`, `Matroid.Flat`,
  `Matroid.delete`, `Matroid.charPoly`, `Matroid.IsBrokenCircuit`, `Matroid.IsNBC`, and
  `(Graph.ofSimpleGraph G).cycleMatroid`
  (`PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial`,
  `PaperLib.Combinatorics.Graph.CycleMatroid`).

## Module Structure & Main Results

| Module | Sections in `arXiv:1604.03063v3` | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_1604_03063.GraphBrokenCircuits` | Sections 1.1, 1.4, 1.5, 2.1, 2.2 | `IsProperColoring` (`properColoringEquiv`), `IsVertexWalk`, `connCount`, `IsGraphCycle` & `IsGraphCircuit` (`isGraphCircuit_iff_exists_walk_isCycle`), `IsGraphBrokenCircuit`, `IsKFree`, `eqs`, `lem_Eqs_proper`, `lem_Eqs_circuit`, `lem_BC_nonempty`, `lem_NBCm_moeb` |
| `Papers.arxiv_1604_03063.SymmetricPowerSums` | Section 1.2 | `SeqPartition` (`seqPartitionEquivSigmaNatPartition`), `IsCoeffFinite`, `formalSum`, `symmetricFunctions`, `powerSum`, `powerSumSeq` |
| `Papers.arxiv_1604_03063.SymmetricFunctionBridge` | Section 1.2 | `symmetricFunctionsAlgEquiv` (`TauCeti.SymmetricFunction k ≃ₐ[k] symmetricFunctions k`), `symmetricFunctionsAlgEquiv_of_stablePsum`, `symmetricFunctionsAlgEquiv_of_stablePsumPart`, `symmetricFunctionsAlgEquiv_symm_powerSumSeq` |
| `Papers.arxiv_1604_03063.ChromaticSymmetric` | Sections 1.3–1.5, 2.1, 2.2 | `coloringMonomial`, `chromSym`, `chromSymFunc`, `chromSymStable`, `compPartition`, `compNatPartition`, `lem_eqs_sum`, `thm_chromsym_varis`, `cor_chromsym_K_free`, `cor_chromsym_NBC`, `thm_chromsym_empty` (and `TauCeti.SymmetricFunction` forms) |
| `Papers.arxiv_1604_03063.ChromaticPolynomial` | Section 3 | `lem_eqs_sum1`, `lem_chrompol_weak_varis`, `prop_poly0_field`, `cor_poly0_intdom`, `cor_poly0_eq`, `thm_chrompol_exist`, `thm_chrompol_varis`, `cor_chrompol_K_free`, `cor_chrompol_NBC`, `thm_chrompol_empty`, `lem_conn_forest`, `cor_chrompol_NBCfor` |
| `Papers.arxiv_1604_03063.TransitiveDigraphs` | Section 4 | `IsTwoPathFree`, `digraphArcEquiv`, `digraphClosedInterval`, `digraphEdgeLabel`, `twoPathBrokenCircuits`, `prop_digraph_twoPathFree_chrom`, `prop_digraph_twoPathFree_chrom_subdigraph` |
| `Papers.arxiv_1604_03063.Ambigraphs` | Section 5 | `Ambigraph`, `Ambigraph.IsSingleton`, `Ambigraph.IsCycle`, `Ambigraph.IsCircuit`, `Ambigraph.IsBrokenCircuit`, `lem_cancel`, `lem_ambiEqs_proper`, `lem_ambiEqs_union`, `lem_ambiEqs_circuit`, `lem_ambiEqs_no_bc`, `lem_ambiNBCm_moeb`, `ambiChromSym`, `ambiChromSymFunc`, `thm_ambichromsym_empty`, `thm_ambichromsym_varis`, `cor_ambichromsym_K_free`, `cor_ambichromsym_NBC`, `ambiChromPoly`, `thm_ambichrompol_exist`, `thm_ambichrompol_empty`, `thm_ambichrompol_varis`, `cor_ambichrompol_K_free`, `cor_ambichrompol_NBC` |
| `Papers.arxiv_1604_03063.WeightedChromaticSymmetric` | Sections 6.1, 6.2 | `weightedColoringMonomial`, `subsetWeight`, `weightedCompPartition`, `weightedCompNatPartition`, `lem_wEqs_sum`, `weightedChromSym`, `weightedChromSymFunc`, `thm_wchromsym_empty`, `thm_wchromsym_varis`, `cor_wchromsym_K_free`, `cor_wchromsym_NBC`, `weightedAmbiChromSym`, `weightedAmbiChromSymFunc`, `thm_wambichromsym_empty`, `thm_wambichromsym_varis`, `cor_wambichromsym_K_free`, `cor_wambichromsym_NBC` |
| `Papers.arxiv_1604_03063.NoncommutativeChromatic` | Section 6.3 | `NCPowerSeries`, `ncSymmetricFunctions`, `ncAbelianizeFun`, `thm_setpar_eqrel_a`, `setoidOfPartition`, `thm_setpar_eqrel_b`, `setoidEquivPartitions`, `thm_setpar_eqrel_c`, `ncPowerSum`, `prop_graph_setpar`, `graphListSetoid`, `graphListSetPartition`, `ncAmbiChromSym`, `lem_ncEqs_sum`, `thm_ncambichromsym_empty`, `thm_ncambichromsym_varis`, `cor_ncambichromsym_K_free`, `cor_ncambichromsym_NBC` |
| `Papers.arxiv_1604_03063.AbstractChromatic` | Sections 6.4, 7 | `genAmbiChrom`, `genEqsSum`, `thm_genambichromsym_empty`, `thm_genambichromsym_varis`, `cor_genambichromsym_K_free`, `cor_genambichromsym_NBC`, `thm_dahwil_gen`, `hasSum_formalSum_of_isCoeffFinite`, `thm_dahwil_graph`, `thm_dahwil_graph_fromEdgeSet`, `thm_dahwil_graph_symmetricFunction` |
| `Papers.arxiv_1604_03063.MatroidFlatsMobius` | Sections 8.1, 8.2, Prop. 8.26 | `matroidOfIndepAxioms`, `rk_eq_sSup_indep_ncard`, `IsKFlat`, `isFlat_iff_forall_isCircuit_sdiff_singleton`, `closure_eq_biInter_isFlat`, `posetMobius`, `moebius_inversion_zmodule`, `flatCharPoly`, `tildeFlatCharPoly` |
| `Papers.arxiv_1604_03063.MatroidCharPoly` | Sections 8.3, 8.4 | `IsMatroidBrokenCircuit`, `lem_matroid_nbc_moeb`, `thm_matroid_charpol_varis`, `thm_matroid_charpol_empty`, `cor_matroid_charpol_kFree`, `cor_matroid_charpol_nbc`, `cor_matroid_charpol_nbc_forest`, `thm_dahwil_matroid`, `thm_dahwil_matroid_charPoly` |
| `Papers.arxiv_1604_03063.GraphicalMatroid` | Examples 8.5 & 8.18 | `graphicalMatroid`, `graphicalMatroid_eq_cycleMatroid`, `instLooplessGraphicalMatroid`, `graphicalMatroid_rk_eq`, `graphicalMatroid_isCircuit_iff`, `graphicalMatroid_isFlat_edgeSet_inter_eqs`, `exists_coloring_edgeSet_inter_eqs_eq_of_isFlat`, `chromaticPolynomial_eq_X_pow_connCount_mul_flatCharPoly` |
