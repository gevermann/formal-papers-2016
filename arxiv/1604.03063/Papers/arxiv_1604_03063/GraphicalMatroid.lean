module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Generalized Whitney
   formulas for broken circuits in ambigraphs and matroids", arXiv:1604.03063v3,
   https://arxiv.org/abs/1604.03063v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Papers.arxiv_1604_03063.ChromaticPolynomial
public import Papers.arxiv_1604_03063.MatroidCharPoly

import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph

/-!
# The Graphical Matroid of a Finite Simple Graph and Its Characteristic Polynomial

This module formalizes the graphical (cycle) matroid of a finite simple graph, its structural
properties (looplessness, subset-rank formula in terms of connected components, circuit
characterization, and flat-coloring correspondence), its canonical identification with
`Graph.cycleMatroid` on `Graph.ofSimpleGraph G`, and the polynomial identity connecting the
characteristic polynomial of the graphical matroid to the chromatic polynomial of the graph from
Darij Grinberg, *Generalized Whitney formulas for broken circuits in ambigraphs and matroids*
(`arXiv:1604.03063v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_03063.connCount_le_of_reachable_imp`,
  `Papers.arxiv_1604_03063.connCount_anti`,
  `Papers.arxiv_1604_03063.connCount_eq_of_reachable_eq`,
  `Papers.arxiv_1604_03063.connCount_le_natCard`,
  `Papers.arxiv_1604_03063.connCount_eq_componentCount_ofSimpleGraph`: connected-component
  count bounds, order anti-monotonicity, and agreement with `Graph.componentCount`.
- `Papers.arxiv_1604_03063.graphicalIndepSets`,
  `Papers.arxiv_1604_03063.mem_graphicalIndepSets_iff_isAcyclic`,
  `Papers.arxiv_1604_03063.empty_mem_graphicalIndepSets`,
  `Papers.arxiv_1604_03063.graphicalIndepSets_subset`,
  `Papers.arxiv_1604_03063.graphicalIndepSets_augment`,
  `Papers.arxiv_1604_03063.graphicalMatroid`: independent-set family of circuit-free edge
  subsets, verification of the three finite matroid independence axioms, and the graphical
  matroid of a finite simple graph.
- `Papers.arxiv_1604_03063.graphicalMatroid_eq_cycleMatroid`: canonical equality between
  `graphicalMatroid G` and `(Graph.ofSimpleGraph G).cycleMatroid`.
- `Papers.arxiv_1604_03063.graphicalMatroid_loopless`,
  `Papers.arxiv_1604_03063.instLooplessGraphicalMatroid`,
  `Papers.arxiv_1604_03063.graphicalMatroid_rk_add_connCount`,
  `Papers.arxiv_1604_03063.graphicalMatroid_rk_eq`,
  `Papers.arxiv_1604_03063.graphicalMatroid_isCircuit_iff`,
  `Papers.arxiv_1604_03063.isMatroidBrokenCircuit_graphicalMatroid_iff`: looplessness,
  subset-rank formula $|V| - \mathrm{conn}(V, T)$, circuit characterization, and broken-circuit
  identification.
- `Papers.arxiv_1604_03063.graphicalMatroid_isFlat_edgeSet_inter_eqs`,
  `Papers.arxiv_1604_03063.exists_coloring_edgeSet_inter_eqs_eq_of_isFlat_of_embedding`,
  `Papers.arxiv_1604_03063.exists_coloring_edgeSet_inter_eqs_eq_of_isFlat`,
  `Papers.arxiv_1604_03063.exists_coloring_edgeSet_inter_eqs_eq_of_isFlat_of_enatCard_le`,
  `Papers.arxiv_1604_03063.exists_vertex_coloring_edgeSet_inter_eqs_eq_of_isFlat`,
  `Papers.arxiv_1604_03063.exists_nat_coloring_edgeSet_inter_eqs_eq_of_isFlat`,
  `Papers.arxiv_1604_03063.exists_ne_coloring_same_flat_graphicalMatroid`: flat-coloring
  characterization and non-injectivity of the coloring-to-flat map.
- `Papers.arxiv_1604_03063.chromaticPolynomial_eq_X_pow_connCount_mul_flatCharPoly`,
  `Papers.arxiv_1604_03063.chromaticPolynomial_eq_X_pow_connCount_mul_graphicalMatroid_charPoly`,
  `Papers.arxiv_1604_03063.chromaticPolynomial_eq_X_pow_connCount_mul_cycleMatroid_charPoly`:
  the identity $x^{\mathrm{conn}\,G} \cdot \chi_{(E, \mathcal{I})}(x) = \chi_G(x)$ on both
  `flatCharPoly` and `Matroid.charPoly` / `Graph.cycleMatroid`.
- `Papers.arxiv_1604_03063.graphicalMatroid_complete_fin3_witness`: intended-domain non-vacuity
  witness on the complete graph `⊤ : SimpleGraph (Fin 3)`.

## Source correspondence

In `chromatic.tex` (Sections 8.1 and 8.2):

- Example 8.5 (`exam.matroid.graphical`, `chromatic.tex:12332–12367`):
  - Construction and matroid axioms: `graphicalIndepSets`, `graphicalIndepSets_def`,
    `mem_graphicalIndepSets_iff`, `mem_graphicalIndepSets_iff_isAcyclic`,
    `empty_mem_graphicalIndepSets`, `graphicalIndepSets_subset`, `graphicalIndepSets_augment`,
    `graphicalMatroid`, `graphicalMatroid_def`, `graphicalMatroid_ground`,
    `graphicalMatroid_indep_iff`, `instFiniteGraphicalMatroid`,
    `graphicalMatroid_eq_cycleMatroid`.
  - Bullet 1 (looplessness): `graphicalMatroid_loopless`, `instLooplessGraphicalMatroid`,
    `ofSimpleGraph_cycleMatroid_loopless`.
  - Bullet 2 (rank formula): `connCount_le_natCard`, `connCount_anti`,
    `graphicalMatroid_rk_add_connCount`, `graphicalMatroid_rk_eq`,
    `graphicalMatroid_rk_ground_eq`, `ofSimpleGraph_cycleMatroid_rk_eq`.
  - Bullet 3 (circuits): `IsGraphCircuit.sdiff_singleton_mem_graphicalIndepSets`,
    `graphicalMatroid_isCircuit_iff`, `ofSimpleGraph_cycleMatroid_isCircuit_iff`,
    `isMatroidBrokenCircuit_graphicalMatroid_iff`.
  - Bullet 4 (flats and colorings): `graphicalMatroid_isFlat_edgeSet_inter_eqs`,
    `ofSimpleGraph_cycleMatroid_isFlat_edgeSet_inter_eqs`,
    `exists_coloring_edgeSet_inter_eqs_eq_of_isFlat_of_embedding`,
    `exists_coloring_edgeSet_inter_eqs_eq_of_isFlat`,
    `exists_coloring_edgeSet_inter_eqs_eq_of_isFlat_of_enatCard_le`,
    `exists_vertex_coloring_edgeSet_inter_eqs_eq_of_isFlat`,
    `exists_nat_coloring_edgeSet_inter_eqs_eq_of_isFlat`,
    `ofSimpleGraph_cycleMatroid_exists_coloring_of_isFlat`,
    `exists_ne_coloring_same_flat_graphicalMatroid`.
- Example 8.18 (`exam.matroid.charpol.graph`, `chromatic.tex:13136–13155`):
  `chromaticPolynomial_eq_X_pow_connCount_mul_flatCharPoly`,
  `chromaticPolynomial_eq_X_pow_connCount_mul_graphicalMatroid_charPoly`,
  `chromaticPolynomial_eq_X_pow_connCount_mul_cycleMatroid_charPoly`,
  `chromaticPolynomial_eq_X_pow_componentCount_mul_cycleMatroid_charPoly`.
-/

public section

open Set Polynomial

namespace Papers.arxiv_1604_03063

/-! ### 1. Connected-Component Count Bounds and Monotonicity -/

/-- If reachability in `H₂` implies reachability in `H₁` on a finite vertex type `V`, then `H₁`
has at most as many connected components as `H₂`. -/
theorem connCount_le_of_reachable_imp {V : Type*} [Finite V] {H₁ H₂ : SimpleGraph V}
    (h : ∀ ⦃u v : V⦄, H₂.Reachable u v → H₁.Reachable u v) :
    connCount H₁ ≤ connCount H₂ := by
  let φ : H₂.ConnectedComponent → H₁.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift H₁.connectedComponentMk
      (fun _ _ p _ ↦ SimpleGraph.ConnectedComponent.eq.mpr (h ⟨p⟩))
  have hsurj : Function.Surjective φ :=
    SimpleGraph.ConnectedComponent.ind fun v ↦ ⟨H₂.connectedComponentMk v, rfl⟩
  have : Finite H₂.ConnectedComponent :=
    Finite.of_surjective H₂.connectedComponentMk
      (SimpleGraph.ConnectedComponent.ind fun v ↦ ⟨v, rfl⟩)
  rw [connCount_def, connCount_def]
  exact Nat.card_le_card_of_surjective φ hsurj

/-- Adding edges to a simple graph on a finite vertex type cannot increase the number of
connected components. -/
theorem connCount_anti {V : Type*} [Finite V] {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) :
    connCount H₂ ≤ connCount H₁ :=
  connCount_le_of_reachable_imp fun _ _ hr ↦ hr.mono hle

/-- Two simple graphs on a finite vertex type with the same reachability relation have the same
connected-component count. -/
theorem connCount_eq_of_reachable_eq {V : Type*} [Finite V] {H₁ H₂ : SimpleGraph V}
    (h : H₁.Reachable = H₂.Reachable) : connCount H₁ = connCount H₂ :=
  le_antisymm (connCount_le_of_reachable_imp fun _ _ hr ↦ h ▸ hr)
    (connCount_le_of_reachable_imp fun _ _ hr ↦ h.symm ▸ hr)

/-- Every simple graph `H` on a finite vertex type `V` has at most `Nat.card V` connected
components. -/
theorem connCount_le_natCard {V : Type*} [Finite V] (H : SimpleGraph V) :
    connCount H ≤ Nat.card V := by
  simpa only [connCount_bot] using connCount_anti (bot_le : (⊥ : SimpleGraph V) ≤ H)

/-- For every simple graph `H`, `connCount H` coincides with the multigraph component count
`(Graph.ofSimpleGraph H).componentCount`. -/
theorem connCount_eq_componentCount_ofSimpleGraph {V : Type*} (H : SimpleGraph V) :
    connCount H = (Graph.ofSimpleGraph H).componentCount := by
  rw [connCount_def, Graph.componentCount_ofSimpleGraph]

/-! ### 2. Circuit-Free Edge Subsets and the Graphical Matroid -/

/-- The family of independent edge subsets of a simple graph `G`: subsets `T ⊆ G.edgeSet` that
contain no circuit of `G` as a subset. -/
def graphicalIndepSets {V : Type*} (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  { T | T ⊆ G.edgeSet ∧ ¬ ∃ C : Set (Sym2 V), IsGraphCircuit G C ∧ C ⊆ T }

/-- Unfolding equation for `graphicalIndepSets`. -/
theorem graphicalIndepSets_def {V : Type*} (G : SimpleGraph V) :
    graphicalIndepSets G =
      { T | T ⊆ G.edgeSet ∧ ¬ ∃ C : Set (Sym2 V), IsGraphCircuit G C ∧ C ⊆ T } := by
  rfl

@[simp, grind =]
theorem mem_graphicalIndepSets_iff {V : Type*} {G : SimpleGraph V} {T : Set (Sym2 V)} :
    T ∈ graphicalIndepSets G ↔
      T ⊆ G.edgeSet ∧ ¬ ∃ C : Set (Sym2 V), IsGraphCircuit G C ∧ C ⊆ T := by
  rfl

/-- For `T ⊆ G.edgeSet`, a set `C` is a circuit of `SimpleGraph.fromEdgeSet T` if and only if
`C` is a circuit of `G` contained in `T`. -/
theorem isGraphCircuit_fromEdgeSet_iff {V : Type*} {G : SimpleGraph V} {T C : Set (Sym2 V)}
    (hT : T ⊆ G.edgeSet) :
    IsGraphCircuit (SimpleGraph.fromEdgeSet T) C ↔ IsGraphCircuit G C ∧ C ⊆ T := by
  constructor
  · intro hC
    have hCT : C ⊆ T := by
      have hsub := hC.subset_edgeSet
      rwa [edgeSet_fromEdgeSet_of_subset hT] at hsub
    obtain ⟨vs, hvs, rfl⟩ := isGraphCircuit_iff.mp hC
    obtain ⟨hlen, hhead, hnodup, hadj⟩ := isGraphCycle_iff.mp hvs
    refine ⟨isGraphCircuit_iff.mpr ⟨vs, isGraphCycle_iff.mpr
      ⟨hlen, hhead, hnodup, fun i hi ↦ ?_⟩, rfl⟩, hCT⟩
    have he := hadj i hi
    rw [edgeSet_fromEdgeSet_of_subset hT] at he
    exact hT he
  · rintro ⟨hCG, hCT⟩
    obtain ⟨vs, hvs, rfl⟩ := isGraphCircuit_iff.mp hCG
    obtain ⟨hlen, hhead, hnodup, _⟩ := isGraphCycle_iff.mp hvs
    refine isGraphCircuit_iff.mpr ⟨vs, isGraphCycle_iff.mpr
      ⟨hlen, hhead, hnodup, fun i hi ↦ ?_⟩, rfl⟩
    rw [edgeSet_fromEdgeSet_of_subset hT]
    exact hCT (mem_cycleEdgeSet_iff.mpr ⟨i, hi, rfl⟩)

/-- A subset `T` belongs to `graphicalIndepSets G` if and only if `T ⊆ G.edgeSet` and the
spanning subgraph `SimpleGraph.fromEdgeSet T` is acyclic. -/
theorem mem_graphicalIndepSets_iff_isAcyclic {V : Type*} {G : SimpleGraph V}
    {T : Set (Sym2 V)} :
    T ∈ graphicalIndepSets G ↔ T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsAcyclic := by
  rw [mem_graphicalIndepSets_iff, isAcyclic_iff_not_exists_isGraphCircuit]
  refine and_congr_right fun hT ↦ not_congr ?_
  exact exists_congr fun C ↦ (isGraphCircuit_fromEdgeSet_iff hT).symm

private lemma fromEdgeSet_insert_eq_sup_edge {V : Type*} (u v : V) (T : Set (Sym2 V)) :
    SimpleGraph.fromEdgeSet (insert s(u, v) T) =
      SimpleGraph.fromEdgeSet T ⊔ SimpleGraph.edge u v := by
  ext x y
  simp only [SimpleGraph.fromEdgeSet_adj, mem_insert_iff, Sym2.eq_iff, SimpleGraph.sup_adj,
    SimpleGraph.edge_adj]
  tauto

private lemma isAcyclic_fromEdgeSet_insert_of_not_reachable {V : Type*} {T : Set (Sym2 V)}
    {u v : V} (hT : (SimpleGraph.fromEdgeSet T).IsAcyclic)
    (hnr : ¬ (SimpleGraph.fromEdgeSet T).Reachable u v) :
    (SimpleGraph.fromEdgeSet (insert s(u, v) T)).IsAcyclic := by
  rw [fromEdgeSet_insert_eq_sup_edge]
  exact hT.sup_edge_of_not_reachable hnr

/-- First matroid independence axiom for `graphicalIndepSets G`: the empty edge set contains no
circuits of `G`. -/
theorem empty_mem_graphicalIndepSets {V : Type*} (G : SimpleGraph V) :
    ∅ ∈ graphicalIndepSets G := by
  rw [mem_graphicalIndepSets_iff]
  refine ⟨empty_subset _, ?_⟩
  rintro ⟨C, hC, hC0⟩
  have h3 := hC.three_le_ncard
  have h0 : C.ncard = 0 := by rw [subset_empty_iff.mp hC0, ncard_empty]
  omega

/-- Second matroid independence axiom for `graphicalIndepSets G`: any subset of a circuit-free
edge subset is circuit-free. -/
theorem graphicalIndepSets_subset {V : Type*} {G : SimpleGraph V} {Y Z : Set (Sym2 V)}
    (hY : Y ∈ graphicalIndepSets G) (hZY : Z ⊆ Y) : Z ∈ graphicalIndepSets G := by
  rw [mem_graphicalIndepSets_iff] at hY ⊢
  exact ⟨hZY.trans hY.1, fun ⟨C, hC, hCZ⟩ ↦ hY.2 ⟨C, hC, hCZ.trans hZY⟩⟩

/-- Third matroid independence axiom (finite cardinality augmentation) for `graphicalIndepSets G`
on a finite vertex type `V`. -/
theorem graphicalIndepSets_augment {V : Type*} [Finite V] {G : SimpleGraph V}
    {T₁ T₂ : Set (Sym2 V)} (hT₁ : T₁ ∈ graphicalIndepSets G)
    (hT₂ : T₂ ∈ graphicalIndepSets G) (hlt : T₁.ncard < T₂.ncard) :
    ∃ e ∈ T₂ \ T₁, insert e T₁ ∈ graphicalIndepSets G := by
  obtain ⟨hT₁E, hT₁Acyc⟩ := mem_graphicalIndepSets_iff_isAcyclic.mp hT₁
  obtain ⟨hT₂E, hT₂Acyc⟩ := mem_graphicalIndepSets_iff_isAcyclic.mp hT₂
  have hcard₁ : connCount (SimpleGraph.fromEdgeSet T₁) + T₁.ncard = Nat.card V := by
    simpa only [edgeSet_fromEdgeSet_of_subset hT₁E] using
      connCount_add_ncard_edgeSet_of_isAcyclic hT₁Acyc
  have hcard₂ : connCount (SimpleGraph.fromEdgeSet T₂) + T₂.ncard = Nat.card V := by
    simpa only [edgeSet_fromEdgeSet_of_subset hT₂E] using
      connCount_add_ncard_edgeSet_of_isAcyclic hT₂Acyc
  have hconn_lt : connCount (SimpleGraph.fromEdgeSet T₂) <
      connCount (SimpleGraph.fromEdgeSet T₁) := by omega
  have hex : ∃ u v : V, s(u, v) ∈ T₂ ∧ ¬ (SimpleGraph.fromEdgeSet T₁).Reachable u v := by
    by_contra! hall
    have hreach : ∀ ⦃a b : V⦄,
        (SimpleGraph.fromEdgeSet T₂).Reachable a b →
          (SimpleGraph.fromEdgeSet T₁).Reachable a b := by
      intro a b hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj _ ih =>
        have hxyT₂ : s(x, y) ∈ T₂ := by
          have he := (SimpleGraph.fromEdgeSet T₂).mem_edgeSet.mpr hadj
          rwa [edgeSet_fromEdgeSet_of_subset hT₂E] at he
        exact (hall x y hxyT₂).trans ih
    exact hconn_lt.not_ge (connCount_le_of_reachable_imp hreach)
  obtain ⟨u, v, heT₂, hnr⟩ := hex
  have henotT₁ : s(u, v) ∉ T₁ := fun heT₁ ↦ hnr <| by
    have hadj₁ : (SimpleGraph.fromEdgeSet T₁).Adj u v := by
      rw [← SimpleGraph.mem_edgeSet, edgeSet_fromEdgeSet_of_subset hT₁E]
      exact heT₁
    exact hadj₁.reachable
  refine ⟨s(u, v), ⟨heT₂, henotT₁⟩, mem_graphicalIndepSets_iff_isAcyclic.mpr
    ⟨insert_subset (hT₂E heT₂) hT₁E,
      isAcyclic_fromEdgeSet_insert_of_not_reachable hT₁Acyc hnr⟩⟩

/-- The graphical (cycle) matroid of a finite simple graph `G`, constructed from its edge set
`G.edgeSet` and circuit-free edge subsets `graphicalIndepSets G` via `matroidOfIndepAxioms`. -/
noncomputable def graphicalMatroid {V : Type*} [Finite V] (G : SimpleGraph V) :
    Matroid (Sym2 V) :=
  matroidOfIndepAxioms G.edgeSet (Set.toFinite G.edgeSet) (graphicalIndepSets G)
    (fun _ hI ↦ (mem_graphicalIndepSets_iff.mp hI).1)
    (empty_mem_graphicalIndepSets G)
    (fun _ _ hY hZY ↦ graphicalIndepSets_subset hY hZY)
    (fun _ _ hT₁ hT₂ hlt ↦ graphicalIndepSets_augment hT₁ hT₂ hlt)

/-- Unfolding equation for `graphicalMatroid`. -/
theorem graphicalMatroid_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    graphicalMatroid G =
      matroidOfIndepAxioms G.edgeSet (Set.toFinite G.edgeSet) (graphicalIndepSets G)
        (fun _ hI ↦ (mem_graphicalIndepSets_iff.mp hI).1)
        (empty_mem_graphicalIndepSets G)
        (fun _ _ hY hZY ↦ graphicalIndepSets_subset hY hZY)
        (fun _ _ hT₁ hT₂ hlt ↦ graphicalIndepSets_augment hT₁ hT₂ hlt) := by
  rfl

/-- The ground set of `graphicalMatroid G` is `G.edgeSet`. -/
@[simp, grind =]
theorem graphicalMatroid_ground {V : Type*} [Finite V] (G : SimpleGraph V) :
    (graphicalMatroid G).E = G.edgeSet := by
  rw [graphicalMatroid_def, matroidOfIndepAxioms_ground]

/-- A set `T` is independent in `graphicalMatroid G` if and only if `T ∈ graphicalIndepSets G`. -/
@[simp, grind =]
theorem graphicalMatroid_indep_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {T : Set (Sym2 V)} :
    (graphicalMatroid G).Indep T ↔ T ∈ graphicalIndepSets G := by
  rw [graphicalMatroid_def, matroidOfIndepAxioms_indep_iff]

/-- Acyclic-subgraph characterization of independence in `graphicalMatroid G`. -/
theorem graphicalMatroid_indep_iff_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    {T : Set (Sym2 V)} :
    (graphicalMatroid G).Indep T ↔ T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsAcyclic := by
  rw [graphicalMatroid_indep_iff, mem_graphicalIndepSets_iff_isAcyclic]

/-- For every simple graph `G` on a finite vertex type `V`, `graphicalMatroid G` is a finite
matroid. -/
instance instFiniteGraphicalMatroid {V : Type*} [Finite V] (G : SimpleGraph V) :
    (graphicalMatroid G).Finite := by
  rw [graphicalMatroid_def]
  infer_instance

/-! ### 3. Canonical Identification with `Graph.cycleMatroid` -/

/-- Restricting the multigraph `Graph.ofSimpleGraph G` to an edge subset `T ⊆ G.edgeSet` yields
`Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet T)`. -/
theorem ofSimpleGraph_restrict_eq_fromEdgeSet {V : Type*} {G : SimpleGraph V}
    {T : Set (Sym2 V)} (hT : T ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).restrict T = Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet T) := by
  have hle : SimpleGraph.fromEdgeSet T ≤ G :=
    SimpleGraph.edgeSet_subset_edgeSet.mp (by rw [edgeSet_fromEdgeSet_of_subset hT]; exact hT)
  have hsdiff : G.deleteEdges (G.edgeSet \ T) = SimpleGraph.fromEdgeSet T := by
    simpa only [edgeSet_fromEdgeSet_of_subset hT] using G.deleteEdges_sdiff_eq_of_le hle
  rw [Graph.restrict_eq_deleteEdges, Graph.edgeSet_ofSimpleGraph, Graph.ofSimpleGraph_deleteEdges,
    hsdiff]

/-- Canonical bridge: for every finite simple graph `G`, `graphicalMatroid G` is equal to the
canonical cycle matroid `(Graph.ofSimpleGraph G).cycleMatroid`. -/
theorem graphicalMatroid_eq_cycleMatroid {V : Type*} [Finite V] (G : SimpleGraph V) :
    graphicalMatroid G = (Graph.ofSimpleGraph G).cycleMatroid := by
  refine Matroid.ext_indep (by simp) fun T hTE ↦ ?_
  have hT : T ⊆ G.edgeSet := by simpa only [graphicalMatroid_ground] using hTE
  rw [graphicalMatroid_indep_iff_isAcyclic, Graph.cycleMatroid_indep_iff,
    Graph.edgeSet_ofSimpleGraph, ofSimpleGraph_restrict_eq_fromEdgeSet hT,
    Graph.isForest_ofSimpleGraph_iff]

/-! ### 4. Looplessness, Subset Rank, Circuits, and Flats via Colorings -/

/-- The graphical matroid `graphicalMatroid G` of any finite simple graph `G` is loopless. -/
theorem graphicalMatroid_loopless {V : Type*} [Finite V] (G : SimpleGraph V) :
    (graphicalMatroid G).Loopless := by
  rw [loopless_iff_forall_mem_ground_indep_singleton]
  intro e he
  rw [graphicalMatroid_ground] at he
  rw [graphicalMatroid_indep_iff, mem_graphicalIndepSets_iff]
  refine ⟨singleton_subset_iff.mpr he, ?_⟩
  rintro ⟨C, hC, hCe⟩
  have h3 : 3 ≤ C.ncard := hC.three_le_ncard
  have h1 : C.ncard ≤ 1 := by
    simpa only [ncard_singleton] using ncard_le_ncard hCe (finite_singleton e)
  omega

/-- Looplessness typeclass instance for `graphicalMatroid G`. -/
instance instLooplessGraphicalMatroid {V : Type*} [Finite V] (G : SimpleGraph V) :
    (graphicalMatroid G).Loopless :=
  graphicalMatroid_loopless G

/-- Canonical `Graph.cycleMatroid` form of looplessness for a finite simple graph `G`. -/
theorem ofSimpleGraph_cycleMatroid_loopless {V : Type*} [Finite V] (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).cycleMatroid.Loopless :=
  graphicalMatroid_eq_cycleMatroid G ▸ graphicalMatroid_loopless G

/-- Non-truncated subset-rank identity for `graphicalMatroid G`: for every `T ⊆ G.edgeSet`,
`(graphicalMatroid G).rk T + connCount (SimpleGraph.fromEdgeSet T) = Nat.card V`. -/
theorem graphicalMatroid_rk_add_connCount {V : Type*} [Finite V] (G : SimpleGraph V)
    {T : Set (Sym2 V)} (hT : T ⊆ G.edgeSet) :
    (graphicalMatroid G).rk T + connCount (SimpleGraph.fromEdgeSet T) = Nat.card V := by
  have hTE : T ⊆ (graphicalMatroid G).E := by rwa [graphicalMatroid_ground]
  obtain ⟨S, hSInd, -, hST, hScard⟩ :=
    exists_indep_subset_rk_eq hTE (empty_mem_indep (graphicalMatroid G)) (empty_subset T)
  obtain ⟨hSE, hSAcyc⟩ := graphicalMatroid_indep_iff_isAcyclic.mp hSInd
  have hReach : (SimpleGraph.fromEdgeSet S).Reachable =
      (SimpleGraph.fromEdgeSet T).Reachable := by
    ext u v
    refine ⟨fun hr ↦ hr.mono (SimpleGraph.fromEdgeSet_mono hST), fun hr ↦ ?_⟩
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj _ ih =>
      have hxyT : s(x, y) ∈ T := by
        have he := (SimpleGraph.fromEdgeSet T).mem_edgeSet.mpr hadj
        rwa [edgeSet_fromEdgeSet_of_subset hT] at he
      have hxyS : (SimpleGraph.fromEdgeSet S).Reachable x y := by
        by_contra hnr
        have hxynotS : s(x, y) ∉ S := fun heS ↦ hnr <| by
          have hadjS : (SimpleGraph.fromEdgeSet S).Adj x y := by
            rw [← SimpleGraph.mem_edgeSet, edgeSet_fromEdgeSet_of_subset hSE]
            exact heS
          exact hadjS.reachable
        have hinsInd : (graphicalMatroid G).Indep (insert s(x, y) S) :=
          graphicalMatroid_indep_iff_isAcyclic.mpr
            ⟨insert_subset (hT hxyT) hSE,
              isAcyclic_fromEdgeSet_insert_of_not_reachable hSAcyc hnr⟩
        have hinsCard : (insert s(x, y) S).ncard = S.ncard + 1 :=
          ncard_insert_of_notMem hxynotS (Set.toFinite S)
        have hinsLe : (insert s(x, y) S).ncard ≤ (graphicalMatroid G).rk T := by
          rw [← rk_eq_ncard_of_indep hinsInd]
          exact rk_mono_subset (insert_subset hxyT hST)
        omega
      exact hxyS.trans ih
  have hConnEq : connCount (SimpleGraph.fromEdgeSet S) =
      connCount (SimpleGraph.fromEdgeSet T) :=
    connCount_eq_of_reachable_eq hReach
  have hSForest : connCount (SimpleGraph.fromEdgeSet S) = Nat.card V - S.ncard :=
    lem_conn_forest_fromEdgeSet
      (fun _ he ↦ mem_offDiagSym2_iff.mpr (G.not_isDiag_of_mem_edgeSet (hSE he)))
      (isAcyclic_iff_not_exists_isGraphCircuit.mp hSAcyc)
  have hSLe : S.ncard ≤ Nat.card V := by
    simpa only [edgeSet_fromEdgeSet_of_subset hSE] using
      ncard_edgeSet_le_natCard_of_isAcyclic hSAcyc
  omega

/-- Subset-rank formula for `graphicalMatroid G`: for every `T ⊆ G.edgeSet`,
`(graphicalMatroid G).rk T = Nat.card V - connCount (SimpleGraph.fromEdgeSet T)`. -/
theorem graphicalMatroid_rk_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    {T : Set (Sym2 V)} (hT : T ⊆ G.edgeSet) :
    (graphicalMatroid G).rk T = Nat.card V - connCount (SimpleGraph.fromEdgeSet T) := by
  have h := graphicalMatroid_rk_add_connCount G hT
  omega

/-- Full ground-set rank of `graphicalMatroid G`:
`(graphicalMatroid G).rk G.edgeSet = Nat.card V - connCount G`. -/
theorem graphicalMatroid_rk_ground_eq {V : Type*} [Finite V] (G : SimpleGraph V) :
    (graphicalMatroid G).rk G.edgeSet = Nat.card V - connCount G := by
  simpa only [SimpleGraph.fromEdgeSet_edgeSet] using graphicalMatroid_rk_eq G Subset.rfl

/-- Canonical `Graph.cycleMatroid` form of the subset-rank formula for `G : SimpleGraph V`. -/
theorem ofSimpleGraph_cycleMatroid_rk_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    {T : Set (Sym2 V)} (hT : T ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).cycleMatroid.rk T =
      Nat.card V - connCount (SimpleGraph.fromEdgeSet T) := by
  rw [← graphicalMatroid_eq_cycleMatroid]
  exact graphicalMatroid_rk_eq G hT

private lemma exists_append_cons_of_mem_edges {V : Type*} {G : SimpleGraph V} {e : Sym2 V} :
    ∀ {a b : V} (w : G.Walk a b), e ∈ w.edges →
      ∃ (x y : V) (hadj : G.Adj x y) (q : G.Walk a x) (r : G.Walk y b),
        e = s(x, y) ∧ w = q.append (.cons hadj r)
  | _, _, .nil, h => by simp at h
  | a, b, .cons hadj w', h => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
    rcases h with rfl | hw'
    · exact ⟨a, _, hadj, .nil, w', rfl, rfl⟩
    · obtain ⟨x, y, hxy, q, r, rfl, rfl⟩ := exists_append_cons_of_mem_edges w' hw'
      exact ⟨x, y, hxy, .cons hadj q, r, rfl, rfl⟩

private lemma isAcyclic_fromEdgeSet_edges_of_isPath {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} {s : G.Walk a b}, s.IsPath →
      (SimpleGraph.fromEdgeSet { e : Sym2 V | e ∈ s.edges }).IsAcyclic
  | _, _, .nil, _ => by
    simp [SimpleGraph.Walk.edges_nil, SimpleGraph.isAcyclic_bot]
  | a, _, @SimpleGraph.Walk.cons _ _ _ w _ hadj r, hs => by
    have hr : r.IsPath := hs.of_cons
    have ha_notMem : a ∉ r.support :=
      (List.nodup_cons.mp ((SimpleGraph.Walk.isPath_def _).mp hs)).1
    let Er : Set (Sym2 V) := { e : Sym2 V | e ∈ r.edges }
    have hEr_sub : Er ⊆ G.edgeSet := fun _ he ↦ r.edges_subset_edgeSet he
    have hEr_acyc : (SimpleGraph.fromEdgeSet Er).IsAcyclic :=
      isAcyclic_fromEdgeSet_edges_of_isPath hr
    have hnr : ¬ (SimpleGraph.fromEdgeSet Er).Reachable a w := by
      rintro ⟨q⟩
      cases q with
      | nil => exact G.ne_of_adj hadj rfl
      | @cons _ z _ h₁ _ =>
        have heEr : s(a, z) ∈ Er := by
          have he := (SimpleGraph.fromEdgeSet Er).mem_edgeSet.mpr h₁
          rwa [edgeSet_fromEdgeSet_of_subset hEr_sub] at he
        exact ha_notMem (r.fst_mem_support_of_mem_edges heEr)
    have hset : ({ e : Sym2 V | e ∈ (SimpleGraph.Walk.cons hadj r).edges } : Set (Sym2 V)) =
        insert s(a, w) Er := by
      ext e
      simp [Er]
    rw [hset]
    exact isAcyclic_fromEdgeSet_insert_of_not_reachable hEr_acyc hnr

/-- Deleting any single edge `e ∈ C` from a circuit `C` of `G` yields an edge set in
`graphicalIndepSets G`. -/
theorem IsGraphCircuit.sdiff_singleton_mem_graphicalIndepSets {V : Type*} {G : SimpleGraph V}
    {C : Set (Sym2 V)} {e : Sym2 V} (hC : IsGraphCircuit G C) (he : e ∈ C) :
    C \ {e} ∈ graphicalIndepSets G := by
  obtain ⟨u, p, hp, rfl⟩ := isGraphCircuit_iff_exists_walk_isCycle.mp hC
  obtain ⟨x, y, hadj, q, r, rfl, hp_eq⟩ := exists_append_cons_of_mem_edges p he
  let s : G.Walk y x := r.append q
  have hnodup_edges : (q.edges ++ s(x, y) :: r.edges).Nodup := by
    simpa only [hp_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons] using
      hp.edges_nodup
  have he_not_q : s(x, y) ∉ q.edges := fun hq ↦
    List.disjoint_of_nodup_append hnodup_edges hq List.mem_cons_self
  have he_not_r : s(x, y) ∉ r.edges :=
    (List.nodup_cons.mp (List.nodup_append.mp hnodup_edges).2.1).1
  have hp_drop : (q.append (.cons hadj r)).support.dropLast.Nodup :=
    hp_eq ▸ hp.nodup_dropLast_support
  have hdrop_eq : (q.append (.cons hadj r)).support.dropLast =
      q.support ++ r.support.dropLast := by
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
      List.dropLast_append_of_ne_nil r.support_ne_nil]
  rw [hdrop_eq] at hp_drop
  have hs_path : s.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append_eq_support_dropLast_append]
    exact List.perm_append_comm.nodup_iff.mp hp_drop
  have hs_edges :
      ({ d : Sym2 V | d ∈ p.edges } \ {s(x, y)} : Set (Sym2 V)) =
        { d : Sym2 V | d ∈ s.edges } := by
    ext d
    simp only [hp_eq, s, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      List.mem_append, List.mem_cons, mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hdq | rfl | hdr, hne⟩
      · exact Or.inr hdq
      · exact (hne rfl).elim
      · exact Or.inl hdr
    · rintro (hdr | hdq)
      · exact ⟨Or.inr (Or.inr hdr), fun hEq ↦ he_not_r (hEq ▸ hdr)⟩
      · exact ⟨Or.inl hdq, fun hEq ↦ he_not_q (hEq ▸ hdq)⟩
  refine mem_graphicalIndepSets_iff_isAcyclic.mpr ⟨sdiff_subset.trans hC.subset_edgeSet, ?_⟩
  rw [hs_edges]
  exact isAcyclic_fromEdgeSet_edges_of_isPath hs_path

/-- The circuits of `graphicalMatroid G` are precisely the graph circuits `IsGraphCircuit G C` of
`G`. -/
theorem graphicalMatroid_isCircuit_iff {V : Type*} [Finite V] (G : SimpleGraph V)
    (C : Set (Sym2 V)) :
    (graphicalMatroid G).IsCircuit C ↔ IsGraphCircuit G C := by
  rw [isCircuit_iff_minimal_not_indep]
  constructor
  · rintro ⟨⟨hCE, hnotInd⟩, hmin⟩
    rw [graphicalMatroid_ground] at hCE
    rw [graphicalMatroid_indep_iff, mem_graphicalIndepSets_iff, not_and_or] at hnotInd
    have hex : ∃ D, IsGraphCircuit G D ∧ D ⊆ C := by
      rcases hnotInd with hnotE | hnotFree
      · exact (hnotE hCE).elim
      · exact not_not.mp hnotFree
    obtain ⟨D, hD, hDC⟩ := hex
    have hDdep : D ⊆ (graphicalMatroid G).E ∧ ¬ (graphicalMatroid G).Indep D := by
      rw [graphicalMatroid_ground, graphicalMatroid_indep_iff, mem_graphicalIndepSets_iff]
      exact ⟨hD.subset_edgeSet, fun ⟨_, hno⟩ ↦ hno ⟨D, hD, Subset.rfl⟩⟩
    have hCD : C ⊆ D := hmin hDdep hDC
    exact Subset.antisymm hDC hCD ▸ hD
  · intro hC
    refine ⟨?_, fun D ⟨_, hDnotInd⟩ hDC ↦ ?_⟩
    · dsimp only
      rw [graphicalMatroid_ground, graphicalMatroid_indep_iff, mem_graphicalIndepSets_iff]
      exact ⟨hC.subset_edgeSet, fun ⟨_, hno⟩ ↦ hno ⟨C, hC, Subset.rfl⟩⟩
    · by_contra hnotCD
      obtain ⟨e, heC, heD⟩ := not_subset.mp hnotCD
      have hDsdiff : D ⊆ C \ {e} := fun x hxD ↦ ⟨hDC hxD, fun hxe ↦ heD (hxe ▸ hxD)⟩
      have hCind : C \ {e} ∈ graphicalIndepSets G :=
        hC.sdiff_singleton_mem_graphicalIndepSets heC
      exact hDnotInd (graphicalMatroid_indep_iff.mpr (graphicalIndepSets_subset hCind hDsdiff))

/-- Canonical `Graph.cycleMatroid` form of the circuit characterization for `G : SimpleGraph V`. -/
theorem ofSimpleGraph_cycleMatroid_isCircuit_iff {V : Type*} [Finite V] (G : SimpleGraph V)
    (C : Set (Sym2 V)) :
    (Graph.ofSimpleGraph G).cycleMatroid.IsCircuit C ↔ IsGraphCircuit G C := by
  rw [← graphicalMatroid_eq_cycleMatroid]
  exact graphicalMatroid_isCircuit_iff G C

/-- Under the ground-set identification `(graphicalMatroid G).E = G.edgeSet`, matroid broken
circuits of `graphicalMatroid G` coincide with graph broken circuits `IsGraphBrokenCircuit G`. -/
theorem isMatroidBrokenCircuit_graphicalMatroid_iff {V L : Type*} [Finite V] [LinearOrder L]
    (G : SimpleGraph V) (ℓ : G.edgeSet → L) (K : Set (Sym2 V)) :
    IsMatroidBrokenCircuit (graphicalMatroid G)
        (fun e ↦ ℓ ⟨e.1, (graphicalMatroid_ground G).subset e.2⟩) K ↔
      IsGraphBrokenCircuit G ℓ K := by
  rw [isMatroidBrokenCircuit_def, isGraphBrokenCircuit_iff]
  refine exists_congr fun C ↦ and_congr (graphicalMatroid_isCircuit_iff G C) ?_
  constructor
  · rintro ⟨e, heC, heMax, hK⟩
    refine ⟨⟨e.1, (graphicalMatroid_ground G).subset e.2⟩, heC, fun e' he'C hle ↦ ?_, hK⟩
    have hEq := heMax ⟨e'.1, (graphicalMatroid_ground G).symm.subset e'.2⟩ he'C hle
    exact Subtype.ext (congrArg (Subtype.val : (graphicalMatroid G).E → Sym2 V) hEq)
  · rintro ⟨e, heC, heMax, hK⟩
    refine ⟨⟨e.1, (graphicalMatroid_ground G).symm.subset e.2⟩, heC, fun e' he'C hle ↦ ?_, hK⟩
    have hEq := heMax ⟨e'.1, (graphicalMatroid_ground G).subset e'.2⟩ he'C hle
    exact Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) hEq)

/-- For every finite simple graph `G` and every `X`-coloring `f : V → X`, the monochromatic edge
set `G.edgeSet ∩ eqs f` is a flat of `graphicalMatroid G`. -/
theorem graphicalMatroid_isFlat_edgeSet_inter_eqs {V X : Type*} [Finite V] (G : SimpleGraph V)
    (f : V → X) :
    (graphicalMatroid G).IsFlat (G.edgeSet ∩ eqs f) := by
  have hsubE : G.edgeSet ∩ eqs f ⊆ (graphicalMatroid G).E := by
    rw [graphicalMatroid_ground]
    exact inter_subset_left
  rw [isFlat_iff_forall_isCircuit_sdiff_singleton hsubE]
  intro C e hC heC hCsdiff
  have hCG : IsGraphCircuit G C := (graphicalMatroid_isCircuit_iff G C).mp hC
  have heMem : e ∈ G.edgeSet ∩ eqs f :=
    mem_edgeSet_inter_eqs_of_isGraphCircuit_sdiff_subset hCG heC
      (hCsdiff.trans inter_subset_right)
  intro x hxC
  rcases eq_or_ne x e with rfl | hxe
  · exact heMem
  · exact hCsdiff ⟨hxC, hxe⟩

/-- Canonical `Graph.cycleMatroid` form of `graphicalMatroid_isFlat_edgeSet_inter_eqs`. -/
theorem ofSimpleGraph_cycleMatroid_isFlat_edgeSet_inter_eqs {V X : Type*} [Finite V]
    (G : SimpleGraph V) (f : V → X) :
    (Graph.ofSimpleGraph G).cycleMatroid.IsFlat (G.edgeSet ∩ eqs f) := by
  rw [← graphicalMatroid_eq_cycleMatroid]
  exact graphicalMatroid_isFlat_edgeSet_inter_eqs G f

/-- Every flat `F` of `graphicalMatroid G` arises as `G.edgeSet ∩ eqs f` for an `X`-coloring
`f : V → X` whenever `(SimpleGraph.fromEdgeSet F).ConnectedComponent` embeds into `X`. -/
theorem exists_coloring_edgeSet_inter_eqs_eq_of_isFlat_of_embedding {V X : Type*} [Finite V]
    {G : SimpleGraph V} {F : Set (Sym2 V)} (hF : (graphicalMatroid G).IsFlat F)
    (hemb : Nonempty ((SimpleGraph.fromEdgeSet F).ConnectedComponent ↪ X)) :
    ∃ f : V → X, F = G.edgeSet ∩ eqs f := by
  obtain ⟨emb⟩ := hemb
  have hFE_mat : F ⊆ (graphicalMatroid G).E := hF.subset_ground
  have hFE : F ⊆ G.edgeSet := by simpa only [graphicalMatroid_ground] using hFE_mat
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet F
  have hHE : H.edgeSet = F := edgeSet_fromEdgeSet_of_subset hFE
  have hHle : H ≤ G := SimpleGraph.edgeSet_subset_edgeSet.mp (hHE ▸ hFE)
  let f : V → X := fun v ↦ emb (H.connectedComponentMk v)
  refine ⟨f, Subset.antisymm ?_ ?_⟩
  · intro e heF
    refine ⟨hFE heF, ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadjG : G.Adj u v := G.mem_edgeSet.mp (hFE heF)
      have hadjH : H.Adj u v := H.mem_edgeSet.mp (hHE.symm ▸ heF)
      exact s_mem_eqs_iff.mpr ⟨G.ne_of_adj hadjG,
        congrArg emb (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadjH)⟩
  · rintro e ⟨heG, heEqs⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadjG : G.Adj u v := G.mem_edgeSet.mp heG
      have hfu : f u = f v := (s_mem_eqs_iff.mp heEqs).2
      have hReach : H.Reachable u v :=
        SimpleGraph.ConnectedComponent.eq.mp (emb.injective hfu)
      by_contra henotF
      obtain ⟨p, hp⟩ := hReach.exists_isPath
      let q : G.Walk u v := p.mapLe hHle
      have hq_path : q.IsPath := hp.mapLe hHle
      have hq_edges : q.edges = p.edges := by
        simp [q, SimpleGraph.Walk.mapLe]
      have hp_subF : ∀ d ∈ p.edges, d ∈ F := by
        intro d hd
        rw [← hHE]
        exact p.edges_subset_edgeSet hd
      have he_not_q : s(v, u) ∉ q.edges := by
        rw [Sym2.eq_swap, hq_edges]
        exact fun hmem ↦ henotF (hp_subF _ hmem)
      let c : G.Walk v v := SimpleGraph.Walk.cons hadjG.symm q
      have hc : c.IsCycle :=
        (SimpleGraph.Walk.cons_isCycle_iff q hadjG.symm).mpr ⟨hq_path, he_not_q⟩
      let C : Set (Sym2 V) := { d : Sym2 V | d ∈ c.edges }
      have hCG : IsGraphCircuit G C :=
        isGraphCircuit_iff_exists_walk_isCycle.mpr ⟨v, c, hc, rfl⟩
      have hCM : (graphicalMatroid G).IsCircuit C :=
        (graphicalMatroid_isCircuit_iff G C).mpr hCG
      have heC : s(u, v) ∈ C := by
        change s(u, v) ∈ (SimpleGraph.Walk.cons hadjG.symm q).edges
        rw [SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
        exact List.mem_cons_self
      have hCsdiff : C \ {s(u, v)} ⊆ F := by
        rintro d ⟨hdC, hdne⟩
        change d ∈ s(v, u) :: q.edges at hdC
        rcases List.mem_cons.mp hdC with rfl | hdq
        · exact False.elim (hdne Sym2.eq_swap)
        · rw [hq_edges] at hdq
          exact hp_subF d hdq
      have hCF : C ⊆ F :=
        (isFlat_iff_forall_isCircuit_sdiff_singleton hFE_mat).mp hF hCM heC hCsdiff
      exact henotF (hCF heC)

/-- Every flat `F` of `graphicalMatroid G` arises as `G.edgeSet ∩ eqs f` for some `X`-coloring
`f : V → X` whenever `X` is a finite color set with
`connCount (SimpleGraph.fromEdgeSet F) ≤ Nat.card X`. -/
theorem exists_coloring_edgeSet_inter_eqs_eq_of_isFlat {V X : Type*} [Finite V] [Finite X]
    {G : SimpleGraph V} {F : Set (Sym2 V)} (hF : (graphicalMatroid G).IsFlat F)
    (hcard : connCount (SimpleGraph.fromEdgeSet F) ≤ Nat.card X) :
    ∃ f : V → X, F = G.edgeSet ∩ eqs f := by
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet F
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk
      (SimpleGraph.ConnectedComponent.ind fun v ↦ ⟨v, rfl⟩)
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let _ : Fintype X := Fintype.ofFinite X
  have hfintype : Fintype.card H.ConnectedComponent ≤ Fintype.card X := by
    simpa only [connCount_def, Nat.card_eq_fintype_card] using hcard
  exact exists_coloring_edgeSet_inter_eqs_eq_of_isFlat_of_embedding hF
    (Function.Embedding.nonempty_of_card_le hfintype)

/-- Cardinality-unrestricted form of `exists_coloring_edgeSet_inter_eqs_eq_of_isFlat` using
`ENat.card X` (covering both finite and infinite color sets `X`). -/
theorem exists_coloring_edgeSet_inter_eqs_eq_of_isFlat_of_enatCard_le {V X : Type*} [Finite V]
    {G : SimpleGraph V} {F : Set (Sym2 V)} (hF : (graphicalMatroid G).IsFlat F)
    (hcard : (connCount (SimpleGraph.fromEdgeSet F) : ℕ∞) ≤ ENat.card X) :
    ∃ f : V → X, F = G.edgeSet ∩ eqs f := by
  by_cases hX : Finite X
  · have hnat : connCount (SimpleGraph.fromEdgeSet F) ≤ Nat.card X := by
      rw [ENat.card_eq_coe_natCard] at hcard
      exact_mod_cast hcard
    exact exists_coloring_edgeSet_inter_eqs_eq_of_isFlat hF hnat
  · have : Infinite X := not_finite_iff_infinite.mp hX
    let H : SimpleGraph V := SimpleGraph.fromEdgeSet F
    have : Finite H.ConnectedComponent :=
      Finite.of_surjective H.connectedComponentMk
        (SimpleGraph.ConnectedComponent.ind fun v ↦ ⟨v, rfl⟩)
    obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin H.ConnectedComponent
    let embNat : H.ConnectedComponent ↪ ℕ :=
      eFin.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
    exact exists_coloring_edgeSet_inter_eqs_eq_of_isFlat_of_embedding hF
      ⟨embNat.trans (Infinite.natEmbedding X)⟩

/-- Every flat `F` of `graphicalMatroid G` arises as `G.edgeSet ∩ eqs f` for a `V`-coloring
`f : V → V`. -/
theorem exists_vertex_coloring_edgeSet_inter_eqs_eq_of_isFlat {V : Type*} [Finite V]
    {G : SimpleGraph V} {F : Set (Sym2 V)} (hF : (graphicalMatroid G).IsFlat F) :
    ∃ f : V → V, F = G.edgeSet ∩ eqs f :=
  exists_coloring_edgeSet_inter_eqs_eq_of_isFlat hF (connCount_le_natCard _)

/-- Every flat `F` of `graphicalMatroid G` arises as `G.edgeSet ∩ eqs f` for an `ℕ`-coloring
`f : V → ℕ`. -/
theorem exists_nat_coloring_edgeSet_inter_eqs_eq_of_isFlat {V : Type*} [Finite V]
    {G : SimpleGraph V} {F : Set (Sym2 V)} (hF : (graphicalMatroid G).IsFlat F) :
    ∃ f : V → ℕ, F = G.edgeSet ∩ eqs f := by
  refine exists_coloring_edgeSet_inter_eqs_eq_of_isFlat_of_enatCard_le hF ?_
  rw [ENat.card_eq_top_of_infinite]
  exact le_top

/-- Canonical `Graph.cycleMatroid` form of `exists_coloring_edgeSet_inter_eqs_eq_of_isFlat`. -/
theorem ofSimpleGraph_cycleMatroid_exists_coloring_of_isFlat {V X : Type*} [Finite V] [Finite X]
    {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : (Graph.ofSimpleGraph G).cycleMatroid.IsFlat F)
    (hcard : connCount (SimpleGraph.fromEdgeSet F) ≤ Nat.card X) :
    ∃ f : V → X, F = G.edgeSet ∩ eqs f := by
  rw [← graphicalMatroid_eq_cycleMatroid] at hF
  exact exists_coloring_edgeSet_inter_eqs_eq_of_isFlat hF hcard

/-- Distinct colorings of a finite graph can induce the exact same flat of its graphical matroid:
on the complete graph `⊤ : SimpleGraph (Fin 3)`, the two distinct colorings `f₁ = fun _ ↦ 0` and
`f₂ = fun _ ↦ 1` into `Fin 2` yield the same flat `G.edgeSet ∩ eqs f₁ = G.edgeSet ∩ eqs f₂`. -/
theorem exists_ne_coloring_same_flat_graphicalMatroid :
    ∃ (G : SimpleGraph (Fin 3)) (f₁ f₂ : Fin 3 → Fin 2),
      G.edgeSet.Nonempty ∧ f₁ ≠ f₂ ∧
        (graphicalMatroid G).IsFlat (G.edgeSet ∩ eqs f₁) ∧
        G.edgeSet ∩ eqs f₁ = G.edgeSet ∩ eqs f₂ := by
  let G : SimpleGraph (Fin 3) := ⊤
  let f₁ : Fin 3 → Fin 2 := fun _ ↦ 0
  let f₂ : Fin 3 → Fin 2 := fun _ ↦ 1
  refine ⟨G, f₁, f₂, ⟨s(0, 1), by simp [G]⟩, ?_,
    graphicalMatroid_isFlat_edgeSet_inter_eqs G f₁, ?_⟩
  · intro hEq
    have h0 : f₁ 0 = f₂ 0 := congrFun hEq 0
    exact absurd h0 (by decide)
  · ext e
    induction e using Sym2.ind with
    | _ u v => simp [G, f₁, f₂]

/-! ### 5. Characteristic Polynomial of the Graphical Matroid vs. Chromatic Polynomial -/

/-- For every finite simple graph `G`, multiplying the flat-lattice characteristic polynomial
`flatCharPoly (graphicalMatroid G)` by `X ^ connCount G` recovers `G.chromaticPolynomial`. -/
theorem chromaticPolynomial_eq_X_pow_connCount_mul_flatCharPoly {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    Polynomial.X ^ connCount G * flatCharPoly (graphicalMatroid G) = G.chromaticPolynomial := by
  classical
  rw [← tildeFlatCharPoly_of_loopless (graphicalMatroid G),
    thm_matroid_charpol_empty (graphicalMatroid G), thm_chrompol_empty G]
  let eSub : { F : Set (Sym2 V) // F ⊆ (graphicalMatroid G).E } ≃
      { F : Set (Sym2 V) // F ⊆ G.edgeSet } :=
    Equiv.subtypeEquivRight fun F ↦ by rw [graphicalMatroid_ground]
  rw [← finsum_comp_equiv eSub.symm]
  let _ : Fintype { F : Set (Sym2 V) // F ⊆ G.edgeSet } := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hcoe : (eSub.symm F : Set (Sym2 V)) = F.1 := rfl
  rw [hcoe, graphicalMatroid_ground, graphicalMatroid_rk_ground_eq G,
    graphicalMatroid_rk_eq G F.2]
  have hle : SimpleGraph.fromEdgeSet F.1 ≤ G :=
    SimpleGraph.edgeSet_subset_edgeSet.mp (by rw [edgeSet_fromEdgeSet_of_subset F.2]; exact F.2)
  have hconn_le : connCount G ≤ connCount (SimpleGraph.fromEdgeSet F.1) := connCount_anti hle
  have hconn_card : connCount (SimpleGraph.fromEdgeSet F.1) ≤ Nat.card V :=
    connCount_le_natCard _
  have hexp :
      connCount G +
          ((Nat.card V - connCount G) -
            (Nat.card V - connCount (SimpleGraph.fromEdgeSet F.1))) =
        connCount (SimpleGraph.fromEdgeSet F.1) := by
    omega
  calc
    Polynomial.X ^ connCount G *
        ((-1 : Polynomial ℤ) ^ F.1.ncard *
          Polynomial.X ^
            ((Nat.card V - connCount G) -
              (Nat.card V - connCount (SimpleGraph.fromEdgeSet F.1))))
      = (-1 : Polynomial ℤ) ^ F.1.ncard *
          (Polynomial.X ^ connCount G *
            Polynomial.X ^
              ((Nat.card V - connCount G) -
                (Nat.card V - connCount (SimpleGraph.fromEdgeSet F.1)))) := by ring
    _ = (-1 : Polynomial ℤ) ^ F.1.ncard *
          Polynomial.X ^
            (connCount G +
              ((Nat.card V - connCount G) -
                (Nat.card V - connCount (SimpleGraph.fromEdgeSet F.1)))) := by
          rw [← pow_add]
    _ = (-1 : Polynomial ℤ) ^ F.1.ncard *
          Polynomial.X ^ connCount (SimpleGraph.fromEdgeSet F.1) := by
          rw [hexp]

/-- `Matroid.charPoly` form of `chromaticPolynomial_eq_X_pow_connCount_mul_flatCharPoly` on
`graphicalMatroid G`. -/
theorem chromaticPolynomial_eq_X_pow_connCount_mul_graphicalMatroid_charPoly {V : Type*}
    [Finite V] (G : SimpleGraph V) :
    Polynomial.X ^ connCount G * (graphicalMatroid G).charPoly = G.chromaticPolynomial := by
  rw [← flatCharPoly_eq_charPoly_of_loopless (graphicalMatroid G)]
  exact chromaticPolynomial_eq_X_pow_connCount_mul_flatCharPoly G

/-- Canonical `Graph.cycleMatroid` form of the chromatic-characteristic polynomial identity:
`X ^ connCount G * (Graph.ofSimpleGraph G).cycleMatroid.charPoly = G.chromaticPolynomial`. -/
theorem chromaticPolynomial_eq_X_pow_connCount_mul_cycleMatroid_charPoly {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    Polynomial.X ^ connCount G * (Graph.ofSimpleGraph G).cycleMatroid.charPoly =
      G.chromaticPolynomial := by
  rw [← graphicalMatroid_eq_cycleMatroid]
  exact chromaticPolynomial_eq_X_pow_connCount_mul_graphicalMatroid_charPoly G

/-- Multigraph `Graph.componentCount` and `Graph.cycleMatroid` form of the
chromatic-characteristic polynomial identity. -/
theorem chromaticPolynomial_eq_X_pow_componentCount_mul_cycleMatroid_charPoly {V : Type*}
    [Finite V] (G : SimpleGraph V) :
    Polynomial.X ^ (Graph.ofSimpleGraph G).componentCount *
        (Graph.ofSimpleGraph G).cycleMatroid.charPoly =
      G.chromaticPolynomial := by
  rw [← connCount_eq_componentCount_ofSimpleGraph]
  exact chromaticPolynomial_eq_X_pow_connCount_mul_cycleMatroid_charPoly G

/-! ### 6. Intended-Domain Non-Vacuity Witness on the Complete Graph on Three Vertices -/

/-- Concrete intended-domain non-vacuity witness on `K₃ = (⊤ : SimpleGraph (Fin 3))`: verifies
looplessness, `(graphicalMatroid K₃).rk K₃.edgeSet = 2`,
`flatCharPoly (graphicalMatroid K₃) = (X - 1) * (X - 2)`, and
`X ^ connCount K₃ * flatCharPoly (graphicalMatroid K₃) = K₃.chromaticPolynomial`. -/
theorem graphicalMatroid_complete_fin3_witness :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    (graphicalMatroid K₃).Loopless ∧
      (graphicalMatroid K₃).rk K₃.edgeSet = 2 ∧
      flatCharPoly (graphicalMatroid K₃) = (Polynomial.X - 1) * (Polynomial.X - 2) ∧
      Polynomial.X ^ connCount K₃ * flatCharPoly (graphicalMatroid K₃) =
        K₃.chromaticPolynomial := by
  dsimp only
  let K₃ : SimpleGraph (Fin 3) := ⊤
  have hsub : Subsingleton K₃.ConnectedComponent :=
    ⟨SimpleGraph.ConnectedComponent.ind₂ fun u v ↦ by
      apply SimpleGraph.ConnectedComponent.eq.mpr
      rcases eq_or_ne u v with rfl | hne
      · exact SimpleGraph.Reachable.refl u
      · exact (show K₃.Adj u v from hne).reachable⟩
  have hne : Nonempty K₃.ConnectedComponent := ⟨K₃.connectedComponentMk 0⟩
  have hconn : connCount K₃ = 1 := by
    rw [connCount_def]
    exact Nat.card_unique
  have hrk : (graphicalMatroid K₃).rk K₃.edgeSet = 2 := by
    rw [graphicalMatroid_rk_ground_eq, Nat.card_fin, hconn]
  have hbridge : Polynomial.X ^ connCount K₃ * flatCharPoly (graphicalMatroid K₃) =
      K₃.chromaticPolynomial :=
    chromaticPolynomial_eq_X_pow_connCount_mul_flatCharPoly K₃
  have hpoly : flatCharPoly (graphicalMatroid K₃) = (Polynomial.X - 1) * (Polynomial.X - 2) := by
    have hmul : (Polynomial.X : Polynomial ℤ) * flatCharPoly (graphicalMatroid K₃) =
        Polynomial.X * ((Polynomial.X - 1) * (Polynomial.X - 2)) := by
      calc
        (Polynomial.X : Polynomial ℤ) * flatCharPoly (graphicalMatroid K₃)
          = Polynomial.X ^ connCount K₃ * flatCharPoly (graphicalMatroid K₃) := by
              rw [hconn, pow_one]
        _ = K₃.chromaticPolynomial := hbridge
        _ = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) :=
              SimpleGraph.chromaticPolynomial_top_fin_three
        _ = Polynomial.X * ((Polynomial.X - 1) * (Polynomial.X - 2)) := by ring
    exact mul_left_cancel₀ Polynomial.X_ne_zero hmul
  exact ⟨graphicalMatroid_loopless K₃, hrk, hpoly, hbridge⟩

end Papers.arxiv_1604_03063
