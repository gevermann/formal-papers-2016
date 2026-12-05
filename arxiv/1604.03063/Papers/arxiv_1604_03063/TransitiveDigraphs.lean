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

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import Papers.arxiv_1604_03063.ChromaticPolynomial

/-!
# Application to Transitive Directed Graphs

This module formalizes Section 4 (*Application: Transitive directed graphs*) of Darij Grinberg,
*Generalized Whitney formulas for broken circuits in ambigraphs and matroids*
(`arXiv:1604.03063v3`), under standard Lean axioms.

Given a finite transitive loopless directed graph `D : Digraph V`, forgetting arc orientations
produces its inclusive underlying simple graph `D.toSimpleGraphInclusive`. Using the closed poset
interval-cardinality edge labeling sending each undirected edge `{u, w}` oriented as `u → w` in `D`
to `|[u, w]| = |{ v ∈ V | u ≤ v ≤ w }|` under the induced strict order `i < j ↔ D.Adj i j`, every
`2`-path `{u → v, v → w}` projects to a broken circuit `{{u, v}, {v, w}}` obtained by deleting the
transitive shortcut `{u, w}` from the `3`-cycle `{{u, v}, {v, w}, {u, w}}`. Specializing the
`𝔉`-free broken-circuit expansion of the chromatic polynomial yields Postnikov's alternating-sum
formula over `2`-path-free arc subsets `F ⊆ D.arcSet` (and equivalently over `2`-path-free spanning
subdigraphs `H ≤ D`).

## Main declarations

- `Papers.arxiv_1604_03063.digraphOfArcSet`,
  `Papers.arxiv_1604_03063.digraphOrderIsoArcSet`,
  `Papers.arxiv_1604_03063.isLoopless_iff_forall_notMem_arcSet`,
  `Papers.arxiv_1604_03063.isTransitive_iff_arcSet`: order isomorphism between `Digraph V` and arc
  sets `Set (V × V)`, together with arc-membership characterizations of looplessness and
  transitivity (with arc source `Prod.fst` and target `Prod.snd`).
- `Papers.arxiv_1604_03063.IsTwoPathFree`,
  `Papers.arxiv_1604_03063.isTwoPathFree_digraphOfArcSet_iff`: `2`-path-free digraphs and their
  arc-subset characterization.
- `Papers.arxiv_1604_03063.arcSym2`,
  `Papers.arxiv_1604_03063.arcSym2_mem_offDiagSym2_of_isLoopless`,
  `Papers.arxiv_1604_03063.pair_mem_twoElemSubsets_of_isLoopless`,
  `Papers.arxiv_1604_03063.edgeSet_toSimpleGraphInclusive_of_isLoopless`,
  `Papers.arxiv_1604_03063.toSimpleGraphInclusive_eq_fromEdgeSet_image_arcSet`,
  `Papers.arxiv_1604_03063.toSimpleGraphInclusive_digraphOfArcSet`: unordered-pair projection of
  arcs and canonical identification of the underlying simple graph `D.toSimpleGraphInclusive` with
  `SimpleGraph.fromEdgeSet (arcSym2 '' D.arcSet)`.
- `Papers.arxiv_1604_03063.digraphArcProj`,
  `Papers.arxiv_1604_03063.digraphArcProj_bijective`,
  `Papers.arxiv_1604_03063.digraphArcEquiv`,
  `Papers.arxiv_1604_03063.digraphClosedInterval`,
  `Papers.arxiv_1604_03063.digraphArcLabel`,
  `Papers.arxiv_1604_03063.digraphEdgeLabel`,
  `Papers.arxiv_1604_03063.twoPathBrokenCircuits`,
  `Papers.arxiv_1604_03063.isGraphBrokenCircuit_of_mem_twoPathBrokenCircuits`,
  `Papers.arxiv_1604_03063.isTwoPathFree_digraphOfArcSet_iff_isKFree`: arc-to-edge bijection,
  poset closed-interval cardinality edge labeling, broken-circuit verification for `2`-paths, and
  equivalence between `2`-path-free subdigraphs and `twoPathBrokenCircuits D`-free edge subsets.
- `Papers.arxiv_1604_03063.prop_digraph_twoPathFree_chrom`,
  `Papers.arxiv_1604_03063.prop_digraph_twoPathFree_chrom_subdigraph`: chromatic polynomial
  expansion of `D.toSimpleGraphInclusive` over `2`-path-free arc subsets and `2`-path-free spanning
  subdigraphs.
- `Papers.arxiv_1604_03063.transitiveTournament_fin3_twoPathFree_witness`: concrete non-vacuity
  witness on the strict-order transitive tournament on `Fin 3`.

## Source correspondence

In `chromatic.tex` (Section 4):

- Definition 4.1 (`def.digraph`, `chromatic.tex:4837–4872`):
  - Part (a): `Digraph`, `Digraph.arcSet`, `digraphOfArcSet`, `digraphOrderIsoArcSet`.
  - Part (b): `Digraph.IsLoopless`, `isLoopless_iff_forall_notMem_arcSet`.
  - Part (c): `Digraph.IsTransitive`, `isTransitive_iff_arcSet`.
  - Part (d): `IsTwoPathFree`, `isTwoPathFree_iff`, `isTwoPathFree_digraphOfArcSet_iff`.
  - Part (e): `arcSym2`, `arcSym2_mem_offDiagSym2_of_isLoopless`,
    `pair_mem_twoElemSubsets_of_isLoopless`, `edgeSet_toSimpleGraphInclusive_of_isLoopless`,
    `toSimpleGraphInclusive_eq_fromEdgeSet_image_arcSet`, `toSimpleGraphInclusive_digraphOfArcSet`.
- Proposition 4.5 (`prop.digraph.2pf-chrom`, `chromatic.tex:4944–4960`):
  `digraphArcProj`, `digraphArcProj_bijective`, `digraphArcEquiv`, `digraphClosedInterval`,
  `digraphArcLabel`, `digraphEdgeLabel`, `twoPathBrokenCircuits`,
  `isGraphBrokenCircuit_of_mem_twoPathBrokenCircuits`, `isTwoPathFree_digraphOfArcSet_iff_isKFree`,
  `prop_digraph_twoPathFree_chrom`, `prop_digraph_twoPathFree_chrom_subdigraph`.
-/

public section

namespace Papers.arxiv_1604_03063

/-! ### 1. Digraphs, Arc Sets, `2`-Path-Freeness, and the Underlying Simple Graph -/

/-- Constructs a digraph on `V` from a set of directed arcs `A ⊆ V × V`. -/
def digraphOfArcSet {V : Type*} (A : Set (V × V)) : Digraph V where
  Adj u v := (u, v) ∈ A

/-- Unfolding lemma for `digraphOfArcSet`. -/
theorem digraphOfArcSet_def {V : Type*} (A : Set (V × V)) :
    digraphOfArcSet A = ⟨fun u v ↦ (u, v) ∈ A⟩ := by
  rfl

@[simp, grind =]
theorem digraphOfArcSet_adj {V : Type*} (A : Set (V × V)) (u v : V) :
    (digraphOfArcSet A).Adj u v ↔ (u, v) ∈ A := by
  rfl

@[simp, grind =]
theorem arcSet_digraphOfArcSet {V : Type*} (A : Set (V × V)) :
    (digraphOfArcSet A).arcSet = A := by
  ext ⟨u, v⟩
  simp

@[simp, grind =]
theorem digraphOfArcSet_arcSet {V : Type*} (D : Digraph V) :
    digraphOfArcSet D.arcSet = D := by
  ext u v
  simp

/-- Order isomorphism identifying `Digraph V` with subsets `Set (V × V)` of ordered vertex pairs via
`Digraph.arcSet` and `digraphOfArcSet`. -/
def digraphOrderIsoArcSet (V : Type*) : Digraph V ≃o Set (V × V) where
  toFun := Digraph.arcSet
  invFun := digraphOfArcSet
  left_inv := digraphOfArcSet_arcSet
  right_inv := arcSet_digraphOfArcSet
  map_rel_iff' {D₁ D₂} := by
    constructor
    · intro h u v huv
      exact @h (u, v) huv
    · rintro h ⟨u, v⟩ huv
      exact h huv

@[simp, grind =]
theorem digraphOrderIsoArcSet_apply {V : Type*} (D : Digraph V) :
    digraphOrderIsoArcSet V D = D.arcSet := by
  rfl

@[simp, grind =]
theorem digraphOrderIsoArcSet_symm_apply {V : Type*} (A : Set (V × V)) :
    (digraphOrderIsoArcSet V).symm A = digraphOfArcSet A := by
  rfl

/-- Arc-set characterization of looplessness: `D` is loopless if and only if no diagonal pair
`(v, v)` belongs to `D.arcSet`. -/
theorem isLoopless_iff_forall_notMem_arcSet {V : Type*} {D : Digraph V} :
    D.IsLoopless ↔ ∀ v : V, (v, v) ∉ D.arcSet := by
  simp [Digraph.isLoopless_iff]

/-- Arc-set characterization of transitivity: `D` is transitive if and only if `(u, v) ∈ D.arcSet`
and `(v, w) ∈ D.arcSet` imply `(u, w) ∈ D.arcSet`. -/
theorem isTransitive_iff_arcSet {V : Type*} {D : Digraph V} :
    D.IsTransitive ↔ ∀ ⦃u v w : V⦄, (u, v) ∈ D.arcSet → (v, w) ∈ D.arcSet → (u, w) ∈ D.arcSet := by
  simp [Digraph.isTransitive_iff]

/-- A digraph `D` is `2`-path-free if there exist no three vertices `u, v, w : V` satisfying both
`D.Adj u v` and `D.Adj v w`. -/
def IsTwoPathFree {V : Type*} (D : Digraph V) : Prop :=
  ¬ ∃ u v w : V, D.Adj u v ∧ D.Adj v w

/-- Unfolding lemma for `IsTwoPathFree`. -/
theorem isTwoPathFree_def {V : Type*} (D : Digraph V) :
    IsTwoPathFree D = ¬ ∃ u v w : V, D.Adj u v ∧ D.Adj v w := by
  rfl

@[simp, grind =]
theorem isTwoPathFree_iff {V : Type*} {D : Digraph V} :
    IsTwoPathFree D ↔ ∀ u v w : V, D.Adj u v → ¬ D.Adj v w := by
  rw [isTwoPathFree_def]
  push Not
  rfl

/-- Characterization of `IsTwoPathFree (digraphOfArcSet F)` in terms of nonexistence of composable
ordered pairs `(u, v) ∈ F` and `(v, w) ∈ F`. -/
theorem isTwoPathFree_digraphOfArcSet_iff {V : Type*} {F : Set (V × V)} :
    IsTwoPathFree (digraphOfArcSet F) ↔ ¬ ∃ u v w : V, (u, v) ∈ F ∧ (v, w) ∈ F := by
  rw [isTwoPathFree_def]
  simp only [digraphOfArcSet_adj]

/-- Projects an ordered vertex pair `a : V × V` to the unordered pair `s(a.1, a.2) : Sym2 V`. -/
def arcSym2 {V : Type*} (a : V × V) : Sym2 V :=
  s(a.1, a.2)

/-- Unfolding lemma for `arcSym2`. -/
theorem arcSym2_def {V : Type*} (a : V × V) : arcSym2 a = s(a.1, a.2) := by
  rfl

@[simp, grind =]
theorem arcSym2_mk {V : Type*} (u v : V) : arcSym2 (u, v) = s(u, v) := by
  rfl

/-- Every arc of a loopless digraph projects under `arcSym2` to a non-diagonal unordered pair in
`offDiagSym2 V`. -/
theorem arcSym2_mem_offDiagSym2_of_isLoopless {V : Type*} {D : Digraph V}
    (hD : D.IsLoopless) {a : V × V} (ha : a ∈ D.arcSet) :
    arcSym2 a ∈ offDiagSym2 V := by
  rcases a with ⟨u, v⟩
  rw [arcSym2_mk, s_mem_offDiagSym2_iff]
  exact hD.ne_of_adj ha

/-- Every arc `(u, v)` of a loopless digraph determines a `2`-element vertex subset
`{u, v} ∈ twoElemSubsets V`. -/
theorem pair_mem_twoElemSubsets_of_isLoopless {V : Type*} {D : Digraph V}
    (hD : D.IsLoopless) {a : V × V} (ha : a ∈ D.arcSet) :
    ({a.1, a.2} : Set V) ∈ twoElemSubsets V := by
  rw [mem_twoElemSubsets_iff_exists_pair]
  exact ⟨a.1, a.2, hD.ne_of_adj ha, rfl⟩

private theorem toSimpleGraphInclusive_adj_iff {V : Type*} (D : Digraph V) (u v : V) :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) :=
  SimpleGraph.fromRel_adj D.Adj u v

/-- For a loopless digraph `D`, the edge set of its inclusive underlying simple graph
`D.toSimpleGraphInclusive` equals the image `arcSym2 '' D.arcSet`. -/
theorem edgeSet_toSimpleGraphInclusive_of_isLoopless {V : Type*} {D : Digraph V}
    (hD : D.IsLoopless) :
    D.toSimpleGraphInclusive.edgeSet = arcSym2 '' D.arcSet := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, toSimpleGraphInclusive_adj_iff]
    constructor
    · rintro ⟨_, huv | hvu⟩
      · exact ⟨(u, v), huv, rfl⟩
      · exact ⟨(v, u), hvu, Sym2.eq_swap⟩
    · rintro ⟨⟨x, y⟩, hxy, heq⟩
      have hne : x ≠ y := hD.ne_of_adj hxy
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne, Or.inl hxy⟩
      · exact ⟨hne.symm, Or.inr hxy⟩

/-- For a loopless digraph `D`, `D.toSimpleGraphInclusive` coincides with the simple graph built
from `arcSym2 '' D.arcSet`. -/
theorem toSimpleGraphInclusive_eq_fromEdgeSet_image_arcSet {V : Type*} {D : Digraph V}
    (hD : D.IsLoopless) :
    D.toSimpleGraphInclusive = SimpleGraph.fromEdgeSet (arcSym2 '' D.arcSet) := by
  rw [← edgeSet_toSimpleGraphInclusive_of_isLoopless hD, SimpleGraph.fromEdgeSet_edgeSet]

/-- For any arc set `F ⊆ V × V`, the inclusive underlying simple graph of `digraphOfArcSet F`
equals `SimpleGraph.fromEdgeSet (arcSym2 '' F)`. -/
theorem toSimpleGraphInclusive_digraphOfArcSet {V : Type*} (F : Set (V × V)) :
    (digraphOfArcSet F).toSimpleGraphInclusive = SimpleGraph.fromEdgeSet (arcSym2 '' F) := by
  ext u v
  rw [toSimpleGraphInclusive_adj_iff, SimpleGraph.fromEdgeSet_adj]
  simp only [digraphOfArcSet_adj]
  constructor
  · rintro ⟨hne, huv | hvu⟩
    · exact ⟨⟨(u, v), huv, rfl⟩, hne⟩
    · exact ⟨⟨(v, u), hvu, Sym2.eq_swap⟩, hne⟩
  · rintro ⟨⟨⟨x, y⟩, hxy, heq⟩, hne⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, Or.inl hxy⟩
    · exact ⟨hne, Or.inr hxy⟩

/-! ### 2. Three-Edge Triangles Form Graph Circuits -/

private theorem isGraphCircuit_threeCycle {V : Type*} (G : SimpleGraph V) {u v w : V}
    (huv : s(u, v) ∈ G.edgeSet) (hvw : s(v, w) ∈ G.edgeSet) (huw : s(u, w) ∈ G.edgeSet) :
    IsGraphCircuit G ({s(u, v), s(v, w), s(u, w)} : Set (Sym2 V)) ∧
      ({s(u, v), s(v, w), s(u, w)} : Set (Sym2 V)) \ {s(u, w)} = {s(u, v), s(v, w)} := by
  have hne_uv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp huv)
  have hne_vw : v ≠ w := G.ne_of_adj (G.mem_edgeSet.mp hvw)
  have hne_uw : u ≠ w := G.ne_of_adj (G.mem_edgeSet.mp huw)
  have hcyc : IsGraphCycle G [u, v, w, u] := by
    refine isGraphCycle_iff.mpr ⟨by simp, rfl, ?_, fun i hi ↦ ?_⟩
    · change List.Nodup [u, v, w]
      simp [hne_uv, hne_vw, hne_uw]
    · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
        simp only [List.length_cons, List.length_nil] at hi
        omega
      rcases hi3 with rfl | rfl | rfl
      · exact huv
      · exact hvw
      · simpa [Sym2.eq_swap] using huw
  have hcedges : cycleEdgeSet [u, v, w, u] = ({s(u, v), s(v, w), s(u, w)} : Set (Sym2 V)) := by
    ext e
    simp only [mem_cycleEdgeSet_iff, List.length_cons, List.length_nil, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr Sym2.eq_swap)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, Sym2.eq_swap⟩
  have hnotMem : s(u, w) ∉ ({s(u, v), s(v, w)} : Set (Sym2 V)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    rintro ((⟨_, hwv⟩ | ⟨huv', _⟩) | (⟨huv', _⟩ | ⟨huw', _⟩))
    · exact hne_vw hwv.symm
    · exact hne_uv huv'
    · exact hne_uv huv'
    · exact hne_uw huw'
  refine ⟨isGraphCircuit_iff.mpr ⟨[u, v, w, u], hcyc, hcedges⟩, ?_⟩
  ext e
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hne⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hne
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, fun h ↦ hnotMem (h ▸ Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl), fun h ↦ hnotMem (h ▸ Or.inr rfl)⟩

/-! ### 3. Arc-Edge Bijection, Interval Labeling, and `2`-Path Broken Circuits -/

/-- Every transitive loopless digraph is asymmetric (`Digraph.IsOriented`). -/
theorem isOriented_of_isTransitive_of_isLoopless {V : Type*} {D : Digraph V}
    (hT : D.IsTransitive) (hL : D.IsLoopless) : D.IsOriented :=
  fun u _ huv hvu ↦ hL.not_adj_self u (hT.trans huv hvu)

/-- On a transitive loopless digraph `D`, `arcSym2` is injective on `D.arcSet`. -/
theorem injOn_arcSym2_arcSet {V : Type*} {D : Digraph V}
    (hT : D.IsTransitive) (hL : D.IsLoopless) :
    Set.InjOn arcSym2 D.arcSet := by
  rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (isOriented_of_isTransitive_of_isLoopless hT hL hij hij')

/-- Restricted projection from `D.arcSet` to `D.toSimpleGraphInclusive.edgeSet` for a loopless
digraph `D`, sending each directed arc `a` to its underlying unordered edge `arcSym2 a.1`. -/
def digraphArcProj {V : Type*} (D : Digraph V) (hL : D.IsLoopless)
    (a : D.arcSet) : D.toSimpleGraphInclusive.edgeSet :=
  ⟨arcSym2 a.1, by
    rw [edgeSet_toSimpleGraphInclusive_of_isLoopless hL]
    exact ⟨a.1, a.2, rfl⟩⟩

/-- Unfolding lemma for `digraphArcProj`. -/
theorem digraphArcProj_def {V : Type*} (D : Digraph V) (hL : D.IsLoopless) (a : D.arcSet) :
    digraphArcProj D hL a =
      ⟨arcSym2 a.1, by
        rw [edgeSet_toSimpleGraphInclusive_of_isLoopless hL]
        exact ⟨a.1, a.2, rfl⟩⟩ := by
  rfl

@[simp, grind =]
theorem coe_digraphArcProj_apply {V : Type*} (D : Digraph V) (hL : D.IsLoopless)
    (a : D.arcSet) :
    (digraphArcProj D hL a : Sym2 V) = arcSym2 a.1 := by
  rfl

/-- For a transitive loopless digraph `D`, `digraphArcProj D hL` is a bijection from `D.arcSet`
onto `D.toSimpleGraphInclusive.edgeSet`. -/
theorem digraphArcProj_bijective {V : Type*} {D : Digraph V}
    (hT : D.IsTransitive) (hL : D.IsLoopless) :
    Function.Bijective (digraphArcProj D hL) := by
  refine ⟨fun a b hab ↦ ?_, fun e ↦ ?_⟩
  · exact Subtype.ext (injOn_arcSym2_arcSet hT hL a.2 b.2 (congrArg Subtype.val hab))
  · have he : (e : Sym2 V) ∈ arcSym2 '' D.arcSet := by
      rw [← edgeSet_toSimpleGraphInclusive_of_isLoopless hL]
      exact e.2
    obtain ⟨a, ha, ha_eq⟩ := he
    exact ⟨⟨a, ha⟩, Subtype.ext ha_eq⟩

/-- Canonical equivalence `D.arcSet ≃ D.toSimpleGraphInclusive.edgeSet` induced by `digraphArcProj`
for a transitive loopless digraph `D`. -/
noncomputable def digraphArcEquiv {V : Type*} (D : Digraph V)
    (hT : D.IsTransitive) (hL : D.IsLoopless) :
    D.arcSet ≃ D.toSimpleGraphInclusive.edgeSet :=
  Equiv.ofBijective (digraphArcProj D hL) (digraphArcProj_bijective hT hL)

/-- Unfolding lemma for `digraphArcEquiv`. -/
theorem digraphArcEquiv_def {V : Type*} (D : Digraph V)
    (hT : D.IsTransitive) (hL : D.IsLoopless) :
    digraphArcEquiv D hT hL =
      Equiv.ofBijective (digraphArcProj D hL) (digraphArcProj_bijective hT hL) := by
  rfl

@[simp, grind =]
theorem digraphArcEquiv_apply {V : Type*} (D : Digraph V)
    (hT : D.IsTransitive) (hL : D.IsLoopless) (a : D.arcSet) :
    digraphArcEquiv D hT hL a = digraphArcProj D hL a := by
  rfl

@[simp, grind =]
theorem digraphArcEquiv_symm_apply_arcProj {V : Type*} (D : Digraph V)
    (hT : D.IsTransitive) (hL : D.IsLoopless) (a : D.arcSet) :
    (digraphArcEquiv D hT hL).symm (digraphArcProj D hL a) = a :=
  (digraphArcEquiv D hT hL).symm_apply_apply a

@[simp, grind =]
theorem digraphArcEquiv_symm_mk_arcSym2 {V : Type*} (D : Digraph V)
    (hT : D.IsTransitive) (hL : D.IsLoopless) {u v : V} (huv : D.Adj u v)
    (he : s(u, v) ∈ D.toSimpleGraphInclusive.edgeSet) :
    (digraphArcEquiv D hT hL).symm ⟨s(u, v), he⟩ = ⟨(u, v), huv⟩ := by
  have heq : (⟨s(u, v), he⟩ : D.toSimpleGraphInclusive.edgeSet) =
      digraphArcProj D hL ⟨(u, v), huv⟩ :=
    Subtype.ext rfl
  rw [heq, digraphArcEquiv_symm_apply_arcProj]

@[simp, grind =]
theorem arcSym2_coe_digraphArcEquiv_symm_apply {V : Type*} (D : Digraph V)
    (hT : D.IsTransitive) (hL : D.IsLoopless) (e : D.toSimpleGraphInclusive.edgeSet) :
    arcSym2 ((digraphArcEquiv D hT hL).symm e).1 = (e : Sym2 V) := by
  have h := congrArg Subtype.val ((digraphArcEquiv D hT hL).apply_symm_apply e)
  rwa [digraphArcEquiv_apply, coe_digraphArcProj_apply] at h

/-- The set of directed `2`-path vertex triples `(i, k, j) : V × V × V` satisfying `D.Adj i k` and
`D.Adj k j`. -/
def twoPathTriples {V : Type*} (D : Digraph V) : Set (V × V × V) :=
  { t | D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2 }

/-- Unfolding lemma for `twoPathTriples`. -/
theorem twoPathTriples_def {V : Type*} (D : Digraph V) :
    twoPathTriples D = { t | D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2 } := by
  rfl

@[simp, grind =]
theorem mem_twoPathTriples_iff {V : Type*} {D : Digraph V} {t : V × V × V} :
    t ∈ twoPathTriples D ↔ D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2 := by
  rfl

/-- The collection `𝔉` of `2`-element edge sets `{{i, k}, {k, j}}` arising from directed `2`-paths
`i → k → j` in `D`. -/
def twoPathBrokenCircuits {V : Type*} (D : Digraph V) : Set (Set (Sym2 V)) :=
  (fun t : V × V × V ↦ ({s(t.1, t.2.1), s(t.2.1, t.2.2)} : Set (Sym2 V))) '' twoPathTriples D

/-- Unfolding lemma for `twoPathBrokenCircuits`. -/
theorem twoPathBrokenCircuits_def {V : Type*} (D : Digraph V) :
    twoPathBrokenCircuits D =
      (fun t : V × V × V ↦ ({s(t.1, t.2.1), s(t.2.1, t.2.2)} : Set (Sym2 V))) ''
        twoPathTriples D := by
  rfl

@[simp, grind =]
theorem mem_twoPathBrokenCircuits_iff {V : Type*} {D : Digraph V} {K : Set (Sym2 V)} :
    K ∈ twoPathBrokenCircuits D ↔
      ∃ u v w : V, D.Adj u v ∧ D.Adj v w ∧ K = {s(u, v), s(v, w)} := by
  rw [twoPathBrokenCircuits_def]
  constructor
  · rintro ⟨⟨u, v, w⟩, ⟨huv, hvw⟩, rfl⟩
    exact ⟨u, v, w, huv, hvw, rfl⟩
  · rintro ⟨u, v, w, huv, hvw, rfl⟩
    exact ⟨(u, v, w), ⟨huv, hvw⟩, rfl⟩

/-- For any loopless digraph `D`, every member of `twoPathBrokenCircuits D` is a subset of
`D.toSimpleGraphInclusive.edgeSet`. -/
theorem twoPathBrokenCircuits_subset_powerset_edgeSet {V : Type*} {D : Digraph V}
    (hL : D.IsLoopless) :
    twoPathBrokenCircuits D ⊆ 𝒫 D.toSimpleGraphInclusive.edgeSet := by
  intro K hK
  obtain ⟨u, v, w, huv, hvw, rfl⟩ := mem_twoPathBrokenCircuits_iff.mp hK
  rw [Set.mem_powerset_iff, edgeSet_toSimpleGraphInclusive_of_isLoopless hL]
  rintro e (rfl | rfl)
  · exact ⟨(u, v), huv, rfl⟩
  · exact ⟨(v, w), hvw, rfl⟩

/-- The closed poset interval `[i, j] = { k : V | i ≤ k ≤ j }` under the strict order `x < y ↔
D.Adj x y` induced by a transitive loopless digraph `D`. -/
def digraphClosedInterval {V : Type*} (D : Digraph V) (p : V × V) : Set V :=
  { k : V | (p.1 = k ∨ D.Adj p.1 k) ∧ (k = p.2 ∨ D.Adj k p.2) }

/-- Unfolding lemma for `digraphClosedInterval`. -/
theorem digraphClosedInterval_def {V : Type*} (D : Digraph V) (p : V × V) :
    digraphClosedInterval D p =
      { k : V | (p.1 = k ∨ D.Adj p.1 k) ∧ (k = p.2 ∨ D.Adj k p.2) } := by
  rfl

@[simp, grind =]
theorem mem_digraphClosedInterval_iff {V : Type*} {D : Digraph V} {p : V × V} {k : V} :
    k ∈ digraphClosedInterval D p ↔ (p.1 = k ∨ D.Adj p.1 k) ∧ (k = p.2 ∨ D.Adj k p.2) := by
  rfl

/-- Arc labeling `ℓ' : D.arcSet → ℕ` assigning to each arc `a = (i, j)` the cardinality
`|[i, j]| = (digraphClosedInterval D a.1).ncard` of the closed poset interval `[i, j]`. -/
noncomputable def digraphArcLabel {V : Type*} (D : Digraph V) (a : D.arcSet) : ℕ :=
  (digraphClosedInterval D a.1).ncard

/-- Unfolding lemma for `digraphArcLabel`. -/
theorem digraphArcLabel_def {V : Type*} (D : Digraph V) :
    digraphArcLabel D = fun a : D.arcSet ↦ (digraphClosedInterval D a.1).ncard := by
  rfl

@[simp, grind =]
theorem digraphArcLabel_apply {V : Type*} (D : Digraph V) (a : D.arcSet) :
    digraphArcLabel D a = (digraphClosedInterval D a.1).ncard := by
  rfl

/-- Edge labeling `ℓ : D.toSimpleGraphInclusive.edgeSet → ℕ` transported from `digraphArcLabel D`
along `(digraphArcEquiv D hT hL).symm`. -/
noncomputable def digraphEdgeLabel {V : Type*} (D : Digraph V)
    (hT : D.IsTransitive) (hL : D.IsLoopless) :
    D.toSimpleGraphInclusive.edgeSet → ℕ :=
  digraphArcLabel D ∘ (digraphArcEquiv D hT hL).symm

/-- Unfolding lemma for `digraphEdgeLabel`. -/
theorem digraphEdgeLabel_def {V : Type*} (D : Digraph V)
    (hT : D.IsTransitive) (hL : D.IsLoopless) :
    digraphEdgeLabel D hT hL = digraphArcLabel D ∘ (digraphArcEquiv D hT hL).symm := by
  rfl

@[simp, grind =]
theorem digraphEdgeLabel_arcSym2 {V : Type*} (D : Digraph V)
    (hT : D.IsTransitive) (hL : D.IsLoopless) {u v : V} (huv : D.Adj u v)
    (he : s(u, v) ∈ D.toSimpleGraphInclusive.edgeSet) :
    digraphEdgeLabel D hT hL ⟨s(u, v), he⟩ = (digraphClosedInterval D (u, v)).ncard := by
  rw [digraphEdgeLabel_def, Function.comp_apply, digraphArcEquiv_symm_mk_arcSym2 D hT hL huv he,
    digraphArcLabel_apply]

/-- In a transitive loopless digraph `D`, every directed `2`-path `u → v → w` yields three edges
`s(u, w)`, `s(u, v)`, and `s(v, w)` in `D.toSimpleGraphInclusive.edgeSet`. -/
theorem mem_edgeSet_of_two_path {V : Type*} {D : Digraph V}
    (hT : D.IsTransitive) (hL : D.IsLoopless) {u v w : V}
    (huv : D.Adj u v) (hvw : D.Adj v w) :
    s(u, w) ∈ D.toSimpleGraphInclusive.edgeSet ∧
      s(u, v) ∈ D.toSimpleGraphInclusive.edgeSet ∧
      s(v, w) ∈ D.toSimpleGraphInclusive.edgeSet := by
  rw [edgeSet_toSimpleGraphInclusive_of_isLoopless hL]
  exact ⟨⟨(u, w), hT.trans huv hvw, rfl⟩, ⟨(u, v), huv, rfl⟩, ⟨(v, w), hvw, rfl⟩⟩

/-- Strict inclusion of closed poset intervals along a `2`-path `u → v → w` in a transitive
loopless digraph: `[u, v] ⊂ [u, w]` (witnessed by `w`) and `[v, w] ⊂ [u, w]` (witnessed by `u`). -/
theorem digraphClosedInterval_ssubset_of_two_path {V : Type*} {D : Digraph V}
    (hT : D.IsTransitive) (hL : D.IsLoopless) {u v w : V}
    (huv : D.Adj u v) (hvw : D.Adj v w) :
    digraphClosedInterval D (u, v) ⊂ digraphClosedInterval D (u, w) ∧
      digraphClosedInterval D (v, w) ⊂ digraphClosedInterval D (u, w) := by
  have huw : D.Adj u w := hT.trans huv hvw
  have hw_mem : w ∈ digraphClosedInterval D (u, w) := ⟨Or.inr huw, Or.inl rfl⟩
  have hu_mem : u ∈ digraphClosedInterval D (u, w) := ⟨Or.inl rfl, Or.inr huw⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro k ⟨huk, hkv⟩
    refine ⟨huk, Or.inr ?_⟩
    rcases hkv with rfl | hkv
    · exact hvw
    · exact hT.trans hkv hvw
  · intro hsub
    rcases (hsub hw_mem).2 with rfl | hwv
    · exact hL.not_adj_self w hvw
    · exact hL.not_adj_self v (hT.trans hvw hwv)
  · rintro k ⟨hvk, hkw⟩
    refine ⟨Or.inr ?_, hkw⟩
    rcases hvk with rfl | hvk
    · exact huv
    · exact hT.trans huv hvk
  · intro hsub
    rcases (hsub hu_mem).1 with rfl | hvu
    · exact hL.not_adj_self v huv
    · exact hL.not_adj_self u (hT.trans huv hvu)

/-- On a finite transitive loopless digraph `D`, for any directed `2`-path `u → v → w`, the
transitive shortcut edge `s(u, w)` has strictly larger `digraphEdgeLabel` than both `s(u, v)` and
`s(v, w)`. -/
theorem digraphEdgeLabel_lt_of_two_path {V : Type*} [Finite V] {D : Digraph V}
    (hT : D.IsTransitive) (hL : D.IsLoopless) {u v w : V}
    (huv : D.Adj u v) (hvw : D.Adj v w) :
    let hmem := mem_edgeSet_of_two_path hT hL huv hvw
    digraphEdgeLabel D hT hL ⟨s(u, v), hmem.2.1⟩ < digraphEdgeLabel D hT hL ⟨s(u, w), hmem.1⟩ ∧
      digraphEdgeLabel D hT hL ⟨s(v, w), hmem.2.2⟩ <
        digraphEdgeLabel D hT hL ⟨s(u, w), hmem.1⟩ := by
  dsimp only
  have huw : D.Adj u w := hT.trans huv hvw
  obtain ⟨hss₁, hss₂⟩ := digraphClosedInterval_ssubset_of_two_path hT hL huv hvw
  simp only [digraphEdgeLabel_arcSym2 D hT hL huv, digraphEdgeLabel_arcSym2 D hT hL hvw,
    digraphEdgeLabel_arcSym2 D hT hL huw]
  exact ⟨Set.ncard_lt_ncard hss₁, Set.ncard_lt_ncard hss₂⟩

/-- Every element `K ∈ twoPathBrokenCircuits D` of a finite transitive loopless digraph `D` is a
broken circuit of `D.toSimpleGraphInclusive` with respect to `digraphEdgeLabel D hT hL`. -/
theorem isGraphBrokenCircuit_of_mem_twoPathBrokenCircuits {V : Type*} [Finite V] {D : Digraph V}
    (hT : D.IsTransitive) (hL : D.IsLoopless) {K : Set (Sym2 V)}
    (hK : K ∈ twoPathBrokenCircuits D) :
    IsGraphBrokenCircuit D.toSimpleGraphInclusive (digraphEdgeLabel D hT hL) K := by
  obtain ⟨u, v, w, huv, hvw, rfl⟩ := mem_twoPathBrokenCircuits_iff.mp hK
  obtain ⟨huw_mem, huv_mem, hvw_mem⟩ := mem_edgeSet_of_two_path hT hL huv hvw
  obtain ⟨hcirc, hsdiff⟩ :=
    isGraphCircuit_threeCycle D.toSimpleGraphInclusive huv_mem hvw_mem huw_mem
  obtain ⟨hlt₁, hlt₂⟩ := digraphEdgeLabel_lt_of_two_path hT hL huv hvw
  refine isGraphBrokenCircuit_iff_lt.mpr
    ⟨{s(u, v), s(v, w), s(u, w)}, hcirc, ⟨s(u, w), huw_mem⟩, by simp, ?_, hsdiff.symm⟩
  intro e' he'C hne
  have he'_sdiff : (e' : Sym2 V) ∈ ({s(u, v), s(v, w), s(u, w)} : Set (Sym2 V)) \ {s(u, w)} :=
    ⟨he'C, fun h ↦ hne (Subtype.ext h)⟩
  rw [hsdiff] at he'_sdiff
  rcases he'_sdiff with heq | heq
  · have he' : e' = ⟨s(u, v), huv_mem⟩ := Subtype.ext heq
    rwa [he']
  · have he' : e' = ⟨s(v, w), hvw_mem⟩ := Subtype.ext heq
    rwa [he']

/-- Coercing `digraphArcProj D hL '' { a : D.arcSet | a.1 ∈ F }` to `Set (Sym2 V)` recovers
`arcSym2 '' F` whenever `F ⊆ D.arcSet`. -/
theorem coe_image_digraphArcProj_eq_image_arcSym2 {V : Type*} {D : Digraph V}
    (hL : D.IsLoopless) {F : Set (V × V)} (hF : F ⊆ D.arcSet) :
    Subtype.val '' (digraphArcProj D hL '' { a : D.arcSet | a.1 ∈ F }) = arcSym2 '' F := by
  ext e
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨a, haF, rfl⟩, rfl⟩
    exact ⟨a.1, haF, coe_digraphArcProj_apply D hL a⟩
  · rintro ⟨a, haF, rfl⟩
    exact ⟨digraphArcProj D hL ⟨a, hF haF⟩, ⟨⟨a, hF haF⟩, haF, rfl⟩,
      coe_digraphArcProj_apply D hL ⟨a, hF haF⟩⟩

/-- For any arc subset `F ⊆ D.arcSet` of a transitive loopless digraph `D`, `digraphOfArcSet F` is
`2`-path-free if and only if `arcSym2 '' F` is `twoPathBrokenCircuits D`-free. -/
theorem isTwoPathFree_digraphOfArcSet_iff_isKFree {V : Type*} {D : Digraph V}
    (hT : D.IsTransitive) (hL : D.IsLoopless) {F : Set (V × V)} (hF : F ⊆ D.arcSet) :
    IsTwoPathFree (digraphOfArcSet F) ↔ IsKFree (twoPathBrokenCircuits D) (arcSym2 '' F) := by
  rw [isTwoPathFree_digraphOfArcSet_iff, isKFree_iff]
  constructor
  · intro hfree K hK hKsub
    obtain ⟨u, v, w, huv, hvw, rfl⟩ := mem_twoPathBrokenCircuits_iff.mp hK
    have huv_img : s(u, v) ∈ arcSym2 '' F := hKsub (Or.inl rfl)
    have hvw_img : s(v, w) ∈ arcSym2 '' F := hKsub (Or.inr rfl)
    obtain ⟨f₁, hf₁F, hf₁_eq⟩ := huv_img
    obtain ⟨f₂, hf₂F, hf₂_eq⟩ := hvw_img
    have hf₁ : f₁ = (u, v) := injOn_arcSym2_arcSet hT hL (hF hf₁F) huv hf₁_eq
    have hf₂ : f₂ = (v, w) := injOn_arcSym2_arcSet hT hL (hF hf₂F) hvw hf₂_eq
    exact hfree ⟨u, v, w, hf₁ ▸ hf₁F, hf₂ ▸ hf₂F⟩
  · rintro hKfree ⟨u, v, w, huvF, hvwF⟩
    have hK : ({s(u, v), s(v, w)} : Set (Sym2 V)) ∈ twoPathBrokenCircuits D :=
      mem_twoPathBrokenCircuits_iff.mpr ⟨u, v, w, hF huvF, hF hvwF, rfl⟩
    refine hKfree {s(u, v), s(v, w)} hK ?_
    rintro e (rfl | rfl)
    · exact ⟨(u, v), huvF, rfl⟩
    · exact ⟨(v, w), hvwF, rfl⟩

/-- Equivalent `digraphArcProj`-image formulation of `isTwoPathFree_digraphOfArcSet_iff_isKFree`. -/
theorem isTwoPathFree_digraphOfArcSet_iff_isKFree_digraphArcProj {V : Type*} {D : Digraph V}
    (hT : D.IsTransitive) (hL : D.IsLoopless) {F : Set (V × V)} (hF : F ⊆ D.arcSet) :
    IsTwoPathFree (digraphOfArcSet F) ↔
      IsKFree (twoPathBrokenCircuits D)
        (Subtype.val '' (digraphArcProj D hL '' { a : D.arcSet | a.1 ∈ F })) := by
  rw [coe_image_digraphArcProj_eq_image_arcSym2 hL hF]
  exact isTwoPathFree_digraphOfArcSet_iff_isKFree hT hL hF

/-! ### 4. Chromatic Polynomial Expansion over `2`-Path-Free Subdigraphs -/

/-- For any finite transitive loopless digraph `D`, the chromatic polynomial of its underlying
simple graph `D.toSimpleGraphInclusive` equals the alternating sum of
`(-1) ^ |F| * X ^ connCount(V, arcSym2 '' F)` over all `2`-path-free arc subsets `F ⊆ D.arcSet`. -/
theorem prop_digraph_twoPathFree_chrom {V : Type*} [Finite V]
    (D : Digraph V) (hT : D.IsTransitive) (hL : D.IsLoopless) :
    D.toSimpleGraphInclusive.chromaticPolynomial =
      ∑ᶠ F : { F : Set (V × V) // F ⊆ D.arcSet ∧ IsTwoPathFree (digraphOfArcSet F) },
        (-1 : Polynomial ℤ) ^ (F : Set (V × V)).ncard *
          Polynomial.X ^ connCount (SimpleGraph.fromEdgeSet (arcSym2 '' (F : Set (V × V)))) := by
  have hbc : ∀ K ∈ twoPathBrokenCircuits D,
      IsGraphBrokenCircuit D.toSimpleGraphInclusive (digraphEdgeLabel D hT hL) K :=
    fun _ hK ↦ isGraphBrokenCircuit_of_mem_twoPathBrokenCircuits hT hL hK
  rw [cor_chrompol_K_free D.toSimpleGraphInclusive (digraphEdgeLabel D hT hL) hbc]
  have hinj : Set.InjOn arcSym2 D.arcSet := injOn_arcSym2_arcSet hT hL
  have hleft : ∀ F : Set (V × V), F ⊆ D.arcSet →
      D.arcSet ∩ arcSym2 ⁻¹' (arcSym2 '' F) = F := by
    intro F hF
    ext a
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨haA, b, hbF, hba⟩ ↦ hinj (hF hbF) haA hba ▸ hbF,
      fun haF ↦ ⟨hF haF, a, haF, rfl⟩⟩
  have hright : ∀ E' : Set (Sym2 V), E' ⊆ D.toSimpleGraphInclusive.edgeSet →
      arcSym2 '' (D.arcSet ∩ arcSym2 ⁻¹' E') = E' := by
    intro E' hE'
    ext e
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨a, ⟨_, haE⟩, rfl⟩
      exact haE
    · intro he
      have he_img : e ∈ arcSym2 '' D.arcSet := by
        rw [← edgeSet_toSimpleGraphInclusive_of_isLoopless hL]
        exact hE' he
      obtain ⟨a, haA, rfl⟩ := he_img
      exact ⟨a, ⟨haA, he⟩, rfl⟩
  let eSub : { F : Set (V × V) // F ⊆ D.arcSet ∧ IsTwoPathFree (digraphOfArcSet F) } ≃
      { E' : Set (Sym2 V) //
          E' ⊆ D.toSimpleGraphInclusive.edgeSet ∧ IsKFree (twoPathBrokenCircuits D) E' } :=
    { toFun := fun F ↦
        ⟨arcSym2 '' F.1,
          by
            rw [edgeSet_toSimpleGraphInclusive_of_isLoopless hL]
            exact Set.image_mono F.2.1,
          (isTwoPathFree_digraphOfArcSet_iff_isKFree hT hL F.2.1).mp F.2.2⟩
      invFun := fun E' ↦
        ⟨D.arcSet ∩ arcSym2 ⁻¹' E'.1, Set.inter_subset_left, by
          rw [isTwoPathFree_digraphOfArcSet_iff_isKFree hT hL Set.inter_subset_left,
            hright E'.1 E'.2.1]
          exact E'.2.2⟩
      left_inv := fun F ↦ Subtype.ext (hleft F.1 F.2.1)
      right_inv := fun E' ↦ Subtype.ext (hright E'.1 E'.2.1) }
  rw [← finsum_comp_equiv eSub]
  refine finsum_congr fun F ↦ ?_
  have heSub : (eSub F : Set (Sym2 V)) = arcSym2 '' F.1 := rfl
  rw [heSub, (hinj.mono F.2.1).ncard_image]

/-- Spanning-subdigraph formulation of `prop_digraph_twoPathFree_chrom`: sums over all `2`-path-free
spanning subdigraphs `H ≤ D` using `H.arcSet.ncard` and `connCount H.toSimpleGraphInclusive`. -/
theorem prop_digraph_twoPathFree_chrom_subdigraph {V : Type*} [Finite V]
    (D : Digraph V) (hT : D.IsTransitive) (hL : D.IsLoopless) :
    D.toSimpleGraphInclusive.chromaticPolynomial =
      ∑ᶠ H : { H : Digraph V // H ≤ D ∧ IsTwoPathFree H },
        (-1 : Polynomial ℤ) ^ H.1.arcSet.ncard *
          Polynomial.X ^ connCount H.1.toSimpleGraphInclusive := by
  rw [prop_digraph_twoPathFree_chrom D hT hL]
  let eDig : { H : Digraph V // H ≤ D ∧ IsTwoPathFree H } ≃
      { F : Set (V × V) // F ⊆ D.arcSet ∧ IsTwoPathFree (digraphOfArcSet F) } :=
    { toFun := fun H ↦
        ⟨H.1.arcSet, fun ⟨u, v⟩ huv ↦ H.2.1 huv, by
          rw [digraphOfArcSet_arcSet]
          exact H.2.2⟩
      invFun := fun F ↦
        ⟨digraphOfArcSet F.1, fun u v huv ↦ F.2.1 huv, F.2.2⟩
      left_inv := fun H ↦ Subtype.ext (digraphOfArcSet_arcSet H.1)
      right_inv := fun F ↦ Subtype.ext (arcSet_digraphOfArcSet F.1) }
  rw [← finsum_comp_equiv eDig]
  refine finsum_congr fun H ↦ ?_
  have heDig : (eDig H : Set (V × V)) = H.1.arcSet := rfl
  rw [heDig, ← toSimpleGraphInclusive_eq_fromEdgeSet_image_arcSet (hL.anti H.2.1)]

/-! ### 5. Concrete Non-Vacuity Witness on the Strict-Order Transitive Tournament on `Fin 3` -/

/-- Concrete non-vacuity verification on the strict-order transitive tournament
`D₃ : Digraph (Fin 3) := ⟨(· < ·)⟩`: verifies `D₃.IsTransitive`, `D₃.IsLoopless`,
`D₃.toSimpleGraphInclusive = ⊤`, `(twoPathBrokenCircuits D₃).Nonempty`, `¬ IsTwoPathFree D₃`, and
instantiates `prop_digraph_twoPathFree_chrom` with
`D₃.toSimpleGraphInclusive.chromaticPolynomial = X * (X - 1) * (X - 2) ≠ 0`. -/
theorem transitiveTournament_fin3_twoPathFree_witness :
    let D₃ : Digraph (Fin 3) := ⟨(· < ·)⟩
    D₃.IsTransitive ∧
      D₃.IsLoopless ∧
      D₃.toSimpleGraphInclusive = ⊤ ∧
      (twoPathBrokenCircuits D₃).Nonempty ∧
      ¬ IsTwoPathFree D₃ ∧
      D₃.toSimpleGraphInclusive.chromaticPolynomial =
        Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) ∧
      D₃.toSimpleGraphInclusive.chromaticPolynomial ≠ 0 ∧
      D₃.toSimpleGraphInclusive.chromaticPolynomial =
        ∑ᶠ F : { F : Set (Fin 3 × Fin 3) //
            F ⊆ D₃.arcSet ∧ IsTwoPathFree (digraphOfArcSet F) },
          (-1 : Polynomial ℤ) ^ (F : Set (Fin 3 × Fin 3)).ncard *
            Polynomial.X ^ connCount
              (SimpleGraph.fromEdgeSet (arcSym2 '' (F : Set (Fin 3 × Fin 3)))) := by
  dsimp only
  let D₃ : Digraph (Fin 3) := ⟨(· < ·)⟩
  have hT₃ : D₃.IsTransitive := Digraph.isTransitive_iff.mpr fun _ _ _ ↦ lt_trans
  have hL₃ : D₃.IsLoopless := Digraph.isLoopless_iff.mpr fun _ ↦ lt_irrefl _
  have htop : D₃.toSimpleGraphInclusive = ⊤ := by
    ext u v
    rw [toSimpleGraphInclusive_adj_iff, SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, lt_or_gt_of_ne hne⟩⟩
  have hbc_ne : (twoPathBrokenCircuits D₃).Nonempty :=
    ⟨{s(0, 1), s(1, 2)},
      mem_twoPathBrokenCircuits_iff.mpr ⟨0, 1, 2, by decide, by decide, rfl⟩⟩
  have hnot_2pf : ¬ IsTwoPathFree D₃ := fun h ↦
    isTwoPathFree_iff.mp h 0 1 2 (by decide) (by decide)
  have hchrom : D₃.toSimpleGraphInclusive.chromaticPolynomial =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) := by
    rw [htop]
    exact SimpleGraph.chromaticPolynomial_top_fin_three
  refine ⟨hT₃, hL₃, htop, hbc_ne, hnot_2pf, hchrom,
    D₃.toSimpleGraphInclusive.monic_chromaticPolynomial.ne_zero,
    prop_digraph_twoPathFree_chrom D₃ hT₃ hL₃⟩

end Papers.arxiv_1604_03063
