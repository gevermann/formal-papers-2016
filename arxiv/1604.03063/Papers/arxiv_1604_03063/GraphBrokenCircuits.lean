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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Order.RelIso.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Finset.Max

/-!
# Graph Foundations, Broken Circuits, and Alternating Sums

This module formalizes the foundational graph-theoretic definitions, broken-circuit theory,
equality-edge sets of vertex colorings, and the alternating-sum cancellation identity from
Darij Grinberg, *Generalized Whitney formulas for broken circuits in ambigraphs and matroids*
(`arXiv:1604.03063v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_03063.twoElemSubsets`, `Papers.arxiv_1604_03063.offDiagSym2`,
  `Papers.arxiv_1604_03063.offDiagSym2EquivTwoElemSubsets`,
  `Papers.arxiv_1604_03063.simpleGraphOrderIsoEdgeSubsets`,
  `Papers.arxiv_1604_03063.edgeSet_fromEdgeSet_of_subset`: `2`-element vertex subsets,
  non-diagonal `Sym2` pairs, and the order isomorphism identifying `SimpleGraph V` with subsets
  of non-diagonal unordered pairs.
- `Papers.arxiv_1604_03063.IsProperColoring`,
  `Papers.arxiv_1604_03063.properColoringEquiv`: proper vertex colorings and equivalence with
  `SimpleGraph.Coloring`.
- `Papers.arxiv_1604_03063.IsVertexWalk`,
  `Papers.arxiv_1604_03063.exists_isVertexWalk_iff_reachable`,
  `Papers.arxiv_1604_03063.connCount`: vertex-list walks, equivalence with
  `SimpleGraph.Reachable` (inducing `G.reachableSetoid` and `G.ConnectedComponent`), and the
  connected-component count.
- `Papers.arxiv_1604_03063.cycleEdgeSet`, `Papers.arxiv_1604_03063.IsGraphCycle`,
  `Papers.arxiv_1604_03063.IsGraphCircuit`,
  `Papers.arxiv_1604_03063.isGraphCircuit_iff_exists_walk_isCycle`,
  `Papers.arxiv_1604_03063.isAcyclic_iff_not_exists_isGraphCircuit`: cycles (with `m > 2`,
  i.e., `4 ≤ vs.length`), circuits, and the bridge to `SimpleGraph.Walk.IsCycle` and
  `SimpleGraph.IsAcyclic`.
- `Papers.arxiv_1604_03063.IsGraphBrokenCircuit`, `Papers.arxiv_1604_03063.IsKFree`:
  broken circuits with respect to an edge labeling `ℓ : G.edgeSet → X` into a linear order and
  `𝔉`-free subsets.
- `Papers.arxiv_1604_03063.eqs`,
  `Papers.arxiv_1604_03063.isProperColoring_iff_edgeSet_inter_eqs_eq_empty`,
  `Papers.arxiv_1604_03063.mem_edgeSet_inter_eqs_of_isGraphCircuit_sdiff_subset`,
  `Papers.arxiv_1604_03063.IsGraphBrokenCircuit.nonempty`: equality-edge sets `Eqs f`, the
  proper-coloring characterization, the circuit monochromatic-closure lemma, and nonemptiness
  of broken circuits.
- `Papers.arxiv_1604_03063.iverson`,
  `Papers.arxiv_1604_03063.finsum_powerset_neg_one_pow_mul_prod_eq_iverson`,
  `Papers.arxiv_1604_03063.finsum_mem_powerset_neg_one_pow_mul_prod_eq_iverson`,
  `Papers.arxiv_1604_03063.finprod_zero_eq_ite_isKFree`,
  `Papers.arxiv_1604_03063.lem_NBCm_moeb`: Iverson brackets, the reusable abstract powerset
  sign-reversing involution cancellation engine, its `𝔉`-free `a = 0` specialization, and the
  weighted broken-circuit alternating-sum lemma.

## Source correspondence

In `chromatic.tex` (Sections 1, 2, and 3):

- Definition 1.1 (`def.graph`, `chromatic.tex:238–272`): `twoElemSubsets`, `offDiagSym2`,
  `offDiagSym2EquivTwoElemSubsets`, `simpleGraphOrderIsoEdgeSubsets`,
  `edgeSet_fromEdgeSet_of_subset`.
- Definition 1.2 (`def.coloring`, `chromatic.tex:274–291`): `IsProperColoring`,
  `isProperColoring_iff_forall_mem_edgeSet`, `properColoringEquiv`.
- Definition 1.6 (`def.walk`, `chromatic.tex:740–751`): `IsVertexWalk`,
  `exists_isVertexWalk_iff_reachable`.
- Definition 1.7 (a) (`def.connectedness`, `chromatic.tex:753–770`): `SimpleGraph.reachableSetoid`
  and `SimpleGraph.ConnectedComponent`, linked via
  `reachableSetoid_rel_iff_exists_isVertexWalk`.
- Definition 1.9 (`def.cycle`, `chromatic.tex:792–816`): `cycleEdgeSet`,
  `IsGraphCycle`, `IsGraphCircuit`, `isGraphCircuit_iff_exists_walk_isCycle`.
- Definition 1.10 (`def.BC`, `chromatic.tex:818–850`): `IsGraphBrokenCircuit`,
  `isGraphBrokenCircuit_iff_lt`.
- Definition 1.13 (`def.K-free`, `chromatic.tex:936–948`): `IsKFree`.
- Definition 2.1 (`def.Eqs`, `chromatic.tex:1301–1311`): `eqs`.
- Lemma 2.3 (`lem.Eqs.proper`, `chromatic.tex:1326–1331`):
  `isProperColoring_iff_edgeSet_inter_eqs_eq_empty`.
- Lemma 2.4 (`lem.Eqs.circuit`, `chromatic.tex:1455–1461`):
  `mem_edgeSet_inter_eqs_of_isGraphCircuit_sdiff_subset`.
- Lemma 2.6 (`lem.BC.nonempty`, `chromatic.tex:2522–2528`): `IsGraphBrokenCircuit.nonempty`,
  `IsGraphBrokenCircuit.ne_empty`.
- Definition 2.7 (`def.iverson`, `chromatic.tex:2597–2608`): `iverson`.
- Lemma 2.8 (`lem.NBCm.moeb`, `chromatic.tex:2610–2624`): `lem_NBCm_moeb` (via
  `finsum_powerset_neg_one_pow_mul_prod_eq_iverson`).
- Definition 3.3 (`def.conn`, `chromatic.tex:3449–3456`): `connCount`, `connCount_eq_fintype_card`,
  `connCount_bot`.
-/

public section

namespace Papers.arxiv_1604_03063

/-! ### 1. Graphs, Unordered Pairs, and Proper Colorings -/

/-- The set of all `2`-element subsets of `V`. -/
def twoElemSubsets (V : Type*) : Set (Set V) :=
  { S | S.ncard = 2 }

/-- Unfolding lemma for `twoElemSubsets`. -/
theorem twoElemSubsets_def (V : Type*) : twoElemSubsets V = { S | S.ncard = 2 } := by
  rfl

@[simp, grind =]
theorem mem_twoElemSubsets_iff {V : Type*} {S : Set V} :
    S ∈ twoElemSubsets V ↔ S.ncard = 2 := by
  rfl

/-- A subset of `V` has cardinality `2` if and only if it is `{s, t}` for distinct `s, t : V`. -/
theorem mem_twoElemSubsets_iff_exists_pair {V : Type*} {S : Set V} :
    S ∈ twoElemSubsets V ↔ ∃ s t : V, s ≠ t ∧ S = {s, t} :=
  Set.ncard_eq_two

/-- The set of non-diagonal unordered pairs in `Sym2 V`. -/
def offDiagSym2 (V : Type*) : Set (Sym2 V) :=
  { e | ¬ e.IsDiag }

/-- Unfolding lemma for `offDiagSym2`. -/
theorem offDiagSym2_def (V : Type*) : offDiagSym2 V = { e | ¬ e.IsDiag } := by
  rfl

@[simp, grind =]
theorem mem_offDiagSym2_iff {V : Type*} {e : Sym2 V} :
    e ∈ offDiagSym2 V ↔ ¬ e.IsDiag := by
  rfl

/-- An unordered pair `s(s, t)` is non-diagonal if and only if `s ≠ t`. -/
theorem s_mem_offDiagSym2_iff {V : Type*} {s t : V} :
    s(s, t) ∈ offDiagSym2 V ↔ s ≠ t := by
  simp

/-- Equivalence between non-diagonal elements of `Sym2 V` and `2`-element subsets of `V`,
sending an unordered pair `e` to `{ v : V | v ∈ e.1 }`. -/
noncomputable def offDiagSym2EquivTwoElemSubsets (V : Type*) :
    offDiagSym2 V ≃ twoElemSubsets V :=
  Equiv.ofBijective
    (fun e ↦
      ⟨{ v : V | v ∈ e.1 }, by
        obtain ⟨p, hp⟩ := e
        induction p using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa using hp
          have hset : ({ v : V | v ∈ s(a, b) } : Set V) = {a, b} := by
            ext v
            simp
          rw [mem_twoElemSubsets_iff, hset]
          exact Set.ncard_pair hab⟩)
    ⟨by
      rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h
      have hset : ({ v : V | v ∈ p₁ } : Set V) = { v : V | v ∈ p₂ } :=
        congrArg Subtype.val h
      ext : 1
      exact Sym2.ext fun v ↦ by simpa using Set.ext_iff.mp hset v,
     by
      rintro ⟨S, hS⟩
      obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hS
      refine ⟨⟨s(a, b), by simp [hab]⟩, Subtype.ext ?_⟩
      ext v
      simp⟩

@[simp, grind =]
theorem coe_offDiagSym2EquivTwoElemSubsets_apply {V : Type*} (e : offDiagSym2 V) :
    ((offDiagSym2EquivTwoElemSubsets V e : twoElemSubsets V) : Set V) = { v : V | v ∈ e.1 } := by
  rfl

/-- Order isomorphism between `SimpleGraph V` and subsets of `offDiagSym2 V`, given forward by
`SimpleGraph.edgeSet` and backward by `SimpleGraph.fromEdgeSet`. -/
def simpleGraphOrderIsoEdgeSubsets (V : Type*) :
    SimpleGraph V ≃o { E : Set (Sym2 V) // E ⊆ offDiagSym2 V } where
  toFun G := ⟨G.edgeSet, fun _ he ↦ G.not_isDiag_of_mem_edgeSet he⟩
  invFun E := SimpleGraph.fromEdgeSet E.1
  left_inv G := SimpleGraph.fromEdgeSet_edgeSet G
  right_inv E := by
    ext e
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Sym2.mem_diagSet]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, E.2 h⟩⟩
  map_rel_iff' {G₁ G₂} := SimpleGraph.edgeSet_subset_edgeSet

@[simp, grind =]
theorem coe_simpleGraphOrderIsoEdgeSubsets_apply {V : Type*} (G : SimpleGraph V) :
    ((simpleGraphOrderIsoEdgeSubsets V G : { E : Set (Sym2 V) // E ⊆ offDiagSym2 V }) :
      Set (Sym2 V)) = G.edgeSet := by
  rfl

@[simp, grind =]
theorem simpleGraphOrderIsoEdgeSubsets_symm_apply {V : Type*}
    (E : { E : Set (Sym2 V) // E ⊆ offDiagSym2 V }) :
    (simpleGraphOrderIsoEdgeSubsets V).symm E = SimpleGraph.fromEdgeSet E.1 := by
  rfl

/-- Forming a simple graph from a subset `F ⊆ G.edgeSet` recovers `F` as its edge set. -/
theorem edgeSet_fromEdgeSet_of_subset {V : Type*} {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : F ⊆ G.edgeSet) : (SimpleGraph.fromEdgeSet F).edgeSet = F := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Sym2.mem_diagSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.not_isDiag_of_mem_edgeSet (hF h)⟩⟩

/-- A map `f : V → X` is a proper `X`-coloring of `G` if adjacent vertices receive distinct
colors. -/
def IsProperColoring {V X : Type*} (G : SimpleGraph V) (f : V → X) : Prop :=
  ∀ ⦃s t : V⦄, G.Adj s t → f s ≠ f t

/-- Unfolding lemma for `IsProperColoring`. -/
theorem isProperColoring_def {V X : Type*} (G : SimpleGraph V) (f : V → X) :
    IsProperColoring G f = ∀ ⦃s t : V⦄, G.Adj s t → f s ≠ f t := by
  rfl

@[simp, grind =]
theorem isProperColoring_iff {V X : Type*} {G : SimpleGraph V} {f : V → X} :
    IsProperColoring G f ↔ ∀ ⦃s t : V⦄, G.Adj s t → f s ≠ f t := by
  rfl

/-- Characterization of proper colorings in terms of membership in `G.edgeSet`. -/
theorem isProperColoring_iff_forall_mem_edgeSet {V X : Type*} {G : SimpleGraph V} {f : V → X} :
    IsProperColoring G f ↔ ∀ ⦃s t : V⦄, s(s, t) ∈ G.edgeSet → f s ≠ f t := by
  simp [SimpleGraph.mem_edgeSet]

/-- Equivalence between proper `X`-colorings `{ f : V → X // IsProperColoring G f }` and
`SimpleGraph.Coloring G X`. -/
def properColoringEquiv {V : Type*} (G : SimpleGraph V) (X : Type*) :
    { f : V → X // IsProperColoring G f } ≃ G.Coloring X where
  toFun f := SimpleGraph.Coloring.mk f.1 fun hadj ↦ f.2 hadj
  invFun c := ⟨c, fun _ _ hadj ↦ c.valid hadj⟩
  left_inv _ := rfl
  right_inv c := by
    ext v
    rfl

@[simp, grind =]
theorem properColoringEquiv_apply_coe {V : Type*} (G : SimpleGraph V) (X : Type*)
    (f : { f : V → X // IsProperColoring G f }) (v : V) :
    properColoringEquiv G X f v = f.1 v := by
  rfl

@[simp, grind =]
theorem properColoringEquiv_symm_apply_coe {V : Type*} (G : SimpleGraph V) (X : Type*)
    (c : G.Coloring X) : (properColoringEquiv G X).symm c = (c : V → X) := by
  rfl

/-! ### 2. Vertex-List Walks, Reachability, and Connected Component Count -/

/-- A walk from `u` to `v` in `G` represented as a nonempty vertex sequence `(w₀, ..., wₖ)`
with `w₀ = u`, `wₖ = v`, and `{wᵢ, wᵢ₊₁} ∈ G.edgeSet` for every `0 ≤ i < k`. -/
def IsVertexWalk {V : Type*} (G : SimpleGraph V) (u v : V) (ws : List V) : Prop :=
  ws ≠ [] ∧ ws.head? = some u ∧ ws.getLast? = some v ∧
    ∀ (i : ℕ) (hi : i + 1 < ws.length), s(ws[i], ws[i + 1]) ∈ G.edgeSet

/-- Unfolding lemma for `IsVertexWalk`. -/
theorem isVertexWalk_def {V : Type*} (G : SimpleGraph V) (u v : V) (ws : List V) :
    IsVertexWalk G u v ws =
      (ws ≠ [] ∧ ws.head? = some u ∧ ws.getLast? = some v ∧
        ∀ (i : ℕ) (hi : i + 1 < ws.length), s(ws[i], ws[i + 1]) ∈ G.edgeSet) := by
  rfl

@[simp, grind =]
theorem isVertexWalk_iff {V : Type*} {G : SimpleGraph V} {u v : V} {ws : List V} :
    IsVertexWalk G u v ws ↔
      ws ≠ [] ∧ ws.head? = some u ∧ ws.getLast? = some v ∧
        ∀ (i : ℕ) (hi : i + 1 < ws.length), s(ws[i], ws[i + 1]) ∈ G.edgeSet := by
  rfl

/-- Private constructor building a `SimpleGraph.Walk u v` whose `support` equals `ws` from a
vertex-list walk. -/
private def walkOfIsVertexWalk {V : Type*} {G : SimpleGraph V} :
    ∀ (ws : List V) {u v : V}, IsVertexWalk G u v ws → { p : G.Walk u v // p.support = ws }
  | [], _, _, ⟨hne, _, _, _⟩ => absurd rfl hne
  | [a], u, v, ⟨_, hhead, hlast, _⟩ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact ⟨(SimpleGraph.Walk.nil : G.Walk u u).copy rfl (hhead.symm.trans hlast), by
      subst hhead
      simp⟩
  | a :: b :: rest, u, v, ⟨_, hhead, hlast, hadj⟩ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    have hub : G.Adj u b := by
      have h0 := hadj 0 (by simp)
      simpa [hhead, SimpleGraph.mem_edgeSet] using h0
    have hrec : IsVertexWalk G b v (b :: rest) := by
      refine ⟨List.cons_ne_nil _ _, rfl, ?_, fun i hi ↦ ?_⟩
      · simpa using hlast
      · have hi' : (i + 1) + 1 < (a :: b :: rest).length := by
          simp only [List.length_cons] at hi ⊢
          omega
        simpa only [List.getElem_cons_succ] using hadj (i + 1) hi'
    obtain ⟨p', hp'⟩ := walkOfIsVertexWalk (b :: rest) hrec
    exact ⟨SimpleGraph.Walk.cons hub p', by simp [hp', hhead]⟩

private theorem walk_edges_getElem_eq_support_pair {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi : i < p.length) :
    p.edges[i]'(by simpa using hi) =
      s(p.support[i]'(by rw [p.length_support]; omega),
        p.support[i + 1]'(by rw [p.length_support]; omega)) := by
  have hd : i < p.darts.length := by simpa using hi
  have hi0 : i < p.support.length := by rw [p.length_support]; omega
  have hi1 : i + 1 < p.support.length := by rw [p.length_support]; omega
  rw [p.getElem_edges_eq_edge_getElem_darts (by simpa using hi)]
  have hfst : p.darts[i].fst = p.support[i] := by
    rw [p.fst_darts_getElem hd, List.getElem_dropLast]
  have hsnd : p.darts[i].snd = p.support[i + 1] := by
    rw [p.snd_darts_getElem hd, List.getElem_tail]
  cases hd_eq : p.darts[i] with
  | mk prod hadj =>
    rcases prod with ⟨x, y⟩
    have hx : x = p.support[i] := by simpa [hd_eq] using hfst
    have hy : y = p.support[i + 1] := by simpa [hd_eq] using hsnd
    simp [SimpleGraph.Dart.edge, hx, hy]

private theorem isVertexWalk_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : IsVertexWalk G u v p.support := by
  refine ⟨p.support_ne_nil, ?_, ?_, fun i hi ↦ ?_⟩
  · rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
  · rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
  · have hlen : i < p.length := by
      rw [p.length_support] at hi
      omega
    rw [← walk_edges_getElem_eq_support_pair p i hlen]
    exact p.edges_subset_edgeSet (List.getElem_mem _)

/-- Two vertices `u` and `v` are joined by a vertex-list walk if and only if `G.Reachable u v`. -/
theorem exists_isVertexWalk_iff_reachable {V : Type*} {G : SimpleGraph V} {u v : V} :
    (∃ ws, IsVertexWalk G u v ws) ↔ G.Reachable u v :=
  ⟨fun ⟨ws, hws⟩ ↦ ⟨(walkOfIsVertexWalk ws hws).1⟩,
   fun ⟨p⟩ ↦ ⟨p.support, isVertexWalk_support p⟩⟩

/-- Two vertices are equivalent under the connectedness equivalence relation `G.reachableSetoid`
if and only if there exists a vertex-list walk between them; the quotient type of connected
components is `G.ConnectedComponent`. -/
theorem reachableSetoid_rel_iff_exists_isVertexWalk {V : Type*} {G : SimpleGraph V} {u v : V} :
    G.reachableSetoid u v ↔ ∃ ws, IsVertexWalk G u v ws :=
  exists_isVertexWalk_iff_reachable.symm

/-- The number of connected components of a simple graph `G`, defined as
`Nat.card G.ConnectedComponent`. -/
noncomputable def connCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

/-- Unfolding lemma for `connCount`. -/
theorem connCount_def {V : Type*} (G : SimpleGraph V) :
    connCount G = Nat.card G.ConnectedComponent := by
  rfl

@[simp, grind =]
theorem connCount_eq_fintype_card {V : Type*} (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    connCount G = Fintype.card G.ConnectedComponent :=
  Nat.card_eq_fintype_card

/-- On the edgeless graph `⊥ : SimpleGraph V`, every vertex forms a singleton connected
component, so `connCount ⊥ = Nat.card V`. -/
@[simp]
theorem connCount_bot {V : Type*} : connCount (⊥ : SimpleGraph V) = Nat.card V := by
  rw [connCount_def]
  refine Nat.card_congr
    { toFun := Quot.lift id fun u v h ↦ by
        obtain ⟨p⟩ := h
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim hadj
      invFun := Quot.mk _
      left_inv := Quot.ind fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-! ### 3. Cycles, Circuits, Broken Circuits, and `𝔉`-Free Subsets -/

/-- The set of unordered edges formed by consecutive entries of a vertex list `vs`. -/
def cycleEdgeSet {V : Type*} (vs : List V) : Set (Sym2 V) :=
  { e | ∃ (i : ℕ) (hi : i + 1 < vs.length), e = s(vs[i], vs[i + 1]) }

/-- Unfolding lemma for `cycleEdgeSet`. -/
theorem cycleEdgeSet_def {V : Type*} (vs : List V) :
    cycleEdgeSet vs = { e | ∃ (i : ℕ) (hi : i + 1 < vs.length), e = s(vs[i], vs[i + 1]) } := by
  rfl

@[simp, grind =]
theorem mem_cycleEdgeSet_iff {V : Type*} {vs : List V} {e : Sym2 V} :
    e ∈ cycleEdgeSet vs ↔ ∃ (i : ℕ) (hi : i + 1 < vs.length), e = s(vs[i], vs[i + 1]) := by
  rfl

/-- A cycle of a simple graph `G`: a vertex list `(v₁, v₂, ..., v_{m+1})` with `m > 2`
(`4 ≤ vs.length`), `v_{m+1} = v₁`, pairwise distinct `v₁, ..., v_m`, and each consecutive
pair `{vᵢ, vᵢ₊₁}` lying in `G.edgeSet`. -/
def IsGraphCycle {V : Type*} (G : SimpleGraph V) (vs : List V) : Prop :=
  4 ≤ vs.length ∧ vs.head? = vs.getLast? ∧ vs.dropLast.Nodup ∧
    ∀ (i : ℕ) (hi : i + 1 < vs.length), s(vs[i], vs[i + 1]) ∈ G.edgeSet

/-- Unfolding lemma for `IsGraphCycle`. -/
theorem isGraphCycle_def {V : Type*} (G : SimpleGraph V) (vs : List V) :
    IsGraphCycle G vs =
      (4 ≤ vs.length ∧ vs.head? = vs.getLast? ∧ vs.dropLast.Nodup ∧
        ∀ (i : ℕ) (hi : i + 1 < vs.length), s(vs[i], vs[i + 1]) ∈ G.edgeSet) := by
  rfl

@[simp, grind =]
theorem isGraphCycle_iff {V : Type*} {G : SimpleGraph V} {vs : List V} :
    IsGraphCycle G vs ↔
      4 ≤ vs.length ∧ vs.head? = vs.getLast? ∧ vs.dropLast.Nodup ∧
        ∀ (i : ℕ) (hi : i + 1 < vs.length), s(vs[i], vs[i + 1]) ∈ G.edgeSet := by
  rfl

/-- A circuit of a simple graph `G`: the set of edges traversed by a cycle of `G`. -/
def IsGraphCircuit {V : Type*} (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop :=
  ∃ vs : List V, IsGraphCycle G vs ∧ cycleEdgeSet vs = C

/-- Unfolding lemma for `IsGraphCircuit`. -/
theorem isGraphCircuit_def {V : Type*} (G : SimpleGraph V) (C : Set (Sym2 V)) :
    IsGraphCircuit G C = ∃ vs : List V, IsGraphCycle G vs ∧ cycleEdgeSet vs = C := by
  rfl

@[simp, grind =]
theorem isGraphCircuit_iff {V : Type*} {G : SimpleGraph V} {C : Set (Sym2 V)} :
    IsGraphCircuit G C ↔ ∃ vs : List V, IsGraphCycle G vs ∧ cycleEdgeSet vs = C := by
  rfl

/-- Every circuit of `G` is a subset of `G.edgeSet`. -/
theorem IsGraphCircuit.subset_edgeSet {V : Type*} {G : SimpleGraph V} {C : Set (Sym2 V)}
    (hC : IsGraphCircuit G C) : C ⊆ G.edgeSet := by
  obtain ⟨vs, ⟨_, _, _, hadj⟩, rfl⟩ := hC
  rintro _ ⟨i, hi, rfl⟩
  exact hadj i hi

private theorem cycleEdgeSet_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : cycleEdgeSet p.support = { e : Sym2 V | e ∈ p.edges } := by
  ext e
  simp only [mem_cycleEdgeSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hlen : i < p.length := by
      rw [p.length_support] at hi
      omega
    rw [← walk_edges_getElem_eq_support_pair p i hlen]
    exact List.getElem_mem _
  · intro he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hlen : i < p.length := by simpa using hi
    exact ⟨i, by rw [p.length_support]; omega, walk_edges_getElem_eq_support_pair p i hlen⟩

private theorem snd_mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {x y : V} :
    ∀ {a b : V} (w : G.Walk a b), s(x, y) ∈ w.edges → y ∈ w.support
  | _, _, .nil, h => by simp at h
  | _, _, .cons _ w', h => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff,
      SimpleGraph.Walk.support_cons] at h ⊢
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h'
    · exact Or.inr w'.start_mem_support
    · exact Or.inl rfl
    · exact Or.inr (snd_mem_support_of_mem_edges w' h')

private theorem walk_isCycle_of_three_le_length {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hlen : 3 ≤ p.length) (hnodup : p.support.dropLast.Nodup) :
    p.IsCycle := by
  have htail : p.support.tail.Nodup :=
    p.tail_support_perm_dropLast_support.nodup_iff.mpr hnodup
  cases p with
  | nil => simp at hlen
  | @cons _ v _ huv q =>
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    have hq_nodup : q.support.Nodup := by simpa using htail
    refine ⟨(SimpleGraph.Walk.isPath_def q).mpr hq_nodup, fun he ↦ ?_⟩
    cases q with
    | nil => simp at hlen
    | @cons _ w _ _ r =>
      have ⟨hv_notMem, hr_nodup⟩ := List.nodup_cons.mp hq_nodup
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at he
      rcases he with (⟨huv_eq, _⟩ | ⟨huw, _⟩) | he_r
      · exact G.ne_of_adj huv huv_eq
      · subst huw
        cases r with
        | nil => simp at hlen
        | cons _ r' =>
          exact (List.nodup_cons.mp hr_nodup).1 r'.end_mem_support
      · exact hv_notMem (snd_mem_support_of_mem_edges r he_r)

/-- Canonical bridge between circuits `IsGraphCircuit G C` and closed walks satisfying
`SimpleGraph.Walk.IsCycle`. -/
theorem isGraphCircuit_iff_exists_walk_isCycle {V : Type*} {G : SimpleGraph V}
    {C : Set (Sym2 V)} :
    IsGraphCircuit G C ↔
      ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ { e : Sym2 V | e ∈ p.edges } = C := by
  constructor
  · rintro ⟨vs, ⟨hlen, hhead_last, hnodup, hadj⟩, rfl⟩
    have hne : vs ≠ [] := by
      intro h
      simp [h] at hlen
    let u : V := vs.head hne
    have hhead : vs.head? = some u := List.head?_eq_some_head hne
    have hvw : IsVertexWalk G u u vs := ⟨hne, hhead, hhead_last.symm.trans hhead, hadj⟩
    obtain ⟨p, hp⟩ := walkOfIsVertexWalk vs hvw
    refine ⟨u, p, ?_, ?_⟩
    · refine walk_isCycle_of_three_le_length p ?_ (hp.symm ▸ hnodup)
      have hsupp := p.length_support
      rw [hp] at hsupp
      omega
    · rw [← cycleEdgeSet_support p, hp]
  · rintro ⟨u, p, hp, rfl⟩
    refine ⟨p.support, ?_, cycleEdgeSet_support p⟩
    have hvw := isVertexWalk_support p
    refine ⟨?_, hvw.2.1.trans hvw.2.2.1.symm, hp.nodup_dropLast_support, hvw.2.2.2⟩
    have h3 := hp.three_le_length
    rw [p.length_support]
    omega

/-- Every circuit of a simple graph is a finite set of edges. -/
theorem IsGraphCircuit.finite {V : Type*} {G : SimpleGraph V} {C : Set (Sym2 V)}
    (hC : IsGraphCircuit G C) : C.Finite := by
  obtain ⟨_, p, _, rfl⟩ := isGraphCircuit_iff_exists_walk_isCycle.mp hC
  exact List.finite_toSet p.edges

/-- Every circuit of a simple graph contains at least `3` distinct edges. -/
theorem IsGraphCircuit.three_le_ncard {V : Type*} {G : SimpleGraph V} {C : Set (Sym2 V)}
    (hC : IsGraphCircuit G C) : 3 ≤ C.ncard := by
  classical
  obtain ⟨_, p, hp, rfl⟩ := isGraphCircuit_iff_exists_walk_isCycle.mp hC
  have hset : ({ e : Sym2 V | e ∈ p.edges } : Set (Sym2 V)) = (p.edges.toFinset : Set (Sym2 V)) :=
    by
      ext e
      simp
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.edges_nodup, p.length_edges]
  exact hp.three_le_length

/-- Every circuit of a simple graph contains at least `2` distinct edges. -/
theorem IsGraphCircuit.two_le_ncard {V : Type*} {G : SimpleGraph V} {C : Set (Sym2 V)}
    (hC : IsGraphCircuit G C) : 2 ≤ C.ncard :=
  Nat.le_trans (by decide) hC.three_le_ncard

/-- A simple graph `G` is acyclic (`G.IsAcyclic`) if and only if it has no circuits. -/
theorem isAcyclic_iff_not_exists_isGraphCircuit {V : Type*} {G : SimpleGraph V} :
    G.IsAcyclic ↔ ¬ ∃ C, IsGraphCircuit G C := by
  simp only [SimpleGraph.IsAcyclic, isGraphCircuit_iff_exists_walk_isCycle]
  constructor
  · rintro h ⟨_, u, p, hp, _⟩
    exact h p hp
  · intro h u p hp
    exact h ⟨{ e | e ∈ p.edges }, u, p, hp, rfl⟩

/-- A broken circuit of `G` with respect to an edge labeling `ℓ : G.edgeSet → X` into a
linearly ordered set `X`: a set `C \ {e}` obtained by deleting from a circuit `C` the unique
edge `e ∈ C` maximizing `ℓ`. -/
def IsGraphBrokenCircuit {V X : Type*} [LinearOrder X] (G : SimpleGraph V)
    (ℓ : G.edgeSet → X) (K : Set (Sym2 V)) : Prop :=
  ∃ C : Set (Sym2 V), IsGraphCircuit G C ∧ ∃ e : G.edgeSet, (e : Sym2 V) ∈ C ∧
    (∀ e' : G.edgeSet, (e' : Sym2 V) ∈ C → ℓ e ≤ ℓ e' → e' = e) ∧
    K = C \ {(e : Sym2 V)}

/-- Unfolding lemma for `IsGraphBrokenCircuit`. -/
theorem isGraphBrokenCircuit_def {V X : Type*} [LinearOrder X] (G : SimpleGraph V)
    (ℓ : G.edgeSet → X) (K : Set (Sym2 V)) :
    IsGraphBrokenCircuit G ℓ K =
      (∃ C : Set (Sym2 V), IsGraphCircuit G C ∧ ∃ e : G.edgeSet, (e : Sym2 V) ∈ C ∧
        (∀ e' : G.edgeSet, (e' : Sym2 V) ∈ C → ℓ e ≤ ℓ e' → e' = e) ∧
        K = C \ {(e : Sym2 V)}) := by
  rfl

@[simp, grind =]
theorem isGraphBrokenCircuit_iff {V X : Type*} [LinearOrder X] {G : SimpleGraph V}
    {ℓ : G.edgeSet → X} {K : Set (Sym2 V)} :
    IsGraphBrokenCircuit G ℓ K ↔
      ∃ C : Set (Sym2 V), IsGraphCircuit G C ∧ ∃ e : G.edgeSet, (e : Sym2 V) ∈ C ∧
        (∀ e' : G.edgeSet, (e' : Sym2 V) ∈ C → ℓ e ≤ ℓ e' → e' = e) ∧
        K = C \ {(e : Sym2 V)} := by
  rfl

/-- Every broken circuit of `G` is a subset of `G.edgeSet`. -/
theorem IsGraphBrokenCircuit.subset_edgeSet {V X : Type*} [LinearOrder X] {G : SimpleGraph V}
    {ℓ : G.edgeSet → X} {K : Set (Sym2 V)} (hK : IsGraphBrokenCircuit G ℓ K) :
    K ⊆ G.edgeSet := by
  obtain ⟨C, hC, _, _, _, rfl⟩ := hK
  exact Set.sdiff_subset.trans hC.subset_edgeSet

/-- Characterization of `IsGraphBrokenCircuit` expressing unique maximality of `e` via strict
inequality `ℓ e' < ℓ e` for every `e' ∈ C` with `e' ≠ e`. -/
theorem isGraphBrokenCircuit_iff_lt {V X : Type*} [LinearOrder X] {G : SimpleGraph V}
    {ℓ : G.edgeSet → X} {K : Set (Sym2 V)} :
    IsGraphBrokenCircuit G ℓ K ↔
      ∃ C : Set (Sym2 V), IsGraphCircuit G C ∧ ∃ e : G.edgeSet, (e : Sym2 V) ∈ C ∧
        (∀ e' : G.edgeSet, (e' : Sym2 V) ∈ C → e' ≠ e → ℓ e' < ℓ e) ∧
        K = C \ {(e : Sym2 V)} := by
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ exists_congr fun e ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun e' ↦
      imp_congr_right fun _ ↦ ?_
  constructor
  · intro h hne
    exact lt_of_not_ge fun hle ↦ hne (h hle)
  · intro h hle
    by_contra hne
    exact not_lt_of_ge hle (h hne)

/-- A subset `F ⊆ α` is `𝔉`-free if it contains no member `K ∈ 𝔉` as a subset. -/
def IsKFree {α : Type*} (𝔉 : Set (Set α)) (F : Set α) : Prop :=
  ∀ K ∈ 𝔉, ¬ K ⊆ F

/-- Unfolding lemma for `IsKFree`. -/
theorem isKFree_def {α : Type*} (𝔉 : Set (Set α)) (F : Set α) :
    IsKFree 𝔉 F = ∀ K ∈ 𝔉, ¬ K ⊆ F := by
  rfl

@[grind =]
theorem isKFree_iff {α : Type*} {𝔉 : Set (Set α)} {F : Set α} :
    IsKFree 𝔉 F ↔ ∀ K ∈ 𝔉, ¬ K ⊆ F := by
  rfl

/-- Every set `F` is `∅`-free. -/
@[simp, grind .]
theorem isKFree_empty {α : Type*} (F : Set α) : IsKFree (∅ : Set (Set α)) F :=
  fun _ hK ↦ False.elim hK

/-! ### 4. Equality-Edge Sets `eqs f`, Circuit Monochromatic Closure, and Broken Circuits -/

/-- The set of non-diagonal unordered vertex pairs `{s, t}` on which `f : V → X` takes equal
values (`s ≠ t` and `f s = f t`). -/
def eqs {V X : Type*} (f : V → X) : Set (Sym2 V) :=
  { e | ∃ s t : V, s ≠ t ∧ f s = f t ∧ e = s(s, t) }

/-- Unfolding lemma for `eqs`. -/
theorem eqs_def {V X : Type*} (f : V → X) :
    eqs f = { e | ∃ s t : V, s ≠ t ∧ f s = f t ∧ e = s(s, t) } := by
  rfl

@[simp, grind =]
theorem mem_eqs_iff {V X : Type*} {f : V → X} {e : Sym2 V} :
    e ∈ eqs f ↔ ∃ s t : V, s ≠ t ∧ f s = f t ∧ e = s(s, t) := by
  rfl

/-- An unordered pair `s(s, t)` lies in `eqs f` if and only if `s ≠ t` and `f s = f t`. -/
theorem s_mem_eqs_iff {V X : Type*} {f : V → X} {s t : V} :
    s(s, t) ∈ eqs f ↔ s ≠ t ∧ f s = f t := by
  simp only [mem_eqs_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨a, b, hab, hfab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hab, hfab⟩
    · exact ⟨hab.symm, hfab.symm⟩
  · rintro ⟨hst, hfst⟩
    exact ⟨s, t, hst, hfst, Or.inl ⟨rfl, rfl⟩⟩

/-- Every element of `eqs f` is a non-diagonal unordered pair. -/
theorem eqs_subset_offDiagSym2 {V X : Type*} (f : V → X) : eqs f ⊆ offDiagSym2 V := by
  rintro _ ⟨s, t, hst, _, rfl⟩
  simpa using hst

/-- For any injective map `f : V → X`, `eqs f` is empty. -/
theorem eqs_eq_empty_of_injective {V X : Type*} {f : V → X} (hf : Function.Injective f) :
    eqs f = ∅ := by
  ext e
  simp only [mem_eqs_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro s t hst hfst _
  exact hst (hf hfst)

/-- A map `f : V → X` is a proper coloring of `G` if and only if `G.edgeSet ∩ eqs f = ∅`. -/
theorem isProperColoring_iff_edgeSet_inter_eqs_eq_empty {V X : Type*} {G : SimpleGraph V}
    {f : V → X} : IsProperColoring G f ↔ G.edgeSet ∩ eqs f = ∅ := by
  constructor
  · intro hf
    ext e
    simp only [Set.mem_inter_iff, mem_eqs_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro he ⟨s, t, _, hfst, rfl⟩
    exact hf he hfst
  · intro hempty s t hadj hfst
    have hmem : s(s, t) ∈ G.edgeSet ∩ eqs f :=
      ⟨hadj, s, t, G.ne_of_adj hadj, hfst, rfl⟩
    rw [hempty] at hmem
    exact hmem

/-- If `C` is a circuit of `G` and `e ∈ C` satisfies `C \ {e} ⊆ eqs f`, then
`e ∈ G.edgeSet ∩ eqs f`. -/
theorem mem_edgeSet_inter_eqs_of_isGraphCircuit_sdiff_subset {V X : Type*} {G : SimpleGraph V}
    {f : V → X} {C : Set (Sym2 V)} {e : Sym2 V} (hC : IsGraphCircuit G C) (he : e ∈ C)
    (hsub : C \ {e} ⊆ eqs f) : e ∈ G.edgeSet ∩ eqs f := by
  obtain ⟨u, p, hp, rfl⟩ := isGraphCircuit_iff_exists_walk_isCycle.mp hC
  obtain ⟨k, hk_edges, rfl⟩ := List.getElem_of_mem he
  have hk : k < p.length := by simpa using hk_edges
  have he_edgeSet : p.edges[k] ∈ G.edgeSet := p.edges_subset_edgeSet (List.getElem_mem _)
  have hstep : ∀ (i : ℕ) (hi : i < p.length), i ≠ k → f (p.getVert i) = f (p.getVert (i + 1)) := by
    intro i hi hik
    have hi_edges : i < p.edges.length := by simpa using hi
    have hne_edge : p.edges[i] ≠ p.edges[k] :=
      fun heq ↦ hik ((hp.edges_nodup.getElem_inj_iff (i := i) (j := k)).mp heq)
    have hmem_sdiff : p.edges[i] ∈ { x : Sym2 V | x ∈ p.edges } \ {p.edges[k]} :=
      ⟨List.getElem_mem _, hne_edge⟩
    have hpair : p.edges[i] = s(p.getVert i, p.getVert (i + 1)) := by
      rw [walk_edges_getElem_eq_support_pair p i hi,
        p.support_getElem_eq_getVert, p.support_getElem_eq_getVert]
    have heqs : s(p.getVert i, p.getVert (i + 1)) ∈ eqs f := hpair ▸ hsub hmem_sdiff
    exact (s_mem_eqs_iff.mp heqs).2
  have hleft : ∀ j ≤ k, f (p.getVert j) = f (p.getVert 0) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      exact (hstep j (by omega) (by omega)).symm.trans (ih (by omega))
  have hright : ∀ d, k + 1 + d ≤ p.length → f (p.getVert (k + 1 + d)) = f (p.getVert (k + 1)) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep_d := hstep (k + 1 + d) (by omega) (by omega)
      have heq_idx : k + 1 + (d + 1) = k + 1 + d + 1 := by omega
      rw [heq_idx, ← hstep_d]
      exact ih (by omega)
  have hfk0 : f (p.getVert k) = f u := by simpa using hleft k le_rfl
  have hfk1 : f (p.getVert (k + 1)) = f u := by
    have hd := hright (p.length - (k + 1)) (by omega)
    have hsum : k + 1 + (p.length - (k + 1)) = p.length := by omega
    rw [hsum, p.getVert_length] at hd
    exact hd.symm
  have hk_pair : p.edges[k] = s(p.getVert k, p.getVert (k + 1)) := by
    rw [walk_edges_getElem_eq_support_pair p k hk,
      p.support_getElem_eq_getVert, p.support_getElem_eq_getVert]
  have hadj_k : G.Adj (p.getVert k) (p.getVert (k + 1)) := by
    simpa [hk_pair, SimpleGraph.mem_edgeSet] using he_edgeSet
  refine ⟨he_edgeSet, ?_⟩
  rw [hk_pair, s_mem_eqs_iff]
  exact ⟨G.ne_of_adj hadj_k, hfk0.trans hfk1.symm⟩

/-- Every broken circuit of a simple graph is nonempty. -/
theorem IsGraphBrokenCircuit.nonempty {V X : Type*} [LinearOrder X] {G : SimpleGraph V}
    {ℓ : G.edgeSet → X} {K : Set (Sym2 V)} (hK : IsGraphBrokenCircuit G ℓ K) : K.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hempty
  obtain ⟨C, hC, e, heC, _, hK_eq⟩ := hK
  have hsub : C \ {(e : Sym2 V)} ⊆ eqs (id : V → V) := by
    rw [← hK_eq, hempty]
    exact Set.empty_subset _
  have hmem := mem_edgeSet_inter_eqs_of_isGraphCircuit_sdiff_subset hC heC hsub
  rw [eqs_eq_empty_of_injective Function.injective_id, Set.inter_empty] at hmem
  exact hmem

/-- No broken circuit of a simple graph is empty. -/
theorem IsGraphBrokenCircuit.ne_empty {V X : Type*} [LinearOrder X] {G : SimpleGraph V}
    {ℓ : G.edgeSet → X} {K : Set (Sym2 V)} (hK : IsGraphBrokenCircuit G ℓ K) : K ≠ ∅ :=
  hK.nonempty.ne_empty

/-! ### 5. Iverson Bracket, Abstract Alternating-Sum Engine, and Broken-Circuit Cancellation -/

/-- The Iverson bracket `[P] : ℤ` of a proposition `P`, equal to `1` if `P` holds and `0`
otherwise. -/
noncomputable def iverson (P : Prop) : ℤ := by
  classical exact if P then 1 else 0

/-- Unfolding lemma for `iverson`. -/
theorem iverson_def (P : Prop) : iverson P = @ite ℤ P (Classical.propDecidable P) 1 0 := by
  rfl

/-- Evaluation of `iverson P` as `if P then 1 else 0` under any `Decidable P` instance. -/
theorem iverson_eq_ite (P : Prop) [Decidable P] : iverson P = if P then 1 else 0 := by
  rw [iverson_def]
  congr

@[simp, grind =]
theorem iverson_true : iverson True = 1 := by
  rw [iverson_eq_ite]
  simp

@[simp, grind =]
theorem iverson_false : iverson False = 0 := by
  rw [iverson_eq_ite]
  simp

/-- If `P` holds, `iverson P = 1`. -/
theorem iverson_of_true {P : Prop} (h : P) : iverson P = 1 := by
  classical
  rw [iverson_eq_ite, ite_eq_left_iff]
  exact fun hn ↦ absurd h hn

/-- If `¬ P` holds, `iverson P = 0`. -/
theorem iverson_of_false {P : Prop} (h : ¬ P) : iverson P = 0 := by
  classical
  rw [iverson_eq_ite, ite_eq_right_iff]
  exact fun hp ↦ absurd hp h

/-- Cast of `iverson P` into any ring `k`. -/
theorem intCast_iverson {k : Type*} [Ring k] (P : Prop) [Decidable P] :
    ((iverson P : ℤ) : k) = if P then 1 else 0 := by
  rw [iverson_eq_ite]
  split_ifs <;> simp

/-- Specialization of the `𝔉`-product `(∏ᶠ K ⊆ F, 0)` to the `0`/`1` indicator of
`IsKFree 𝔉 F` when `{ K : 𝔉 // (K : Set α) ⊆ F }` is finite. -/
theorem finprod_zero_eq_ite_isKFree {α k : Type*} [CommMonoidWithZero k]
    (𝔉 : Set (Set α)) (F : Set α) [Decidable (IsKFree 𝔉 F)]
    (hfin : Finite { K : 𝔉 // (K : Set α) ⊆ F }) :
    (∏ᶠ _ : { K : 𝔉 // (K : Set α) ⊆ F }, (0 : k)) = if IsKFree 𝔉 F then 1 else 0 := by
  split_ifs with hfree
  · have hempty : IsEmpty { K : 𝔉 // (K : Set α) ⊆ F } :=
      ⟨fun ⟨⟨K, hK⟩, hKF⟩ ↦ hfree K hK hKF⟩
    exact finprod_of_isEmpty _
  · rw [isKFree_iff] at hfree
    push Not at hfree
    obtain ⟨K, hK, hKF⟩ := hfree
    exact finprod_eq_zero _ ⟨⟨K, hK⟩, hKF⟩ rfl (Set.toFinite _)

/-- Specialization of `(∏ᶠ K ⊆ F, 0)` to `if IsKFree 𝔉 F then 1 else 0` whenever `F` itself is
finite (which automatically makes `{ K : 𝔉 // (K : Set α) ⊆ F }` finite). -/
theorem finprod_zero_eq_ite_isKFree_of_finite {α k : Type*} [CommMonoidWithZero k]
    (𝔉 : Set (Set α)) {F : Set α} (hF : F.Finite) [Decidable (IsKFree 𝔉 F)] :
    (∏ᶠ _ : { K : 𝔉 // (K : Set α) ⊆ F }, (0 : k)) = if IsKFree 𝔉 F then 1 else 0 := by
  have hpow : Finite { S : Set α // S ⊆ F } := hF.powerset
  let g : { K : 𝔉 // (K : Set α) ⊆ F } → { S : Set α // S ⊆ F } :=
    fun x ↦ ⟨(x.1 : Set α), x.2⟩
  have hfin : Finite { K : 𝔉 // (K : Set α) ⊆ F } :=
    Finite.of_injective g fun x y h ↦ by
      have hval : (g x).1 = (g y).1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hval)
  exact finprod_zero_eq_ite_isKFree 𝔉 F hfin

/-- Reusable powerset sign-reversing involution cancellation identity (`∑ᶠ B ∈ 𝒫 S` form): if
every `K ∈ 𝔉` is nonempty and every nonempty `S` admits a pivot `d ∈ S` such that `K ⊆ insert d B`
implies `K ⊆ B` for all `B ⊆ S \ {d}`, then the weighted alternating sum over `B ∈ 𝒫 S` equals
`iverson (S = ∅)`. -/
theorem finsum_mem_powerset_neg_one_pow_mul_prod_eq_iverson {α k : Type*} [CommRing k]
    {S : Set α} (hSfin : S.Finite) {𝔉 : Set (Set α)} (hK_ne : ∀ K ∈ 𝔉, K.Nonempty)
    (a : 𝔉 → k)
    (hcancel : S.Nonempty → ∃ d ∈ S, ∀ K ∈ 𝔉, ∀ B ⊆ S \ {d}, K ⊆ insert d B → K ⊆ B) :
    (∑ᶠ B ∈ 𝒫 S, (-1 : k) ^ B.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ B }, a K.1) =
      (iverson (S = ∅) : k) := by
  by_cases hS : S = ∅
  · subst hS
    rw [Set.powerset_empty, finsum_mem_singleton, Set.ncard_empty, pow_zero, one_mul,
      iverson_of_true rfl, Int.cast_one]
    have hempty : IsEmpty { K : 𝔉 // (K : Set α) ⊆ (∅ : Set α) } :=
      ⟨fun ⟨⟨K, hK⟩, hK0⟩ ↦ (hK_ne K hK).ne_empty (Set.subset_empty_iff.mp hK0)⟩
    exact finprod_of_isEmpty _
  · have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hS
    obtain ⟨d, hd, hd_cancel⟩ := hcancel hSne
    rw [finsum_mem_powerset_sdiff_elem hSfin hd, iverson_of_false hS, Int.cast_zero]
    have hcongr :
        (∑ᶠ B ∈ 𝒫 (S \ {d}),
          (-1 : k) ^ (insert d B).ncard *
            ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ insert d B }, a K.1) =
        ∑ᶠ B ∈ 𝒫 (S \ {d}),
          -((-1 : k) ^ B.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ B }, a K.1) := by
      refine finsum_mem_congr rfl fun B hB ↦ ?_
      have hB_sub : B ⊆ S \ {d} := hB
      have hdB : d ∉ B := fun hd_in ↦ (hB_sub hd_in).2 rfl
      have hB_fin : B.Finite := hSfin.subset (hB_sub.trans Set.sdiff_subset)
      rw [Set.ncard_insert_of_notMem hdB hB_fin, pow_succ, mul_neg_one, neg_mul]
      congr 2
      let eSub : { K : 𝔉 // (K : Set α) ⊆ insert d B } ≃ { K : 𝔉 // (K : Set α) ⊆ B } :=
        Equiv.subtypeEquivRight fun K ↦
          ⟨hd_cancel K.1 K.2 B hB_sub, fun hKB ↦ hKB.trans (Set.subset_insert d B)⟩
      exact (finprod_comp_equiv eSub.symm (f := fun K : { K : 𝔉 // (K : Set α) ⊆ insert d B } ↦
        a K.1)).symm
    rw [hcongr]
    have hpow_fin : (𝒫 (S \ {d})).Finite := (hSfin.subset Set.sdiff_subset).powerset
    rw [finsum_mem_eq_finite_toFinset_sum _ hpow_fin,
      finsum_mem_eq_finite_toFinset_sum _ hpow_fin, Finset.sum_neg_distrib, add_neg_cancel]

/-- Reusable powerset sign-reversing involution cancellation identity (`∑ᶠ B : { B // B ⊆ S }`
subtype form). -/
theorem finsum_powerset_neg_one_pow_mul_prod_eq_iverson {α k : Type*} [CommRing k]
    {S : Set α} (hSfin : S.Finite) {𝔉 : Set (Set α)} (hK_ne : ∀ K ∈ 𝔉, K.Nonempty)
    (a : 𝔉 → k)
    (hcancel : S.Nonempty → ∃ d ∈ S, ∀ K ∈ 𝔉, ∀ B ⊆ S \ {d}, K ⊆ insert d B → K ⊆ B) :
    (∑ᶠ B : { B : Set α // B ⊆ S },
      (-1 : k) ^ (B : Set α).ncard * ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ (B : Set α) }, a K.1) =
      (iverson (S = ∅) : k) := by
  have hcoe := finsum_set_coe_eq_finsum_mem (𝒫 S)
    (f := fun B : Set α ↦ (-1 : k) ^ B.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set α) ⊆ B }, a K.1)
  exact hcoe.trans (finsum_mem_powerset_neg_one_pow_mul_prod_eq_iverson hSfin hK_ne a hcancel)

/-- Alternating-sum cancellation identity for broken circuits of a finite graph: for any edge
labeling `ℓ : G.edgeSet → X` into a linear order, any set `𝔉` of broken circuits of `G`, any
weights `a : 𝔉 → k` in a commutative ring `k`, and any map `f : V → Y`, summing
`(-1) ^ |B| * ∏_{K ∈ 𝔉, K ⊆ B} a_K` over `B ⊆ G.edgeSet ∩ eqs f` yields
`iverson (G.edgeSet ∩ eqs f = ∅)`. -/
theorem lem_NBCm_moeb {V X Y k : Type*} [Finite V] [LinearOrder X] [CommRing k]
    (G : SimpleGraph V) (ℓ : G.edgeSet → X) {𝔉 : Set (Set (Sym2 V))}
    (h𝔉 : ∀ K ∈ 𝔉, IsGraphBrokenCircuit G ℓ K) (a : 𝔉 → k) (f : V → Y) :
    (∑ᶠ B : { B : Set (Sym2 V) // B ⊆ G.edgeSet ∩ eqs f },
      (-1 : k) ^ (B : Set (Sym2 V)).ncard *
        ∏ᶠ K : { K : 𝔉 // (K : Set (Sym2 V)) ⊆ (B : Set (Sym2 V)) }, a K.1) =
      (iverson (G.edgeSet ∩ eqs f = ∅) : k) := by
  refine finsum_powerset_neg_one_pow_mul_prod_eq_iverson (Set.toFinite _)
    (fun K hK ↦ (h𝔉 K hK).nonempty) a fun hSne ↦ ?_
  classical
  let S' : Set G.edgeSet := { d : G.edgeSet | (d : Sym2 V) ∈ G.edgeSet ∩ eqs f }
  have hS'_fin : S'.Finite := Set.toFinite S'
  obtain ⟨d_raw, hd_raw⟩ := hSne
  have hS'_ne : hS'_fin.toFinset.Nonempty :=
    ⟨⟨d_raw, hd_raw.1⟩, hS'_fin.mem_toFinset.mpr hd_raw⟩
  obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := Finset.exists_max_image hS'_fin.toFinset ℓ hS'_ne
  have hd₀ : (d₀ : Sym2 V) ∈ G.edgeSet ∩ eqs f := hS'_fin.mem_toFinset.mp hd₀_mem
  refine ⟨(d₀ : Sym2 V), hd₀, fun K hK B hB hKB ↦ ?_⟩
  by_contra hnot_sub
  have hd_in_K : (d₀ : Sym2 V) ∈ K := by
    by_contra hd_not_K
    apply hnot_sub
    intro x hx
    rcases hKB hx with rfl | hxB
    · exact absurd hx hd_not_K
    · exact hxB
  obtain ⟨C, hC, e, heC, he_max, rfl⟩ := h𝔉 K hK
  have hd₀_C : (d₀ : Sym2 V) ∈ C := hd_in_K.1
  have hd₀_ne_e : d₀ ≠ e := fun h ↦ hd_in_K.2 (congrArg Subtype.val h)
  have hC_sdiff_eqs : C \ {(e : Sym2 V)} ⊆ eqs f := by
    refine hKB.trans ?_
    rintro x (rfl | hxB)
    · exact hd₀.2
    · exact (hB hxB).1.2
  have he_mem : (e : Sym2 V) ∈ G.edgeSet ∩ eqs f :=
    mem_edgeSet_inter_eqs_of_isGraphCircuit_sdiff_subset hC heC hC_sdiff_eqs
  have hle : ℓ e ≤ ℓ d₀ := hd₀_max e (hS'_fin.mem_toFinset.mpr he_mem)
  exact hd₀_ne_e (he_max d₀ hd₀_C hle)

end Papers.arxiv_1604_03063
