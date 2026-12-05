module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Daniel Lokshtanov, "A
   $2\ell k$ Kernel for $\ell$-Component Order Connectivity", arXiv:1610.04711,
   https://arxiv.org/abs/1610.04711. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_1610_04711.COCLPPolyTime
public import Papers.arxiv_1610_04711.Defs
public import Papers.arxiv_1610_04711.ExpansionPolyTime
public import Papers.arxiv_1610_04711.GraphPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_1610_04711.LPKernel
import Papers.arxiv_1610_04711.ReduciblePair

/-!
# Polynomial-Time $2\ell k$-Vertex Kernel for $\ell$-Component Order Connectivity

This module implements and verifies the complete polynomial-time kernelization of
Kumar–Lokshtanov (`arXiv:1610.04711`):
- `COCInstance`, `encCOCInstance`, and `COCProblem ℓ`: canonical `Cslib.Complexity` parameterized
  problem formulation for $\ell$-Component Order Connectivity;
- **Executable Lemma 16**: `findReduciblePair`, solving the $\ell$-COC LP via
  Khachiyan's ellipsoid method (`cocLPOptVal`, `solveCOCLP`) and calling `findReduciblePairInAB`
  (Lemma 9) on each `x_v = 1` optimal LP solution;
- **Executable Theorem 1**: `cocKernel`, alternating small-component
  pruning (`removeSmallComponents`), reducible-pair deletion (`findReduciblePair` +
  `deleteVertices`), and vertex normalization (`normalizeGraph`), certified with:
  - `cocKernel_mem_iff`: exact equivalence `cocKernel ℓ x ∈ COCProblem ℓ ↔ x ∈ COCProblem ℓ`;
  - `length_cocKernel_vertices_le`: `(cocKernel ℓ x).graph.vertices.length ≤ 2 * ℓ * x.k`
    (for `1 ≤ ℓ`, `1 ≤ x.k`, and for every YES-instance);
  - `cocKernel_k_le`: `(cocKernel ℓ x).k ≤ x.k`;
  - `computableInPolyTime_cocKernel`: native multi-tape Turing machine polynomial-time bound;
  - `isKernelization_cocKernel` and `COCProblem_hasPolyKernel`: `Cslib.Complexity.IsKernelization`
    and `Cslib.Complexity.HasPolyKernel` certificates under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section ProblemDefs

/-- An instance `(graph, k)` of **$\ell$-Component Order Connectivity** ($\ell$-COC). -/
@[ext]
structure COCInstance where
  /-- The input graph. -/
  graph : Graph
  /-- The vertex-deletion budget `k`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `COCInstance` as `(graph, k)` under `encPair encGraph encNat`. -/
@[expose] def encCOCInstance : COCInstance ↪ List Bool :=
  ⟨fun x => encPair encGraph encNat (x.graph, x.k), fun a b h => by
    have hp := (encPair encGraph encNat).injective h
    exact COCInstance.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

/-- **$\ell$-Component Order Connectivity** (`COCProblem ℓ`): the set of instances `(G, k)` whose
induced graph `G.induced` admits a vertex deletion set of size at most `k` leaving every connected
component of order at most `ℓ`. -/
def COCProblem (ℓ : ℕ) : Set COCInstance :=
  {x | IsCOCYesInstance x.graph.induced ℓ x.k}

/-- Semantic membership characterization of `COCProblem`. -/
theorem mem_COCProblem_iff {ℓ : ℕ} {x : COCInstance} :
    x ∈ COCProblem ℓ ↔ IsCOCYesInstance x.graph.induced ℓ x.k :=
  Iff.rfl

/-- Canonical trivial NO-instance for $\ell$-COC: the complete graph `K_{ℓ+1}` with `k = 0`. -/
@[expose] def cocNoInstance (ℓ : ℕ) : COCInstance :=
  { graph :=
      { vertices := List.range (ℓ + 1)
        edges := (List.range (ℓ + 1)).flatMap fun i =>
          ((List.range (ℓ + 1)).filter fun j => decide (i ≠ j)).map fun j => (i, j) }
    k := 0 }

/-- Relabel the distinct declared vertices of `G` canonically to `0, ..., |V(G)| - 1`. -/
@[expose] def normalizeGraph (G : Graph) : Graph :=
  let V := G.distinctVertices
  { vertices := List.range V.length
    edges := (List.range V.length).flatMap fun i =>
      ((List.range V.length).filter fun j =>
        decide (i ≠ j) && G.adjBool (V.getD i 0) (V.getD j 0)).map fun j => (i, j) }

end ProblemDefs

section AlgorithmDefs

/-- Helper for Lemma 16: test whether fixing `x_v = 1` preserves the optimal LP
value `opt0`, and if so search for a reducible pair `(X, Y)` with `X ⊆ A_v`, `Y ⊆ B_v`. -/
@[expose] def tryFixVertex (ℓ : ℕ) (G : Graph) (opt0 : ℚ) (v : ℕ) : Option (List ℕ × List ℕ) :=
  let Gv := deleteVertices G [v]
  if decide (1 + cocLPOptVal ℓ Gv = opt0) then
    let Vv := Gv.distinctVertices
    let xv := solveCOCLP ℓ Gv
    let Av := v :: ((List.range Vv.length).filter fun i =>
      decide (xv.getD i 0 = 1)).map fun i => Vv.getD i 0
    let Bv := ((List.range Vv.length).filter fun i =>
      decide (xv.getD i 0 = 0)).map fun i => Vv.getD i 0
    findReduciblePairInAB ℓ G Av Bv
  else none

/-- Executable **Lemma 16**: given a graph `G`, solve the $\ell$-COC LP and test
each vertex `v` for a reducible pair `(X, Y)` via `tryFixVertex`. -/
@[expose] def findReduciblePair (ℓ : ℕ) (G : Graph) : Option (List ℕ × List ℕ) :=
  let opt0 := cocLPOptVal ℓ G
  (G.distinctVertices.find? fun v => (tryFixVertex ℓ G opt0 v).isSome).elim none
    fun v => tryFixVertex ℓ G opt0 v

/-- One reduction step of the $\ell$-COC kernelization algorithm: prune components of order `≤ ℓ`,
check the `2ℓk` vertex bound, and otherwise find and delete a reducible pair `(X, Y)`. -/
@[expose] def cocKernelStep (ℓ : ℕ) (x : COCInstance) : COCInstance :=
  let G' := removeSmallComponents ℓ x.graph
  let n := G'.distinctVertices.length
  if decide (n ≤ 2 * ℓ * x.k) then ⟨G', x.k⟩
  else if decide (x.k = 0) then cocNoInstance ℓ
  else
    (findReduciblePair ℓ G').elim (cocNoInstance ℓ) fun p =>
      if decide (p.1.length ≤ x.k) then
        ⟨deleteVertices G' (p.1 ++ p.2), x.k - p.1.length⟩
      else cocNoInstance ℓ

/-- **Theorem 1**: polynomial-time $2\ell k$-vertex kernelization for
$\ell$-Component Order Connectivity. -/
@[expose] def cocKernel (ℓ : ℕ) (x : COCInstance) : COCInstance :=
  let st := (cocKernelStep ℓ)^[x.graph.distinctVertices.length + 1] x
  ⟨normalizeGraph st.graph, st.k⟩

end AlgorithmDefs

section GraphIsoHelpers

private theorem isCOCYesInstance_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {ℓ k : ℕ} (e : G ≃g H)
    (hyes : IsCOCYesInstance G ℓ k) : IsCOCYesInstance H ℓ k := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨S, hScard, hSsol⟩ := isCOCYesInstance_iff.mp hyes
  rw [isCOCSolution_iff_hits_connected] at hSsol
  refine isCOCYesInstance_iff.mpr ⟨S.image e, Finset.card_image_le.trans hScard,
    isCOCSolution_iff_hits_connected.mpr fun C hCcard hCconn => ?_⟩
  let C' := C.image e.symm
  have hC'card : C'.card = ℓ + 1 := by
    rw [Finset.card_image_of_injective _ e.symm.injective, hCcard]
  have hC'conn : IsConnectedSubset G C' := by
    rw [isConnectedSubset_iff] at hCconn ⊢
    have : Nonempty (C' : Set V) := (Finset.card_pos.mp (by omega : 0 < C'.card)).coe_sort
    refine ⟨fun a b => ?_⟩
    obtain ⟨a₀, ha₀, ha_eq⟩ := Finset.mem_image.mp a.2
    obtain ⟨b₀, hb₀, hb_eq⟩ := Finset.mem_image.mp b.2
    let hom : (H.induce (C : Set W)) →g (G.induce (C' : Set V)) :=
      ⟨fun u => ⟨e.symm u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩,
        fun h => e.symm.map_rel_iff.mpr h⟩
    have hr := (hCconn.preconnected ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩).map hom
    rwa [show hom ⟨a₀, ha₀⟩ = a from Subtype.ext ha_eq,
      show hom ⟨b₀, hb₀⟩ = b from Subtype.ext hb_eq] at hr
  obtain ⟨v, hvC', hvS⟩ := hSsol C' hC'card hC'conn
  obtain ⟨w, hwC, rfl⟩ := Finset.mem_image.mp hvC'
  exact ⟨w, hwC, by simpa using Finset.mem_image.mpr ⟨e.symm w, hvS, e.apply_symm_apply w⟩⟩

private theorem isCOCYesInstance_iff_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {ℓ k : ℕ} (e : G ≃g H) :
    IsCOCYesInstance G ℓ k ↔ IsCOCYesInstance H ℓ k :=
  ⟨isCOCYesInstance_of_iso e, isCOCYesInstance_of_iso e.symm⟩

private theorem isLPFeasible_of_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {ℓ : ℕ} (e : G ≃g H)
    {x : V → ℚ} (hx : IsLPFeasible G ℓ x) :
    IsLPFeasible H ℓ (fun w => x (e.symm w)) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨hbounds, hconn⟩ := isLPFeasible_iff.mp hx
  refine isLPFeasible_iff.mpr ⟨fun w => hbounds (e.symm w), fun C hCcard hCconn => ?_⟩
  let C' := C.image e.symm
  have hC'card : C'.card = ℓ + 1 := by
    rw [Finset.card_image_of_injective _ e.symm.injective, hCcard]
  have hC'conn : IsConnectedSubset G C' := by
    rw [isConnectedSubset_iff] at hCconn ⊢
    have : Nonempty (C' : Set V) := (Finset.card_pos.mp (by omega : 0 < C'.card)).coe_sort
    refine ⟨fun a b => ?_⟩
    obtain ⟨a₀, ha₀, ha_eq⟩ := Finset.mem_image.mp a.2
    obtain ⟨b₀, hb₀, hb_eq⟩ := Finset.mem_image.mp b.2
    let hom : (H.induce (C : Set W)) →g (G.induce (C' : Set V)) :=
      ⟨fun u => ⟨e.symm u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩,
        fun h => e.symm.map_rel_iff.mpr h⟩
    have hr := (hCconn.preconnected ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩).map hom
    rwa [show hom ⟨a₀, ha₀⟩ = a from Subtype.ext ha_eq,
      show hom ⟨b₀, hb₀⟩ = b from Subtype.ext hb_eq] at hr
  have hsum := hconn C' hC'card hC'conn
  rwa [Finset.sum_image (fun _ _ _ _ h => e.symm.injective h)] at hsum

private theorem isLPOptimal_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {ℓ : ℕ} (e : G ≃g H)
    {x : V → ℚ} (hx : IsLPOptimal G ℓ x) :
    IsLPOptimal H ℓ (fun w => x (e.symm w)) := by
  obtain ⟨hfeas, hopt⟩ := isLPOptimal_iff.mp hx
  refine isLPOptimal_iff.mpr ⟨isLPFeasible_of_iso e hfeas, fun y hy => ?_⟩
  have hy' : IsLPFeasible G ℓ (fun v => y (e v)) := by
    simpa using isLPFeasible_of_iso e.symm hy
  have h1 : ∑ w : W, x (e.symm w) = ∑ v : V, x v :=
    Fintype.sum_equiv e.symm (fun w => x (e.symm w)) x fun _ => rfl
  have h2 : ∑ w : W, y w = ∑ v : V, y (e v) :=
    (Fintype.sum_equiv e (fun v => y (e v)) y fun _ => rfl).symm
  rw [h1, h2]
  exact hopt _ hy'

private theorem cocNoInstance_notMem (ℓ : ℕ) : cocNoInstance ℓ ∉ COCProblem ℓ := by
  intro hmem
  rw [mem_COCProblem_iff] at hmem
  obtain ⟨S, hScard, hSsol⟩ := isCOCYesInstance_iff.mp hmem
  rw [isCOCSolution_iff_hits_connected] at hSsol
  have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hScard)
  let V := {v // v ∈ (cocNoInstance ℓ).graph.vertices}
  have hcard : (Finset.univ : Finset V).card = ℓ + 1 := by
    rw [Finset.card_univ, Graph.card_vertexSubtype]
    simp [cocNoInstance, List.toFinset_card_of_nodup List.nodup_range]
  have hconn : IsConnectedSubset (cocNoInstance ℓ).graph.induced (Finset.univ : Finset V) := by
    rw [isConnectedSubset_iff]
    have : Nonempty ((Finset.univ : Finset V) : Set V) :=
      (Finset.card_pos.mp (by omega : 0 < (Finset.univ : Finset V).card)).coe_sort
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl _
    · have hne : a.1.1 ≠ b.1.1 := fun h => hab (Subtype.ext (Subtype.ext h))
      have hadj : ((cocNoInstance ℓ).graph.induced.induce
          ((Finset.univ : Finset V) : Set V)).Adj a b := by
        change (cocNoInstance ℓ).graph.toSimpleGraph.Adj a.1.1 b.1.1
        rw [Graph.toSimpleGraph_adj]
        refine ⟨hne, Or.inl ?_⟩
        simp only [cocNoInstance, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, decide_eq_true_eq]
        exact ⟨a.1.1, List.mem_range.mp a.1.2, b.1.1, ⟨List.mem_range.mp b.1.2, hne⟩, rfl⟩
      exact hadj.reachable
  obtain ⟨v, _, hvS⟩ := hSsol Finset.univ hcard hconn
  rw [hSempty] at hvS
  exact Finset.notMem_empty v hvS

private theorem cocNoInstance_noSmallComponents (ℓ : ℕ) :
    NoSmallComponents (cocNoInstance ℓ).graph.induced ℓ := by
  classical
  rw [noSmallComponents_iff]
  intro c
  obtain ⟨u, hu⟩ := c.nonempty_supp
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
  have hall : ∀ v : {x // x ∈ (cocNoInstance ℓ).graph.vertices}, v ∈ c.supp := by
    intro v
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    by_cases hvu : v = u
    · rw [hvu]; exact hu
    · have hne : v.1 ≠ u.1 := fun h => hvu (Subtype.ext h)
      have hadj : (cocNoInstance ℓ).graph.induced.Adj v u := by
        change (cocNoInstance ℓ).graph.toSimpleGraph.Adj v.1 u.1
        rw [Graph.toSimpleGraph_adj]
        refine ⟨hne, Or.inl ?_⟩
        simp only [cocNoInstance, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, decide_eq_true_eq]
        exact ⟨v.1, List.mem_range.mp v.2, u.1, ⟨List.mem_range.mp u.2, hne⟩, rfl⟩
      exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hu
  have hsupp : c.supp = Set.univ := Set.eq_univ_of_forall hall
  rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card, Graph.card_vertexSubtype]
  simp [cocNoInstance, List.toFinset_card_of_nodup List.nodup_range]

private noncomputable def normalizeGraphIso (G : Graph) :
    (normalizeGraph G).induced ≃g G.induced where
  toFun u := G.vertexEquiv ⟨u.1, List.mem_range.mp u.2⟩
  invFun v := ⟨(G.vertexEquiv.symm v).1, List.mem_range.mpr (G.vertexEquiv.symm v).isLt⟩
  left_inv u := Subtype.ext (by simp)
  right_inv v := by simp
  map_rel_iff' {u v} := by
    let iu : Fin G.distinctVertices.length := ⟨u.1, List.mem_range.mp u.2⟩
    let iv : Fin G.distinctVertices.length := ⟨v.1, List.mem_range.mp v.2⟩
    change G.toSimpleGraph.Adj (G.vertexEquiv iu : ℕ) (G.vertexEquiv iv : ℕ) ↔
      (normalizeGraph G).toSimpleGraph.Adj u.1 v.1
    rw [G.vertexEquiv_apply iu, G.vertexEquiv_apply iv]
    have hmem : ∀ e, e ∈ (normalizeGraph G).edges ↔
        ∃ i < G.distinctVertices.length, ∃ j < G.distinctVertices.length,
          i ≠ j ∧ G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) = true ∧
          (i, j) = e := fun e => by
      simp only [normalizeGraph, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨i, hi, j, ⟨hj, hne, hadj⟩, heq⟩ => ⟨i, hi, j, hj, hne, hadj, heq⟩,
        fun ⟨i, hi, j, hj, hne, hadj, heq⟩ => ⟨i, hi, j, ⟨hj, hne, hadj⟩, heq⟩⟩
    conv_rhs => rw [Graph.toSimpleGraph_adj]
    rw [hmem, hmem]
    constructor
    · intro hadj
      have hne : u.1 ≠ v.1 := fun h => by
        have hiu : iu = iv := Fin.ext h
        rw [hiu] at hadj
        exact G.toSimpleGraph.loopless.irrefl _ hadj
      refine ⟨hne, Or.inl ⟨u.1, List.mem_range.mp u.2, v.1, List.mem_range.mp v.2, hne,
        (G.adjBool_eq_true_iff _ _).mpr hadj, rfl⟩⟩
    · rintro ⟨_, (⟨a, _, b, _, _, hab, heq⟩ | ⟨a, _, b, _, _, hab, heq⟩)⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact (G.adjBool_eq_true_iff _ _).mp hab
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ((G.adjBool_eq_true_iff _ _).mp hab).symm

private theorem isCOCYesInstance_normalizeGraph_iff (G : Graph) (ℓ k : ℕ) :
    IsCOCYesInstance (normalizeGraph G).induced ℓ k ↔ IsCOCYesInstance G.induced ℓ k :=
  isCOCYesInstance_iff_of_iso (normalizeGraphIso G)

end GraphIsoHelpers

section Lemma16Correctness

private theorem tryFixVertex_lists_valid (ℓ : ℕ) (G : Graph) {v : ℕ}
    (hv : v ∈ G.distinctVertices) :
    let Gv := deleteVertices G [v]
    let Vv := Gv.distinctVertices
    let xv := solveCOCLP ℓ Gv
    let Av := v :: ((List.range Vv.length).filter fun i =>
      decide (xv.getD i 0 = 1)).map fun i => Vv.getD i 0
    let Bv := ((List.range Vv.length).filter fun i =>
      decide (xv.getD i 0 = 0)).map fun i => Vv.getD i 0
    Av.Nodup ∧ (∀ a ∈ Av, a ∈ G.vertices) ∧
    Bv.Nodup ∧ (∀ b ∈ Bv, b ∈ G.vertices) ∧
    (∀ a ∈ Av, a ∉ Bv) := by
  intro Gv Vv xv Av Bv
  have hVv_sub : ∀ u ∈ Vv, u ∈ G.vertices ∧ u ≠ v := fun u hu => by
    have hmem := mem_deleteVertices_vertices_iff.mp (Graph.mem_distinctVertices.mp hu)
    exact ⟨hmem.1, fun heq => hmem.2 (List.mem_singleton.mpr heq)⟩
  have hget_mem : ∀ {i : ℕ}, i < Vv.length → Vv.getD i 0 ∈ Vv := fun hi => by
    rw [List.getD_eq_getElem Vv 0 hi]; exact List.getElem_mem hi
  have hmap_nodup : ∀ p : ℕ → Bool,
      (((List.range Vv.length).filter p).map fun i => Vv.getD i 0).Nodup := fun p =>
    (List.nodup_range.filter p).map_on fun i₁ hi₁ i₂ hi₂ heq => by
      have h1 : i₁ < Vv.length := List.mem_range.mp (List.mem_filter.mp hi₁).1
      have h2 : i₂ < Vv.length := List.mem_range.mp (List.mem_filter.mp hi₂).1
      rw [List.getD_eq_getElem Vv 0 h1, List.getD_eq_getElem Vv 0 h2] at heq
      exact Gv.nodup_distinctVertices.getElem_inj_iff.mp heq
  have hAv_nodup : Av.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, hmap_nodup _⟩
    intro hmem
    obtain ⟨i, hi, hiv⟩ := List.mem_map.mp hmem
    have hilt : i < Vv.length := List.mem_range.mp (List.mem_filter.mp hi).1
    exact (hVv_sub _ (hget_mem hilt)).2 hiv
  have hAv_sub : ∀ a ∈ Av, a ∈ G.vertices := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | htail
    · exact Graph.mem_distinctVertices.mp hv
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp htail
      exact (hVv_sub _ (hget_mem (List.mem_range.mp (List.mem_filter.mp hi).1))).1
  have hBv_nodup : Bv.Nodup := hmap_nodup _
  have hBv_sub : ∀ b ∈ Bv, b ∈ G.vertices := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact (hVv_sub _ (hget_mem (List.mem_range.mp (List.mem_filter.mp hi).1))).1
  have hdisj : ∀ a ∈ Av, a ∉ Bv := by
    intro a ha hb
    obtain ⟨j, hj, hja⟩ := List.mem_map.mp hb
    have hjlt : j < Vv.length := List.mem_range.mp (List.mem_filter.mp hj).1
    have hj0 : xv.getD j 0 = 0 := of_decide_eq_true (List.mem_filter.mp hj).2
    rcases List.mem_cons.mp ha with rfl | htail
    · exact (hVv_sub _ (hget_mem hjlt)).2 hja
    · obtain ⟨i, hi, hia⟩ := List.mem_map.mp htail
      have hilt : i < Vv.length := List.mem_range.mp (List.mem_filter.mp hi).1
      have hi1 : xv.getD i 0 = 1 := of_decide_eq_true (List.mem_filter.mp hi).2
      have hij_val : Vv[i] = Vv[j] := by
        rw [← List.getD_eq_getElem Vv 0 hilt, ← List.getD_eq_getElem Vv 0 hjlt]
        exact hia.trans hja.symm
      have hij : i = j := Gv.nodup_distinctVertices.getElem_inj_iff.mp hij_val
      subst hij
      rw [hi1] at hj0
      exact one_ne_zero hj0
  exact ⟨hAv_nodup, hAv_sub, hBv_nodup, hBv_sub, hdisj⟩

/-- **Soundness of executable Lemma 16**: any pair `(X, Y)` returned by
`findReduciblePair ℓ G` (`1 ≤ ℓ`) is a valid reducible pair of `G.induced` with `X.Nodup`,
`Y.Nodup`, `X.length > 0`, and `X, Y ⊆ G.vertices`. -/
theorem findReduciblePair_sound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {G : Graph} {X Y : List ℕ}
    (h : findReduciblePair ℓ G = some (X, Y)) :
    X.Nodup ∧ (∀ x ∈ X, x ∈ G.vertices) ∧ X.length > 0 ∧
    Y.Nodup ∧ (∀ y ∈ Y, y ∈ G.vertices) ∧
    IsReduciblePair G.induced ℓ (finsetOfList G X) (finsetOfList G Y) := by
  unfold findReduciblePair at h
  cases hfind : G.distinctVertices.find?
      (fun v => (tryFixVertex ℓ G (cocLPOptVal ℓ G) v).isSome) with
  | none => simp [hfind] at h
  | some v =>
    simp only [hfind, Option.elim_some] at h
    have hv : v ∈ G.distinctVertices := List.mem_of_find?_eq_some hfind
    unfold tryFixVertex at h
    dsimp only at h
    by_cases hopt : 1 + cocLPOptVal ℓ (deleteVertices G [v]) = cocLPOptVal ℓ G
    · simp only [hopt, decide_true, ↓reduceIte] at h
      obtain ⟨hAv_nd, hAv_sub, hBv_nd, hBv_sub, hdisj⟩ := tryFixVertex_lists_valid ℓ G hv
      obtain ⟨hXnd, hXsub, hXpos, hYnd, hYsub, hred⟩ :=
        findReduciblePairInAB_sound hℓ hAv_nd hAv_sub hBv_nd hBv_sub hdisj h
      exact ⟨hXnd, fun x hx => hAv_sub x (hXsub x hx), hXpos,
        hYnd, fun y hy => hBv_sub y (hYsub y hy), hred⟩
    · simp only [hopt, decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

/-- **Completeness of executable Lemma 16**: if `1 ≤ ℓ`, `1 ≤ k`, `G.induced` has
no components of order `≤ ℓ`, `2ℓk ≤ |V(G)|`, and `(G, k)` is a YES-instance of $\ell$-COC, then
`findReduciblePair ℓ G` returns `some (X, Y)`. -/
theorem findReduciblePair_complete {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) {G : Graph}
    (hnosmall : NoSmallComponents G.induced ℓ)
    (hcard : 2 * ℓ * k ≤ G.distinctVertices.length)
    (hyes : IsCOCYesInstance G.induced ℓ k) :
    findReduciblePair ℓ G ≠ none := by
  classical
  let V := {u // u ∈ G.vertices}
  have hcardV : 2 * ℓ * k ≤ Fintype.card V := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]; exact hcard
  obtain ⟨_, hx₀_opt, hx₀_sum⟩ := solveCOCLP_spec ℓ G
  let x₀ : V → ℚ := fun u => (solveCOCLP ℓ G).getD (G.vertexEquiv.symm u).1 0
  let isoV (v : V) : (deleteVertices G [v.1]).induced ≃g G.induced.induce {u : V | u ≠ v} :=
    (deleteVerticesIso G [v.1]).trans
      { toFun := fun u => ⟨u.1, fun heq => u.2 (List.mem_singleton.mpr (congrArg Subtype.val heq))⟩
        invFun := fun u => ⟨u.1, fun hmem => u.2 (Subtype.ext (List.mem_singleton.mp hmem))⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
  let x_ext : V → V → ℚ := fun v u =>
    if h : u = v then 1
    else (solveCOCLP ℓ (deleteVertices G [v.1])).getD
      ((deleteVertices G [v.1]).vertexEquiv.symm ((isoV v).symm ⟨u, h⟩)).1 0
  have hx_ext_one : ∀ v, x_ext v v = 1 := fun v => by simp [x_ext]
  have hx_ext_opt : ∀ v, IsLPOptimal (G.induced.induce {u : V | u ≠ v}) ℓ
      (fun u : {u : V | u ≠ v} => x_ext v u.1) := by
    intro v
    have hopt_v := (solveCOCLP_spec ℓ (deleteVertices G [v.1])).2.1
    have htrans := isLPOptimal_of_iso (isoV v) hopt_v
    have hfun : (fun u : {u : V | u ≠ v} => x_ext v u.1) =
        fun u => (solveCOCLP ℓ (deleteVertices G [v.1])).getD
          ((deleteVertices G [v.1]).vertexEquiv.symm ((isoV v).symm u)).1 0 := by
      ext u
      have hu : u.1 ≠ v := u.2
      simp [x_ext, hu]
    rwa [hfun]
  obtain ⟨v, hval_eq, X₀, Y₀, hred₀, hX₀1, hY₀0⟩ :=
    ker_step_sound_and_complete hℓ hk hnosmall hcardV hyes hx₀_opt x_ext hx_ext_one hx_ext_opt
  -- Show `1 + cocLPOptVal ℓ (deleteVertices G [v.1]) = cocLPOptVal ℓ G`.
  have hopt_eq : 1 + cocLPOptVal ℓ (deleteVertices G [v.1]) = cocLPOptVal ℓ G := by
    have hsum_v := (solveCOCLP_spec ℓ (deleteVertices G [v.1])).2.2
    have hsplit : ∑ u : V, x_ext v u =
        x_ext v v + ∑ u : {u : V | u ≠ v}, x_ext v u.1 := by
      have h1 := Finset.add_sum_erase Finset.univ (x_ext v) (Finset.mem_univ v)
      have h2 : ∑ u : {u : V | u ≠ v}, x_ext v u.1 =
          ∑ u ∈ Finset.univ.erase v, x_ext v u := by
        let e : {u : V | u ≠ v} ≃ Finset.univ.erase v :=
          { toFun := fun u => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
            invFun := fun u => ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Finset.sum_coe_sort (Finset.univ.erase v)]
        exact Fintype.sum_equiv e (fun u => x_ext v u.1) (fun u => x_ext v u.1) fun _ => rfl
      rw [h2, h1]
    have hsub_sum : ∑ u : {u : V | u ≠ v}, x_ext v u.1 =
        cocLPOptVal ℓ (deleteVertices G [v.1]) := by
      rw [← hsum_v]
      refine Fintype.sum_equiv (isoV v).symm _ _ fun u => ?_
      have hu : u.1 ≠ v := u.2
      simp [x_ext, hu]
    rw [← hx₀_sum, ← hval_eq, hsplit, hx_ext_one v, hsub_sum]
  -- Show `tryFixVertex ℓ G (cocLPOptVal ℓ G) v.1` returns `some _`.
  have hv_dist : v.1 ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr v.2
  set Gv := deleteVertices G [v.1]
  set Vv := Gv.distinctVertices
  set xv := solveCOCLP ℓ Gv
  set Av := v.1 :: ((List.range Vv.length).filter fun i =>
    decide (xv.getD i 0 = 1)).map fun i => Vv.getD i 0
  set Bv := ((List.range Vv.length).filter fun i =>
    decide (xv.getD i 0 = 0)).map fun i => Vv.getD i 0
  have hX₀_sub : X₀ ⊆ finsetOfList G Av := by
    intro u hu
    rw [mem_finsetOfList]
    by_cases huv : u = v
    · rw [huv]; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      let w : {z // z ∈ Gv.vertices} := (isoV v).symm ⟨u, huv⟩
      let i := Gv.vertexEquiv.symm w
      have hi1 : xv.getD i.1 0 = 1 := by
        have h1 := hX₀1 u hu
        simp only [x_ext, huv, ↓reduceDIte] at h1
        exact h1
      have hw_val : (w : ℕ) = u.1 := deleteVerticesIso_symm_val G [v.1] _
      have hval : Vv.getD i.1 0 = u.1 := by
        have h1 := Gv.vertexEquiv_apply i
        simp only [i, Equiv.apply_symm_apply] at h1
        exact h1.symm.trans hw_val
      exact List.mem_map.mpr ⟨i.1, List.mem_filter.mpr
        ⟨List.mem_range.mpr i.isLt, decide_eq_true hi1⟩, hval⟩
  have hY₀_sub : Y₀ ⊆ finsetOfList G Bv := by
    intro u hu
    rw [mem_finsetOfList]
    have huv : u ≠ v := fun h => by
      have h0 := hY₀0 u hu
      rw [h, hx_ext_one v] at h0
      exact one_ne_zero h0
    let w : {z // z ∈ Gv.vertices} := (isoV v).symm ⟨u, huv⟩
    let i := Gv.vertexEquiv.symm w
    have hi0 : xv.getD i.1 0 = 0 := by
      have h0 := hY₀0 u hu
      simp only [x_ext, huv, ↓reduceDIte] at h0
      exact h0
    have hw_val : (w : ℕ) = u.1 := deleteVerticesIso_symm_val G [v.1] _
    have hval : Vv.getD i.1 0 = u.1 := by
      have h1 := Gv.vertexEquiv_apply i
      simp only [i, Equiv.apply_symm_apply] at h1
      exact h1.symm.trans hw_val
    exact List.mem_map.mpr ⟨i.1, List.mem_filter.mpr
      ⟨List.mem_range.mpr i.isLt, decide_eq_true hi0⟩, hval⟩
  obtain ⟨hAv_nd, hAv_sub, hBv_nd, hBv_sub, hdisj⟩ := tryFixVertex_lists_valid ℓ G hv_dist
  obtain ⟨X, Y, hAB⟩ := findReduciblePairInAB_complete hℓ hAv_nd hAv_sub hBv_nd hBv_sub hdisj
    ⟨X₀, Y₀, hX₀_sub, hY₀_sub, hred₀⟩
  have htry_some : (tryFixVertex ℓ G (cocLPOptVal ℓ G) v.1).isSome = true := by
    unfold tryFixVertex
    dsimp only
    dsimp only [Gv] at hopt_eq
    simp only [hopt_eq, decide_true, ↓reduceIte]
    change (findReduciblePairInAB ℓ G Av Bv).isSome = true
    rw [hAB]; rfl
  have hfind_ne : G.distinctVertices.find?
      (fun u => (tryFixVertex ℓ G (cocLPOptVal ℓ G) u).isSome) ≠ none := by
    intro hnone
    have hfalse := List.find?_eq_none.mp hnone v.1 hv_dist
    exact hfalse htry_some
  obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.mp hfind_ne
  have hv'_some : (tryFixVertex ℓ G (cocLPOptVal ℓ G) v').isSome = true :=
    List.find?_some (p := fun u => (tryFixVertex ℓ G (cocLPOptVal ℓ G) u).isSome) hv'
  unfold findReduciblePair
  dsimp only
  rw [hv', Option.elim_some]
  exact Option.isSome_iff_ne_none.mp hv'_some

end Lemma16Correctness

section Theorem1Correctness

private theorem cocKernelStep_mem_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : COCInstance) :
    cocKernelStep ℓ x ∈ COCProblem ℓ ↔ x ∈ COCProblem ℓ := by
  unfold cocKernelStep
  dsimp only
  set G' := removeSmallComponents ℓ x.graph
  obtain ⟨hnosmall, hiffG'⟩ := removeSmallComponents_spec ℓ x.k x.graph
  by_cases hle : G'.distinctVertices.length ≤ 2 * ℓ * x.k
  · simp only [hle, decide_true, ↓reduceIte, mem_COCProblem_iff]
    exact hiffG'
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hk0 : x.k = 0
    · simp only [hk0, decide_true, ↓reduceIte]
      have hno_x : x ∉ COCProblem ℓ := by
        intro hyes
        rw [mem_COCProblem_iff] at hyes
        have hyes' := hiffG'.mpr hyes
        obtain ⟨S, hScard, hSsol⟩ := isCOCYesInstance_iff.mp hyes'
        have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk0 ▸ hScard))
        have hpos : 0 < G'.distinctVertices.length := by omega
        obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_length_pos hpos
        have hv₀V : v₀ ∈ G'.vertices := Graph.mem_distinctVertices.mp hv₀
        let c := G'.induced.connectedComponentMk ⟨v₀, hv₀V⟩
        have hbig : ℓ < c.supp.ncard := noSmallComponents_iff.mp hnosmall c
        have hsub : ∀ v, v ∈ S → False := fun v hv => by
          rw [hSempty] at hv; exact Finset.notMem_empty v hv
        let e_empty : G'.induced ≃g G'.induced.induce {v | v ∉ S} :=
          { toFun := fun v => ⟨v, hsub v⟩
            invFun := fun v => v.1
            left_inv := fun _ => rfl
            right_inv := fun _ => Subtype.ext rfl
            map_rel_iff' := Iff.rfl }
        have hsmall := isCOCSolution_iff.mp hSsol
          ((G'.induced.induce {v | v ∉ S}).connectedComponentMk (e_empty ⟨v₀, hv₀V⟩))
        have hcard_eq : c.supp.ncard =
            ((G'.induced.induce {v | v ∉ S}).connectedComponentMk
              (e_empty ⟨v₀, hv₀V⟩)).supp.ncard := by
          have hfin1 : c.supp.Finite := Set.toFinite _
          have hfin2 : ((G'.induced.induce {v | v ∉ S}).connectedComponentMk
              (e_empty ⟨v₀, hv₀V⟩)).supp.Finite := Set.toFinite _
          rw [Set.ncard_eq_toFinset_card _ hfin1, Set.ncard_eq_toFinset_card _ hfin2]
          refine Finset.card_bij (fun u _ => e_empty u)
            (fun u hu => ?_) (fun _ _ _ _ h => e_empty.injective h) (fun w hw => ?_)
          · rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
            exact SimpleGraph.ConnectedComponent.sound
              ((SimpleGraph.ConnectedComponent.exact hu).map e_empty.toHom)
          · rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hw
            refine ⟨e_empty.symm w, ?_, e_empty.apply_symm_apply w⟩
            rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
            have hr := (SimpleGraph.ConnectedComponent.exact hw).map e_empty.symm.toHom
            change G'.induced.Reachable (e_empty.symm w) (e_empty.symm (e_empty ⟨v₀, hv₀V⟩)) at hr
            rw [e_empty.symm_apply_apply] at hr
            exact SimpleGraph.ConnectedComponent.sound hr
        omega
      exact iff_of_false (cocNoInstance_notMem ℓ) hno_x
    · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hred : findReduciblePair ℓ G' with
      | none =>
        simp only [Option.elim_none]
        refine iff_of_false (cocNoInstance_notMem ℓ) fun hyes => ?_
        rw [mem_COCProblem_iff] at hyes
        have hcardG' : 2 * ℓ * x.k ≤ (removeSmallComponents ℓ x.graph).distinctVertices.length := by
          dsimp only [G'] at hle; omega
        have hne := findReduciblePair_complete hℓ (by omega : 1 ≤ x.k) hnosmall hcardG'
          (hiffG'.mpr hyes)
        exact hne hred
      | some p =>
        simp only [Option.elim_some]
        obtain ⟨hXnd, hXsub, _, _, _, hpair⟩ := findReduciblePair_sound hℓ hred
        have hXcard : (finsetOfList G' p.1).card = p.1.length := card_finsetOfList hXnd hXsub
        have hdel_iff := cocYesInstance_iff_delete_reduciblePair (k := x.k) hℓ hpair
        by_cases hXk : p.1.length ≤ x.k
        · simp only [hXk, decide_true, ↓reduceIte, mem_COCProblem_iff]
          rw [← hiffG', hdel_iff]
          have hiso : (deleteVertices G' (p.1 ++ p.2)).induced ≃g
              G'.induced.induce {v : {u // u ∈ G'.vertices} |
                v ∉ finsetOfList G' p.1 ∧ v ∉ finsetOfList G' p.2} :=
            (deleteVerticesIso G' (p.1 ++ p.2)).trans
              { toFun := fun u => ⟨u.1, by
                  have hnot := u.2
                  simp only [List.mem_append, not_or] at hnot
                  exact ⟨fun h => hnot.1 (mem_finsetOfList.mp h),
                    fun h => hnot.2 (mem_finsetOfList.mp h)⟩⟩
                invFun := fun u => ⟨u.1, by
                  simp only [List.mem_append, not_or]
                  exact ⟨fun h => u.2.1 (mem_finsetOfList.mpr h),
                    fun h => u.2.2 (mem_finsetOfList.mpr h)⟩⟩
                left_inv := fun _ => Subtype.ext rfl
                right_inv := fun _ => Subtype.ext rfl
                map_rel_iff' := Iff.rfl }
          rw [isCOCYesInstance_iff_of_iso hiso, hXcard]
          exact ⟨fun h => ⟨hXk, h⟩, fun h => h.2⟩
        · simp only [hXk, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine iff_of_false (cocNoInstance_notMem ℓ) fun hyes => ?_
          rw [mem_COCProblem_iff] at hyes
          have h1 := (hdel_iff.mp (hiffG'.mpr hyes)).1
          omega

private theorem cocKernelStep_k_le (ℓ : ℕ) (x : COCInstance) :
    (cocKernelStep ℓ x).k ≤ x.k := by
  unfold cocKernelStep
  dsimp only
  by_cases h1 : (removeSmallComponents ℓ x.graph).distinctVertices.length ≤ 2 * ℓ * x.k
  · simp only [h1, decide_true, ↓reduceIte, le_refl]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : x.k = 0
    · simp only [h2, decide_true, ↓reduceIte, cocNoInstance, Nat.zero_le]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases findReduciblePair ℓ (removeSmallComponents ℓ x.graph) with
      | none => simp [cocNoInstance]
      | some p =>
        simp only [Option.elim_some]
        by_cases h3 : p.1.length ≤ x.k
        · simp only [h3, decide_true, ↓reduceIte]; exact Nat.sub_le _ _
        · simp [h3, cocNoInstance]

private def IsKernelDone (ℓ : ℕ) (y : COCInstance) : Prop :=
  y.graph.distinctVertices.length ≤ 2 * ℓ * y.k ∨ y = cocNoInstance ℓ

private theorem isKernelDone_preserved {ℓ : ℕ} {y : COCInstance} (h : IsKernelDone ℓ y) :
    IsKernelDone ℓ (cocKernelStep ℓ y) := by
  rcases h with hle | rfl
  · unfold cocKernelStep
    have h1 := (length_removeSmallComponents_distinctVertices_le ℓ y.graph).trans hle
    simp only [h1, decide_true, ↓reduceIte]
    exact Or.inl h1
  · unfold cocKernelStep
    have hcard : (removeSmallComponents ℓ (cocNoInstance ℓ).graph).distinctVertices.length =
        ℓ + 1 := by
      have hnosmall := cocNoInstance_noSmallComponents ℓ
      rw [Graph.length_distinctVertices,
        List.toFinset_card_of_nodup (nodup_removeSmallComponents_vertices ℓ _)]
      have heq : (removeSmallComponents ℓ (cocNoInstance ℓ).graph).vertices =
          (cocNoInstance ℓ).graph.distinctVertices := by
        refine List.filter_eq_self.mpr fun v hv => ?_
        have hvV : v ∈ (cocNoInstance ℓ).graph.vertices := Graph.mem_distinctVertices.mp hv
        have hbig := noSmallComponents_iff.mp hnosmall
          ((cocNoInstance ℓ).graph.induced.connectedComponentMk ⟨v, hvV⟩)
        have hmem : v ∈ (removeSmallComponents ℓ (cocNoInstance ℓ).graph).vertices :=
          mem_removeSmallComponents_vertices_iff.mpr ⟨hvV, hbig⟩
        exact (List.mem_filter.mp hmem).2
      rw [heq, Graph.length_distinctVertices]
      simp [cocNoInstance, List.toFinset_card_of_nodup List.nodup_range]
    have hnot : ¬ (removeSmallComponents ℓ (cocNoInstance ℓ).graph).distinctVertices.length ≤
        2 * ℓ * (cocNoInstance ℓ).k := by
      rw [hcard]; simp [cocNoInstance]
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hk0 : (cocNoInstance ℓ).k = 0 := rfl
    simp only [hk0, decide_true, ↓reduceIte]
    exact Or.inr rfl

private theorem cocKernelStep_progress {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (y : COCInstance) :
    IsKernelDone ℓ (cocKernelStep ℓ y) ∨
      (cocKernelStep ℓ y).graph.distinctVertices.length < y.graph.distinctVertices.length := by
  unfold cocKernelStep
  dsimp only
  set G' := removeSmallComponents ℓ y.graph
  have hleG' := length_removeSmallComponents_distinctVertices_le ℓ y.graph
  by_cases h1 : G'.distinctVertices.length ≤ 2 * ℓ * y.k
  · simp only [h1, decide_true, ↓reduceIte]
    exact Or.inl (Or.inl h1)
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : y.k = 0
    · simp only [h2, decide_true, ↓reduceIte]
      exact Or.inl (Or.inr rfl)
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hred : findReduciblePair ℓ G' with
      | none => exact Or.inl (Or.inr rfl)
      | some p =>
        simp only [Option.elim_some]
        by_cases hXk : p.1.length ≤ y.k
        · simp only [hXk, decide_true, ↓reduceIte]
          right
          obtain ⟨_, hXsub, hXpos, _, _, _⟩ := findReduciblePair_sound hℓ hred
          obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_length_pos hXpos
          have hx₀G' : x₀ ∈ G'.vertices := hXsub x₀ hx₀
          have hlt : (deleteVertices G' (p.1 ++ p.2)).distinctVertices.length <
              G'.distinctVertices.length := by
            rw [Graph.length_distinctVertices, Graph.length_distinctVertices]
            refine Finset.card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
            · exact List.mem_toFinset.mpr
                (mem_deleteVertices_vertices_iff.mp (List.mem_toFinset.mp hu)).1
            · have hmem := List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hx₀G'))
              exact (mem_deleteVertices_vertices_iff.mp hmem).2 (List.mem_append_left _ hx₀)
          exact lt_of_lt_of_le hlt hleG'
        · simp only [hXk, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact Or.inl (Or.inr rfl)

private theorem cocKernelStep_iter_done {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : COCInstance) :
    IsKernelDone ℓ ((cocKernelStep ℓ)^[x.graph.distinctVertices.length + 1] x) ∧
    ((cocKernelStep ℓ)^[x.graph.distinctVertices.length + 1] x).k ≤ x.k := by
  have hgen : ∀ m,
      (IsKernelDone ℓ ((cocKernelStep ℓ)^[m] x) ∨
        ((cocKernelStep ℓ)^[m] x).graph.distinctVertices.length + m ≤
          x.graph.distinctVertices.length) ∧
      ((cocKernelStep ℓ)^[m] x).k ≤ x.k := by
    intro m
    induction m with
    | zero => exact ⟨Or.inr (by simp), le_rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, (cocKernelStep_k_le ℓ _).trans ih.2⟩
      rcases ih.1 with hdone | hdec
      · exact Or.inl (isKernelDone_preserved hdone)
      · rcases cocKernelStep_progress hℓ ((cocKernelStep ℓ)^[m] x) with hdone | hlt
        · exact Or.inl hdone
        · exact Or.inr (by omega)
  obtain ⟨hor, hk⟩ := hgen (x.graph.distinctVertices.length + 1)
  refine ⟨?_, hk⟩
  rcases hor with hdone | hcontra
  · exact hdone
  · omega

/-- **Correctness of Theorem 1**: `cocKernel ℓ` preserves membership in
`COCProblem ℓ` for every `ℓ ≥ 1`. -/
theorem cocKernel_mem_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : COCInstance) :
    cocKernel ℓ x ∈ COCProblem ℓ ↔ x ∈ COCProblem ℓ := by
  unfold cocKernel
  dsimp only
  rw [mem_COCProblem_iff, isCOCYesInstance_normalizeGraph_iff, ← mem_COCProblem_iff]
  have hiter : ∀ m, (cocKernelStep ℓ)^[m] x ∈ COCProblem ℓ ↔ x ∈ COCProblem ℓ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', cocKernelStep_mem_iff hℓ, ih]
  exact hiter _

/-- **Parameter bound of Theorem 1**: `cocKernel ℓ` never increases `k`. -/
theorem cocKernel_k_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : COCInstance) :
    (cocKernel ℓ x).k ≤ x.k :=
  (cocKernelStep_iter_done hℓ x).2

/-- **General vertex bound of `cocKernel ℓ`**: for all `ℓ ≥ 1` and all `x : COCInstance`
(including `x.k = 0`), the normalized kernel graph has at most `max (2 * ℓ * x.k) (ℓ + 1)`
vertices. -/
theorem length_cocKernel_vertices_le_max {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : COCInstance) :
    (cocKernel ℓ x).graph.vertices.length ≤ max (2 * ℓ * x.k) (ℓ + 1) := by
  obtain ⟨hdone, hk⟩ := cocKernelStep_iter_done hℓ x
  unfold cocKernel
  simp only [normalizeGraph, List.length_range]
  rcases hdone with hle | heq
  · have h1 : 2 * ℓ * ((cocKernelStep ℓ)^[x.graph.distinctVertices.length + 1] x).k ≤
        2 * ℓ * x.k := Nat.mul_le_mul_left (2 * ℓ) hk
    exact le_trans (hle.trans h1) (le_max_left _ _)
  · rw [heq, Graph.length_distinctVertices]
    simp only [cocNoInstance, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    exact le_max_right _ _

/-- **Theorem 1 (`\label{LinearKernel}`, `main.tex:380`) — exact $2\ell k$ vertex bound**:
for every `ℓ ≥ 1` and positive budget `1 ≤ x.k`, `(cocKernel ℓ x).graph` has at most `2 * ℓ * x.k`
vertices (both as `vertices.length` and `Fintype.card`). -/
theorem length_cocKernel_vertices_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : COCInstance} (hk : 1 ≤ x.k) :
    (cocKernel ℓ x).graph.vertices.length ≤ 2 * ℓ * x.k := by
  have h := length_cocKernel_vertices_le_max hℓ x
  have hle : ℓ + 1 ≤ 2 * ℓ * x.k := by nlinarith
  exact h.trans (max_le le_rfl hle)

/-- Even for `x.k = 0`, every YES-instance has kernel vertex count at most `2 * ℓ * x.k`. -/
theorem length_cocKernel_vertices_le_of_mem {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : COCInstance}
    (hx : x ∈ COCProblem ℓ) :
    (cocKernel ℓ x).graph.vertices.length ≤ 2 * ℓ * x.k := by
  obtain ⟨hdone, hk⟩ := cocKernelStep_iter_done hℓ x
  have hst_mem : (cocKernelStep ℓ)^[x.graph.distinctVertices.length + 1] x ∈ COCProblem ℓ := by
    have h1 := (cocKernel_mem_iff hℓ x).mpr hx
    unfold cocKernel at h1
    rwa [mem_COCProblem_iff, isCOCYesInstance_normalizeGraph_iff, ← mem_COCProblem_iff] at h1
  unfold cocKernel
  simp only [normalizeGraph, List.length_range]
  rcases hdone with hle | heq
  · exact hle.trans (Nat.mul_le_mul_left (2 * ℓ) hk)
  · rw [heq] at hst_mem
    exact absurd hst_mem (cocNoInstance_notMem ℓ)

/-- **Polynomial encoded-length bound of `cocKernel ℓ`**: the binary encoding length of
`cocKernel ℓ x` is bounded by a cubic polynomial in `x.k + 1` (with constant depending only on
`ℓ`). -/
theorem length_encCOCInstance_cocKernel_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : COCInstance) :
    (encCOCInstance (cocKernel ℓ x)).length ≤ 40 * (2 * ℓ + 2) ^ 3 * (x.k + 1) ^ 3 := by
  set st := (cocKernelStep ℓ)^[x.graph.distinctVertices.length + 1] x
  set m := st.graph.distinctVertices.length
  set M := (2 * ℓ + 2) * (x.k + 1)
  have hm_le : m ≤ M := by
    have h1 := length_cocKernel_vertices_le_max hℓ x
    unfold cocKernel at h1
    simp only [normalizeGraph, List.length_range] at h1
    have h2 : 2 * ℓ * x.k ≤ M := by dsimp only [M]; nlinarith
    have h3 : ℓ + 1 ≤ M := by dsimp only [M]; nlinarith
    exact h1.trans (max_le h2 h3)
  have hk_le : st.k ≤ x.k := (cocKernelStep_iter_done hℓ x).2
  have hvert : (encList encNat (normalizeGraph st.graph).vertices).length ≤ M * (2 * M + 1) := by
    dsimp only [normalizeGraph]
    refine (length_encList_le encNat (List.range m) (b := M) fun i hi => ?_).trans ?_
    · exact (length_encNat_le_self i).trans ((List.mem_range.mp hi).le.trans hm_le)
    · rw [List.length_range]
      exact Nat.mul_le_mul_right _ hm_le
  have hedge_len : (normalizeGraph st.graph).edges.length ≤ m * m := by
    dsimp only [normalizeGraph]
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ m fun n hn => ?_).trans ?_
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hn
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp [m])
    · simp [m]
  have hedge : (encList (encPair encNat encNat) (normalizeGraph st.graph).edges).length ≤
      M * M * (2 * (2 * M + 1 + M) + 1) := by
    refine (length_encList_le (encPair encNat encNat) _ (b := 2 * M + 1 + M)
      fun e he => ?_).trans ?_
    · rcases e with ⟨i, j⟩
      simp only [normalizeGraph, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range] at he
      obtain ⟨a, ha, b, ⟨hb, _⟩, heq⟩ := he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have h1 := (length_encNat_le_self a).trans (ha.le.trans hm_le)
      have h2 := (length_encNat_le_self b).trans (hb.le.trans hm_le)
      rw [length_encPair]
      dsimp only
      omega
    · exact Nat.mul_le_mul_right _ (hedge_len.trans (Nat.mul_le_mul hm_le hm_le))
  have hk_enc : (encNat st.k).length ≤ M := by
    have h1 := (length_encNat_le_self st.k).trans hk_le
    have h2 : x.k ≤ M := by dsimp only [M]; nlinarith
    omega
  have henc : (encCOCInstance (cocKernel ℓ x)).length =
      2 * (2 * (encList encNat (normalizeGraph st.graph).vertices).length + 1 +
        (encList (encPair encNat encNat) (normalizeGraph st.graph).edges).length) + 1 +
      (encNat st.k).length := by
    change (encPair encGraph encNat (normalizeGraph st.graph, st.k)).length = _
    rw [length_encPair, encGraph_apply, length_encPair]
  rw [henc]
  have hM1 : 1 ≤ M := by dsimp only [M]; nlinarith
  have hM3 : M * M * M = (2 * ℓ + 2) ^ 3 * (x.k + 1) ^ 3 := by dsimp only [M]; ring
  have hM2_le : M * M ≤ M * M * M := by nlinarith
  have hM_le : M ≤ M * M * M := by nlinarith
  have h1_le : 1 ≤ M * M * M := by nlinarith
  nlinarith

end Theorem1Correctness

section KernelPolyTime

private theorem poly_toPair :
    ComputableInPolyTime (fun x : COCInstance => (x.graph, x.k))
      encCOCInstance (encPair encGraph encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_ofPair :
    ComputableInPolyTime (fun p : Graph × ℕ => COCInstance.mk p.1 p.2)
      (encPair encGraph encNat) encCOCInstance :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem length_encList_le_of_nodup_subset {α : Type*}
    (enc : α ↪ List Bool) {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    (encList enc l₁).length ≤ (encList enc l₂).length := by
  classical
  have h1 : (encList enc l₁).length = ∑ x ∈ l₁.toFinset, (2 * (enc x).length + 1) := by
    rw [length_encList]
    have := List.sum_toFinset (f := fun x => 2 * (enc x).length + 1) hnd
    simpa [List.map_map] using this.symm
  have h2 : ∑ x ∈ l₂.toFinset, (2 * (enc x).length + 1) ≤ (encList enc l₂).length := by
    clear hsub hnd h1
    rw [length_encList]
    induction l₂ with
    | nil => simp
    | cons a tl ih =>
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
      have hih : ∑ x ∈ tl.toFinset, (2 * (enc x).length + 1) ≤
          (List.map (fun x => 2 * (enc x).length + 1) tl).sum := by
        simpa [length_encList] using ih
      by_cases ha : a ∈ tl.toFinset
      · rw [Finset.insert_eq_of_mem ha]; omega
      · rw [Finset.sum_insert ha]; omega
  have hsub_fin : l₁.toFinset ⊆ l₂.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  rw [h1]
  exact (Finset.sum_le_sum_of_subset hsub_fin).trans h2

private theorem length_encCOCInstance_step_le (ℓ : ℕ) (st : COCInstance) :
    (encCOCInstance (cocKernelStep ℓ st)).length ≤
      (encCOCInstance st).length + (encCOCInstance (cocNoInstance ℓ)).length := by
  have hmono : ∀ (G₁ : Graph) (k' : ℕ), G₁.vertices.Nodup →
      (∀ v ∈ G₁.vertices, v ∈ st.graph.vertices) →
      (encList (encPair encNat encNat) G₁.edges).length ≤
        (encList (encPair encNat encNat) st.graph.edges).length →
      k' ≤ st.k →
      (encCOCInstance ⟨G₁, k'⟩).length ≤ (encCOCInstance st).length := by
    intro G₁ k' hnd hsub hEle hk'
    have hVle := length_encList_le_of_nodup_subset encNat hnd hsub
    have hkle : (encNat k').length ≤ (encNat st.k).length := by
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size hk'
    change (encPair encGraph encNat (G₁, k')).length ≤
      (encPair encGraph encNat (st.graph, st.k)).length
    simp only [length_encPair, encGraph_apply]
    omega
  unfold cocKernelStep
  dsimp only
  set G' := removeSmallComponents ℓ st.graph
  have hG'V : ∀ v ∈ G'.vertices, v ∈ st.graph.vertices := fun v hv =>
    (mem_removeSmallComponents_vertices_iff.mp hv).1
  have hG'E : (encList (encPair encNat encNat) G'.edges).length ≤
      (encList (encPair encNat encNat) st.graph.edges).length :=
    length_encList_filter_le (encPair encNat encNat) st.graph.edges _
  by_cases h1 : G'.distinctVertices.length ≤ 2 * ℓ * st.k
  · simp only [h1, decide_true, ↓reduceIte]
    have := hmono G' st.k (nodup_removeSmallComponents_vertices ℓ st.graph) hG'V hG'E le_rfl
    omega
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : st.k = 0
    · simp only [h2, decide_true, ↓reduceIte]; omega
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases findReduciblePair ℓ G' with
      | none => simp only [Option.elim_none]; omega
      | some p =>
        simp only [Option.elim_some]
        by_cases h3 : p.1.length ≤ st.k
        · simp only [h3, decide_true, ↓reduceIte]
          have hsub : ∀ v ∈ (deleteVertices G' (p.1 ++ p.2)).vertices, v ∈ st.graph.vertices :=
            fun v hv => hG'V v (mem_deleteVertices_vertices_iff.mp hv).1
          have := hmono (deleteVertices G' (p.1 ++ p.2)) (st.k - p.1.length)
            (nodup_deleteVertices_vertices G' _) hsub hG'E (Nat.sub_le _ _)
          omega
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

attribute [local irreducible] encGraph encNat encUnary encList encPair encBool encOption encRat
  encCOCInstance

private theorem poly_cocGraph :
    ComputableInPolyTime (fun x : COCInstance => x.graph) encCOCInstance encGraph :=
  poly_of_fun_eq ((fst _ _).comp poly_toPair) fun _ => rfl

private theorem poly_cocK :
    ComputableInPolyTime (fun x : COCInstance => x.k) encCOCInstance encNat :=
  poly_of_fun_eq ((snd _ _).comp poly_toPair) fun _ => rfl

private theorem poly_binary_le' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encNat) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) input encBool :=
  poly_of_fun_eq (bool_not.comp (binary_lt' hg hf)) fun x => by
    simp only [Function.comp_apply]
    by_cases h : f x ≤ g x
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_le h]

private theorem poly_normalizeGraph :
    ComputableInPolyTime normalizeGraph encGraph encGraph := by
  have hV : ComputableInPolyTime (fun G : Graph => G.distinctVertices)
      encGraph (encList encNat) := Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hV)
      fun _ => by simp only [Function.comp_apply]
  have hverts : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encNat) :=
    poly_of_fun_eq ((map unary_to_binary).comp (unary_range' hn))
      fun _ => by simp only [Function.comp_apply, List.map_id']
  have hedges : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).flatMap fun i =>
          ((List.range G.distinctVertices.length).filter fun j =>
            decide (i ≠ j) &&
              G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)).map
            fun j => (i, j))
      encGraph (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (unary_range' hn) ?_
    let enc1 := encPair encGraph encUnary
    have hn1 : ComputableInPolyTime (fun x : Graph × ℕ => x.1.distinctVertices.length)
        enc1 encUnary := poly_of_fun_eq (hn.comp (fst _ _)) fun _ => rfl
    have hfilt : ComputableInPolyTime
        (fun x : Graph × ℕ =>
          (List.range x.1.distinctVertices.length).filter fun j =>
            decide (x.2 ≠ j) &&
              x.1.adjBool (x.1.distinctVertices.getD x.2 0) (x.1.distinctVertices.getD j 0))
        enc1 (encList encUnary) := by
      refine filterWithInput (unary_range' hn1) ?_
      let enc2 := encPair enc1 encUnary
      have hG2 : ComputableInPolyTime (fun y : (Graph × ℕ) × ℕ => y.1.1) enc2 encGraph :=
        poly_of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl
      have hV2 : ComputableInPolyTime (fun y : (Graph × ℕ) × ℕ => y.1.1.distinctVertices)
          enc2 (encList encNat) :=
        poly_of_fun_eq (hV.comp hG2) fun _ => by simp only [Function.comp_apply]
      have hi2 : ComputableInPolyTime (fun y : (Graph × ℕ) × ℕ => y.1.2) enc2 encUnary :=
        poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
      have hne : ComputableInPolyTime (fun y : (Graph × ℕ) × ℕ => decide (y.1.2 ≠ y.2))
          enc2 encBool :=
        poly_of_fun_eq (bool_not.comp (unary_eq' hi2 (snd _ _)))
          fun y => by simp only [Function.comp_apply]; by_cases h : y.1.2 = y.2 <;> simp [h]
      have hVi : ComputableInPolyTime
          (fun y : (Graph × ℕ) × ℕ => y.1.1.distinctVertices.getD y.1.2 0) enc2 encNat :=
        listGetDWithInput hV2 hi2 0
      have hVj : ComputableInPolyTime
          (fun y : (Graph × ℕ) × ℕ => y.1.1.distinctVertices.getD y.2 0) enc2 encNat :=
        listGetDWithInput hV2 (snd _ _) 0
      have hadj : ComputableInPolyTime
          (fun y : (Graph × ℕ) × ℕ =>
            y.1.1.adjBool (y.1.1.distinctVertices.getD y.1.2 0)
              (y.1.1.distinctVertices.getD y.2 0))
          enc2 encBool :=
        poly_of_fun_eq (Graph.computableInPolyTime_adjBool.comp ((hG2.prod hVi).prod hVj))
          fun _ => by simp only [Function.comp_apply]
      exact bool_and' hne hadj
    refine mapWithInput hfilt ?_
    let enc2 := encPair enc1 encUnary
    have hi2 : ComputableInPolyTime (fun y : (Graph × ℕ) × ℕ => y.1.2) enc2 encNat :=
      poly_of_fun_eq (unary_to_binary.comp ((snd _ _).comp (fst _ _)))
        fun _ => by simp only [Function.comp_apply]
    have hj2 : ComputableInPolyTime (fun y : (Graph × ℕ) × ℕ => y.2) enc2 encNat :=
      poly_of_fun_eq (unary_to_binary.comp (snd _ _)) fun _ => by simp only [Function.comp_apply]
    exact hi2.prod hj2
  exact poly_of_fun_eq (encGraph_mk_polyTime hverts hedges) fun G => by rw [normalizeGraph]

private theorem poly_tryFixVertex (ℓ : ℕ) :
    ComputableInPolyTime
      (fun p : (Graph × ℚ) × ℕ => tryFixVertex ℓ p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encRat) encNat)
      (encOption (encPair (encList encNat) (encList encNat))) := by
  let InTy := (Graph × ℚ) × ℕ
  let encIn := encPair (encPair encGraph encRat) encNat
  have hG : ComputableInPolyTime (fun p : InTy => p.1.1) encIn encGraph :=
    poly_of_fun_eq ((fst _ _).comp (fst _ _)) fun _ => rfl
  have hopt0 : ComputableInPolyTime (fun p : InTy => p.1.2) encIn encRat :=
    poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hv : ComputableInPolyTime (fun p : InTy => p.2) encIn encNat := snd _ _
  have hsing : ComputableInPolyTime (fun p : InTy => [p.2]) encIn (encList encNat) :=
    poly_of_fun_eq ((ComputableInPolyTime.cons encNat).comp (hv.prod (const [])))
      fun _ => by simp only [Function.comp_apply]
  have hGv : ComputableInPolyTime (fun p : InTy => deleteVertices p.1.1 [p.2]) encIn encGraph :=
    poly_of_fun_eq (computableInPolyTime_deleteVertices.comp (hG.prod hsing))
      fun _ => by simp only [Function.comp_apply]
  have hoptv : ComputableInPolyTime
      (fun p : InTy => cocLPOptVal ℓ (deleteVertices p.1.1 [p.2])) encIn encRat :=
    poly_of_fun_eq ((computableInPolyTime_cocLPOptVal ℓ).comp hGv)
      fun _ => by simp only [Function.comp_apply]
  have hcond : ComputableInPolyTime
      (fun p : InTy => decide (1 + cocLPOptVal ℓ (deleteVertices p.1.1 [p.2]) = p.1.2))
      encIn encBool :=
    rat_eq' (rat_add' (const (1 : ℚ)) hoptv) hopt0
  have hVv : ComputableInPolyTime
      (fun p : InTy => (deleteVertices p.1.1 [p.2]).distinctVertices) encIn (encList encNat) :=
    poly_of_fun_eq (Graph.computableInPolyTime_distinctVertices.comp hGv)
      fun _ => by simp only [Function.comp_apply]
  have hVvLen : ComputableInPolyTime
      (fun p : InTy => (deleteVertices p.1.1 [p.2]).distinctVertices.length) encIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hVv)
      fun _ => by simp only [Function.comp_apply]
  have hxv : ComputableInPolyTime
      (fun p : InTy => solveCOCLP ℓ (deleteVertices p.1.1 [p.2])) encIn (encList encRat) :=
    poly_of_fun_eq ((computableInPolyTime_solveCOCLP ℓ).comp hGv)
      fun _ => by simp only [Function.comp_apply]
  have hAidx : ComputableInPolyTime
      (fun p : InTy =>
        (List.range (deleteVertices p.1.1 [p.2]).distinctVertices.length).filter fun i =>
          decide ((solveCOCLP ℓ (deleteVertices p.1.1 [p.2])).getD i 0 = 1))
      encIn (encList encUnary) := by
    refine filterWithInput (unary_range' hVvLen) ?_
    let enc1 := encPair encIn encUnary
    have hxv1 : ComputableInPolyTime
        (fun x : InTy × ℕ => solveCOCLP ℓ (deleteVertices x.1.1.1 [x.1.2]))
        enc1 (encList encRat) :=
      poly_of_fun_eq (hxv.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
    exact rat_eq' (listGetDWithInput hxv1 (snd _ _) (0 : ℚ)) (const (1 : ℚ))
  have hAtail : ComputableInPolyTime
      (fun p : InTy =>
        ((List.range (deleteVertices p.1.1 [p.2]).distinctVertices.length).filter fun i =>
          decide ((solveCOCLP ℓ (deleteVertices p.1.1 [p.2])).getD i 0 = 1)).map fun i =>
            (deleteVertices p.1.1 [p.2]).distinctVertices.getD i 0)
      encIn (encList encNat) :=
    mapWithInput hAidx
      (listGetDWithInput
        (poly_of_fun_eq (hVv.comp (fst _ _)) fun _ => by simp only [Function.comp_apply])
        (snd _ _) 0)
  have hAv : ComputableInPolyTime
      (fun p : InTy =>
        p.2 :: (((List.range (deleteVertices p.1.1 [p.2]).distinctVertices.length).filter fun i =>
          decide ((solveCOCLP ℓ (deleteVertices p.1.1 [p.2])).getD i 0 = 1)).map fun i =>
            (deleteVertices p.1.1 [p.2]).distinctVertices.getD i 0))
      encIn (encList encNat) :=
    poly_of_fun_eq ((ComputableInPolyTime.cons encNat).comp (hv.prod hAtail))
      fun _ => by simp only [Function.comp_apply]
  have hBidx : ComputableInPolyTime
      (fun p : InTy =>
        (List.range (deleteVertices p.1.1 [p.2]).distinctVertices.length).filter fun i =>
          decide ((solveCOCLP ℓ (deleteVertices p.1.1 [p.2])).getD i 0 = 0))
      encIn (encList encUnary) := by
    refine filterWithInput (unary_range' hVvLen) ?_
    let enc1 := encPair encIn encUnary
    have hxv1 : ComputableInPolyTime
        (fun x : InTy × ℕ => solveCOCLP ℓ (deleteVertices x.1.1.1 [x.1.2]))
        enc1 (encList encRat) :=
      poly_of_fun_eq (hxv.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
    exact rat_eq' (listGetDWithInput hxv1 (snd _ _) (0 : ℚ)) (const (0 : ℚ))
  have hBv : ComputableInPolyTime
      (fun p : InTy =>
        ((List.range (deleteVertices p.1.1 [p.2]).distinctVertices.length).filter fun i =>
          decide ((solveCOCLP ℓ (deleteVertices p.1.1 [p.2])).getD i 0 = 0)).map fun i =>
            (deleteVertices p.1.1 [p.2]).distinctVertices.getD i 0)
      encIn (encList encNat) :=
    mapWithInput hBidx
      (listGetDWithInput
        (poly_of_fun_eq (hVv.comp (fst _ _)) fun _ => by simp only [Function.comp_apply])
        (snd _ _) 0)
  have hcall : ComputableInPolyTime
      (fun p : InTy =>
        let Gv := deleteVertices p.1.1 [p.2]
        let Vv := Gv.distinctVertices
        let xv := solveCOCLP ℓ Gv
        let Av := p.2 :: ((List.range Vv.length).filter fun i =>
          decide (xv.getD i 0 = 1)).map fun i => Vv.getD i 0
        let Bv := ((List.range Vv.length).filter fun i =>
          decide (xv.getD i 0 = 0)).map fun i => Vv.getD i 0
        findReduciblePairInAB ℓ p.1.1 Av Bv)
      encIn (encOption (encPair (encList encNat) (encList encNat))) :=
    poly_of_fun_eq
      (computableInPolyTime_findReduciblePairInAB.comp
        ((const ℓ).prod (hG.prod (hAv.prod hBv))))
      fun _ => by simp only [Function.comp_apply]
  exact poly_of_fun_eq (hcond.ite hcall (const none)) fun p => by rw [tryFixVertex]

/-- **Polynomial-time certificate for Lemma 16**: for each fixed `ℓ : ℕ`,
`findReduciblePair ℓ` runs in polynomial time. -/
theorem computableInPolyTime_findReduciblePair (ℓ : ℕ) :
    ComputableInPolyTime (findReduciblePair ℓ) encGraph
      (encOption (encPair (encList encNat) (encList encNat))) := by
  have hpair : ComputableInPolyTime (fun G : Graph => (G, cocLPOptVal ℓ G))
      encGraph (encPair encGraph encRat) :=
    ComputableInPolyTime.id'.prod (computableInPolyTime_cocLPOptVal ℓ)
  have hpair1 : ComputableInPolyTime (fun x : Graph × ℕ => (x.1, cocLPOptVal ℓ x.1))
      (encPair encGraph encNat) (encPair encGraph encRat) :=
    poly_of_fun_eq (hpair.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
  have htry : ComputableInPolyTime
      (fun x : Graph × ℕ => tryFixVertex ℓ x.1 (cocLPOptVal ℓ x.1) x.2)
      (encPair encGraph encNat) (encOption (encPair (encList encNat) (encList encNat))) :=
    poly_of_fun_eq ((poly_tryFixVertex ℓ).comp (hpair1.prod (snd _ _)))
      fun _ => by simp only [Function.comp_apply]
  have hfind : ComputableInPolyTime
      (fun G : Graph =>
        G.distinctVertices.find? fun v => (tryFixVertex ℓ G (cocLPOptVal ℓ G) v).isSome)
      encGraph (encOption encNat) :=
    findWithInput Graph.computableInPolyTime_distinctVertices (optionIsSome htry)
  exact poly_of_fun_eq (optionElimWithInput hfind (const none) htry) fun G => by
    rw [findReduciblePair]

private theorem poly_cocKernelStep (ℓ : ℕ) :
    ComputableInPolyTime (cocKernelStep ℓ) encCOCInstance encCOCInstance := by
  have hG' : ComputableInPolyTime (fun x : COCInstance => removeSmallComponents ℓ x.graph)
      encCOCInstance encGraph :=
    poly_of_fun_eq ((computableInPolyTime_removeSmallComponents ℓ).comp poly_cocGraph)
      fun _ => by simp only [Function.comp_apply]
  have hn_u : ComputableInPolyTime
      (fun x : COCInstance => (removeSmallComponents ℓ x.graph).distinctVertices.length)
      encCOCInstance encUnary :=
    poly_of_fun_eq
      ((ComputableInPolyTime.length_list encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp hG'))
      fun _ => by simp only [Function.comp_apply]
  have hn_b : ComputableInPolyTime
      (fun x : COCInstance => (removeSmallComponents ℓ x.graph).distinctVertices.length)
      encCOCInstance encNat :=
    poly_of_fun_eq (unary_to_binary.comp hn_u) fun _ => by simp only [Function.comp_apply]
  have h2lk : ComputableInPolyTime (fun x : COCInstance => 2 * ℓ * x.k)
      encCOCInstance encNat :=
    poly_of_fun_eq (binary_mul.comp ((const (2 * ℓ)).prod poly_cocK))
      fun _ => by simp only [Function.comp_apply]
  have hcond1 : ComputableInPolyTime
      (fun x : COCInstance =>
        decide ((removeSmallComponents ℓ x.graph).distinctVertices.length ≤ 2 * ℓ * x.k))
      encCOCInstance encBool := poly_binary_le' hn_b h2lk
  have hcond2 : ComputableInPolyTime (fun x : COCInstance => decide (x.k = 0))
      encCOCInstance encBool :=
    poly_of_fun_eq (bool_not.comp (binary_pos.comp poly_cocK)) fun x => by
      simp only [Function.comp_apply]
      by_cases h : x.k = 0 <;> simp [h, Nat.pos_iff_ne_zero]
  have hret1 : ComputableInPolyTime
      (fun x : COCInstance => COCInstance.mk (removeSmallComponents ℓ x.graph) x.k)
      encCOCInstance encCOCInstance :=
    poly_of_fun_eq (poly_ofPair.comp (hG'.prod poly_cocK))
      fun _ => by simp only [Function.comp_apply]
  have hred : ComputableInPolyTime
      (fun x : COCInstance => findReduciblePair ℓ (removeSmallComponents ℓ x.graph))
      encCOCInstance (encOption (encPair (encList encNat) (encList encNat))) :=
    poly_of_fun_eq ((computableInPolyTime_findReduciblePair ℓ).comp hG')
      fun _ => by simp only [Function.comp_apply]
  let encXY := encPair (encList encNat) (encList encNat)
  have helim : ComputableInPolyTime
      (fun x : COCInstance =>
        (findReduciblePair ℓ (removeSmallComponents ℓ x.graph)).elim (cocNoInstance ℓ) fun p =>
          if decide (p.1.length ≤ x.k) then
            COCInstance.mk (deleteVertices (removeSmallComponents ℓ x.graph) (p.1 ++ p.2))
              (x.k - p.1.length)
          else cocNoInstance ℓ)
      encCOCInstance encCOCInstance := by
    refine optionElimWithInput hred (const (cocNoInstance ℓ)) ?_
    let enc1 := encPair encCOCInstance encXY
    have hG'1 : ComputableInPolyTime
        (fun y : COCInstance × List ℕ × List ℕ => removeSmallComponents ℓ y.1.graph)
        enc1 encGraph := poly_of_fun_eq (hG'.comp (fst _ _)) fun _ => rfl
    have hk1 : ComputableInPolyTime (fun y : COCInstance × List ℕ × List ℕ => y.1.k)
        enc1 encNat := poly_of_fun_eq (poly_cocK.comp (fst _ _)) fun _ => rfl
    have hX1 : ComputableInPolyTime (fun y : COCInstance × List ℕ × List ℕ => y.2.1)
        enc1 (encList encNat) := poly_of_fun_eq ((fst _ _).comp (snd _ _)) fun _ => rfl
    have hY1 : ComputableInPolyTime (fun y : COCInstance × List ℕ × List ℕ => y.2.2)
        enc1 (encList encNat) := poly_of_fun_eq ((snd _ _).comp (snd _ _)) fun _ => rfl
    have hXlen_b : ComputableInPolyTime (fun y : COCInstance × List ℕ × List ℕ => y.2.1.length)
        enc1 encNat :=
      poly_of_fun_eq (unary_to_binary.comp ((ComputableInPolyTime.length_list encNat).comp hX1))
        fun _ => by simp only [Function.comp_apply]
    have hdel : ComputableInPolyTime
        (fun y : COCInstance × List ℕ × List ℕ =>
          deleteVertices (removeSmallComponents ℓ y.1.graph) (y.2.1 ++ y.2.2))
        enc1 encGraph :=
      poly_of_fun_eq
        (computableInPolyTime_deleteVertices.comp (hG'1.prod (listAppend' hX1 hY1)))
        fun _ => by simp only [Function.comp_apply]
    have hksub : ComputableInPolyTime
        (fun y : COCInstance × List ℕ × List ℕ => y.1.k - y.2.1.length) enc1 encNat :=
      binary_sub' hk1 hXlen_b
    have hmk : ComputableInPolyTime
        (fun y : COCInstance × List ℕ × List ℕ =>
          COCInstance.mk (deleteVertices (removeSmallComponents ℓ y.1.graph) (y.2.1 ++ y.2.2))
            (y.1.k - y.2.1.length))
        enc1 encCOCInstance :=
      poly_of_fun_eq (poly_ofPair.comp (hdel.prod hksub))
        fun _ => by simp only [Function.comp_apply]
    exact (poly_binary_le' hXlen_b hk1).ite hmk (const (cocNoInstance ℓ))
  exact poly_of_fun_eq (hcond1.ite hret1 (hcond2.ite (const (cocNoInstance ℓ)) helim))
    fun x => by rw [cocKernelStep]

/-- **Polynomial-time certificate for Theorem 1**: for each fixed `ℓ : ℕ`,
`cocKernel ℓ` is computable in polynomial time on multi-tape Turing machines. -/
theorem computableInPolyTime_cocKernel (ℓ : ℕ) :
    ComputableInPolyTime (cocKernel ℓ) encCOCInstance encCOCInstance := by
  have hiters : ComputableInPolyTime
      (fun x : COCInstance => x.graph.distinctVertices.length + 1) encCOCInstance encUnary :=
    unary_add'
      (poly_of_fun_eq
        ((ComputableInPolyTime.length_list encNat).comp
          (Graph.computableInPolyTime_distinctVertices.comp poly_cocGraph))
        fun _ => by simp only [Function.comp_apply])
      (const 1)
  have hstep : ComputableInPolyTime (fun p : Bool × COCInstance => cocKernelStep ℓ p.2)
      (encPair encBool encCOCInstance) encCOCInstance :=
    poly_of_fun_eq ((poly_cocKernelStep ℓ).comp (snd _ _))
      fun _ => by simp only [Function.comp_apply]
  have hgrowth : PolyBounded (fun x : COCInstance => (encCOCInstance x).length)
      (fun _ => (encCOCInstance (cocNoInstance ℓ)).length) :=
    (const (encCOCInstance (cocNoInstance ℓ)).length :
      ComputableInPolyTime (fun _ : COCInstance => (encCOCInstance (cocNoInstance ℓ)).length)
        encCOCInstance encUnary).polyBounded
  have hiter : ComputableInPolyTime
      (fun x : COCInstance =>
        (cocKernelStep ℓ)^[x.graph.distinctVertices.length + 1] x)
      encCOCInstance encCOCInstance :=
    iterateWith_of_bounded_growth (step := fun (_ : Bool) => cocKernelStep ℓ)
      (const false) hiters ComputableInPolyTime.id' hstep hgrowth
      fun _ st => length_encCOCInstance_step_le ℓ st
  have hnorm : ComputableInPolyTime
      (fun x : COCInstance =>
        normalizeGraph ((cocKernelStep ℓ)^[x.graph.distinctVertices.length + 1] x).graph)
      encCOCInstance encGraph :=
    poly_of_fun_eq (poly_normalizeGraph.comp (poly_cocGraph.comp hiter))
      fun _ => by simp only [Function.comp_apply]
  have hkout : ComputableInPolyTime
      (fun x : COCInstance =>
        ((cocKernelStep ℓ)^[x.graph.distinctVertices.length + 1] x).k)
      encCOCInstance encNat :=
    poly_of_fun_eq (poly_cocK.comp hiter) fun _ => by simp only [Function.comp_apply]
  exact poly_of_fun_eq (poly_ofPair.comp (hnorm.prod hkout)) fun x => by
    simp only [Function.comp_apply]; rw [cocKernel]

/-- **Theorem 1 (`\label{LinearKernel}`, `main.tex:380`) as a `Cslib.Complexity.IsKernelization`**:
for every `ℓ ≥ 1`, `cocKernel ℓ` is a polynomial-time kernelization of `COCProblem ℓ` parameterized
by `k`, with at most `2 * ℓ * k` vertices (for `k ≥ 1`) and encoded length at most
`40 * (2 * ℓ + 2) ^ 3 * (k + 1) ^ 3`. -/
theorem isKernelization_cocKernel {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsKernelization encCOCInstance (fun x => x.k) (COCProblem ℓ) (cocKernel ℓ)
      (fun k => 40 * (2 * ℓ + 2) ^ 3 * (k + 1) ^ 3) where
  polyTime := computableInPolyTime_cocKernel ℓ
  mem_iff := cocKernel_mem_iff hℓ
  length_le := length_encCOCInstance_cocKernel_le hℓ
  parameter_le x := by
    have hk := cocKernel_k_le hℓ x
    have h1 : 1 ≤ (2 * ℓ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 : x.k + 1 ≤ (x.k + 1) ^ 3 := Nat.le_self_pow (by omega) _
    nlinarith

/-- **Corollary**: for every `ℓ ≥ 1`, `COCProblem ℓ` admits a polynomial kernel
(`Cslib.Complexity.HasPolyKernel`). -/
theorem COCProblem_hasPolyKernel {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    HasPolyKernel encCOCInstance (fun x => x.k) (COCProblem ℓ) :=
  ⟨cocKernel ℓ, fun k => 40 * (2 * ℓ + 2) ^ 3 * (k + 1) ^ 3,
    Cslib.polynomiallyBounded_iff_le.mpr ⟨40 * (2 * ℓ + 2) ^ 3, 3, fun _ => le_rfl⟩,
    isKernelization_cocKernel hℓ⟩

end KernelPolyTime

section NonVacuityWitnesses

/-- Concrete non-degenerate joint-hypothesis witness (YES-instance): the 4-vertex star `K_{1,3}`
with `ℓ = 1`, `k = 1` satisfies `1 ≤ ℓ`, `1 ≤ k`, `2 * ℓ * k ≤ |V|`, `NoSmallComponents`, and
belongs to `COCProblem 1`; consequently `cocKernel 1 x ∈ COCProblem 1` and
`(cocKernel 1 x).graph.vertices.length ≤ 2`. -/
theorem coc_nonvacuous_yes_witness :
    let G : Graph := { vertices := [0, 1, 2, 3], edges := [(0, 1), (0, 2), (0, 3)] }
    let x : COCInstance := ⟨G, 1⟩
    NoSmallComponents G.induced 1 ∧
    2 * 1 * x.k ≤ G.distinctVertices.length ∧
    x ∈ COCProblem 1 ∧
    cocKernel 1 x ∈ COCProblem 1 ∧
    (cocKernel 1 x).graph.vertices.length ≤ 2 * 1 * x.k := by
  intro G x
  have hreach0 : ∀ v : {u // u ∈ G.vertices},
      G.induced.Reachable ⟨0, by decide⟩ v := by
    rintro ⟨u, hu⟩
    have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simpa [G] using hu
    rcases hu_cases with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact (show G.induced.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ by
        change G.toSimpleGraph.Adj 0 1; rw [Graph.toSimpleGraph_adj]; decide).reachable
    · exact (show G.induced.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ by
        change G.toSimpleGraph.Adj 0 2; rw [Graph.toSimpleGraph_adj]; decide).reachable
    · exact (show G.induced.Adj ⟨0, by decide⟩ ⟨3, by decide⟩ by
        change G.toSimpleGraph.Adj 0 3; rw [Graph.toSimpleGraph_adj]; decide).reachable
  have hnosmall : NoSmallComponents G.induced 1 := by
    rw [noSmallComponents_iff]
    intro c
    obtain ⟨u, hu⟩ := c.nonempty_supp
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
    have hsupp : c.supp = Set.univ := Set.eq_univ_of_forall fun v => by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact (SimpleGraph.ConnectedComponent.sound ((hreach0 v).symm.trans (hreach0 u))).trans hu
    rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card, Graph.card_vertexSubtype]
    decide
  have hcard : 2 * 1 * x.k ≤ G.distinctVertices.length := by
    rw [Graph.length_distinctVertices]; decide
  have hyes : x ∈ COCProblem 1 := by
    rw [mem_COCProblem_iff, isCOCYesInstance_iff]
    refine ⟨{⟨0, by decide⟩}, by simp [x],
      isCOCSolution_iff_hits_connected.mpr fun C hCcard hCconn => ?_⟩
    by_contra hnone
    push Not at hnone
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    obtain ⟨w⟩ := (isConnectedSubset_iff.mp hCconn).preconnected ⟨a, ha⟩ ⟨b, hb⟩
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ v _ hadj _ =>
      have ha0 : a.1 ≠ 0 := fun h => hnone a ha (Finset.mem_singleton.mpr (Subtype.ext h))
      have hv0 : v.1.1 ≠ 0 := fun h => hnone v.1 v.2 (Finset.mem_singleton.mpr (Subtype.ext h))
      have hadj' : G.toSimpleGraph.Adj a.1 v.1.1 := hadj
      rw [Graph.toSimpleGraph_adj] at hadj'
      have ha_m : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 := by simpa [G, x] using a.2
      have hv_m : v.1.1 = 0 ∨ v.1.1 = 1 ∨ v.1.1 = 2 ∨ v.1.1 = 3 := by simpa [G, x] using v.1.2
      rcases ha_m with h | h | h | h <;> rcases hv_m with h' | h' | h' | h' <;>
        simp [G, h, h'] at ha0 hv0 hadj'
  exact ⟨hnosmall, hcard, hyes, (cocKernel_mem_iff le_rfl x).mpr hyes,
    length_cocKernel_vertices_le le_rfl (by decide)⟩

/-- Concrete non-degenerate witness (NO-instance): the triangle `K_3` with `ℓ = 1`, `k = 1` does
not belong to `COCProblem 1`, and `cocKernel 1 x ∉ COCProblem 1` with at most `2` vertices. -/
theorem coc_nonvacuous_no_witness :
    let G : Graph := { vertices := [0, 1, 2], edges := [(0, 1), (1, 2), (0, 2)] }
    let x : COCInstance := ⟨G, 1⟩
    x ∉ COCProblem 1 ∧
    cocKernel 1 x ∉ COCProblem 1 ∧
    (cocKernel 1 x).graph.vertices.length ≤ 2 * 1 * x.k := by
  intro G x
  have hno : x ∉ COCProblem 1 := by
    intro hyes
    rw [mem_COCProblem_iff, isCOCYesInstance_iff] at hyes
    obtain ⟨S, hScard, hSsol⟩ := hyes
    dsimp only [x] at hScard
    rw [isCOCSolution_iff_hits_connected] at hSsol
    have hhit : ∀ a b : {u // u ∈ G.vertices}, a ≠ b → a ∈ S ∨ b ∈ S := by
      intro a b hab
      have hadj : G.induced.Adj a b := by
        change G.toSimpleGraph.Adj a.1 b.1
        rw [Graph.toSimpleGraph_adj]
        have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 := by simpa [G] using a.2
        have hb : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 := by simpa [G] using b.2
        have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 <;> simp [G, h1, h2] at hne ⊢
      have hconn : IsConnectedSubset G.induced ({a, b} : Finset _) := by
        rw [isConnectedSubset_iff]
        have : Nonempty (({a, b} : Finset _) : Set _) := ⟨⟨a, Finset.mem_insert_self a {b}⟩⟩
        refine ⟨fun u v => ?_⟩
        rcases Finset.mem_insert.mp u.2 with hu | hu <;>
          rcases Finset.mem_insert.mp v.2 with hv | hv
        · rw [show u = v from Subtype.ext (hu.trans hv.symm)]
        · rw [Finset.mem_singleton] at hv
          exact SimpleGraph.Adj.reachable
            (show (G.induced.induce (({a, b} : Finset _) : Set _)).Adj u v from by
              change G.induced.Adj u.1 v.1; rw [hu, hv]; exact hadj)
        · rw [Finset.mem_singleton] at hu
          exact SimpleGraph.Adj.reachable
            (show (G.induced.induce (({a, b} : Finset _) : Set _)).Adj u v from by
              change G.induced.Adj u.1 v.1; rw [hu, hv]; exact hadj.symm)
        · rw [Finset.mem_singleton] at hu hv
          rw [show u = v from Subtype.ext (hu.trans hv.symm)]
      obtain ⟨w, hw, hwS⟩ := hSsol {a, b} (Finset.card_pair hab) hconn
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Or.inl hwS
      · exact Or.inr ((Finset.mem_singleton.mp hw') ▸ hwS)
    let v0 : {u // u ∈ G.vertices} := ⟨0, by decide⟩
    let v1 : {u // u ∈ G.vertices} := ⟨1, by decide⟩
    let v2 : {u // u ∈ G.vertices} := ⟨2, by decide⟩
    have h01 : v0 ≠ v1 := by decide
    have h12 : v1 ≠ v2 := by decide
    have h02 : v0 ≠ v2 := by decide
    rcases hhit v0 v1 h01 with h0 | h1
    · rcases hhit v1 v2 h12 with h1' | h2'
      · have : ({v0, v1} : Finset _).card ≤ S.card :=
          Finset.card_le_card (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h1'))
        rw [Finset.card_pair h01] at this; omega
      · have : ({v0, v2} : Finset _).card ≤ S.card :=
          Finset.card_le_card (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h2'))
        rw [Finset.card_pair h02] at this; omega
    · rcases hhit v0 v2 h02 with h0' | h2'
      · have : ({v0, v1} : Finset _).card ≤ S.card :=
          Finset.card_le_card (Finset.insert_subset h0' (Finset.singleton_subset_iff.mpr h1))
        rw [Finset.card_pair h01] at this; omega
      · have : ({v1, v2} : Finset _).card ≤ S.card :=
          Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2'))
        rw [Finset.card_pair h12] at this; omega
  exact ⟨hno, fun h => hno ((cocKernel_mem_iff le_rfl x).mp h),
    length_cocKernel_vertices_le le_rfl (by decide)⟩

end NonVacuityWitnesses

end Papers.arxiv_1610_04711
