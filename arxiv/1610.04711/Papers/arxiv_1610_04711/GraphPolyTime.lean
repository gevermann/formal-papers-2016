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

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_1610_04711.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Papers.arxiv_1610_04711.ReduciblePair

/-!
# Polynomial-Time Graph Reachability and Small-Component Pruning

This module provides shared native multi-tape Turing machine polynomial-time helpers together
with executable reachability (`reachIn`), connectivity testing (`isConnectedIn`), and
small-component pruning (`removeSmallComponents`) on `Cslib.Complexity.Graph`, bridging them to
Mathlib `SimpleGraph.Reachable`, `IsConnectedSubset`, `NoSmallComponents`, and `IsCOCYesInstance`.
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section SharedHelpers

/-- Pointwise function rewriting for `ComputableInPolyTime` without unfolding compositions. -/
theorem poly_of_fun_eq {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB :=
  hf.of_enc_eq fun x => congrArg encB (h x).symm

/-- Congruence for `Function.iterate` that avoids kernel `Nat.iterate` unrolling. -/
theorem iterate_congr_eq {α : Type*} {f g : α → α} {m n : ℕ} {x y : α}
    (hf : f = g) (hk : m = n) (hx : x = y) : f^[m] x = g^[n] y := by
  subst hf hk hx; rfl

/-- Unary `≤` comparison in polynomial time via `a - b = 0`. -/
theorem poly_unary_le' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) input encBool :=
  poly_of_fun_eq (unary_eq' (unary_sub' hf hg) (const 0)) fun x => by
    by_cases h : f x ≤ g x <;> simp [h, Nat.sub_eq_zero_iff_le]

/-- Unary `<` comparison in polynomial time via `a + 1 ≤ b`. -/
theorem poly_unary_lt' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun x => decide (f x < g x)) input encBool :=
  poly_of_fun_eq (poly_unary_le' (unary_add' hf (const 1)) hg) fun x => by
    by_cases h : f x < g x <;> simp [h]

/-- Filtering a list never increases its framed list encoding length. -/
theorem length_encList_filter_le {α : Type*} (enc : α ↪ List Bool) (l : List α) (p : α → Bool) :
    (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons, length_encList, List.map_cons, List.sum_cons] at ih ⊢
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega

/-- Encoding length of `encList encUnary l` when all entries are `≤ b`. -/
theorem length_encList_unary_le (l : List ℕ) {b : ℕ} (hb : ∀ x ∈ l, x ≤ b) :
    (encList encUnary l).length ≤ l.length * (2 * b + 1) :=
  length_encList_le encUnary l fun x hx => by
    rw [encUnary_apply, List.length_replicate]; exact hb x hx

/-- Convert a list of vertex labels to a `Finset` of declared vertices of `G`. -/
noncomputable def finsetOfList (G : Graph) (L : List ℕ) : Finset {v // v ∈ G.vertices} :=
  Finset.univ.filter fun v => v.1 ∈ L

theorem mem_finsetOfList {G : Graph} {L : List ℕ} {v : {v // v ∈ G.vertices}} :
    v ∈ finsetOfList G L ↔ v.1 ∈ L := by
  simp [finsetOfList]

theorem card_finsetOfList {G : Graph} {L : List ℕ}
    (hnodup : L.Nodup) (hsub : ∀ v ∈ L, v ∈ G.vertices) :
    (finsetOfList G L).card = L.length := by
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun (v : {x // x ∈ G.vertices}) _ => v.1)
    (fun v hv => List.mem_toFinset.mpr (mem_finsetOfList.mp hv))
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, hsub x (List.mem_toFinset.mp hx)⟩,
      mem_finsetOfList.mpr (List.mem_toFinset.mp hx), rfl⟩)

end SharedHelpers

section ReachabilityAndSmallComps

/-- One BFS-closure step inside vertex list `S` of `G`. -/
@[expose] def reachStep (G : Graph) (S : List ℕ) (cur : List ℕ) : List ℕ :=
  S.filter fun v => cur.any fun u => decide (u = v) || G.adjBool u v

theorem reachStep_eq (G : Graph) (S cur : List ℕ) :
    reachStep G S cur = S.filter fun v => cur.any fun u => decide (u = v) || G.adjBool u v := rfl

theorem mem_reachStep_iff {G : Graph} {S cur : List ℕ} {v : ℕ} :
    v ∈ reachStep G S cur ↔ v ∈ S ∧ ∃ u ∈ cur, u = v ∨ G.adjBool u v = true := by
  simp [reachStep]

/-- Executable list of vertices in `S` reachable from `u` inside `G[S]`. -/
@[expose] def reachIn (G : Graph) (S : List ℕ) (u : ℕ) : List ℕ :=
  (reachStep G S)^[S.length] (S.filter fun v => decide (v = u))

theorem reachIn_eq_filter_mem (G : Graph) (S : List ℕ) (u : ℕ) :
    reachIn G S u = S.filter fun x => decide (x ∈ reachIn G S u) := by
  cases hlen : S.length with
  | zero =>
    have hnil : S = [] := List.eq_nil_of_length_eq_zero hlen
    simp [reachIn, hnil]
  | succ k =>
    set prev := (reachStep G S)^[k] (S.filter fun y => decide (y = u))
    have hreq : reachIn G S u = reachStep G S prev := by
      rw [reachIn, hlen, Function.iterate_succ_apply']
    conv_lhs => rw [hreq]
    unfold reachStep
    refine List.filter_congr fun x hx => ?_
    have hmem : x ∈ reachIn G S u ↔
        prev.any (fun u' => decide (u' = x) || G.adjBool u' x) = true := by
      rw [hreq, reachStep, List.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    cases hb : prev.any (fun u' => decide (u' = x) || G.adjBool u' x) with
    | true => exact (decide_eq_true (hmem.mpr hb)).symm
    | false =>
      have hnot : x ∉ reachIn G S u := fun hm => by
        rw [hmem.mp hm] at hb; exact Bool.noConfusion hb
      exact (decide_eq_false hnot).symm

/-- Executable connectivity test on a vertex list `S` in `G`. -/
@[expose] def isConnectedIn (G : Graph) (S : List ℕ) : Bool :=
  match S with
  | [] => false
  | u :: _ => S.all fun v => (reachIn G S u).any fun w => decide (w = v)

/-- Remove all connected components of `G` having at most `ℓ` vertices. -/
@[expose] def removeSmallComponents (ℓ : ℕ) (G : Graph) : Graph :=
  let V := G.distinctVertices
  let Vbig := V.filter fun v => decide (ℓ < (reachIn G V v).length)
  let Ebig := G.edges.filter fun e =>
    Vbig.any (fun v => decide (v = e.1)) && Vbig.any (fun v => decide (v = e.2))
  ⟨Vbig, Ebig⟩

private theorem reachStep_iter_spec (G : Graph) (S : List ℕ) {u : ℕ} (hu : u ∈ S) :
    ∀ k v, v ∈ (reachStep G S)^[k] (S.filter fun x => decide (x = u)) ↔
      ∃ hv : v ∈ S, ∃ w : (G.toSimpleGraph.induce {x | x ∈ S}).Walk ⟨u, hu⟩ ⟨v, hv⟩,
        w.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro v
    simp only [Function.iterate_zero, id_eq, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, rfl⟩
      exact ⟨hv, .nil, le_rfl⟩
    · rintro ⟨hv, w, hw⟩
      cases w with
      | nil => exact ⟨hv, rfl⟩
      | cons _ _ => simp at hw
  | succ k ih =>
    intro v
    rw [Function.iterate_succ_apply']
    simp only [reachStep, List.mem_filter, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨hv, x, hx, hxv⟩
      obtain ⟨hxS, w, hw⟩ := (ih x).mp hx
      rcases hxv with rfl | hadj
      · exact ⟨hv, w, hw.trans (Nat.le_succ k)⟩
      · refine ⟨hv, w.concat (show (G.toSimpleGraph.induce {y | y ∈ S}).Adj ⟨x, hxS⟩ ⟨v, hv⟩
          from hadj), ?_⟩
        rw [SimpleGraph.Walk.length_concat]; omega
    · rintro ⟨hv, w, hw⟩
      cases hr : w.reverse with
      | nil =>
        have hlen0 : w.length = 0 := by
          have := congrArg SimpleGraph.Walk.length hr
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
          exact this
        cases w with
        | nil =>
          exact ⟨hv, u, (ih u).mpr ⟨hu, .nil, Nat.zero_le k⟩, Or.inl rfl⟩
        | cons _ _ => simp at hlen0
      | @cons _ x _ hadj p =>
        have hp_len : p.length + 1 = w.length := by
          have := congrArg SimpleGraph.Walk.length hr
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
          exact this.symm
        have hp_rev : p.reverse.length ≤ k := by
          rw [SimpleGraph.Walk.length_reverse]; omega
        refine ⟨hv, x.1, (ih x.1).mpr ⟨x.2, p.reverse, hp_rev⟩, Or.inr hadj.symm⟩

/-- Exact graph-theoretic characterization of `reachIn G S u`. -/
theorem mem_reachIn_iff {G : Graph} {S : List ℕ} {u : ℕ} (hu : u ∈ S) {v : ℕ} :
    v ∈ reachIn G S u ↔
      ∃ hv : v ∈ S, (G.toSimpleGraph.induce {x | x ∈ S}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [reachIn, reachStep_iter_spec G S hu]
  constructor
  · rintro ⟨hv, w, _⟩; exact ⟨hv, ⟨w⟩⟩
  · rintro ⟨hv, ⟨w⟩⟩
    classical
    let p := w.toPath
    have hnodup : p.1.support.Nodup := p.2.support_nodup
    have hlen : p.1.length < p.1.support.length := by
      rw [SimpleGraph.Walk.length_support]; omega
    have hsub : p.1.support.map Subtype.val ⊆ S := fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2
    have hnodup_map : (p.1.support.map Subtype.val).Nodup :=
      hnodup.map Subtype.val_injective
    have hcard : (p.1.support.map Subtype.val).length ≤ S.length := by
      rw [← List.toFinset_card_of_nodup hnodup_map]
      exact (Finset.card_le_card fun x hx =>
        List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))).trans (List.toFinset_card_le S)
    rw [List.length_map] at hcard
    exact ⟨hv, p.1, by omega⟩

/-- `reachIn G S u` preserves `Nodup`. -/
theorem nodup_reachIn {G : Graph} {S : List ℕ} (hS : S.Nodup) (u : ℕ) :
    (reachIn G S u).Nodup := by
  rw [reachIn]
  cases h : S.length with
  | zero => simp [List.Nodup.filter _ hS]
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact hS.filter _

/-- `reachIn G S u` is always a subset of `S`. -/
theorem reachIn_subset {G : Graph} {S : List ℕ} {u v : ℕ} (hv : v ∈ reachIn G S u) :
    v ∈ S := by
  rw [reachIn] at hv
  cases h : S.length with
  | zero =>
    have hS : S = [] := List.eq_nil_of_length_eq_zero h
    subst hS
    simp at hv
  | succ k =>
    rw [h, Function.iterate_succ_apply'] at hv
    exact (List.mem_filter.mp hv).1

/-- Exact correspondence between `isConnectedIn G S` and `IsConnectedSubset G.induced`. -/
theorem isConnectedIn_eq_true_iff {G : Graph} {S : List ℕ} (hsub : ∀ v ∈ S, v ∈ G.vertices) :
    isConnectedIn G S = true ↔ IsConnectedSubset G.induced (finsetOfList G S) := by
  cases S with
  | nil =>
    simp only [isConnectedIn, Bool.false_eq_true, false_iff, isConnectedSubset_iff]
    intro h
    obtain ⟨⟨x, hx⟩⟩ := h.nonempty
    simp [finsetOfList] at hx
  | cons u tl =>
    simp only [isConnectedIn, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    have hu : u ∈ u :: tl := List.mem_cons_self
    have hreach_eq : ∀ (v : ℕ) (hv : v ∈ u :: tl),
        (G.toSimpleGraph.induce {x | x ∈ u :: tl}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔
        (G.induced.induce (finsetOfList G (u :: tl) : Set {x // x ∈ G.vertices})).Reachable
          ⟨⟨u, hsub u hu⟩, mem_finsetOfList.mpr hu⟩
          ⟨⟨v, hsub v hv⟩, mem_finsetOfList.mpr hv⟩ := by
      intro v hv
      let f : (G.toSimpleGraph.induce {x | x ∈ u :: tl}) →g
          (G.induced.induce (finsetOfList G (u :: tl) : Set {x // x ∈ G.vertices})) :=
        ⟨fun x => ⟨⟨x.1, hsub x.1 x.2⟩, mem_finsetOfList.mpr x.2⟩, fun h => h⟩
      let g : (G.induced.induce (finsetOfList G (u :: tl) : Set {x // x ∈ G.vertices})) →g
          (G.toSimpleGraph.induce {x | x ∈ u :: tl}) :=
        ⟨fun x => ⟨x.1.1, mem_finsetOfList.mp x.2⟩, fun h => h⟩
      exact ⟨fun hr => hr.map f, fun hr => hr.map g⟩
    rw [isConnectedSubset_iff]
    constructor
    · intro hall
      have hne : Nonempty (finsetOfList G (u :: tl) : Set {x // x ∈ G.vertices}) :=
        ⟨⟨⟨u, hsub u hu⟩, mem_finsetOfList.mpr hu⟩⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w₁, hw₁, heq₁⟩ := hall a.1.1 (mem_finsetOfList.mp a.2)
      obtain ⟨w₂, hw₂, heq₂⟩ := hall b.1.1 (mem_finsetOfList.mp b.2)
      rw [heq₁] at hw₁; rw [heq₂] at hw₂
      obtain ⟨haS, hra⟩ := (mem_reachIn_iff hu).mp hw₁
      obtain ⟨hbS, hrb⟩ := (mem_reachIn_iff hu).mp hw₂
      exact ((hreach_eq a.1.1 haS).mp hra).symm.trans ((hreach_eq b.1.1 hbS).mp hrb)
    · intro hconn v hv
      have hr := (hreach_eq v hv).mpr (hconn.preconnected
        ⟨⟨u, hsub u hu⟩, mem_finsetOfList.mpr hu⟩ ⟨⟨v, hsub v hv⟩, mem_finsetOfList.mpr hv⟩)
      exact ⟨v, (mem_reachIn_iff hu).mpr ⟨hv, hr⟩, rfl⟩

/-- The length of `reachIn G G.distinctVertices v` equals the component order of `v` in
`G.induced`. -/
theorem length_reachIn_distinctVertices_eq_ncard {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) :
    (reachIn G G.distinctVertices v).length =
      (G.induced.connectedComponentMk ⟨v, hv⟩).supp.ncard := by
  classical
  have hvD : v ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hv
  have hnodup := nodup_reachIn (G := G) G.nodup_distinctVertices v
  have hfin : (G.induced.connectedComponentMk ⟨v, hv⟩).supp.Finite := Set.toFinite _
  rw [← List.toFinset_card_of_nodup hnodup, Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_bij
    (fun (w : ℕ) (hw : w ∈ (reachIn G G.distinctVertices v).toFinset) =>
      (⟨w, Graph.mem_distinctVertices.mp (reachIn_subset (List.mem_toFinset.mp hw))⟩ :
        {x // x ∈ G.vertices}))
    (fun w hw => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun u hu => ?_)
  · rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
    obtain ⟨hwD, hr⟩ := (mem_reachIn_iff hvD).mp (List.mem_toFinset.mp hw)
    let f : (G.toSimpleGraph.induce {x | x ∈ G.distinctVertices}) →g G.induced :=
      ⟨fun x => ⟨x.1, Graph.mem_distinctVertices.mp x.2⟩, fun h => h⟩
    exact SimpleGraph.ConnectedComponent.sound (hr.map f).symm
  · rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
    have hr := (SimpleGraph.ConnectedComponent.exact hu).symm
    let g : G.induced →g (G.toSimpleGraph.induce {x | x ∈ G.distinctVertices}) :=
      ⟨fun x => ⟨x.1, Graph.mem_distinctVertices.mpr x.2⟩, fun h => h⟩
    refine ⟨u.1, List.mem_toFinset.mpr ((mem_reachIn_iff hvD).mpr
      ⟨Graph.mem_distinctVertices.mpr u.2, hr.map g⟩), Subtype.ext rfl⟩

theorem nodup_removeSmallComponents_vertices (ℓ : ℕ) (G : Graph) :
    (removeSmallComponents ℓ G).vertices.Nodup :=
  G.nodup_distinctVertices.filter _

theorem mem_removeSmallComponents_vertices_iff {ℓ : ℕ} {G : Graph} {v : ℕ} :
    v ∈ (removeSmallComponents ℓ G).vertices ↔
      ∃ hv : v ∈ G.vertices, ℓ < (G.induced.connectedComponentMk ⟨v, hv⟩).supp.ncard := by
  simp only [removeSmallComponents, List.mem_filter, Graph.mem_distinctVertices, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hlt⟩
    exact ⟨hv, length_reachIn_distinctVertices_eq_ncard hv ▸ hlt⟩
  · rintro ⟨hv, hlt⟩
    exact ⟨hv, (length_reachIn_distinctVertices_eq_ncard hv).symm ▸ hlt⟩

theorem length_removeSmallComponents_distinctVertices_le (ℓ : ℕ) (G : Graph) :
    (removeSmallComponents ℓ G).distinctVertices.length ≤ G.distinctVertices.length := by
  rw [Graph.length_distinctVertices,
    List.toFinset_card_of_nodup (nodup_removeSmallComponents_vertices ℓ G)]
  exact List.length_filter_le _ _

/-- Graph isomorphism between `(removeSmallComponents ℓ G).induced` and `G.induced` restricted to
vertices whose connected component has order `> ℓ`. -/
private noncomputable def removeSmallComponentsIso (ℓ : ℕ) (G : Graph) :
    (removeSmallComponents ℓ G).induced ≃g
      G.induced.induce
        {v : {x // x ∈ G.vertices} | ℓ < (G.induced.connectedComponentMk v).supp.ncard} where
  toFun u :=
    let h := mem_removeSmallComponents_vertices_iff.mp u.2
    ⟨⟨u.1, h.1⟩, h.2⟩
  invFun u := ⟨u.1.1, mem_removeSmallComponents_vertices_iff.mpr ⟨u.1.2, u.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_rel_iff' {u v} := by
    have hu : u.1 ∈ (removeSmallComponents ℓ G).vertices := u.2
    have hv : v.1 ∈ (removeSmallComponents ℓ G).vertices := v.2
    change G.toSimpleGraph.Adj u.1 v.1 ↔ (removeSmallComponents ℓ G).toSimpleGraph.Adj u.1 v.1
    rw [Graph.toSimpleGraph_adj, Graph.toSimpleGraph_adj]
    simp only [removeSmallComponents, List.mem_filter, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq] at hu hv ⊢
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, Or.inl ⟨h, ⟨u.1, hu, rfl⟩, ⟨v.1, hv, rfl⟩⟩⟩
      · exact ⟨hne, Or.inr ⟨h, ⟨v.1, hv, rfl⟩, ⟨u.1, hu, rfl⟩⟩⟩
    · rintro ⟨hne, ⟨h, _⟩ | ⟨h, _⟩⟩
      · exact ⟨hne, Or.inl h⟩
      · exact ⟨hne, Or.inr h⟩

/-- `removeSmallComponents ℓ G` has no connected component of order `≤ ℓ`, and preserves
`IsCOCYesInstance G.induced ℓ k`. -/
theorem removeSmallComponents_spec (ℓ k : ℕ) (G : Graph) :
    NoSmallComponents (removeSmallComponents ℓ G).induced ℓ ∧
    (IsCOCYesInstance (removeSmallComponents ℓ G).induced ℓ k ↔
      IsCOCYesInstance G.induced ℓ k) := by
  have ⟨hnosmall, hiff⟩ := isCOCYesInstance_iff_remove_small_components G.induced ℓ k
  let e := removeSmallComponentsIso ℓ G
  refine ⟨?_, ?_⟩
  · rw [noSmallComponents_iff] at hnosmall ⊢
    intro c
    obtain ⟨u, hu⟩ := c.nonempty_supp
    have hu' : (removeSmallComponents ℓ G).induced.connectedComponentMk u = c := by
      rwa [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
    have hcard_eq :
        c.supp.ncard = ((G.induced.induce _).connectedComponentMk (e u)).supp.ncard := by
      have hfin1 : c.supp.Finite := Set.toFinite _
      have hfin2 : ((G.induced.induce _).connectedComponentMk (e u)).supp.Finite := Set.toFinite _
      rw [Set.ncard_eq_toFinset_card _ hfin1, Set.ncard_eq_toFinset_card _ hfin2]
      refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_)
        (fun _ _ _ _ h => e.injective h) (fun y hy => ?_)
      · rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
        exact SimpleGraph.ConnectedComponent.sound
          ((SimpleGraph.ConnectedComponent.exact (hx.trans hu'.symm)).map e.toHom)
      · rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        rw [Set.Finite.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
        have hr := (SimpleGraph.ConnectedComponent.exact hy).map e.symm.toHom
        change (removeSmallComponents ℓ G).induced.Reachable (e.symm y) (e.symm (e u)) at hr
        rw [e.symm_apply_apply] at hr
        exact (SimpleGraph.ConnectedComponent.sound hr).trans hu'
    rw [hcard_eq]
    exact hnosmall _
  · rw [hiff]
    constructor
    · intro hyes
      obtain ⟨S, hScard, hSsol⟩ := isCOCYesInstance_iff.mp hyes
      rw [isCOCSolution_iff_hits_connected] at hSsol
      refine isCOCYesInstance_iff.mpr ⟨S.image e, Finset.card_image_le.trans hScard,
        isCOCSolution_iff_hits_connected.mpr fun C hCcard hCconn => ?_⟩
      let C' := C.image e.symm
      have hC'card : C'.card = ℓ + 1 := by
        rw [Finset.card_image_of_injective _ e.symm.injective, hCcard]
      have hC'conn : IsConnectedSubset (removeSmallComponents ℓ G).induced C' := by
        rw [isConnectedSubset_iff] at hCconn ⊢
        have : Nonempty (C' : Set {v // v ∈ (removeSmallComponents ℓ G).vertices}) :=
          (Finset.card_pos.mp (by omega : 0 < C'.card)).coe_sort
        refine ⟨fun a b => ?_⟩
        obtain ⟨a₀, ha₀, ha_eq⟩ := Finset.mem_image.mp a.2
        obtain ⟨b₀, hb₀, hb_eq⟩ := Finset.mem_image.mp b.2
        let hom : ((G.induced.induce _).induce (C : Set _)) →g
            ((removeSmallComponents ℓ G).induced.induce (C' : Set _)) :=
          ⟨fun x => ⟨e.symm x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩,
            fun h => e.symm.map_rel_iff.mpr h⟩
        have hr := (hCconn.preconnected ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩).map hom
        rwa [show hom ⟨a₀, ha₀⟩ = a from Subtype.ext ha_eq,
          show hom ⟨b₀, hb₀⟩ = b from Subtype.ext hb_eq] at hr
      obtain ⟨v, hvC', hvS⟩ := hSsol C' hC'card hC'conn
      obtain ⟨w, hwC, rfl⟩ := Finset.mem_image.mp hvC'
      exact ⟨w, hwC, by simpa using Finset.mem_image.mpr ⟨e.symm w, hvS, e.apply_symm_apply w⟩⟩
    · intro hyes
      obtain ⟨S, hScard, hSsol⟩ := isCOCYesInstance_iff.mp hyes
      rw [isCOCSolution_iff_hits_connected] at hSsol
      refine isCOCYesInstance_iff.mpr ⟨S.image e.symm, Finset.card_image_le.trans hScard,
        isCOCSolution_iff_hits_connected.mpr fun C hCcard hCconn => ?_⟩
      let C' := C.image e
      have hC'card : C'.card = ℓ + 1 := by
        rw [Finset.card_image_of_injective _ e.injective, hCcard]
      have hC'conn : IsConnectedSubset (G.induced.induce _) C' := by
        rw [isConnectedSubset_iff] at hCconn ⊢
        let Sbig : Set {x // x ∈ G.vertices} :=
          {v | ℓ < (G.induced.connectedComponentMk v).supp.ncard}
        have : Nonempty (C' : Set Sbig) := by
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C'.card)
          exact ⟨⟨x, hx⟩⟩
        refine ⟨fun a b => ?_⟩
        obtain ⟨a₀, ha₀, ha_eq⟩ := Finset.mem_image.mp a.2
        obtain ⟨b₀, hb₀, hb_eq⟩ := Finset.mem_image.mp b.2
        let hom : ((removeSmallComponents ℓ G).induced.induce (C : Set _)) →g
            ((G.induced.induce _).induce (C' : Set _)) :=
          ⟨fun x => ⟨e x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩, fun h => e.map_rel_iff.mpr h⟩
        have hr := (hCconn.preconnected ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩).map hom
        rwa [show hom ⟨a₀, ha₀⟩ = a from Subtype.ext ha_eq,
          show hom ⟨b₀, hb₀⟩ = b from Subtype.ext hb_eq] at hr
      obtain ⟨v, hvC', hvS⟩ := hSsol C' hC'card hC'conn
      obtain ⟨w, hwC, rfl⟩ := Finset.mem_image.mp hvC'
      exact ⟨w, hwC, by simpa using Finset.mem_image.mpr ⟨e w, hvS, e.symm_apply_apply w⟩⟩

end ReachabilityAndSmallComps

section ReachPolyTime

attribute [local irreducible] encGraph encNat encUnary encList encPair encBool

private theorem poly_reachStep :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => reachStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  let encIn := encPair (encPair encGraph (encList encNat)) (encList encNat)
  let encP1 := encPair encIn encNat
  let encP2 := encPair encP1 encNat
  have hS : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.1.2)
      encIn (encList encNat) := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hcur : ComputableInPolyTime (fun p : ((Graph × List ℕ) × List ℕ) × ℕ => p.1.2)
      encP1 (encList encNat) := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hG2 : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.1)
      encP2 encGraph :=
    poly_of_fun_eq ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))) fun _ => rfl
  have hv2 : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.1.2)
      encP2 encNat := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hu2 : ComputableInPolyTime (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => q.2)
      encP2 encNat := snd _ _
  have htest2 : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ =>
        decide (q.2 = q.1.2) || q.1.1.1.1.adjBool q.2 q.1.2) encP2 encBool :=
    bool_or' (decide_eq' hu2 hv2) (Graph.computableInPolyTime_adjBool_comp hG2 hu2 hv2)
  have htest1 : ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × List ℕ) × ℕ =>
        p.1.2.any fun u => decide (u = p.2) || p.1.1.1.adjBool u p.2) encP1 encBool :=
    anyWithInput hcur htest2
  exact poly_of_fun_eq (filterWithInput hS htest1) fun p => by rw [reachStep]

/-- `reachIn G S u` is computable in polynomial time. -/
theorem computableInPolyTime_reachIn :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => reachIn p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  let encIn := encPair (encPair encGraph (encList encNat)) encNat
  have hpar : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1)
      encIn (encPair encGraph (encList encNat)) := fst _ _
  have hS : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
      encIn (encList encNat) := poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl
  have hiters : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2.length)
      encIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hS)
      fun _ => by simp only [Function.comp_apply]
  have hinit : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => p.1.2.filter fun v => decide (v = p.2))
      encIn (encList encNat) :=
    filterWithInput hS
      (decide_eq' (snd _ _) (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl))
  have hbound : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encIn p).length)
      (fun p => (encList encNat p.1.2).length) := by
    have h1 : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => (encList encNat p.1.2).length)
        encIn encUnary :=
      poly_of_fun_eq ((ComputableInPolyTime.encoding_length (encList encNat)).comp hS)
        fun _ => by simp only [Function.comp_apply]
    exact h1.polyBounded
  have hiter := iterateWith (step := fun (par : Graph × List ℕ) (cur : List ℕ) =>
      reachStep par.1 par.2 cur) hpar hiters hinit poly_reachStep hbound fun p i _ => by
    cases i with
    | zero => exact length_encList_filter_le encNat p.1.2 _
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact length_encList_filter_le encNat p.1.2 _
  exact poly_of_fun_eq hiter fun p => by rw [reachIn]

/-- `isConnectedIn G S` is computable in polynomial time. -/
theorem computableInPolyTime_isConnectedIn :
    ComputableInPolyTime (fun p : Graph × List ℕ => isConnectedIn p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  let encIn := encPair encGraph (encList encNat)
  have hG : ComputableInPolyTime (fun p : Graph × List ℕ => p.1) encIn encGraph := fst _ _
  have hS : ComputableInPolyTime (fun p : Graph × List ℕ => p.2) encIn (encList encNat) := snd _ _
  have hlen : ComputableInPolyTime (fun p : Graph × List ℕ => p.2.length) encIn encUnary :=
    poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hS)
      fun _ => by simp only [Function.comp_apply]
  have hhead : ComputableInPolyTime (fun p : Graph × List ℕ => p.2.getD 0 0) encIn encNat :=
    listGetDWithInput hS (const 0) 0
  have hreach : ComputableInPolyTime
      (fun p : Graph × List ℕ => reachIn p.1 p.2 (p.2.getD 0 0)) encIn (encList encNat) :=
    poly_of_fun_eq (computableInPolyTime_reachIn.comp ((hG.prod hS).prod hhead))
      fun _ => by simp only [Function.comp_apply]
  have hall : ComputableInPolyTime
      (fun p : Graph × List ℕ => p.2.all fun v =>
        (reachIn p.1 p.2 (p.2.getD 0 0)).any fun w => decide (w = v)) encIn encBool :=
    allWithInput hS (anyWithInput (poly_of_fun_eq (hreach.comp (fst _ _)) fun _ => rfl)
      (decide_eq' (snd _ _) (poly_of_fun_eq ((snd _ _).comp (fst _ _)) fun _ => rfl)))
  exact poly_of_fun_eq ((unary_eq' hlen (const 0)).ite (const false) hall) fun p => by
    cases p.2 with
    | nil => simp [isConnectedIn]
    | cons u tl => simp [isConnectedIn]

/-- `removeSmallComponents ℓ` is computable in polynomial time for any fixed `ℓ : ℕ`. -/
theorem computableInPolyTime_removeSmallComponents (ℓ : ℕ) :
    ComputableInPolyTime (removeSmallComponents ℓ) encGraph encGraph := by
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hVbig : ComputableInPolyTime
      (fun G : Graph => G.distinctVertices.filter fun v =>
        decide (ℓ < (reachIn G G.distinctVertices v).length))
      encGraph (encList encNat) := by
    let encP := encPair encGraph encNat
    have hreach : ComputableInPolyTime
        (fun p : Graph × ℕ => reachIn p.1 p.1.distinctVertices p.2) encP (encList encNat) :=
      poly_of_fun_eq (computableInPolyTime_reachIn.comp
        (((fst _ _).prod (poly_of_fun_eq (hV.comp (fst _ _)) fun _ => rfl)).prod (snd _ _)))
        fun _ => by simp only [Function.comp_apply]
    have hlen : ComputableInPolyTime
        (fun p : Graph × ℕ => (reachIn p.1 p.1.distinctVertices p.2).length) encP encUnary :=
      poly_of_fun_eq ((ComputableInPolyTime.length_list encNat).comp hreach)
        fun _ => by simp only [Function.comp_apply]
    exact filterWithInput hV (poly_unary_lt' (const ℓ) hlen)
  have hE : ComputableInPolyTime Graph.edges encGraph (encList (encPair encNat encNat)) := by
    fun_prop
  have hEbig : ComputableInPolyTime
      (fun G : Graph =>
        let Vbig := G.distinctVertices.filter fun v =>
          decide (ℓ < (reachIn G G.distinctVertices v).length)
        G.edges.filter fun e =>
          Vbig.any (fun v => decide (v = e.1)) && Vbig.any (fun v => decide (v = e.2)))
      encGraph (encList (encPair encNat encNat)) := by
    let encGE := encPair encGraph (encPair encNat encNat)
    have hVb1 : ComputableInPolyTime (fun p : Graph × ℕ × ℕ =>
        p.1.distinctVertices.filter fun v =>
          decide (ℓ < (reachIn p.1 p.1.distinctVertices v).length)) encGE (encList encNat) :=
      poly_of_fun_eq (hVbig.comp (fst _ _)) fun _ => by simp only [Function.comp_apply]
    have he1 : ComputableInPolyTime (fun q : (Graph × ℕ × ℕ) × ℕ => q.1.2.1)
        (encPair encGE encNat) encNat :=
      poly_of_fun_eq ((fst _ _).comp ((snd _ _).comp (fst _ _))) fun _ => rfl
    have he2 : ComputableInPolyTime (fun q : (Graph × ℕ × ℕ) × ℕ => q.1.2.2)
        (encPair encGE encNat) encNat :=
      poly_of_fun_eq ((snd _ _).comp ((snd _ _).comp (fst _ _))) fun _ => rfl
    have h1 : ComputableInPolyTime
        (fun p : Graph × ℕ × ℕ =>
          (p.1.distinctVertices.filter fun v =>
            decide (ℓ < (reachIn p.1 p.1.distinctVertices v).length)).any
            fun v => decide (v = p.2.1))
        encGE encBool :=
      anyWithInput (test := fun (p : Graph × ℕ × ℕ) (v : ℕ) => decide (v = p.2.1)) hVb1
        (decide_eq' (snd _ _) he1)
    have h2 : ComputableInPolyTime
        (fun p : Graph × ℕ × ℕ =>
          (p.1.distinctVertices.filter fun v =>
            decide (ℓ < (reachIn p.1 p.1.distinctVertices v).length)).any
            fun v => decide (v = p.2.2))
        encGE encBool :=
      anyWithInput (test := fun (p : Graph × ℕ × ℕ) (v : ℕ) => decide (v = p.2.2)) hVb1
        (decide_eq' (snd _ _) he2)
    exact filterWithInput hE (bool_and' h1 h2)
  exact poly_of_fun_eq (encGraph_mk_polyTime hVbig hEbig) fun G => by
    rw [removeSmallComponents]

end ReachPolyTime

end Papers.arxiv_1610_04711
