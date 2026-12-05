module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Maximizing the Sum of
   Radii of Disjoint Balls or Disks", arXiv:1607.02184, https://arxiv.org/abs/1607.02184, DOI:
   https://doi.org/10.20382/jocg.v8i1a12. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_1607_02184.RealRAM
public import Papers.arxiv_1607_02184.SepHierarchy
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separator Doubling, Weighted Digraphs, and Bounded-Degree Clone Graphs

Provides three core building blocks for linear-time shortest paths and separator-based bipartite
matching:

1. **Bipartite double-cover lifting (`main.tex:493`)**: lifts any separator hierarchy `T` of `G`
   to `bipartiteDoubleCover G` (`isSepHierarchy_double`, `isSepHierarchy_map`, `doubleSepTreeM`).
2. **Weighted adjacency-list digraphs (`AdjDigraph`) & shortest-path distances (`digraphDist`)**:
   directed walks, nonnegative-weight cycle shortcutting, finite attainment of
   `digraphDist : EReal`, and triangle inequality.
3. **Separator-tree-aligned degree-`≤ 3` clone graph (`buildCloneGraphM`)**: expands a separator
   hierarchy `T` on `Fin n` plus a directed edge-weight query into a directed graph on
   `N = T.cloneCount = O(n)` clone vertices with out-degree `≤ 3`, in-degree `≤ 3`, exact
   shortest-path preservation, and `O(n)` Real-RAM construction cost.

## Main definitions

* `doubleSepTreeM`: `O(n)` counted Real-RAM doubling of a separator tree.
* `AdjDigraph`, `DWalk`, `digraphDist`: adjacency-list directed graphs and exact shortest-path
  distances in `EReal`.
* `SepTree.cloneCount`, `CloneGraphResult`, `buildCloneGraphM`: separator-aligned clone graph.

## Main results

* `isSepHierarchy_double`, `isSepHierarchy_map`, `eval_doubleSepTreeM`, `cost_doubleSepTreeM`.
* `digraphDist_eq_top_iff`, `exists_shortest_dwalk`, `digraphDist_le_add`.
* `cloneCount_le`, `buildCloneGraphM_cost`, `buildCloneGraphM_spec`: linear size/cost, degree `≤ 3`,
  zero-weight clone-tree connectivity, exact shortest-path preservation, and cut-edge localization.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Doubling and Transporting Separator Hierarchies (`main.tex:493`) -/

section Doubling

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem doubleList_nodup {L : List V} (h : L.Nodup) :
    (L.map Sum.inl ++ L.map Sum.inr).Nodup := by
  rw [List.nodup_append]
  refine ⟨h.map Sum.inl_injective, h.map Sum.inr_injective, fun a ha b hb ↦ ?_⟩
  simp only [List.mem_map] at ha hb
  obtain ⟨x, _, rfl⟩ := ha
  obtain ⟨y, _, rfl⟩ := hb
  exact Sum.inl_ne_inr

private theorem doubleList_toFinset (L : List V) :
    (L.map Sum.inl ++ L.map Sum.inr).toFinset =
      L.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        L.toFinset.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext x
  cases x with
  | inl v => simp
  | inr v => simp

private theorem doubleList_disjoint {A B : List V} (h : Disjoint A.toFinset B.toFinset) :
    Disjoint (A.map Sum.inl ++ A.map Sum.inr).toFinset
      (B.map Sum.inl ++ B.map Sum.inr).toFinset := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rw [List.mem_toFinset] at hxA hxB
  cases x with
  | inl v =>
    simp only [List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
      and_false, exists_false, or_false] at hxA hxB
    exact Finset.disjoint_left.mp h (List.mem_toFinset.mpr hxA) (List.mem_toFinset.mpr hxB)
  | inr v =>
    simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
      Sum.inr.injEq, exists_eq_right, false_or] at hxA hxB
    exact Finset.disjoint_left.mp h (List.mem_toFinset.mpr hxA) (List.mem_toFinset.mpr hxB)

/-- Doubling a separator hierarchy lifts `IsSepHierarchyOn G P U T` to `bipartiteDoubleCover G`
with parameters `P.double` (`main.tex:493`). -/
theorem isSepHierarchyOn_double {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) :
    IsSepHierarchyOn (bipartiteDoubleCover G) P.double
      (U.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ U.map ⟨Sum.inr, Sum.inr_injective⟩) T.double := by
  induction h with
  | @leaf U vs hnd hset hsmall =>
    rw [SepTree.double_leaf]
    refine IsSepHierarchyOn.leaf (doubleList_nodup hnd) ?_ ?_
    · rw [doubleList_toFinset, hset]
    · simp only [List.length_append, List.length_map, SepParams.double_p₀]
      omega
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    rw [SepTree.double_node]
    refine IsSepHierarchyOn.node (doubleList_nodup hnd) ?_ (doubleList_nodup hl_nd)
      (doubleList_nodup hr_nd) (doubleList_nodup hs_nd)
      (doubleList_disjoint hlr) (doubleList_disjoint hls) (doubleList_disjoint hrs)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [doubleList_toFinset, hset]
    · ext x
      cases x with
      | inl v =>
        have hmem : v ∈ U ↔ v ∈ l.toFinset ∪ r.toFinset ∪ s.toFinset := by rw [hunion]
        simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
          exists_eq_right, reduceCtorEq, and_false, exists_false, or_false, List.mem_toFinset,
          List.mem_append, List.mem_map] at hmem ⊢
        tauto
      | inr v =>
        have hmem : v ∈ U ↔ v ∈ l.toFinset ∪ r.toFinset ∪ s.toFinset := by rw [hunion]
        simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
          exists_false, Sum.inr.injEq, exists_eq_right, false_or, List.mem_toFinset,
          List.mem_append, List.mem_map] at hmem ⊢
        tauto
    · intro u hu v hv hadj
      simp only [List.mem_append, List.mem_map] at hu hv
      rcases hu with ⟨u', hu', rfl⟩ | ⟨u', hu', rfl⟩ <;>
      rcases hv with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩
      · exact hadj
      · exact hsep u' hu' v' hv' hadj
      · exact hsep u' hu' v' hv' hadj
      · exact hadj
    · simp only [List.length_append, List.length_map, SepParams.double_p₀]
      omega
    · simp only [List.length_append, List.length_map, SepParams.double_s, Nat.cast_add]
      linarith
    · simp only [List.length_append, List.length_map, SepParams.double_s, Nat.cast_add]
      linarith
    · simp only [List.length_append, List.length_map, SepParams.double_α, SepParams.double_c,
        Nat.cast_add]
      have h2v : (vs.length : ℝ) + (vs.length : ℝ) = 2 * (vs.length : ℝ) := by ring
      rw [h2v, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      have h2 : (2 : ℝ) ^ (1 - P.c) * (2 : ℝ) ^ P.c = 2 := by
        rw [← Real.rpow_add (by norm_num), sub_add_cancel, Real.rpow_one]
      have hrhs : (2 : ℝ) ^ (1 - P.c) * P.α * ((2 : ℝ) ^ P.c * (vs.length : ℝ) ^ P.c) =
          2 * (P.α * (vs.length : ℝ) ^ P.c) := by
        calc
          (2 : ℝ) ^ (1 - P.c) * P.α * ((2 : ℝ) ^ P.c * (vs.length : ℝ) ^ P.c)
              = ((2 : ℝ) ^ (1 - P.c) * (2 : ℝ) ^ P.c) * (P.α * (vs.length : ℝ) ^ P.c) := by ring
          _ = 2 * (P.α * (vs.length : ℝ) ^ P.c) := by rw [h2]
      rw [hrhs]
      linarith
    · convert ihl using 1
      ext x
      cases x <;> simp
    · convert ihr using 1
      ext x
      cases x <;> simp

/-- Doubling a separator hierarchy lifts `IsSepHierarchy G P T` to `bipartiteDoubleCover G`
(`main.tex:493`). -/
theorem isSepHierarchy_double [Fintype V] {G : SimpleGraph V} {P : SepParams}
    {T : SepTree V} (h : IsSepHierarchy G P T) :
    IsSepHierarchy (bipartiteDoubleCover G) P.double T.double := by
  rw [isSepHierarchy_iff] at h ⊢
  have h1 := isSepHierarchyOn_double h
  convert h1 using 1
  ext x
  cases x <;> simp

/-- Transport `IsSepHierarchyOn` along an equivalence `e : V ≃ W`. -/
theorem isSepHierarchyOn_map {W : Type} [DecidableEq W] (e : V ≃ W)
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hadj : ∀ u v, H.Adj (e u) (e v) ↔ G.Adj u v)
    {P : SepParams} {U : Finset V} {T : SepTree V} (h : IsSepHierarchyOn G P U T) :
    IsSepHierarchyOn H P (U.map e.toEmbedding) (T.map e) := by
  induction h with
  | @leaf U vs hnd hset hsmall =>
    rw [SepTree.map_leaf]
    refine IsSepHierarchyOn.leaf (hnd.map e.injective) ?_ (by simpa using hsmall)
    ext w
    simp only [List.mem_toFinset, List.mem_map, mem_map, Equiv.coe_toEmbedding, ← hset]
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    rw [SepTree.map_node]
    have hdisj : ∀ {A B : List V}, Disjoint A.toFinset B.toFinset →
        Disjoint (A.map e).toFinset (B.map e).toFinset := by
      intro A B hd
      rw [Finset.disjoint_left]
      intro w hwA hwB
      rw [List.mem_toFinset, List.mem_map] at hwA hwB
      obtain ⟨a, ha, rfl⟩ := hwA
      obtain ⟨b, hb, heq⟩ := hwB
      have := e.injective heq
      subst this
      exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
    refine IsSepHierarchyOn.node (hnd.map e.injective) ?_ (hl_nd.map e.injective)
      (hr_nd.map e.injective) (hs_nd.map e.injective) (hdisj hlr) (hdisj hls) (hdisj hrs)
      ?_ ?_ (by simpa using hbig) (by simpa using hl_le) (by simpa using hr_le)
      (by simpa using hs_le) ?_ ?_
    · ext w
      simp only [List.mem_toFinset, List.mem_map, mem_map, Equiv.coe_toEmbedding, ← hset]
    · ext w
      have hmem : ∀ v, v ∈ U ↔ v ∈ l ∨ v ∈ r ∨ v ∈ s := fun v ↦ by
        rw [← hunion]; simp only [mem_union, List.mem_toFinset]; tauto
      simp only [mem_union, List.mem_toFinset, List.mem_map, mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩)
        · exact ⟨v, (hmem v).mpr (Or.inl hv), rfl⟩
        · exact ⟨v, (hmem v).mpr (Or.inr (Or.inl hv)), rfl⟩
        · exact ⟨v, (hmem v).mpr (Or.inr (Or.inr hv)), rfl⟩
      · rintro ⟨v, hv, rfl⟩
        rcases (hmem v).mp hv with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨v, h1, rfl⟩)
        · exact Or.inl (Or.inr ⟨v, h2, rfl⟩)
        · exact Or.inr ⟨v, h3, rfl⟩
    · intro u hu v hv hadj'
      simp only [List.mem_map] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      exact hsep u' hu' v' hv' ((hadj u' v').mp hadj')
    · convert ihl using 1
      ext w
      simp only [mem_union, List.mem_toFinset, List.mem_map, mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact ⟨v, Or.inl hv, rfl⟩
        · exact ⟨v, Or.inr hv, rfl⟩
      · rintro ⟨v, hv | hv, rfl⟩
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩
    · convert ihr using 1
      ext w
      simp only [mem_union, List.mem_toFinset, List.mem_map, mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact ⟨v, Or.inl hv, rfl⟩
        · exact ⟨v, Or.inr hv, rfl⟩
      · rintro ⟨v, hv | hv, rfl⟩
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩

/-- Transport `IsSepHierarchy` along an equivalence `e : V ≃ W`. -/
theorem isSepHierarchy_map [Fintype V] {W : Type} [Fintype W] [DecidableEq W] (e : V ≃ W)
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hadj : ∀ u v, H.Adj (e u) (e v) ↔ G.Adj u v)
    {P : SepParams} {T : SepTree V} (h : IsSepHierarchy G P T) :
    IsSepHierarchy H P (T.map e) := by
  rw [isSepHierarchy_iff] at h ⊢
  have h1 := isSepHierarchyOn_map e hadj h
  convert h1 using 1
  ext w
  simp only [mem_univ, mem_map, Equiv.coe_toEmbedding, true_and, true_iff]
  exact ⟨e.symm w, e.apply_symm_apply w⟩

end Doubling

/-- Canonical equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` (`inl i ↦ i`, `inr i ↦ n + i`). -/
def finDoubleEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr i => ⟨n + i.val, by omega⟩
  invFun j :=
    if h : j.val < n then .inl ⟨j.val, h⟩ else .inr ⟨j.val - n, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr i =>
      have h : ¬ (n + i.val < n) := by omega
      simp [h]
  right_inv j := by
    by_cases h : j.val < n
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]; ext; dsimp only; omega

/-- Counted `RealM` construction of `T.double`, charging one `.step` per tree node. -/
def doubleSepTreeM {R Q V : Type} : SepTree V → RealM R Q (SepTree (V ⊕ V))
  | .leaf vs => do
    let _ ← rStep
    pure (.leaf (vs.map Sum.inl ++ vs.map Sum.inr))
  | .node vs l r s tl tr => do
    let _ ← rStep
    let dl ← doubleSepTreeM tl
    let dr ← doubleSepTreeM tr
    pure (.node (vs.map Sum.inl ++ vs.map Sum.inr)
      (l.map Sum.inl ++ l.map Sum.inr)
      (r.map Sum.inl ++ r.map Sum.inr)
      (s.map Sum.inl ++ s.map Sum.inr) dl dr)

theorem eval_doubleSepTreeM {Q V : Type} (inp : Q → ℝ) (T : SepTree V) :
    (doubleSepTreeM (R := ℝ) (Q := Q) T).eval (RealOp.honest inp) = T.double := by
  induction T with
  | leaf vs => simp [doubleSepTreeM]
  | node vs l r s tl tr ihl ihr =>
    simp [doubleSepTreeM, ihl, ihr]

theorem cost_doubleSepTreeM {Q V : Type} (inp : Q → ℝ) (T : SepTree V) :
    (doubleSepTreeM (R := ℝ) (Q := Q) T).countQueries (RealOp.honest inp) = T.nodeCount := by
  induction T with
  | leaf vs => simp [doubleSepTreeM]
  | node vs l r s tl tr ihl ihr =>
    simp only [doubleSepTreeM, SepTree.nodeCount_node, FreeM.countQueries_bind, cost_rStep,
      FreeM.countQueries_pure, ihl, ihr]
    omega

/-! ### Weighted Adjacency-List Digraphs & Exact Shortest Paths in `EReal` -/

/-- Weighted directed graph on `Fin N` represented by outgoing adjacency lists. -/
structure AdjDigraph (R : Type) (N : ℕ) where
  /-- Outgoing `(target, weight)` adjacency list for each vertex. -/
  outAdj : Vector (List (Fin N × R)) N

namespace AdjDigraph

/-- Empty weighted digraph on `Fin N`. -/
def empty (R : Type) (N : ℕ) : AdjDigraph R N :=
  ⟨Vector.replicate N []⟩

/-- Prepend a single directed edge `(u, v)` of weight `w`. -/
def addEdge {R : Type} {N : ℕ} (g : AdjDigraph R N) (u v : Fin N) (w : R) : AdjDigraph R N :=
  ⟨vset g.outAdj u ((v, w) :: vget g.outAdj u)⟩

/-- Prepend a bidirectional edge `u ↔ v` of weight `w`. -/
def addBiEdge {R : Type} {N : ℕ} (g : AdjDigraph R N) (u v : Fin N) (w : R) : AdjDigraph R N :=
  (g.addEdge u v w).addEdge v u w

/-- Membership of a weighted directed edge `(u, v, w)` in `g`. -/
def HasEdge {R : Type} {N : ℕ} (g : AdjDigraph R N) (u v : Fin N) (w : R) : Prop :=
  (v, w) ∈ vget g.outAdj u

/-- All directed edges of `g` have nonnegative real weight. -/
def NonnegWeights {N : ℕ} (g : AdjDigraph ℝ N) : Prop :=
  ∀ u v w, g.HasEdge u v w → 0 ≤ w

/-- Out-degree of vertex `u` (length of its outgoing adjacency list). -/
def outDeg {R : Type} {N : ℕ} (g : AdjDigraph R N) (u : Fin N) : ℕ :=
  (vget g.outAdj u).length

/-- In-degree of vertex `v` (number of incoming adjacency list entries pointing to `v`). -/
def inDeg {R : Type} {N : ℕ} (g : AdjDigraph R N) (v : Fin N) : ℕ :=
  ∑ u : Fin N, ((vget g.outAdj u).filter (fun e ↦ e.1 == v)).length

theorem hasEdge_addEdge {R : Type} {N : ℕ} (g : AdjDigraph R N) (u v a b : Fin N) (w w' : R) :
    (g.addEdge u v w).HasEdge a b w' ↔ (a = u ∧ b = v ∧ w' = w) ∨ g.HasEdge a b w' := by
  unfold HasEdge addEdge
  by_cases ha : a = u
  · subst ha
    rw [vget_vset_self, List.mem_cons]
    simp [eq_comm]
  · rw [vget_vset_ne _ _ (Ne.symm ha)]
    simp [ha]

theorem outDeg_addEdge_le {R : Type} {N : ℕ} (g : AdjDigraph R N) (u v x : Fin N) (w : R) :
    (g.addEdge u v w).outDeg x = g.outDeg x + if x = u then 1 else 0 := by
  unfold outDeg addEdge
  by_cases hx : x = u
  · subst hx; simp [vget_vset_self]
  · simp [vget_vset_ne _ _ (Ne.symm hx), hx]

theorem inDeg_addEdge {R : Type} {N : ℕ} (g : AdjDigraph R N) (u v x : Fin N) (w : R) :
    (g.addEdge u v w).inDeg x = g.inDeg x + if x = v then 1 else 0 := by
  unfold inDeg addEdge
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hrest : ∑ a ∈ Finset.univ.erase u,
      ((vget (vset g.outAdj u ((v, w) :: vget g.outAdj u)) a).filter (fun e ↦ e.1 == x)).length =
      ∑ a ∈ Finset.univ.erase u, ((vget g.outAdj a).filter (fun e ↦ e.1 == x)).length := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [vget_vset_ne _ _ (Ne.symm (Finset.mem_erase.mp ha).1)]
  rw [hrest, vget_vset_self, List.filter_cons]
  by_cases hx : x = v
  · subst hx; simp; omega
  · have hbeq : (v == x) = false := beq_false_of_ne (Ne.symm hx)
    simp [hbeq, hx]

@[simp] theorem hasEdge_empty {R : Type} {N : ℕ} (a b : Fin N) (w : R) :
    ¬ (AdjDigraph.empty R N).HasEdge a b w := by
  simp [AdjDigraph.empty, HasEdge, vget_replicate]

@[simp] theorem outDeg_empty {R : Type} {N : ℕ} (x : Fin N) :
    (AdjDigraph.empty R N).outDeg x = 0 := by
  simp [AdjDigraph.empty, outDeg, vget_replicate]

@[simp] theorem inDeg_empty {R : Type} {N : ℕ} (x : Fin N) :
    (AdjDigraph.empty R N).inDeg x = 0 := by
  simp [AdjDigraph.empty, inDeg, vget_replicate]

theorem hasEdge_addBiEdge {R : Type} {N : ℕ} (g : AdjDigraph R N) (u v a b : Fin N) (w w' : R) :
    (g.addBiEdge u v w).HasEdge a b w' ↔
      (a = v ∧ b = u ∧ w' = w) ∨ (a = u ∧ b = v ∧ w' = w) ∨ g.HasEdge a b w' := by
  unfold addBiEdge
  rw [hasEdge_addEdge, hasEdge_addEdge]

theorem outDeg_addBiEdge {R : Type} {N : ℕ} (g : AdjDigraph R N) (u v x : Fin N) (w : R) :
    (g.addBiEdge u v w).outDeg x =
      g.outDeg x + (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  unfold addBiEdge
  rw [outDeg_addEdge_le, outDeg_addEdge_le]

theorem inDeg_addBiEdge {R : Type} {N : ℕ} (g : AdjDigraph R N) (u v x : Fin N) (w : R) :
    (g.addBiEdge u v w).inDeg x =
      g.inDeg x + (if x = v then 1 else 0) + (if x = u then 1 else 0) := by
  unfold addBiEdge
  rw [inDeg_addEdge, inDeg_addEdge]

theorem outAdj_addEdge_ne {R : Type} {N : ℕ} (g : AdjDigraph R N) {u v x : Fin N} (w : R)
    (hx : x ≠ u) : vget (g.addEdge u v w).outAdj x = vget g.outAdj x := by
  unfold addEdge
  exact vget_vset_ne _ _ hx.symm

theorem addBiEdge_eq {R : Type} {N : ℕ} (g : AdjDigraph R N) (u v : Fin N) (w : R) :
    g.addBiEdge u v w = (g.addEdge u v w).addEdge v u w := by rfl

theorem hasEdge_iff {R : Type} {N : ℕ} (g : AdjDigraph R N) (u v : Fin N) (w : R) :
    g.HasEdge u v w ↔ (v, w) ∈ vget g.outAdj u := by rfl

theorem nonnegWeights_iff {N : ℕ} (g : AdjDigraph ℝ N) :
    g.NonnegWeights ↔ ∀ u v w, g.HasEdge u v w → 0 ≤ w := by rfl

theorem outDeg_eq {R : Type} {N : ℕ} (g : AdjDigraph R N) (u : Fin N) :
    g.outDeg u = (vget g.outAdj u).length := by rfl

theorem inDeg_eq {R : Type} {N : ℕ} (g : AdjDigraph R N) (v : Fin N) :
    g.inDeg v = ∑ u : Fin N, ((vget g.outAdj u).filter (fun e ↦ e.1 == v)).length := by rfl

end AdjDigraph

/-- Directed walk in a weighted adjacency-list digraph `g`. -/
inductive DWalk {N : ℕ} (g : AdjDigraph ℝ N) : Fin N → Fin N → Type where
  | nil {u : Fin N} : DWalk g u u
  | cons {u v t : Fin N} {w : ℝ} (he : g.HasEdge u v w) (rest : DWalk g v t) : DWalk g u t

namespace DWalk

variable {N : ℕ} {g : AdjDigraph ℝ N}

/-- Total weight of a directed walk. -/
def weight : {u v : Fin N} → DWalk g u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons (w := w) _ rest => w + rest.weight

@[simp] theorem weight_nil {u : Fin N} : (DWalk.nil (g := g) (u := u)).weight = 0 := by rfl

@[simp] theorem weight_cons {u v t : Fin N} {w : ℝ} (he : g.HasEdge u v w) (rest : DWalk g v t) :
    (DWalk.cons he rest).weight = w + rest.weight := by rfl

/-- Number of edges in a directed walk. -/
def length : {u v : Fin N} → DWalk g u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ rest => rest.length + 1

@[simp] theorem length_nil {u : Fin N} : (DWalk.nil (g := g) (u := u)).length = 0 := by rfl

@[simp] theorem length_cons {u v t : Fin N} {w : ℝ} (he : g.HasEdge u v w) (rest : DWalk g v t) :
    (DWalk.cons he rest).length = rest.length + 1 := by rfl

/-- Concatenation of two directed walks. -/
def append : {u v t : Fin N} → DWalk g u v → DWalk g v t → DWalk g u t
  | _, _, _, .nil, q => q
  | _, _, _, .cons he rest, q => .cons he (rest.append q)

/-- List of vertices visited by a directed walk (length `p.length + 1`). -/
def vertices : {u v : Fin N} → DWalk g u v → List (Fin N)
  | u, _, .nil => [u]
  | u, _, .cons _ rest => u :: rest.vertices

@[simp] theorem vertices_nil {u : Fin N} : (DWalk.nil (g := g) (u := u)).vertices = [u] := by rfl

@[simp] theorem vertices_cons {u v t : Fin N} {w : ℝ} (he : g.HasEdge u v w)
    (rest : DWalk g v t) : (DWalk.cons he rest).vertices = u :: rest.vertices := by rfl

theorem weight_append {u v t : Fin N} (p : DWalk g u v) (q : DWalk g v t) :
    (p.append q).weight = p.weight + q.weight := by
  induction p with
  | nil => simp [append, weight]
  | cons he rest ih => simp [append, weight, ih, add_assoc]

theorem length_append {u v t : Fin N} (p : DWalk g u v) (q : DWalk g v t) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append, length]
  | cons he rest ih => simp [append, length, ih]; omega

theorem vertices_length {u v : Fin N} (p : DWalk g u v) : p.vertices.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ rest ih => simp [vertices, length, ih]

theorem weight_nonneg (hg : g.NonnegWeights) {u v : Fin N} (p : DWalk g u v) : 0 ≤ p.weight := by
  induction p with
  | nil => exact le_rfl
  | cons he _ ih => exact add_nonneg (hg _ _ _ he) ih

/-- Split a walk at any vertex `x` occurring in `p.vertices` into prefix and suffix walks. -/
noncomputable def splitAt : {u v : Fin N} → (p : DWalk g u v) → {x : Fin N} → x ∈ p.vertices →
    Σ' (p1 : DWalk g u x) (p2 : DWalk g x v),
      p1.weight + p2.weight = p.weight ∧ p1.length + p2.length = p.length
  | _, _, .nil, x, hx => by
    simp only [vertices, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, .nil, by simp [weight], by simp [length]⟩
  | _, _, .cons (u := a) (v := b) (t := t) (w := w) he rest, x, hx =>
    if hxa : x = a then
      by
        subst hxa
        exact ⟨.nil, .cons he rest, by simp [weight], by simp [length]⟩
    else
      let hxr : x ∈ rest.vertices := (List.mem_cons.mp hx).resolve_left hxa
      let ⟨p1, p2, hw, hl⟩ := rest.splitAt hxr
      ⟨.cons he p1, p2, by simp [weight, ← hw, add_assoc], by simp [length]; omega⟩

/-- Every walk in a nonnegative-weight digraph can be shortcut to a simple walk of length `< N`
with no greater weight. -/
theorem exists_simple_le (hg : g.NonnegWeights) {u v : Fin N} (p : DWalk g u v) :
    ∃ q : DWalk g u v, q.vertices.Nodup ∧ q.length < N ∧ q.weight ≤ p.weight := by
  suffices h : ∀ k (u v : Fin N) (p : DWalk g u v), p.length = k →
      ∃ q : DWalk g u v, q.vertices.Nodup ∧ q.length ≤ p.length ∧ q.weight ≤ p.weight by
    obtain ⟨q, hnd, _, hw⟩ := h p.length u v p rfl
    have hcard : q.vertices.length ≤ N := by
      have := hnd.length_le_card
      simpa [Fintype.card_fin] using this
    rw [q.vertices_length] at hcard
    exact ⟨q, hnd, by omega, hw⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v p hlen
    cases p with
    | nil => exact ⟨.nil, List.nodup_singleton _, le_rfl, le_rfl⟩
    | @cons _ b _ w he rest =>
      have hlt : rest.length < k := by simp [length] at hlen; omega
      obtain ⟨q, hnd, hqlen, hqw⟩ := ih rest.length hlt b v rest rfl
      by_cases haq : u ∈ q.vertices
      · obtain ⟨p1, p2, hw, hl⟩ := q.splitAt haq
        have hlt2 : p2.length < k := by omega
        obtain ⟨q', hnd', hq'len, hq'w⟩ := ih p2.length hlt2 u v p2 rfl
        have hp1_nn : 0 ≤ p1.weight := p1.weight_nonneg hg
        have hw_nn : 0 ≤ w := hg _ _ _ he
        refine ⟨q', hnd', by simp [length]; omega, ?_⟩
        simp only [weight]
        linarith
      · exact ⟨.cons he q, List.nodup_cons.mpr ⟨haq, hnd⟩, by simp [length]; omega,
          by simp only [weight]; linarith⟩

end DWalk

/-- Exact multi-source shortest-path distance in `EReal` from `sources` to `v` in `g`. -/
noncomputable def digraphDist {N : ℕ} (g : AdjDigraph ℝ N) (sources : Fin N → Prop)
    (v : Fin N) : EReal :=
  sInf { d : EReal | ∃ (u : Fin N) (p : DWalk g u v), sources u ∧ d = (p.weight : EReal) }

theorem digraphDist_le_weight {N : ℕ} {g : AdjDigraph ℝ N} {sources : Fin N → Prop}
    {u v : Fin N} (hu : sources u) (p : DWalk g u v) :
    digraphDist g sources v ≤ (p.weight : EReal) :=
  sInf_le ⟨u, p, hu, rfl⟩

theorem le_digraphDist {N : ℕ} {g : AdjDigraph ℝ N} {sources : Fin N → Prop} {v : Fin N}
    {d : EReal} (h : ∀ (u : Fin N) (p : DWalk g u v), sources u → d ≤ (p.weight : EReal)) :
    d ≤ digraphDist g sources v := by
  apply le_sInf
  rintro _ ⟨u, p, hu, rfl⟩
  exact h u p hu

theorem digraphDist_nonneg {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    (sources : Fin N → Prop) (v : Fin N) :
    0 ≤ digraphDist g sources v := by
  apply le_sInf
  rintro d ⟨u, p, _, rfl⟩
  exact_mod_cast p.weight_nonneg hg

theorem digraphDist_source_eq_zero {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {sources : Fin N → Prop} {u : Fin N} (hu : sources u) :
    digraphDist g sources u = 0 := by
  apply le_antisymm
  · exact digraphDist_le_weight hu DWalk.nil
  · exact digraphDist_nonneg hg sources u

theorem digraphDist_le_add {N : ℕ} {g : AdjDigraph ℝ N} {sources : Fin N → Prop}
    {u v : Fin N} {w : ℝ} (he : g.HasEdge u v w) :
    digraphDist g sources v ≤ digraphDist g sources u + (w : EReal) := by
  by_cases htop : digraphDist g sources u = ⊤
  · rw [htop, EReal.top_add_coe]; exact le_top
  · have hbound : ∀ d ∈ { d : EReal |
        ∃ (s : Fin N) (p : DWalk g s u), sources s ∧ d = (p.weight : EReal) },
        digraphDist g sources v ≤ d + (w : EReal) := by
      rintro d ⟨s, p, hs, rfl⟩
      let hwalk : DWalk g s v := p.append (.cons he .nil)
      have hw : hwalk.weight = p.weight + w := by
        simp [hwalk, DWalk.weight_append, DWalk.weight]
      have hle := digraphDist_le_weight hs hwalk
      rw [hw, EReal.coe_add] at hle
      exact hle
    have hle' : ∀ d ∈ { d : EReal |
        ∃ (s : Fin N) (p : DWalk g s u), sources s ∧ d = (p.weight : EReal) },
        digraphDist g sources v - (w : EReal) ≤ d := by
      intro d hd
      have h1 := hbound d hd
      exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot w))
        (.inl (EReal.coe_ne_top w))).mpr h1
    have hinf := le_sInf hle'
    exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot w))
      (.inl (EReal.coe_ne_top w))).mp hinf

private theorem finite_walk_weights_le {N : ℕ} (g : AdjDigraph ℝ N) (sources : Fin N → Prop) :
    ∀ k (v : Fin N),
      ({ r : ℝ | ∃ (u : Fin N) (p : DWalk g u v),
          sources u ∧ p.length ≤ k ∧ p.weight = r } : Set ℝ).Finite := by
  intro k
  induction k with
  | zero =>
    intro v
    apply (Set.finite_singleton (0 : ℝ)).subset
    rintro r ⟨u, p, _, hlen, rfl⟩
    cases p with
    | nil => simp [DWalk.weight]
    | cons _ _ => simp [DWalk.length] at hlen
  | succ k ih =>
    intro v
    have hsub : { r : ℝ | ∃ (u : Fin N) (p : DWalk g u v),
          sources u ∧ p.length ≤ k + 1 ∧ p.weight = r } ⊆
        { r : ℝ | ∃ (u : Fin N) (p : DWalk g u v), sources u ∧ p.length ≤ k ∧ p.weight = r } ∪
        ⋃ x : Fin N, ⋃ e ∈ (vget g.outAdj x).toFinset,
          (fun r' ↦ r' + e.2) ''
            { r' : ℝ | ∃ (u : Fin N) (p : DWalk g u x),
                sources u ∧ p.length ≤ k ∧ p.weight = r' } := by
      rintro r ⟨u, p, hu, hlen, rfl⟩
      by_cases h0 : p.length ≤ k
      · exact Or.inl ⟨u, p, hu, h0, rfl⟩
      · right
        have hlast : ∀ {a b : Fin N} (q : DWalk g a b), 0 < q.length →
            ∃ (x : Fin N) (w : ℝ) (q' : DWalk g a x),
              g.HasEdge x b w ∧ q'.length + 1 = q.length ∧ q.weight = q'.weight + w := by
          intro a b q hpos
          induction q with
          | nil => simp [DWalk.length] at hpos
          | @cons a1 a2 t w1 he1 rest ihr =>
            cases rest with
            | nil =>
              exact ⟨a1, w1, .nil, he1, by simp [DWalk.length], by simp [DWalk.weight]⟩
            | @cons b1 b2 t2 w2 he2 rest2 =>
              obtain ⟨x, wx, q', hex, hqlen, hqw⟩ := ihr (by simp [DWalk.length])
              refine ⟨x, wx, .cons he1 q', hex, ?_, ?_⟩
              · simp only [DWalk.length] at hqlen ⊢; omega
              · simp only [DWalk.weight] at hqw ⊢; linarith
        obtain ⟨x, wx, q', hex, hqlen, hqw⟩ := hlast p (by omega)
        refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨(v, wx), Set.mem_iUnion.mpr
          ⟨List.mem_toFinset.mpr hex, ⟨q'.weight, ⟨u, q', hu, by omega, rfl⟩, hqw.symm⟩⟩⟩⟩
    refine Set.Finite.subset ?_ hsub
    refine (ih v).union (Set.finite_iUnion fun x ↦ ?_)
    exact (vget g.outAdj x).toFinset.finite_toSet.biUnion fun e _ ↦ (ih x).image _

/-- Reachability characterization: `digraphDist g sources v = ⊤` iff no walk from `sources`
reaches `v`. -/
theorem digraphDist_eq_top_iff {N : ℕ} {g : AdjDigraph ℝ N} {sources : Fin N → Prop}
    {v : Fin N} :
    digraphDist g sources v = ⊤ ↔ ∀ u, sources u → IsEmpty (DWalk g u v) := by
  unfold digraphDist
  rw [sInf_eq_top]
  constructor
  · intro h u hu
    refine ⟨fun p ↦ ?_⟩
    exact EReal.coe_ne_top p.weight (h (p.weight : EReal) ⟨u, p, hu, rfl⟩)
  · rintro h d ⟨u, p, hu, rfl⟩
    exact False.elim ((h u hu).false p)

/-- Whenever `v` is reachable from `sources` in a nonnegative-weight digraph, the infimum
`digraphDist g sources v` is attained by a simple directed walk of length `< N`. -/
theorem exists_shortest_dwalk {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    {sources : Fin N → Prop} {v : Fin N} (hreach : digraphDist g sources v ≠ ⊤) :
    ∃ (u : Fin N) (p : DWalk g u v),
      sources u ∧ p.vertices.Nodup ∧ p.length < N ∧
        (p.weight : EReal) = digraphDist g sources v := by
  classical
  have hne_raw : ∃ (u : Fin N) (p : DWalk g u v), sources u := by
    by_contra hno
    apply hreach
    rw [digraphDist_eq_top_iff]
    intro u hu
    exact ⟨fun p ↦ hno ⟨u, p, hu⟩⟩
  let S : Set ℝ := { r : ℝ | ∃ (u : Fin N) (p : DWalk g u v),
      sources u ∧ p.vertices.Nodup ∧ p.length ≤ N ∧ p.weight = r }
  have hS_fin : S.Finite := by
    apply (finite_walk_weights_le g sources N v).subset
    rintro r ⟨u, p, hu, _, hlen, hr⟩
    exact ⟨u, p, hu, hlen, hr⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨u, p, hu⟩ := hne_raw
    obtain ⟨q, hnd, hlt, _⟩ := p.exists_simple_le hg
    exact ⟨q.weight, u, q, hu, hnd, hlt.le, rfl⟩
  obtain ⟨r0, hr0_mem, hr0_min⟩ := hS_fin.toFinset.exists_min_image id (by simpa using hS_ne)
  rw [Set.Finite.mem_toFinset] at hr0_mem
  obtain ⟨u, p, hu, hnd, _, rfl⟩ := hr0_mem
  have hplen : p.length < N := by
    have hcard := hnd.length_le_card
    simp only [Fintype.card_fin] at hcard
    rw [p.vertices_length] at hcard
    omega
  refine ⟨u, p, hu, hnd, hplen, le_antisymm ?_ (digraphDist_le_weight hu p)⟩
  apply le_sInf
  rintro d ⟨u', p', hu', rfl⟩
  obtain ⟨q', hnd', hq'lt, hq'w⟩ := p'.exists_simple_le hg
  have hmem' : q'.weight ∈ hS_fin.toFinset :=
    hS_fin.mem_toFinset.mpr ⟨u', q', hu', hnd', hq'lt.le, rfl⟩
  have hle : p.weight ≤ q'.weight := hr0_min q'.weight hmem'
  exact_mod_cast hle.trans hq'w

/-! ### Separator-Tree-Aligned Degree-`≤ 3` Clone Graph -/

/-- Number of clone vertices assigned to a separator tree `T`: one separator clone per `v ∈ s`
at internal nodes, plus one hub and `|vs|` ports per vertex at each leaf. -/
def SepTree.cloneCount {V : Type} : SepTree V → ℕ
  | .leaf vs => vs.length + vs.length * vs.length
  | .node _ _ _ s tl tr => s.length + tl.cloneCount + tr.cloneCount

@[simp] theorem SepTree.cloneCount_leaf {V : Type} (vs : List V) :
    (SepTree.leaf vs).cloneCount = vs.length + vs.length * vs.length := by rfl

@[simp] theorem SepTree.cloneCount_node {V : Type} (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).cloneCount = s.length + tl.cloneCount + tr.cloneCount := by rfl

theorem SepTree.cloneCount_eq {V : Type} (T : SepTree V) :
    T.cloneCount = T.sepSum + T.leafVertSum + T.leafPairSum := by
  induction T with
  | leaf vs => simp [cloneCount]
  | node _ _ _ s tl tr ihl ihr =>
    simp only [cloneCount, sepSum_node, leafVertSum_node, leafPairSum_node, ihl, ihr]
    omega

/-- Constant `cloneConst(P)` bounding `T.cloneCount ≤ cloneConst(P) * |V|`. -/
noncomputable def SepParams.cloneConst (P : SepParams) : ℝ :=
  P.linConst 0 P.α 0 + (1 + (P.p₀ : ℝ)) * P.linConst 1 0 0

theorem SepParams.cloneConst_nonneg (P : SepParams) : 0 ≤ P.cloneConst := by
  unfold SepParams.cloneConst
  have h1 := P.linConst_nonneg le_rfl P.hα.le le_rfl
  have h2 := P.linConst_nonneg (by norm_num : (0 : ℝ) ≤ 1) le_rfl le_rfl
  positivity

theorem cloneCount_le {V : Type} [DecidableEq V] {G : SimpleGraph V} {P : SepParams}
    {U : Finset V} {T : SepTree V} (h : IsSepHierarchyOn G P U T) :
    (T.cloneCount : ℝ) ≤ P.cloneConst * (T.size : ℝ) := by
  rw [T.cloneCount_eq]
  have h1 := sepTree_sepSum_le h
  have h2 := sepTree_leafVertSum_le h
  have h3 := sepTree_leafPairSum_le h
  unfold SepParams.cloneConst
  push_cast
  linarith

/-- State threaded through post-order clone-graph construction. -/
structure CloneBuildState (R : Type) (n N : ℕ) where
  /-- Accumulated clone digraph. -/
  graph : AdjDigraph R N
  /-- Most recently visited clone index for each original vertex. -/
  lastClone : Vector (Option (Fin N)) n
  /-- Mapping from each clone vertex back to its original vertex. -/
  origVert : Vector (Fin n) N

section CloneBuildOps

variable {R Q : Type}

/-- Single hub initialization step inside `buildCloneLeafM`. -/
def leafHubStepM {n N : ℕ} (vs : List (Fin n)) (off : ℕ)
    (hbound : off + (vs.length + vs.length * vs.length) ≤ N)
    (i : Fin vs.length) (st : CloneBuildState R n N) : RealM R Q (CloneBuildState R n N) :=
  let v := vs[i.val]'i.isLt
  let hub : Fin N := ⟨off + i.val, by omega⟩
  pure { st with
    lastClone := vset st.lastClone v (some hub)
    origVert := vset st.origVert hub v }

private theorem leafPortLt {k i j : ℕ} (hi : i < k) (hj : j < k) : i * k + j < k * k := by
  have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
  have h2 : (i + 1) * k = i * k + k := by ring
  omega

/-- Single port-and-edge attachment step inside `buildCloneLeafM`. -/
def leafPortStepM {n N : ℕ} (wM : Fin n → Fin n → RealM R Q (Option R)) (z0 : R)
    (vs : List (Fin n)) (off : ℕ) (hbound : off + (vs.length + vs.length * vs.length) ≤ N)
    (i j : Fin vs.length) (stB : CloneBuildState R n N) : RealM R Q (CloneBuildState R n N) :=
  let u := vs[i.val]'i.isLt
  let v := vs[j.val]'j.isLt
  let hub : Fin N := ⟨off + i.val, by omega⟩
  let portIJ : Fin N := ⟨off + vs.length + i.val * vs.length + j.val, by
    have := leafPortLt i.isLt j.isLt; omega⟩
  let prev : Fin N :=
    if j.val = 0 then hub
    else ⟨off + vs.length + i.val * vs.length + (j.val - 1), by
      have := leafPortLt i.isLt j.isLt; omega⟩
  let g1 := stB.graph.addBiEdge prev portIJ z0
  let ov1 := vset stB.origVert portIJ u
  if i = j then
    pure { stB with graph := g1, origVert := ov1 }
  else
    let portJI : Fin N := ⟨off + vs.length + j.val * vs.length + i.val, by
      have := leafPortLt j.isLt i.isLt; omega⟩
    wM u v >>= fun ow ↦
      match ow with
      | some w_uv => pure { stB with graph := g1.addEdge portIJ portJI w_uv, origVert := ov1 }
      | none => pure { stB with graph := g1, origVert := ov1 }

/-- Build the hub-and-port clone gadget for a leaf vertex list `vs` at offset `off` inside
`Fin N` (using `wM` to query edge weights). -/
def buildCloneLeafM {n N : ℕ} (wM : Fin n → Fin n → RealM R Q (Option R))
    (z0 : R) (vs : List (Fin n)) (off : ℕ) (hbound : off + (vs.length + vs.length * vs.length) ≤ N)
    (st0 : CloneBuildState R n N) : RealM R Q (CloneBuildState R n N) := do
  let st1 ← forFinM vs.length st0 (leafHubStepM vs off hbound)
  forFinM vs.length st1 fun i stA ↦
    forFinM vs.length stA (leafPortStepM wM z0 vs off hbound i)

/-- Helper step for saving `lastClone` entries of separator vertices `s`. -/
def readSepTargetsM {n N : ℕ} (s : List (Fin n)) (last : Vector (Option (Fin N)) n) :
    RealM R Q (Vector (Option (Fin N)) s.length) :=
  forFinM s.length (Vector.replicate s.length none) fun k acc ↦
    pure (vset acc k (vget last (s[k.val]'k.isLt)))

/-- Single separator-clone attachment step inside `buildCloneAuxM`. -/
def sepLinkStepM {n N : ℕ} (z0 : R) (s : List (Fin n)) (off : ℕ) (hbound : off + s.length ≤ N)
    (leftTargets : Vector (Option (Fin N)) s.length)
    (k : Fin s.length) (stB : CloneBuildState R n N) : RealM R Q (CloneBuildState R n N) :=
  let v := s[k.val]'k.isLt
  let cid : Fin N := ⟨off + k.val, by omega⟩
  let g1 := match vget leftTargets k with
    | some lc => stB.graph.addBiEdge cid lc z0
    | none => stB.graph
  let g2 := match vget stB.lastClone v with
    | some rc => g1.addBiEdge cid rc z0
    | none => g1
  pure {
    graph := g2
    lastClone := vset stB.lastClone v (some cid)
    origVert := vset stB.origVert cid v }

/-- Post-order `RealM` clone-graph builder over a subtree `T'` occupying
`[off, off + T'.cloneCount)`. -/
def buildCloneAuxM {n N : ℕ} (wM : Fin n → Fin n → RealM R Q (Option R))
    (z0 : R) : (T' : SepTree (Fin n)) → (off : ℕ) → off + T'.cloneCount ≤ N →
    CloneBuildState R n N → RealM R Q (CloneBuildState R n N)
  | .leaf vs, off, hbound, st =>
    buildCloneLeafM wM z0 vs off hbound st
  | .node _ _ _ s tl tr, off, hbound, st => do
    let _ ← rStep
    let lOff := off + s.length
    let rOff := off + s.length + tl.cloneCount
    let st1 ← buildCloneAuxM wM z0 tl lOff (by simp [SepTree.cloneCount] at hbound; omega) st
    let leftTargets ← readSepTargetsM s st1.lastClone
    let st2 ← buildCloneAuxM wM z0 tr rOff (by simp [SepTree.cloneCount] at hbound; omega) st1
    forFinM s.length st2
      (sepLinkStepM z0 s off (by simp [SepTree.cloneCount] at hbound; omega) leftTargets)

/-- Build the complete separator-aligned degree-`≤ 3` clone graph on `N = T.cloneCount` vertices
in `O(n)` Real-RAM operations. -/
def buildCloneGraphM {n : ℕ} (hn : 0 < n) (wM : Fin n → Fin n → RealM R Q (Option R))
    (T : SepTree (Fin n)) : RealM R Q (CloneBuildState R n T.cloneCount) := do
  let z0 ← rOfNat 0
  let st0 : CloneBuildState R n T.cloneCount :=
    { graph := AdjDigraph.empty R T.cloneCount
      lastClone := Vector.replicate n none
      origVert := Vector.replicate T.cloneCount ⟨0, hn⟩ }
  buildCloneAuxM wM z0 T 0 (by omega) st0

end CloneBuildOps

/-! ### Cost Bounds for `buildCloneGraphM` -/

section CloneBuildCost

variable {Q : Type} (inp : Q → ℝ)

private theorem countQueries_readSepTargetsM {n N : ℕ} (s : List (Fin n))
    (last : Vector (Option (Fin N)) n) :
    (readSepTargetsM (R := ℝ) (Q := Q) s last).countQueries (RealOp.honest inp) ≤ s.length := by
  unfold readSepTargetsM
  have h := cost_forFinM_le (Q := Q) inp (n := s.length) (init := Vector.replicate s.length none)
    (f := fun k acc ↦ pure (vset acc k (vget last (s[k.val]'k.isLt)))) (B := 0)
    (fun _ _ ↦ by simp)
  simpa using h

private theorem countQueries_buildCloneLeafM {n N B : ℕ}
    (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (hwB : ∀ u v, (wM u v).countQueries (RealOp.honest inp) ≤ B)
    (z0 : ℝ) (vs : List (Fin n)) (off : ℕ)
    (hbound : off + (vs.length + vs.length * vs.length) ≤ N)
    (st0 : CloneBuildState ℝ n N) :
    (buildCloneLeafM wM z0 vs off hbound st0).countQueries (RealOp.honest inp) ≤
      vs.length + vs.length + (B + 1) * (vs.length * vs.length) := by
  classical
  unfold buildCloneLeafM
  rw [FreeM.countQueries_bind]
  have h1 := cost_forFinM_le (Q := Q) inp (n := vs.length) (init := st0)
    (f := leafHubStepM vs off hbound) (B := 0) (fun _ _ ↦ by simp [leafHubStepM])
  have h2 := cost_forFinM_le (Q := Q) inp (n := vs.length)
    (init := (forFinM vs.length st0 (leafHubStepM vs off hbound)).eval (RealOp.honest inp))
    (f := fun i stA ↦ forFinM vs.length stA (leafPortStepM wM z0 vs off hbound i))
    (B := vs.length * (B + 1)) (fun i stA ↦ by
      apply cost_forFinM_le (Q := Q) inp (B := B)
      intro j stB
      unfold leafPortStepM
      dsimp only
      by_cases hij : i = j
      · rw [ite_eq_left hij]; simp
      · rw [ite_eq_right hij, FreeM.countQueries_bind]
        have hq := hwB (vs[i.val]'i.isLt) (vs[j.val]'j.isLt)
        cases (wM (vs[i.val]'i.isLt) (vs[j.val]'j.isLt)).eval (RealOp.honest inp) with
        | none => simp only [FreeM.countQueries_pure]; omega
        | some _ => simp only [FreeM.countQueries_pure]; omega)
  have hr : vs.length * (vs.length * (B + 1) + 1) =
      vs.length + (B + 1) * (vs.length * vs.length) := by ring
  omega

private theorem countQueries_buildCloneAuxM {n N B : ℕ}
    (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (hwB : ∀ u v, (wM u v).countQueries (RealOp.honest inp) ≤ B)
    (z0 : ℝ) (T' : SepTree (Fin n)) (off : ℕ) (hbound : off + T'.cloneCount ≤ N)
    (st0 : CloneBuildState ℝ n N) :
    (buildCloneAuxM wM z0 T' off hbound st0).countQueries (RealOp.honest inp) ≤
      T'.nodeCount + 2 * T'.sepSum + 2 * T'.leafVertSum + (B + 1) * T'.leafPairSum := by
  induction T' generalizing off st0 with
  | leaf vs =>
    simp only [buildCloneAuxM, SepTree.nodeCount_leaf, SepTree.sepSum_leaf,
      SepTree.leafVertSum_leaf, SepTree.leafPairSum_leaf]
    have h := countQueries_buildCloneLeafM inp wM hwB z0 vs off hbound st0
    omega
  | node vs l r s tl tr ihl ihr =>
    dsimp only [buildCloneAuxM]
    rw [FreeM.countQueries_bind, cost_rStep, FreeM.countQueries_bind, FreeM.countQueries_bind,
      FreeM.countQueries_bind]
    have hL := ihl (off + s.length) (by simp [SepTree.cloneCount] at hbound; omega) st0
    set st1 := (buildCloneAuxM wM z0 tl (off + s.length)
      (by simp [SepTree.cloneCount] at hbound; omega) st0).eval (RealOp.honest inp)
    have hRead := countQueries_readSepTargetsM (Q := Q) inp s st1.lastClone
    set leftTargets := (readSepTargetsM (R := ℝ) (Q := Q) s st1.lastClone).eval (RealOp.honest inp)
    have hR := ihr (off + s.length + tl.cloneCount)
      (by simp [SepTree.cloneCount] at hbound; omega) st1
    set st2 := (buildCloneAuxM wM z0 tr (off + s.length + tl.cloneCount)
      (by simp [SepTree.cloneCount] at hbound; omega) st1).eval (RealOp.honest inp)
    have hLoop := cost_forFinM_le (Q := Q) inp (n := s.length) (init := st2)
      (f := sepLinkStepM z0 s off (by simp [SepTree.cloneCount] at hbound; omega) leftTargets)
      (B := 0) (fun _ _ ↦ by simp [sepLinkStepM])
    simp only [SepTree.nodeCount_node, SepTree.sepSum_node, SepTree.leafVertSum_node,
      SepTree.leafPairSum_node, Nat.mul_add]
    omega

/-- `buildCloneGraphM` runs in `O(n)` Real-RAM operations for any separator hierarchy `T`. -/
theorem buildCloneGraphM_cost {n B : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} {P : SepParams} {T : SepTree (Fin n)}
    (hT : IsSepHierarchy G P T)
    (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (hwB : ∀ u v, (wM u v).countQueries (RealOp.honest inp) ≤ B) :
    ((buildCloneGraphM hn wM T).countQueries (RealOp.honest inp) : ℝ) ≤
      (P.linConst 1 0 1 + 2 * P.linConst 0 P.α 0 +
        (2 + ((B : ℝ) + 1) * (P.p₀ : ℝ)) * P.linConst 1 0 0 + 2) * (n : ℝ) := by
  have hT' : IsSepHierarchyOn G P Finset.univ T := (isSepHierarchy_iff).mp hT
  have hle : ((buildCloneGraphM hn wM T).countQueries (RealOp.honest inp) : ℝ) ≤
      1 + (T.nodeCount : ℝ) + 2 * (T.sepSum : ℝ) + 2 * (T.leafVertSum : ℝ) +
        ((B : ℝ) + 1) * (T.leafPairSum : ℝ) := by
    unfold buildCloneGraphM
    rw [FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_zero]
    have haux := countQueries_buildCloneAuxM inp wM hwB 0 T 0 (by omega)
      { graph := AdjDigraph.empty ℝ T.cloneCount
        lastClone := Vector.replicate n none
        origVert := Vector.replicate T.cloneCount ⟨0, hn⟩ }
    have hnat : 1 + (buildCloneAuxM wM 0 T 0 (by omega)
        { graph := AdjDigraph.empty ℝ T.cloneCount
          lastClone := Vector.replicate n none
          origVert := Vector.replicate T.cloneCount ⟨0, hn⟩ }).countQueries (RealOp.honest inp) ≤
        1 + T.nodeCount + 2 * T.sepSum + 2 * T.leafVertSum + (B + 1) * T.leafPairSum := by omega
    exact_mod_cast hnat
  have hsz : T.size = n := by rw [hT'.size_eq_card, Finset.card_univ, Fintype.card_fin]
  have h1 := sepTree_nodeCount_le hT'
  have h2 := sepTree_sepSum_le hT'
  have h3 := sepTree_leafVertSum_le hT'
  have h4 := sepTree_leafPairSum_le hT'
  rw [hsz] at h1 h2 h3 h4
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hB1 : (0 : ℝ) ≤ (B : ℝ) + 1 := by positivity
  have h4' : ((B : ℝ) + 1) * (T.leafPairSum : ℝ) ≤
      ((B : ℝ) + 1) * ((P.p₀ : ℝ) * P.linConst 1 0 0 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left h4 hB1
  linarith

theorem eval_leafHubStepM {n N : ℕ} (vs : List (Fin n)) (off : ℕ)
    (hbound : off + (vs.length + vs.length * vs.length) ≤ N)
    (i : Fin vs.length) (st : CloneBuildState ℝ n N) :
    (leafHubStepM (Q := Q) vs off hbound i st).eval (RealOp.honest inp) =
      { st with
        lastClone := vset st.lastClone (vs[i.val]'i.isLt) (some ⟨off + i.val, by omega⟩)
        origVert := vset st.origVert ⟨off + i.val, by omega⟩ (vs[i.val]'i.isLt) } := by
  simp [leafHubStepM]

theorem eval_leafPortStepM {n N : ℕ} (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ)) (z0 : ℝ)
    (vs : List (Fin n)) (off : ℕ) (hbound : off + (vs.length + vs.length * vs.length) ≤ N)
    (i j : Fin vs.length) (stB : CloneBuildState ℝ n N) :
    (leafPortStepM wM z0 vs off hbound i j stB).eval (RealOp.honest inp) =
      let u := vs[i.val]'i.isLt
      let v := vs[j.val]'j.isLt
      let hub : Fin N := ⟨off + i.val, by omega⟩
      let portIJ : Fin N := ⟨off + vs.length + i.val * vs.length + j.val, by
        have := leafPortLt i.isLt j.isLt; omega⟩
      let prev : Fin N :=
        if j.val = 0 then hub
        else ⟨off + vs.length + i.val * vs.length + (j.val - 1), by
          have := leafPortLt i.isLt j.isLt; omega⟩
      let g1 := stB.graph.addBiEdge prev portIJ z0
      let ov1 := vset stB.origVert portIJ u
      if i = j then
        { stB with graph := g1, origVert := ov1 }
      else
        let portJI : Fin N := ⟨off + vs.length + j.val * vs.length + i.val, by
          have := leafPortLt j.isLt i.isLt; omega⟩
        match (wM u v).eval (RealOp.honest inp) with
        | some w_uv => { stB with graph := g1.addEdge portIJ portJI w_uv, origVert := ov1 }
        | none => { stB with graph := g1, origVert := ov1 } := by
  unfold leafPortStepM
  dsimp only
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij, FreeM.eval_pure]
  · rw [ite_eq_right hij, ite_eq_right hij, FreeM.eval_bind]
    cases (wM (vs[i.val]'i.isLt) (vs[j.val]'j.isLt)).eval (RealOp.honest inp) <;> rfl

theorem eval_buildCloneLeafM {n N : ℕ} (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (z0 : ℝ) (vs : List (Fin n)) (off : ℕ) (hbound : off + (vs.length + vs.length * vs.length) ≤ N)
    (st0 : CloneBuildState ℝ n N) :
    (buildCloneLeafM wM z0 vs off hbound st0).eval (RealOp.honest inp) =
      let st1 := (forFinM vs.length st0 (leafHubStepM (Q := Q) vs off hbound)).eval
        (RealOp.honest inp)
      (forFinM vs.length st1 fun i stA ↦
        forFinM vs.length stA (leafPortStepM wM z0 vs off hbound i)).eval (RealOp.honest inp) := by
  simp [buildCloneLeafM]

theorem eval_readSepTargetsM {n N : ℕ} (s : List (Fin n)) (last : Vector (Option (Fin N)) n)
    (k : Fin s.length) :
    vget ((readSepTargetsM (R := ℝ) (Q := Q) s last).eval (RealOp.honest inp)) k =
      vget last (s[k.val]'k.isLt) := by
  unfold readSepTargetsM
  have hinv := eval_forFinM_inv (Q := Q) inp (n := s.length)
    (init := Vector.replicate s.length none)
    (f := fun (i : Fin s.length) acc ↦ pure (vset acc i (vget last (s[i.val]'i.isLt))))
    (P := fun j acc ↦ ∀ (t : Fin s.length), t.val < j →
      vget acc t = vget last (s[t.val]'t.isLt))
    (fun t ht ↦ by omega)
    (fun i acc ih t ht ↦ by
      rw [FreeM.eval_pure]
      by_cases hti : t = i
      · subst hti; exact vget_vset_self _ _ _
      · rw [vget_vset_ne _ _ (Ne.symm hti)]
        exact ih t (by have : t.val ≠ i.val := fun hv ↦ hti (Fin.ext hv); omega))
  exact hinv k k.isLt

theorem eval_sepLinkStepM {n N : ℕ} (z0 : ℝ) (s : List (Fin n)) (off : ℕ)
    (hbound : off + s.length ≤ N) (leftTargets : Vector (Option (Fin N)) s.length)
    (k : Fin s.length) (stB : CloneBuildState ℝ n N) :
    (sepLinkStepM (Q := Q) z0 s off hbound leftTargets k stB).eval (RealOp.honest inp) =
      let v := s[k.val]'k.isLt
      let cid : Fin N := ⟨off + k.val, by omega⟩
      let g1 := match vget leftTargets k with
        | some lc => stB.graph.addBiEdge cid lc z0
        | none => stB.graph
      let g2 := match vget stB.lastClone v with
        | some rc => g1.addBiEdge cid rc z0
        | none => g1
      { graph := g2
        lastClone := vset stB.lastClone v (some cid)
        origVert := vset stB.origVert cid v } := by
  unfold sepLinkStepM
  exact FreeM.eval_pure _ _

theorem eval_buildCloneAuxM_leaf {n N : ℕ} (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (z0 : ℝ) (vs : List (Fin n)) (off : ℕ)
    (hbound : off + (SepTree.leaf vs).cloneCount ≤ N) (st : CloneBuildState ℝ n N) :
    (buildCloneAuxM wM z0 (.leaf vs) off hbound st).eval (RealOp.honest inp) =
      (buildCloneLeafM wM z0 vs off
        (by simpa [SepTree.cloneCount_leaf] using hbound) st).eval (RealOp.honest inp) := by
  rfl

theorem eval_buildCloneAuxM_node {n N : ℕ} (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (z0 : ℝ) (vs l r s : List (Fin n)) (tl tr : SepTree (Fin n)) (off : ℕ)
    (hbound : off + (SepTree.node vs l r s tl tr).cloneCount ≤ N)
    (st : CloneBuildState ℝ n N) :
    (buildCloneAuxM wM z0 (.node vs l r s tl tr) off hbound st).eval (RealOp.honest inp) =
      let st1 := (buildCloneAuxM wM z0 tl (off + s.length)
        (by simp [SepTree.cloneCount] at hbound; omega) st).eval (RealOp.honest inp)
      let leftTargets := (readSepTargetsM (Q := Q) s st1.lastClone).eval (RealOp.honest inp)
      let st2 := (buildCloneAuxM wM z0 tr (off + s.length + tl.cloneCount)
        (by simp [SepTree.cloneCount] at hbound; omega) st1).eval (RealOp.honest inp)
      (forFinM s.length st2 (sepLinkStepM z0 s off
        (by simp [SepTree.cloneCount] at hbound; omega) leftTargets)).eval
        (RealOp.honest inp) := by
  simp [buildCloneAuxM]

theorem eval_buildCloneGraphM {n : ℕ} (hn : 0 < n) (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (T : SepTree (Fin n)) :
    (buildCloneGraphM hn wM T).eval (RealOp.honest inp) =
      (buildCloneAuxM wM 0 T 0 (by omega)
        { graph := AdjDigraph.empty ℝ T.cloneCount
          lastClone := Vector.replicate n none
          origVert := Vector.replicate T.cloneCount ⟨0, hn⟩ }).eval (RealOp.honest inp) := by
  simp [buildCloneGraphM]

end CloneBuildCost

end Papers.arxiv_1607_02184

