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
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_1610_04711.Defs
public import Papers.arxiv_1610_04711.GraphPolyTime
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable Max-Min Allocation Cycle-Canceling Algorithm (Lemma 1)

This module implements and verifies the cycle-canceling algorithm (`acyclicAlloc`) for Lemma 1
(`\label{forrest}`, `main.tex:162-166`) of Kumar and Lokshtanov (`arXiv:1610.04711`), together
with the executable definitions for Lemmas 2 and 7 (`unsplittingAlloc`, `roundWeightedQExpansion`)
and the support-graph isomorphism bridges.
-/

public section

namespace Papers.arxiv_1610_04711

open Cslib.Complexity

section MaxMinAlgDefs

/-- Interpret an `nA × nB` integer matrix `f : List (List ℕ)` as a bipartite weight function. -/
@[expose] def allocFn (nA nB : ℕ) (f : List (List ℕ)) : Fin nA → Fin nB → ℕ :=
  fun a b => (f.getD a.1 []).getD b.1 0

/-- Normalize an allocation matrix to exact shape `nA × nB`. -/
@[expose] def normAlloc (nA nB : ℕ) (f : List (List ℕ)) : List (List ℕ) :=
  (List.range nA).map fun a => (List.range nB).map fun b => (f.getD a []).getD b 0

/-- Positive-weight support graph of `f` on vertices `0 .. nA + nB - 1`, encoding `a ∈ A` as `a`
and `b ∈ B` as `nA + b`. -/
@[expose] def supportGraphOfAlloc (nA nB : ℕ) (f : List (List ℕ)) : Graph :=
  let V := List.range (nA + nB)
  let E := (List.range nA).flatMap fun a =>
    ((List.range nB).filter fun b => decide (0 < (f.getD a []).getD b 0)).map fun b => (a, nA + b)
  ⟨V, E⟩

/-- Delete the undirected edge `{a₀, nA + b₀}` from a `Cslib.Complexity.Graph`. -/
@[expose] def deleteBipEdge (nA : ℕ) (H : Graph) (a₀ b₀ : ℕ) : Graph :=
  ⟨H.vertices, H.edges.filter fun e =>
    !((decide (e.1 = a₀) && decide (e.2 = nA + b₀)) ||
      (decide (e.1 = nA + b₀) && decide (e.2 = a₀)))⟩

/-- Vertices in `S` reachable from `u` in `H[S]` in at most `d` steps. -/
@[expose] def bfsReachAt (H : Graph) (S : List ℕ) (u d : ℕ) : List ℕ :=
  (reachStep H S)^[d] (S.filter fun v => decide (v = u))

/-- Shortest-path distance from `u` to `v` in `H[S]` (or `S.length` if unreachable). -/
@[expose] def bfsDist (H : Graph) (S : List ℕ) (u v : ℕ) : ℕ :=
  ((List.range S.length).find? fun d =>
    (bfsReachAt H S u d).any fun w => decide (w = v)).getD S.length

/-- One BFS backtracking step prepending a predecessor of the head of `path` closer to `u`. -/
@[expose] def backtrackStep (H : Graph) (S : List ℕ) (u : ℕ) (path : List ℕ) : List ℕ :=
  let cur := path.getD 0 u
  let d := bfsDist H S u cur
  if decide (d = 0) then path
  else
    let prev := (S.find? fun x => H.adjBool x cur &&
      (bfsReachAt H S u (d - 1)).any fun w => decide (w = x)).getD u
    prev :: path

/-- Shortest path from `u` to `v` in `H[S]` obtained by `bfsDist H S u v` backtracking steps. -/
@[expose] def shortestPath (H : Graph) (S : List ℕ) (u v : ℕ) : List ℕ :=
  (backtrackStep H S u)^[bfsDist H S u v] [v]

/-- Find a positive-weight edge `(a₀, b₀)` that lies on a cycle in `supportGraphOfAlloc nA nB f`. -/
@[expose] def findCycleEdge (nA nB : ℕ) (f : List (List ℕ)) : Option (ℕ × ℕ) :=
  let H := supportGraphOfAlloc nA nB f
  let V := List.range (nA + nB)
  let pairs := (List.range nA).flatMap fun a => (List.range nB).map fun b => (a, b)
  pairs.find? fun p =>
    decide (0 < (f.getD p.1 []).getD p.2 0) &&
    (reachIn (deleteBipEdge nA H p.1 p.2) V p.1).any fun v => decide (v = nA + p.2)

/-- One cycle-canceling step on an `nA × nB` allocation matrix `f`. -/
@[expose] def acyclicAllocStep (nA nB : ℕ) (f : List (List ℕ)) : List (List ℕ) :=
  match findCycleEdge nA nB f with
  | none => f
  | some (a₀, b₀) =>
    let H := supportGraphOfAlloc nA nB f
    let Hdel := deleteBipEdge nA H a₀ b₀
    let V := List.range (nA + nB)
    let d := bfsDist Hdel V a₀ (nA + b₀)
    let P := shortestPath Hdel V a₀ (nA + b₀)
    let evenIdx := ((List.range d).map fun k => k + k).filter fun i => decide (i < d)
    let oddIdx := ((List.range d).map fun k => k + k + 1).filter fun i => decide (i + 1 < d)
    let posE := evenIdx.map fun i => (P.getD i 0, P.getD (i + 1) 0 - nA)
    let negE := (a₀, b₀) :: oddIdx.map fun i => (P.getD (i + 1) 0, P.getD i 0 - nA)
    let c := negE.foldl (fun acc e =>
      let w := (f.getD e.1 []).getD e.2 0
      if decide (w ≤ acc) then w else acc) ((f.getD a₀ []).getD b₀ 0)
    (List.range nA).map fun a =>
      (List.range nB).map fun b =>
        if negE.any fun e => decide (e.1 = a) && decide (e.2 = b) then
          (f.getD a []).getD b 0 - c
        else if posE.any fun e => decide (e.1 = a) && decide (e.2 = b) then
          (f.getD a []).getD b 0 + c
        else
          (f.getD a []).getD b 0

/-- Executable **Lemma 1**: iterate cycle-canceling `nA * nB` times to produce
an acyclic bipartite edge-weight allocation preserving all row and column sums. -/
@[expose] def acyclicAlloc (nA nB : ℕ) (f : List (List ℕ)) : List (List ℕ) :=
  (acyclicAllocStep nA nB)^[nA * nB] (normAlloc nA nB f)

/-- Executable **Lemma 2**: round an allocation `f` with capacities `w_b` and
distinguished customer `r` to an unsplitting allocation via `acyclicAlloc` and tree rooting. -/
@[expose] def unsplittingAlloc (nA nB : ℕ) (w_b : List ℕ) (f : List (List ℕ)) (r : ℕ) :
    List (List ℕ) :=
  let f' := acyclicAlloc nA nB f
  let H := supportGraphOfAlloc nA nB f'
  let V := List.range (nA + nB)
  (List.range nA).map fun a =>
    (List.range nB).map fun b =>
      let comp := reachIn H V (nA + b)
      let root := if comp.any fun u => decide (u = r) then r
        else (comp.find? fun u => decide (u < nA)).getD (nA + b)
      if decide (0 < (f'.getD a []).getD b 0) &&
         (reachIn (deleteBipEdge nA H a b) V root).any fun u => decide (u = a) then
        w_b.getD b 0
      else 0

/-- Executable **Lemma 7 (`\label{qstrict}`, repaired)**: round a weighted $q$-expansion matrix
`f` into an unsplitting $W$-strict (or strict, when `r` witnesses strictness) weighted
`(q - (W - 1))`-expansion. -/
@[expose] def roundWeightedQExpansion (nA nB : ℕ) (w_b : List ℕ) (f : List (List ℕ)) (r : ℕ) :
    List (List ℕ) :=
  unsplittingAlloc nA nB w_b f r

theorem allocFn_apply (nA nB : ℕ) (f : List (List ℕ)) (a : Fin nA) (b : Fin nB) :
    allocFn nA nB f a b = (f.getD a.1 []).getD b.1 0 := rfl

theorem normAlloc_eq (nA nB : ℕ) (f : List (List ℕ)) :
    normAlloc nA nB f =
      (List.range nA).map fun a => (List.range nB).map fun b => (f.getD a []).getD b 0 := rfl

theorem normAlloc_length (nA nB : ℕ) (f : List (List ℕ)) :
    (normAlloc nA nB f).length = nA := by simp [normAlloc]

theorem normAlloc_row_length {nA nB : ℕ} {f : List (List ℕ)} {row : List ℕ}
    (hrow : row ∈ normAlloc nA nB f) : row.length = nB := by
  simp only [normAlloc, List.mem_map] at hrow
  obtain ⟨_, _, rfl⟩ := hrow
  simp

theorem normAlloc_getElem_sum (nA nB : ℕ) (f : List (List ℕ)) (a : Fin nA) :
    ((normAlloc nA nB f)[a.1]'(by rw [normAlloc_length]; exact a.isLt)).sum =
      ∑ b : Fin nB, allocFn nA nB f a b := by
  simp only [normAlloc, List.getElem_map, List.getElem_range]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem supportGraphOfAlloc_eq (nA nB : ℕ) (f : List (List ℕ)) :
    supportGraphOfAlloc nA nB f =
      ⟨List.range (nA + nB),
        (List.range nA).flatMap fun a =>
          ((List.range nB).filter fun b => decide (0 < (f.getD a []).getD b 0)).map
            fun b => (a, nA + b)⟩ := rfl

theorem deleteBipEdge_eq (nA : ℕ) (H : Graph) (a₀ b₀ : ℕ) :
    deleteBipEdge nA H a₀ b₀ =
      ⟨H.vertices, H.edges.filter fun e =>
        !((decide (e.1 = a₀) && decide (e.2 = nA + b₀)) ||
          (decide (e.1 = nA + b₀) && decide (e.2 = a₀)))⟩ := rfl

theorem bfsReachAt_eq (H : Graph) (S : List ℕ) (u d : ℕ) :
    bfsReachAt H S u d = (reachStep H S)^[d] (S.filter fun v => decide (v = u)) := rfl

theorem bfsDist_eq (H : Graph) (S : List ℕ) (u v : ℕ) :
    bfsDist H S u v =
      ((List.range S.length).find? fun d =>
        (bfsReachAt H S u d).any fun w => decide (w = v)).getD S.length := rfl

theorem backtrackStep_eq (H : Graph) (S : List ℕ) (u : ℕ) (path : List ℕ) :
    backtrackStep H S u path =
      let cur := path.getD 0 u
      let d := bfsDist H S u cur
      if decide (d = 0) then path
      else
        let prev := (S.find? fun x => H.adjBool x cur &&
          (bfsReachAt H S u (d - 1)).any fun w => decide (w = x)).getD u
        prev :: path := rfl

theorem shortestPath_eq (H : Graph) (S : List ℕ) (u v : ℕ) :
    shortestPath H S u v = (backtrackStep H S u)^[bfsDist H S u v] [v] := rfl

theorem findCycleEdge_eq (nA nB : ℕ) (f : List (List ℕ)) :
    findCycleEdge nA nB f =
      let H := supportGraphOfAlloc nA nB f
      let V := List.range (nA + nB)
      let pairs := (List.range nA).flatMap fun a => (List.range nB).map fun b => (a, b)
      pairs.find? fun p =>
        decide (0 < (f.getD p.1 []).getD p.2 0) &&
        (reachIn (deleteBipEdge nA H p.1 p.2) V p.1).any fun v => decide (v = nA + p.2) := rfl

theorem acyclicAllocStep_eq (nA nB : ℕ) (f : List (List ℕ)) :
    acyclicAllocStep nA nB f =
      match findCycleEdge nA nB f with
      | none => f
      | some (a₀, b₀) =>
        let H := supportGraphOfAlloc nA nB f
        let Hdel := deleteBipEdge nA H a₀ b₀
        let V := List.range (nA + nB)
        let d := bfsDist Hdel V a₀ (nA + b₀)
        let P := shortestPath Hdel V a₀ (nA + b₀)
        let evenIdx := ((List.range d).map fun k => k + k).filter fun i => decide (i < d)
        let oddIdx := ((List.range d).map fun k => k + k + 1).filter fun i => decide (i + 1 < d)
        let posE := evenIdx.map fun i => (P.getD i 0, P.getD (i + 1) 0 - nA)
        let negE := (a₀, b₀) :: oddIdx.map fun i => (P.getD (i + 1) 0, P.getD i 0 - nA)
        let c := negE.foldl (fun acc e =>
          let w := (f.getD e.1 []).getD e.2 0
          if decide (w ≤ acc) then w else acc) ((f.getD a₀ []).getD b₀ 0)
        (List.range nA).map fun a =>
          (List.range nB).map fun b =>
            if negE.any fun e => decide (e.1 = a) && decide (e.2 = b) then
              (f.getD a []).getD b 0 - c
            else if posE.any fun e => decide (e.1 = a) && decide (e.2 = b) then
              (f.getD a []).getD b 0 + c
            else
              (f.getD a []).getD b 0 := rfl

theorem acyclicAlloc_eq (nA nB : ℕ) (f : List (List ℕ)) :
    acyclicAlloc nA nB f = (acyclicAllocStep nA nB)^[nA * nB] (normAlloc nA nB f) := rfl

theorem unsplittingAlloc_eq (nA nB : ℕ) (w_b : List ℕ) (f : List (List ℕ)) (r : ℕ) :
    unsplittingAlloc nA nB w_b f r =
      let f' := acyclicAlloc nA nB f
      let H := supportGraphOfAlloc nA nB f'
      let V := List.range (nA + nB)
      (List.range nA).map fun a =>
        (List.range nB).map fun b =>
          let comp := reachIn H V (nA + b)
          let root := if comp.any fun u => decide (u = r) then r
            else (comp.find? fun u => decide (u < nA)).getD (nA + b)
          if decide (0 < (f'.getD a []).getD b 0) &&
             (reachIn (deleteBipEdge nA H a b) V root).any fun u => decide (u = a) then
            w_b.getD b 0
          else 0 := rfl

theorem unsplittingAlloc_length (nA nB : ℕ) (w_b : List ℕ) (f : List (List ℕ)) (r : ℕ) :
    (unsplittingAlloc nA nB w_b f r).length = nA := by simp [unsplittingAlloc]

theorem unsplittingAlloc_row_length {nA nB : ℕ} {w_b : List ℕ} {f : List (List ℕ)} {r : ℕ}
    {row : List ℕ} (hrow : row ∈ unsplittingAlloc nA nB w_b f r) : row.length = nB := by
  simp only [unsplittingAlloc, List.mem_map] at hrow
  obtain ⟨_, _, rfl⟩ := hrow
  simp

theorem roundWeightedQExpansion_eq (nA nB : ℕ) (w_b : List ℕ) (f : List (List ℕ)) (r : ℕ) :
    roundWeightedQExpansion nA nB w_b f r = unsplittingAlloc nA nB w_b f r := rfl

end MaxMinAlgDefs

section BFSAndSupportBridge

/-- Distance characterization of `bfsReachAt H S u k`. -/
private theorem mem_bfsReachAt_iff (H : Graph) (S : List ℕ) {u : ℕ} (hu : u ∈ S) :
    ∀ k v, v ∈ bfsReachAt H S u k ↔
      ∃ hv : v ∈ S, ∃ w : (H.toSimpleGraph.induce {x | x ∈ S}).Walk ⟨u, hu⟩ ⟨v, hv⟩,
        w.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro v
    simp only [bfsReachAt, Function.iterate_zero, id_eq, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, rfl⟩; exact ⟨hv, .nil, le_rfl⟩
    · rintro ⟨hv, w, hw⟩
      cases w with
      | nil => exact ⟨hv, rfl⟩
      | cons _ _ => simp at hw
  | succ k ih =>
    intro v
    rw [bfsReachAt, Function.iterate_succ_apply', mem_reachStep_iff]
    simp only [Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨hv, x, hx, hxv⟩
      obtain ⟨hxS, w, hw⟩ := (ih x).mp hx
      rcases hxv with rfl | hadj
      · exact ⟨hv, w, hw.trans (Nat.le_succ k)⟩
      · refine ⟨hv, w.concat (show (H.toSimpleGraph.induce {y | y ∈ S}).Adj ⟨x, hxS⟩ ⟨v, hv⟩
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
        | nil => exact ⟨hv, u, (ih u).mpr ⟨hu, .nil, Nat.zero_le k⟩, Or.inl rfl⟩
        | cons _ _ => simp at hlen0
      | @cons _ x _ hadj p =>
        have hp_len : p.length + 1 = w.length := by
          have := congrArg SimpleGraph.Walk.length hr
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
          exact this.symm
        have hp_rev : p.reverse.length ≤ k := by rw [SimpleGraph.Walk.length_reverse]; omega
        refine ⟨hv, x.1, (ih x.1).mpr ⟨x.2, p.reverse, hp_rev⟩, Or.inr hadj.symm⟩

/-- Exact characterization of `bfsDist H S u v` when `v ∈ reachIn H S u`. -/
private theorem bfsDist_spec {H : Graph} {S : List ℕ} {u v : ℕ}
    (hu : u ∈ S) (hreach : v ∈ reachIn H S u) :
    bfsDist H S u v < S.length ∧
    v ∈ bfsReachAt H S u (bfsDist H S u v) ∧
    ∀ k < bfsDist H S u v, v ∉ bfsReachAt H S u k := by
  obtain ⟨hv, hr⟩ := (mem_reachIn_iff hu).mp hreach
  classical
  obtain ⟨w, hwlen⟩ := hr.exists_walk_length_eq_dist
  have hpath : w.IsPath := w.isPath_of_length_eq_dist hwlen
  have hsub : w.support.map Subtype.val ⊆ S := fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2
  have hcard : w.support.length ≤ S.length := by
    rw [← List.length_map Subtype.val,
      ← List.toFinset_card_of_nodup (hpath.support_nodup.map Subtype.val_injective)]
    exact (Finset.card_le_card fun x hx =>
      List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))).trans (List.toFinset_card_le S)
  have hwlt : w.length < S.length := by rw [SimpleGraph.Walk.length_support] at hcard; omega
  have hex : ∃ d ∈ List.range S.length,
      (bfsReachAt H S u d).any (fun x => decide (x = v)) = true :=
    ⟨w.length, List.mem_range.mpr hwlt,
      List.any_eq_true.mpr ⟨v, (mem_bfsReachAt_iff H S hu w.length v).mpr ⟨hv, w, le_rfl⟩,
        decide_eq_true rfl⟩⟩
  cases hf : (List.range S.length).find? fun d => (bfsReachAt H S u d).any fun x => decide (x = v)
    with
  | none =>
    obtain ⟨d, hd, hpred⟩ := hex
    exact absurd hpred (by simpa using List.find?_eq_none.mp hf d hd)
  | some d =>
    have hd_mem := List.mem_of_find?_eq_some hf
    have hd_pred := List.find?_some hf
    have hd_lt : d < S.length := List.mem_range.mp hd_mem
    have hv_in : v ∈ bfsReachAt H S u d := by
      obtain ⟨x, hx, hxv⟩ := List.any_eq_true.mp hd_pred
      exact (of_decide_eq_true hxv) ▸ hx
    have hmin : ∀ k < d, v ∉ bfsReachAt H S u k := by
      intro k hk hkin
      have hidx : (List.range S.length).find?
          (fun d' => (bfsReachAt H S u d').any fun x => decide (x = v)) = some d := hf
      have hbefore := List.find?_eq_some_iff_append.mp hidx
      obtain ⟨_, l₁, l₂, hrange_eq, hnot⟩ := hbefore
      have hk_in : k ∈ l₁ := by
        have hlen_l1 : l₁.length = d := by
          have := congrArg (·[l₁.length]?) hrange_eq
          have hlt1 : l₁.length < (List.range S.length).length := by
            rw [hrange_eq]; simp
          rw [List.getElem?_eq_getElem hlt1, List.getElem_range] at this
          simpa using this
        have hklt : k < l₁.length := hlen_l1.symm ▸ hk
        have hget := congrArg (·[k]?) hrange_eq
        have hkltR : k < (List.range S.length).length := by rw [List.length_range]; omega
        rw [List.getElem?_eq_getElem hkltR, List.getElem_range, List.getElem?_append_left hklt,
          List.getElem?_eq_getElem hklt] at hget
        exact Option.some.inj hget ▸ List.getElem_mem hklt
      have hfalse := hnot k hk_in
      have htrue : ((bfsReachAt H S u k).any fun x => decide (x = v)) = true :=
        List.any_eq_true.mpr ⟨v, hkin, decide_eq_true rfl⟩
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    simpa [bfsDist, hf] using ⟨hd_lt, hv_in, hmin⟩

/-- `bfsDist H S u x = 0` iff `x = u` when `x ∈ reachIn H S u`. -/
private theorem bfsDist_eq_zero_iff {H : Graph} {S : List ℕ} {u x : ℕ}
    (hu : u ∈ S) (hreach : x ∈ reachIn H S u) :
    bfsDist H S u x = 0 ↔ x = u := by
  obtain ⟨_, hmem, hmin⟩ := bfsDist_spec hu hreach
  constructor
  · intro h0
    rw [h0] at hmem
    simp only [bfsReachAt, Function.iterate_zero, id_eq, List.mem_filter, decide_eq_true_eq] at hmem
    exact hmem.2
  · rintro rfl
    by_contra hne
    exact hmin 0 (Nat.pos_of_ne_zero hne)
      (by simp only [bfsReachAt, Function.iterate_zero, id_eq, List.mem_filter, decide_eq_true_eq]
          exact ⟨hu, trivial⟩)

/-- Shortest-path invariants for `(backtrackStep H S u)^[t] [v]`. -/
private theorem backtrackStep_iter_spec {H : Graph} {S : List ℕ} {u v : ℕ}
    (hu : u ∈ S) (hreach : v ∈ reachIn H S u) :
    ∀ t ≤ bfsDist H S u v,
      let P := (backtrackStep H S u)^[t] [v]
      P.length = t + 1 ∧
      P.getD t 0 = v ∧
      (∀ i ≤ t, P.getD i 0 ∈ reachIn H S u ∧ bfsDist H S u (P.getD i 0) = bfsDist H S u v - t + i) ∧
      (∀ i < t, H.adjBool (P.getD i 0) (P.getD (i + 1) 0) = true) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨rfl, rfl, fun i hi => ?_, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simpa using hreach
  | succ t ih =>
    intro ht
    obtain ⟨hlen, hlast, hdist, hadj⟩ := ih (by omega)
    set P := (backtrackStep H S u)^[t] [v]
    have hcur_eq : P.getD 0 u = P.getD 0 0 := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have hcur_spec := hdist 0 (Nat.zero_le t)
    have hcur_reach : P.getD 0 u ∈ reachIn H S u := hcur_eq ▸ hcur_spec.1
    have hcur_d : bfsDist H S u (P.getD 0 u) = bfsDist H S u v - t := by
      rw [hcur_eq, hcur_spec.2, add_zero]
    have hcur_d_pos : 0 < bfsDist H S u (P.getD 0 u) := by omega
    have hcur_d_ne : bfsDist H S u (P.getD 0 u) ≠ 0 := by omega
    obtain ⟨_, hcur_in, hcur_min⟩ := bfsDist_spec hu hcur_reach
    -- Extract a predecessor `x ∈ S` adjacent to `P.getD 0 u` in `bfsReachAt H S u (d - 1)`.
    have hex_prev : ∃ x ∈ S, H.adjBool x (P.getD 0 u) = true ∧
        ((bfsReachAt H S u (bfsDist H S u (P.getD 0 u) - 1)).any
          fun w => decide (w = x)) = true := by
      have hd_succ : bfsDist H S u (P.getD 0 u) = (bfsDist H S u (P.getD 0 u) - 1) + 1 := by omega
      rw [hd_succ, bfsReachAt, Function.iterate_succ_apply', mem_reachStep_iff] at hcur_in
      obtain ⟨_, x, hx, hxv⟩ := hcur_in
      rcases hxv with rfl | hadj_x
      · exact absurd hx (hcur_min (bfsDist H S u (P.getD 0 u) - 1) (by omega))
      · have hxS : x ∈ S := ((mem_bfsReachAt_iff H S hu _ _).mp hx).1
        exact ⟨x, hxS, hadj_x, List.any_eq_true.mpr ⟨x, hx, decide_eq_true rfl⟩⟩
    cases hfind : S.find? (fun x => H.adjBool x (P.getD 0 u) &&
        (bfsReachAt H S u (bfsDist H S u (P.getD 0 u) - 1)).any fun w => decide (w = x)) with
    | none =>
      obtain ⟨x, hxS, hxadj, hxin⟩ := hex_prev
      have hfalse := List.find?_eq_none.mp hfind x hxS
      rw [hxadj, hxin] at hfalse
      exact False.elim (hfalse rfl)
    | some prev =>
      have hprev_S : prev ∈ S := List.mem_of_find?_eq_some hfind
      have hprev_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hprev_pred
      obtain ⟨hprev_adj, w, hw, hweq⟩ := hprev_pred
      have hprev_in : prev ∈ bfsReachAt H S u (bfsDist H S u (P.getD 0 u) - 1) := hweq ▸ hw
      have hprev_reach : prev ∈ reachIn H S u := by
        obtain ⟨_, w0, _⟩ := (mem_bfsReachAt_iff H S hu _ _).mp hprev_in
        exact (mem_reachIn_iff hu).mpr ⟨hprev_S, ⟨w0⟩⟩
      have hprev_d : bfsDist H S u prev = bfsDist H S u (P.getD 0 u) - 1 := by
        obtain ⟨_, hpmem, hpmin⟩ := bfsDist_spec hu hprev_reach
        have hle : bfsDist H S u prev ≤ bfsDist H S u (P.getD 0 u) - 1 := by
          by_contra hgt
          exact hpmin (bfsDist H S u (P.getD 0 u) - 1) (by omega) hprev_in
        have hge : bfsDist H S u (P.getD 0 u) - 1 ≤ bfsDist H S u prev := by
          by_contra hlt
          have hcur_le : P.getD 0 u ∈ bfsReachAt H S u (bfsDist H S u prev + 1) := by
            rw [bfsReachAt, Function.iterate_succ_apply', mem_reachStep_iff]
            exact ⟨reachIn_subset hcur_reach, prev, hpmem, Or.inr hprev_adj⟩
          exact hcur_min (bfsDist H S u prev + 1) (by omega) hcur_le
        omega
      have hstep_eq : (backtrackStep H S u)^[t + 1] [v] = prev :: P := by
        rw [Function.iterate_succ_apply']
        change backtrackStep H S u P = prev :: P
        unfold backtrackStep
        dsimp only
        rw [decide_eq_false hcur_d_ne, hfind]
        rfl
      rw [hstep_eq]
      refine ⟨by simp [hlen], ?_, ?_, ?_⟩
      · simpa using hlast
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getD_cons_zero, add_zero]
          exact ⟨hprev_reach, by omega⟩
        | succ j =>
          simp only [List.getD_cons_succ]
          obtain ⟨hrj, hdj⟩ := hdist j (by omega)
          exact ⟨hrj, by omega⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          exact hcur_eq ▸ hprev_adj
        | succ j =>
          simp only [List.getD_cons_succ]
          exact hadj j (by omega)

/-- Adjacency in `supportGraphOfAlloc nA nB f` corresponds exactly to positive entries of `f`. -/
private theorem supportGraphOfAlloc_adj_iff (nA nB : ℕ) (f : List (List ℕ)) (x y : ℕ) :
    (supportGraphOfAlloc nA nB f).toSimpleGraph.Adj x y ↔
      (x < nA ∧ nA ≤ y ∧ y < nA + nB ∧ 0 < (f.getD x []).getD (y - nA) 0) ∨
      (y < nA ∧ nA ≤ x ∧ x < nA + nB ∧ 0 < (f.getD y []).getD (x - nA) 0) := by
  rw [Graph.toSimpleGraph_adj]
  simp only [supportGraphOfAlloc, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨a, ha, b, ⟨hb, hpos⟩, rfl, rfl⟩ | ⟨a, ha, b, ⟨hb, hpos⟩, rfl, rfl⟩⟩
    · exact Or.inl ⟨ha, by omega, by omega, by simpa using hpos⟩
    · exact Or.inr ⟨ha, by omega, by omega, by simpa using hpos⟩
  · rintro (⟨hx, hy1, hy2, hpos⟩ | ⟨hy, hx1, hx2, hpos⟩)
    · refine ⟨by omega, Or.inl ⟨x, hx, y - nA, ⟨by omega, hpos⟩, rfl, by omega⟩⟩
    · refine ⟨by omega, Or.inr ⟨y, hy, x - nA, ⟨by omega, hpos⟩, rfl, by omega⟩⟩

/-- Adjacency in `deleteBipEdge nA H a₀ b₀`. -/
theorem deleteBipEdge_adj_iff (nA : ℕ) (H : Graph) (a₀ b₀ x y : ℕ) :
    (deleteBipEdge nA H a₀ b₀).toSimpleGraph.Adj x y ↔
      H.toSimpleGraph.Adj x y ∧
      ¬ ((x = a₀ ∧ y = nA + b₀) ∨ (x = nA + b₀ ∧ y = a₀)) := by
  rw [Graph.toSimpleGraph_adj, Graph.toSimpleGraph_adj]
  simp only [deleteBipEdge, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hne, ⟨h1, ⟨h1a, h1b⟩⟩ | ⟨h2, ⟨h2a, h2b⟩⟩⟩
    · exact ⟨⟨hne, Or.inl h1⟩, by tauto⟩
    · exact ⟨⟨hne, Or.inr h2⟩, by tauto⟩
  · rintro ⟨⟨hne, h1 | h2⟩, hnot⟩
    · exact ⟨hne, Or.inl ⟨h1, ⟨by tauto, by tauto⟩⟩⟩
    · exact ⟨hne, Or.inr ⟨h2, ⟨by tauto, by tauto⟩⟩⟩

/-- Graph isomorphism between `supportGraph (allocFn nA nB f)` and
`(supportGraphOfAlloc nA nB f).toSimpleGraph.induce {x | x ∈ List.range (nA + nB)}`. -/
def supportGraphIso (nA nB : ℕ) (f : List (List ℕ)) :
    supportGraph (allocFn nA nB f) ≃g
      (supportGraphOfAlloc nA nB f).toSimpleGraph.induce {x | x ∈ List.range (nA + nB)} where
  toFun
    | .inl a => ⟨a.1, List.mem_range.mpr (by omega)⟩
    | .inr b => ⟨nA + b.1, List.mem_range.mpr (by omega)⟩
  invFun x :=
    if h : x.1 < nA then .inl ⟨x.1, h⟩
    else .inr ⟨x.1 - nA, by have := List.mem_range.mp x.2; omega⟩
  left_inv
    | .inl a => by simp [a.isLt]
    | .inr b => by simp [show ¬ (nA + b.1 < nA) by omega]
  right_inv x := by
    by_cases h : x.1 < nA
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Subtype.ext
      dsimp only
      omega
  map_rel_iff' {u v} := by
    change (supportGraphOfAlloc nA nB f).toSimpleGraph.Adj _ _ ↔
      (supportGraph (allocFn nA nB f)).Adj u v
    cases u with
    | inl a =>
      cases v with
      | inl a' =>
        rw [supportGraphOfAlloc_adj_iff]
        have h1 : ¬ (supportGraph (allocFn nA nB f)).Adj (.inl a) (.inl a') :=
          (isBipartiteOn_supportGraph _).not_adj_inl a a'
        simp [h1, show ¬ (nA ≤ a'.1) by omega, show ¬ (nA ≤ a.1) by omega]
      | inr b =>
        rw [supportGraphOfAlloc_adj_iff, supportGraph_adj_inl_inr]
        have h2 : ¬ (nA + b.1 < nA) := by omega
        simp [a.isLt, b.isLt, h2, allocFn]
    | inr b =>
      cases v with
      | inl a =>
        rw [supportGraphOfAlloc_adj_iff, supportGraph_adj_inr_inl]
        have h2 : ¬ (nA + b.1 < nA) := by omega
        simp [a.isLt, b.isLt, h2, allocFn]
      | inr b' =>
        rw [supportGraphOfAlloc_adj_iff]
        have h1 : ¬ (supportGraph (allocFn nA nB f)).Adj (.inr b) (.inr b') :=
          (isBipartiteOn_supportGraph _).not_adj_inr b b'
        simp [h1, show ¬ (nA + b.1 < nA) by omega, show ¬ (nA + b'.1 < nA) by omega]

theorem supportGraphIso_inl (nA nB : ℕ) (f : List (List ℕ)) (a : Fin nA) :
    (supportGraphIso nA nB f (.inl a)).1 = a.1 := by rfl

theorem supportGraphIso_inr (nA nB : ℕ) (f : List (List ℕ)) (b : Fin nB) :
    (supportGraphIso nA nB f (.inr b)).1 = nA + b.1 := by rfl

theorem supportGraphIso_symm_of_lt {nA nB : ℕ} {f : List (List ℕ)}
    {x : {v // v ∈ List.range (nA + nB)}} (hx : x.1 < nA) :
    (supportGraphIso nA nB f).symm x = .inl ⟨x.1, hx⟩ := by
  simp [supportGraphIso, hx]

end BFSAndSupportBridge

section AcyclicCorrectness

/-- Positive-support cardinality of an `nA × nB` allocation matrix. -/
def allocSupportCard (nA nB : ℕ) (f : List (List ℕ)) : ℕ :=
  (Finset.univ.filter fun p : Fin nA × Fin nB => 0 < allocFn nA nB f p.1 p.2).card

/-- Shifting one index up by `c` and a distinct index down by `c` preserves a `Finset.univ` sum. -/
private theorem fin_sum_shift_pair {n : ℕ} (g : Fin n → ℕ) (iPos iNeg : Fin n) (c : ℕ)
    (hne : iPos ≠ iNeg) (hle : c ≤ g iNeg) :
    ∑ i : Fin n, (if i = iNeg then g i - c else if i = iPos then g i + c else g i) =
      ∑ i : Fin n, g i := by
  have hz : ∀ i : Fin n,
      ((if i = iNeg then g i - c else if i = iPos then g i + c else g i : ℕ) : ℤ) =
        (g i : ℤ) + (if i = iPos then (c : ℤ) else 0) - (if i = iNeg then (c : ℤ) else 0) := by
    intro i
    by_cases h1 : i = iNeg
    · subst h1
      simp [hne.symm]
      omega
    · by_cases h2 : i = iPos
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hsum :
      (∑ i : Fin n,
        ((if i = iNeg then g i - c else if i = iPos then g i + c else g i : ℕ) : ℤ)) =
      ∑ i : Fin n, (g i : ℤ) := by
    simp_rw [hz, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  exact_mod_cast hsum

/-- If `findCycleEdge nA nB f = none`, then `supportGraph (allocFn nA nB f)` is acyclic. -/
private theorem isAcyclic_of_findCycleEdge_none {nA nB : ℕ} {f : List (List ℕ)}
    (hnone : findCycleEdge nA nB f = none) :
    (supportGraph (allocFn nA nB f)).IsAcyclic := by
  by_contra hcyc
  obtain ⟨v₀, p, hp⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hcyc
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons v₀ v₁ _ hadj q =>
    have hnotmem : s(v₀, v₁) ∉ q.edges := by
      have hnd := hp.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    -- Extract endpoints `(a₀, b₀)` of `{v₀, v₁}` and the walk `q` avoiding `{a₀, nA + b₀}`.
    have hcases : ∃ (a₀ : Fin nA) (b₀ : Fin nB),
        0 < allocFn nA nB f a₀ b₀ ∧
        ((deleteBipEdge nA (supportGraphOfAlloc nA nB f) a₀.1 b₀.1).toSimpleGraph.induce
          {x | x ∈ List.range (nA + nB)}).Reachable
          ⟨a₀.1, List.mem_range.mpr (by omega)⟩ ⟨nA + b₀.1, List.mem_range.mpr (by omega)⟩ := by
      let iso := supportGraphIso nA nB f
      have hmap_del : ∀ (a₀ : Fin nA) (b₀ : Fin nB) {u w : Fin nA ⊕ Fin nB}
          (r : (supportGraph (allocFn nA nB f)).Walk u w),
          s(Sum.inl a₀, Sum.inr b₀) ∉ r.edges →
          ((deleteBipEdge nA (supportGraphOfAlloc nA nB f) a₀.1 b₀.1).toSimpleGraph.induce
            {x | x ∈ List.range (nA + nB)}).Reachable (iso u) (iso w) := by
        intro a₀ b₀ u w r hr
        induction r with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy r' ih =>
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hr
          have hadj_del :
              ((deleteBipEdge nA (supportGraphOfAlloc nA nB f) a₀.1 b₀.1).toSimpleGraph.induce
                {x | x ∈ List.range (nA + nB)}).Adj (iso x) (iso y) := by
            change (deleteBipEdge nA (supportGraphOfAlloc nA nB f) a₀.1 b₀.1).toSimpleGraph.Adj
              (iso x).1 (iso y).1
            rw [deleteBipEdge_adj_iff]
            refine ⟨iso.map_rel_iff.mpr hxy, ?_⟩
            intro hbad
            apply hr.1
            rcases hbad with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · have hx' : x = .inl a₀ := iso.injective (Subtype.ext hx)
              have hy' : y = .inr b₀ := iso.injective (Subtype.ext hy)
              simp [hx', hy']
            · have hx' : x = .inr b₀ := iso.injective (Subtype.ext hx)
              have hy' : y = .inl a₀ := iso.injective (Subtype.ext hy)
              simp [hx', hy', Sym2.eq_swap]
          exact hadj_del.reachable.trans (ih hr.2)
      cases v₀ with
      | inl a₀ =>
        cases v₁ with
        | inl a₁ => exact absurd hadj ((isBipartiteOn_supportGraph _).not_adj_inl a₀ a₁)
        | inr b₀ =>
          refine ⟨a₀, b₀, hadj, (hmap_del a₀ b₀ q hnotmem).symm⟩
      | inr b₀ =>
        cases v₁ with
        | inr b₁ => exact absurd hadj ((isBipartiteOn_supportGraph _).not_adj_inr b₀ b₁)
        | inl a₀ =>
          have hnotmem' : s(Sum.inl a₀, Sum.inr b₀) ∉ q.edges := by
            rwa [Sym2.eq_swap]
          refine ⟨a₀, b₀, hadj, hmap_del a₀ b₀ q hnotmem'⟩
    obtain ⟨a₀, b₀, hpos, hreach⟩ := hcases
    unfold findCycleEdge at hnone
    have hmem_pairs : (a₀.1, b₀.1) ∈ (List.range nA).flatMap
        (fun a => (List.range nB).map fun b => (a, b)) :=
      List.mem_flatMap.mpr ⟨a₀.1, List.mem_range.mpr a₀.isLt,
        List.mem_map.mpr ⟨b₀.1, List.mem_range.mpr b₀.isLt, rfl⟩⟩
    have hfalse := List.find?_eq_none.mp hnone (a₀.1, b₀.1) hmem_pairs
    have hrin : nA + b₀.1 ∈ reachIn (deleteBipEdge nA (supportGraphOfAlloc nA nB f) a₀.1 b₀.1)
        (List.range (nA + nB)) a₀.1 :=
      (mem_reachIn_iff (List.mem_range.mpr (by omega))).mpr
        ⟨List.mem_range.mpr (by omega), hreach⟩
    have htrue : (decide (0 < (f.getD a₀.1 []).getD b₀.1 0) &&
        (reachIn (deleteBipEdge nA (supportGraphOfAlloc nA nB f) a₀.1 b₀.1)
          (List.range (nA + nB)) a₀.1).any fun v => decide (v = nA + b₀.1)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpos,
        List.any_eq_true.mpr ⟨nA + b₀.1, hrin, decide_eq_true rfl⟩⟩
    rw [htrue] at hfalse
    exact hfalse rfl

/-- One step of `acyclicAllocStep` preserves exact shape `nA × nB`, support inclusion, all row and
column sums, and strictly decreases `allocSupportCard` whenever the support graph has a cycle. -/
theorem acyclicAllocStep_spec {nA nB : ℕ} {f : List (List ℕ)}
    (hfLen : f.length = nA) (hfRows : ∀ row ∈ f, row.length = nB) :
    let f' := acyclicAllocStep nA nB f
    f'.length = nA ∧ (∀ row ∈ f', row.length = nB) ∧
    (∀ a b, allocFn nA nB f a b = 0 → allocFn nA nB f' a b = 0) ∧
    (∀ a, ∑ b, allocFn nA nB f' a b = ∑ b, allocFn nA nB f a b) ∧
    (∀ b, ∑ a, allocFn nA nB f' a b = ∑ a, allocFn nA nB f a b) ∧
    ((supportGraph (allocFn nA nB f)).IsAcyclic ∨
      allocSupportCard nA nB f' < allocSupportCard nA nB f) := by
  intro f'
  cases hfind : findCycleEdge nA nB f with
  | none =>
    have hf'_eq : f' = f := by simp [f', acyclicAllocStep, hfind]
    rw [hf'_eq]
    exact ⟨hfLen, hfRows, fun _ _ h => h, fun _ => rfl, fun _ => rfl,
      Or.inl (isAcyclic_of_findCycleEdge_none hfind)⟩
  | some p =>
    rcases p with ⟨a₀, b₀⟩
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp_pred := List.find?_some hfind
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hp_mem
    obtain ⟨a', ha', b', hb', rfl, rfl⟩ := hp_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hp_pred
    obtain ⟨hpos₀, v_hit, hv_hit, hveq⟩ := hp_pred
    have hreach₀ : nA + b' ∈ reachIn (deleteBipEdge nA (supportGraphOfAlloc nA nB f) a' b')
        (List.range (nA + nB)) a' := hveq ▸ hv_hit
    set H := supportGraphOfAlloc nA nB f
    set Hdel := deleteBipEdge nA H a' b'
    set V := List.range (nA + nB)
    set d := bfsDist Hdel V a' (nA + b')
    set P := shortestPath Hdel V a' (nA + b')
    set evenIdx := ((List.range d).map fun k => k + k).filter fun i => decide (i < d)
    set oddIdx := ((List.range d).map fun k => k + k + 1).filter fun i => decide (i + 1 < d)
    set posE := evenIdx.map fun i => (P.getD i 0, P.getD (i + 1) 0 - nA)
    set negE := (a', b') :: oddIdx.map fun i => (P.getD (i + 1) 0, P.getD i 0 - nA)
    set c := negE.foldl (fun acc e =>
      let w := (f.getD e.1 []).getD e.2 0
      if decide (w ≤ acc) then w else acc) ((f.getD a' []).getD b' 0)
    have hf'_eq : f' = (List.range nA).map fun a => (List.range nB).map fun b =>
        if negE.any fun e => decide (e.1 = a) && decide (e.2 = b) then (f.getD a []).getD b 0 - c
        else if posE.any fun e => decide (e.1 = a) && decide (e.2 = b) then
          (f.getD a []).getD b 0 + c
        else (f.getD a []).getD b 0 := by
      simp [f', acyclicAllocStep, hfind, H, Hdel, V, d, P, evenIdx, oddIdx, posE, negE, c]
    have ha'V : a' ∈ V := List.mem_range.mpr (by omega)
    have hP_spec : P.length = d + 1 ∧ P.getD d 0 = nA + b' ∧
        (∀ i ≤ d, P.getD i 0 ∈ reachIn Hdel V a' ∧ bfsDist Hdel V a' (P.getD i 0) = d - d + i) ∧
        (∀ i < d, Hdel.adjBool (P.getD i 0) (P.getD (i + 1) 0) = true) :=
      backtrackStep_iter_spec ha'V hreach₀ d le_rfl
    obtain ⟨hPlen, hPlast, hPdist, hPadj⟩ := hP_spec
    have hP0 : P.getD 0 0 = a' := by
      have h0 := hPdist 0 (Nat.zero_le d)
      exact (bfsDist_eq_zero_iff ha'V h0.1).mp (by omega)
    have hPd : P.getD d 0 = nA + b' := hPlast
    have hPdist_eq : ∀ i ≤ d, bfsDist Hdel V a' (P.getD i 0) = i := fun i hi => by
      have := (hPdist i hi).2; omega
    have hPinj : ∀ {i j}, i ≤ d → j ≤ d → P.getD i 0 = P.getD j 0 → i = j := by
      intro i j hi hj heq
      rw [← hPdist_eq i hi, ← hPdist_eq j hj, heq]
    -- Parity along `P`: even indices lie in `[0, nA)`, odd indices lie in `[nA, nA + nB)`.
    have hPside : ∀ i ≤ d,
        (i % 2 = 0 → P.getD i 0 < nA) ∧ (i % 2 = 1 → nA ≤ P.getD i 0 ∧ P.getD i 0 < nA + nB) := by
      intro i
      induction i with
      | zero => intro _; exact ⟨fun _ => by rw [hP0]; exact ha', fun h => by omega⟩
      | succ i ih =>
        intro hi
        obtain ⟨heven, hodd⟩ := ih (by omega)
        have hadj_i := (Graph.adjBool_eq_true_iff _ _ _).mp (hPadj i (by omega))
        have hadj_H := (deleteBipEdge_adj_iff nA H a' b' _ _).mp hadj_i |>.1
        have hbip := (supportGraphOfAlloc_adj_iff nA nB f _ _).mp hadj_H
        constructor
        · intro hev
          have hprev := hodd (by omega)
          rcases hbip with ⟨h1, _⟩ | ⟨h2, _⟩
          · omega
          · exact h2
        · intro hod
          have hprev := heven (by omega)
          rcases hbip with ⟨_, h1, h2, _⟩ | ⟨_, h1, _⟩
          · exact ⟨h1, h2⟩
          · omega
    have hd_odd : d % 2 = 1 := by
      by_contra hnot
      have := (hPside d le_rfl).1 (by omega)
      rw [hPd] at this; omega
    have hd_ge3 : 3 ≤ d := by
      by_contra hlt
      have hd1 : d = 1 := by omega
      have h01 := (Graph.adjBool_eq_true_iff _ _ _).mp (hPadj 0 (by omega))
      rw [hP0, Nat.zero_add, ← hd1, hPd] at h01
      exact ((deleteBipEdge_adj_iff nA H a' b' a' (nA + b')).mp h01).2 (Or.inl ⟨rfl, rfl⟩)
    -- Characterize membership in `evenIdx`, `oddIdx`, `posE`, and `negE`.
    have heven_mem : ∀ i, i ∈ evenIdx ↔ i < d ∧ i % 2 = 0 := fun i => by
      simp only [evenIdx, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
      exact ⟨fun ⟨⟨k, _, hk⟩, hlt⟩ => ⟨hlt, by omega⟩,
        fun ⟨hlt, hmod⟩ => ⟨⟨i / 2, by omega, by omega⟩, hlt⟩⟩
    have hodd_mem : ∀ i, i ∈ oddIdx ↔ i + 1 < d ∧ i % 2 = 1 := fun i => by
      simp only [oddIdx, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
      exact ⟨fun ⟨⟨k, _, hk⟩, hlt⟩ => ⟨hlt, by omega⟩,
        fun ⟨hlt, hmod⟩ => ⟨⟨i / 2, by omega, by omega⟩, hlt⟩⟩
    have hpos_mem : ∀ a b, (a, b) ∈ posE ↔
        ∃ i < d, i % 2 = 0 ∧ P.getD i 0 = a ∧ P.getD (i + 1) 0 - nA = b := fun a b => by
      simp only [posE, List.mem_map, heven_mem, Prod.mk.injEq]
      exact ⟨fun ⟨i, ⟨h1, h2⟩, h3, h4⟩ => ⟨i, h1, h2, h3, h4⟩,
        fun ⟨i, h1, h2, h3, h4⟩ => ⟨i, ⟨h1, h2⟩, h3, h4⟩⟩
    have hneg_mem : ∀ a b, (a, b) ∈ negE ↔
        (a = a' ∧ b = b') ∨
        ∃ i, i + 1 < d ∧ i % 2 = 1 ∧ P.getD (i + 1) 0 = a ∧ P.getD i 0 - nA = b := fun a b => by
      simp only [negE, List.mem_cons, List.mem_map, hodd_mem, Prod.mk.injEq]
      exact ⟨fun h => h.imp id (fun ⟨i, ⟨h1, h2⟩, h3, h4⟩ => ⟨i, h1, h2, h3, h4⟩),
        fun h => h.imp id (fun ⟨i, h1, h2, h3, h4⟩ => ⟨i, ⟨h1, h2⟩, h3, h4⟩)⟩
    have hpos_valid : ∀ a b, (a, b) ∈ posE → 0 < (f.getD a []).getD b 0 := by
      intro a b hmem
      obtain ⟨i, hilt, himod, rfl, rfl⟩ := (hpos_mem a b).mp hmem
      have h1 := (Graph.adjBool_eq_true_iff _ _ _).mp (hPadj i hilt)
      have h2 := ((deleteBipEdge_adj_iff nA H a' b' _ _).mp h1).1
      have hside := (hPside i (by omega)).1 himod
      rcases (supportGraphOfAlloc_adj_iff nA nB f _ _).mp h2 with ⟨_, _, _, hp⟩ | ⟨_, hge, _, _⟩
      · exact hp
      · omega
    have hneg_valid : ∀ a b, (a, b) ∈ negE → 0 < (f.getD a []).getD b 0 := by
      intro a b hmem
      rcases (hneg_mem a b).mp hmem with ⟨rfl, rfl⟩ | ⟨i, hilt, himod, rfl, rfl⟩
      · exact hpos₀
      · have h1 := (Graph.adjBool_eq_true_iff _ _ _).mp (hPadj i (by omega))
        have h2 := ((deleteBipEdge_adj_iff nA H a' b' _ _).mp h1).1
        have hside := (hPside i (by omega)).2 himod
        rcases (supportGraphOfAlloc_adj_iff nA nB f _ _).mp h2 with ⟨hlt, _, _, _⟩ | ⟨_, _, _, hp⟩
        · omega
        · exact hp
    have hdisj : ∀ a b, (a, b) ∈ posE → (a, b) ∉ negE := by
      intro a b hpos hneg
      obtain ⟨i, hilt, himod, rfl, hb1⟩ := (hpos_mem a b).mp hpos
      have hi1_side := (hPside (i + 1) (by omega)).2 (by omega)
      rcases (hneg_mem _ b).mp hneg with ⟨ha0, hb0⟩ | ⟨j, hjlt, hjmod, haj, hbj⟩
      · have hi0 : i = 0 := hPinj (by omega) (Nat.zero_le d) (ha0.trans hP0.symm)
        subst hi0
        rw [Nat.zero_add] at hb1 hi1_side
        have h1d : P.getD 1 0 = P.getD d 0 := by rw [hPd]; omega
        have := hPinj (by omega) le_rfl h1d
        omega
      · have hj_side := (hPside j (by omega)).2 hjmod
        have hEq1 : P.getD (i + 1) 0 = P.getD j 0 := by omega
        have hij : i + 1 = j := hPinj (by omega) (by omega) hEq1
        have hEq2 := hPinj (by omega) (by omega) haj.symm
        omega
    -- Properties of the minimum weight `c` over `negE`.
    have hfold_min : ∀ (L : List (ℕ × ℕ)) (init : ℕ),
        (∀ e ∈ L, L.foldl (fun acc e => let w := (f.getD e.1 []).getD e.2 0;
            if decide (w ≤ acc) then w else acc) init ≤ (f.getD e.1 []).getD e.2 0) ∧
        L.foldl (fun acc e => let w := (f.getD e.1 []).getD e.2 0;
            if decide (w ≤ acc) then w else acc) init ≤ init ∧
        (L.foldl (fun acc e => let w := (f.getD e.1 []).getD e.2 0;
            if decide (w ≤ acc) then w else acc) init = init ∨
          ∃ e ∈ L, L.foldl (fun acc e => let w := (f.getD e.1 []).getD e.2 0;
            if decide (w ≤ acc) then w else acc) init = (f.getD e.1 []).getD e.2 0) := by
      intro L
      induction L with
      | nil => intro init; exact ⟨fun _ h => absurd h (by simp), le_rfl, Or.inl rfl⟩
      | cons e₀ tl ih =>
        intro init
        set w₀ := (f.getD e₀.1 []).getD e₀.2 0
        set init' := if decide (w₀ ≤ init) then w₀ else init
        obtain ⟨h1, h2, h3⟩ := ih init'
        have hinit'_le_init : init' ≤ init := by
          dsimp [init']
          by_cases h : w₀ ≤ init
          · simp [h]
          · simp [h]
        have hinit'_le_w0 : init' ≤ w₀ := by
          dsimp [init']
          by_cases h : w₀ ≤ init
          · simp [h]
          · simp [h]; omega
        refine ⟨fun e he => ?_, h2.trans hinit'_le_init, ?_⟩
        · rcases List.mem_cons.mp he with rfl | htl
          · exact h2.trans hinit'_le_w0
          · exact h1 e htl
        · rcases h3 with heq | ⟨e, he, heq⟩
          · dsimp [init'] at heq
            by_cases hle : w₀ ≤ init
            · simp only [hle, decide_true, ↓reduceIte] at heq
              refine Or.inr ⟨e₀, List.mem_cons_self, ?_⟩
              rw [List.foldl_cons]
              dsimp only
              rw [decide_eq_true hle]
              exact heq
            · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at heq
              left
              rw [List.foldl_cons]
              dsimp only
              rw [decide_eq_false hle]
              exact heq
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, heq⟩
    obtain ⟨hc_le, _, hc_att⟩ := hfold_min negE ((f.getD a' []).getD b' 0)
    have hc_exists : ∃ e ∈ negE, (f.getD e.1 []).getD e.2 0 = c := by
      rcases hc_att with heq | ⟨e, he, heq⟩
      · exact ⟨(a', b'), List.mem_cons_self, heq.symm⟩
      · exact ⟨e, he, heq.symm⟩
    have hc_pos : 0 < c := by
      obtain ⟨⟨ae, be⟩, he, hceq⟩ := hc_exists
      exact hceq ▸ hneg_valid ae be he
    have hf'_eval : ∀ (a : Fin nA) (b : Fin nB),
        allocFn nA nB f' a b =
          if (a.1, b.1) ∈ negE then allocFn nA nB f a b - c
          else if (a.1, b.1) ∈ posE then allocFn nA nB f a b + c
          else allocFn nA nB f a b := by
      intro a b
      have hrow : f'.getD a.1 [] = (List.range nB).map fun b' =>
          if negE.any fun e => decide (e.1 = a.1) && decide (e.2 = b') then
            (f.getD a.1 []).getD b' 0 - c
          else if posE.any fun e => decide (e.1 = a.1) && decide (e.2 = b') then
            (f.getD a.1 []).getD b' 0 + c
          else (f.getD a.1 []).getD b' 0 := by
        rw [hf'_eq, List.getD_eq_getElem _ _ (by simp [a.isLt]), List.getElem_map,
          List.getElem_range]
      dsimp only [allocFn]
      rw [hrow, List.getD_eq_getElem _ _ (by simp [b.isLt]), List.getElem_map, List.getElem_range]
      have hneg_any : (negE.any fun e => decide (e.1 = a.1) && decide (e.2 = b.1)) = true ↔
          (a.1, b.1) ∈ negE := by
        simp [List.any_eq_true]
      have hpos_any : (posE.any fun e => decide (e.1 = a.1) && decide (e.2 = b.1)) = true ↔
          (a.1, b.1) ∈ posE := by
        simp [List.any_eq_true]
      by_cases hn : (a.1, b.1) ∈ negE
      · simp only [hneg_any.mpr hn, hn, ↓reduceIte]
      · by_cases hp : (a.1, b.1) ∈ posE
        · simp only [Bool.eq_false_iff.mpr (mt hneg_any.mp hn), hpos_any.mpr hp, hn, hp,
            Bool.false_eq_true, ↓reduceIte]
        · simp only [Bool.eq_false_iff.mpr (mt hneg_any.mp hn),
            Bool.eq_false_iff.mpr (mt hpos_any.mp hp), hn, hp, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by rw [hf'_eq]; simp, fun row hrow => by
        rw [hf'_eq] at hrow; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow; simp,
      ?_, ?_, ?_, Or.inr ?_⟩
    · intro a b h0
      rw [hf'_eval]
      dsimp only [allocFn] at h0
      have hnn : (a.1, b.1) ∉ negE := fun h => by have := hneg_valid a.1 b.1 h; omega
      have hnp : (a.1, b.1) ∉ posE := fun h => by have := hpos_valid a.1 b.1 h; omega
      simp only [hnn, hnp, ↓reduceIte]
      exact h0
    · -- Row sums preserved.
      intro a
      simp_rw [hf'_eval]
      by_cases hex : ∃ i < d, i % 2 = 0 ∧ P.getD i 0 = a.1
      · obtain ⟨i, hilt, himod, hPa⟩ := hex
        have hi1_side := (hPside (i + 1) (by omega)).2 (by omega)
        let bPos : Fin nB := ⟨P.getD (i + 1) 0 - nA, by omega⟩
        let bNeg : Fin nB := if hi0 : i = 0 then ⟨b', hb'⟩
          else ⟨P.getD (i - 1) 0 - nA, by have := (hPside (i - 1) (by omega)).2 (by omega); omega⟩
        have hbne : bPos ≠ bNeg := by
          intro heq
          have hv := congrArg Fin.val heq
          by_cases hi0 : i = 0
          · subst hi0
            simp only [bPos, bNeg, ↓reduceDIte, Nat.zero_add] at hv
            rw [Nat.zero_add] at hi1_side
            have h1d : P.getD 1 0 = P.getD d 0 := by rw [hPd]; omega
            have := hPinj (by omega) le_rfl h1d
            omega
          · simp only [bPos, bNeg, hi0, ↓reduceDIte] at hv
            have hm1 := (hPside (i - 1) (by omega)).2 (by omega)
            have hEq : P.getD (i + 1) 0 = P.getD (i - 1) 0 := by omega
            have := hPinj (by omega) (by omega) hEq
            omega
        have hpos_iff : ∀ b : Fin nB, (a.1, b.1) ∈ posE ↔ b = bPos := fun b => by
          rw [hpos_mem]
          constructor
          · rintro ⟨j, hjlt, _, hPj, hbj⟩
            have hij : j = i := hPinj (by omega) (by omega) (hPj.trans hPa.symm)
            subst hij; exact Fin.ext hbj.symm
          · rintro rfl; exact ⟨i, hilt, himod, hPa, rfl⟩
        have hneg_iff : ∀ b : Fin nB, (a.1, b.1) ∈ negE ↔ b = bNeg := fun b => by
          rw [hneg_mem]
          constructor
          · rintro (⟨haeq, rfl⟩ | ⟨j, hjlt, _, hPj, hbj⟩)
            · have hi0 : i = 0 := hPinj (by omega) (Nat.zero_le d) (hPa.trans (haeq.trans hP0.symm))
              simp [bNeg, hi0]
            · have hij : j + 1 = i := hPinj (by omega) (by omega) (hPj.trans hPa.symm)
              have hi0 : i ≠ 0 := by omega
              have hjeq : j = i - 1 := by omega
              subst hjeq
              exact Fin.ext (by simp only [bNeg, hi0, ↓reduceDIte]; exact hbj.symm)
          · rintro rfl
            by_cases hi0 : i = 0
            · subst hi0; left; exact ⟨hPa.symm.trans hP0, by simp [bNeg]⟩
            · right
              refine ⟨i - 1, by omega, by omega, by rwa [Nat.sub_add_cancel (by omega)],
                by simp [bNeg, hi0]⟩
        have hcle : c ≤ allocFn nA nB f a bNeg := hc_le (a.1, bNeg.1) ((hneg_iff bNeg).mpr rfl)
        simpa [hneg_iff, hpos_iff] using
          fin_sum_shift_pair (allocFn nA nB f a) bPos bNeg c hbne hcle
      · refine Finset.sum_congr rfl fun b _ => ?_
        have hnp : (a.1, b.1) ∉ posE := fun hp => by
          obtain ⟨i, hilt, himod, hPa, _⟩ := (hpos_mem a.1 b.1).mp hp
          exact hex ⟨i, hilt, himod, hPa⟩
        have hnn : (a.1, b.1) ∉ negE := fun hn => by
          rcases (hneg_mem a.1 b.1).mp hn with ⟨rfl, _⟩ | ⟨j, hjlt, hjmod, hPj, _⟩
          · exact hex ⟨0, by omega, by omega, hP0⟩
          · exact hex ⟨j + 1, hjlt, by omega, hPj⟩
        simp [hnn, hnp]
    · -- Column sums preserved.
      intro b
      simp_rw [hf'_eval]
      by_cases hex : ∃ i < d, i % 2 = 1 ∧ P.getD i 0 = nA + b.1
      · obtain ⟨i, hilt, himod, hPb⟩ := hex
        have hm1_side := (hPside (i - 1) (by omega)).1 (by omega)
        let aPos : Fin nA := ⟨P.getD (i - 1) 0, hm1_side⟩
        let aNeg : Fin nA := ⟨P.getD (i + 1) 0, (hPside (i + 1) (by omega)).1 (by omega)⟩
        have hane : aPos ≠ aNeg := by
          intro heq
          have := hPinj (by omega) (by omega) (congrArg Fin.val heq)
          omega
        have hpos_iff : ∀ a : Fin nA, (a.1, b.1) ∈ posE ↔ a = aPos := fun a => by
          rw [hpos_mem]
          constructor
          · rintro ⟨j, hjlt, hjmod, hPj, hbj⟩
            have hj1_side := (hPside (j + 1) (by omega)).2 (by omega)
            have hji : j + 1 = i := hPinj (by omega) (by omega) (by omega)
            have hjeq : j = i - 1 := by omega
            subst hjeq; exact Fin.ext hPj.symm
          · rintro rfl
            exact ⟨i - 1, by omega, by omega, rfl, by
              rw [Nat.sub_add_cancel (by omega), hPb]; omega⟩
        have hneg_iff : ∀ a : Fin nA, (a.1, b.1) ∈ negE ↔ a = aNeg := fun a => by
          rw [hneg_mem]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨j, hjlt, hjmod, hPj, hbj⟩)
            · have hid : i = d := hPinj (by omega) le_rfl (hPb.trans hPd.symm)
              omega
            · have hj_side := (hPside j (by omega)).2 hjmod
              have hji : j = i := hPinj (by omega) (by omega) (by omega)
              subst hji; exact Fin.ext hPj.symm
          · rintro rfl
            right; exact ⟨i, by omega, himod, rfl, by rw [hPb]; omega⟩
        have hcle : c ≤ allocFn nA nB f aNeg b := hc_le (aNeg.1, b.1) ((hneg_iff aNeg).mpr rfl)
        simpa [hneg_iff, hpos_iff] using
          fin_sum_shift_pair (fun a => allocFn nA nB f a b) aPos aNeg c hane hcle
      · by_cases hbb' : b.1 = b'
        · -- `b = b'` corresponds to `P[d] = nA + b'`.
          have hm1_side := (hPside (d - 1) (by omega)).1 (by omega)
          let aPos : Fin nA := ⟨P.getD (d - 1) 0, hm1_side⟩
          let aNeg : Fin nA := ⟨a', ha'⟩
          have hane : aPos ≠ aNeg := by
            intro heq
            have := hPinj (by omega) (Nat.zero_le d) ((congrArg Fin.val heq).trans hP0.symm)
            omega
          have hpos_iff : ∀ a : Fin nA, (a.1, b.1) ∈ posE ↔ a = aPos := fun a => by
            rw [hpos_mem]
            constructor
            · rintro ⟨j, hjlt, hjmod, hPj, hbj⟩
              have hj1_side := (hPside (j + 1) (by omega)).2 (by omega)
              have hjd : j + 1 = d := hPinj (by omega) le_rfl (by rw [hPd]; omega)
              have hjeq : j = d - 1 := by omega
              subst hjeq; exact Fin.ext hPj.symm
            · rintro rfl
              exact ⟨d - 1, by omega, by omega, rfl, by
                rw [Nat.sub_add_cancel (by omega), hPd]; omega⟩
          have hneg_iff : ∀ a : Fin nA, (a.1, b.1) ∈ negE ↔ a = aNeg := fun a => by
            rw [hneg_mem]
            constructor
            · rintro (⟨rfl, _⟩ | ⟨j, hjlt, hjmod, _, hbj⟩)
              · rfl
              · have hj_side := (hPside j (by omega)).2 hjmod
                have hjd : j = d := hPinj (by omega) le_rfl (by rw [hPd]; omega)
                omega
            · rintro rfl; left; exact ⟨rfl, hbb'⟩
          have hcle : c ≤ allocFn nA nB f aNeg b := hc_le (aNeg.1, b.1) ((hneg_iff aNeg).mpr rfl)
          simpa [hneg_iff, hpos_iff] using
            fin_sum_shift_pair (fun a => allocFn nA nB f a b) aPos aNeg c hane hcle
        · refine Finset.sum_congr rfl fun a _ => ?_
          have hnp : (a.1, b.1) ∉ posE := fun hp => by
            obtain ⟨j, hjlt, hjmod, _, hbj⟩ := (hpos_mem a.1 b.1).mp hp
            have hj1_side := (hPside (j + 1) (by omega)).2 (by omega)
            by_cases hjd : j + 1 = d
            · rw [hjd, hPd] at hbj; omega
            · exact hex ⟨j + 1, by omega, by omega, by omega⟩
          have hnn : (a.1, b.1) ∉ negE := fun hn => by
            rcases (hneg_mem a.1 b.1).mp hn with ⟨_, hbe⟩ | ⟨j, hjlt, hjmod, _, hbj⟩
            · exact hbb' hbe
            · have hj_side := (hPside j (by omega)).2 hjmod
              exact hex ⟨j, by omega, hjmod, by omega⟩
          simp [hnn, hnp]
    · -- Support card strictly decreases.
      simp only [allocSupportCard]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · rintro ⟨a, b⟩ hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        rw [hf'_eval] at hmem
        by_cases hn : (a.1, b.1) ∈ negE
        · exact hneg_valid a.1 b.1 hn
        · by_cases hp : (a.1, b.1) ∈ posE
          · exact hpos_valid a.1 b.1 hp
          · simpa [hn, hp] using hmem
      · intro heq
        obtain ⟨⟨ae, be⟩, hmem_neg, hceq⟩ := hc_exists
        have hae : ae < nA := by
          rcases (hneg_mem ae be).mp hmem_neg with ⟨rfl, _⟩ | ⟨j, hjlt, hjmod, rfl, _⟩
          · exact ha'
          · exact (hPside (j + 1) (by omega)).1 (by omega)
        have hbe : be < nB := by
          rcases (hneg_mem ae be).mp hmem_neg with ⟨_, rfl⟩ | ⟨j, hjlt, hjmod, _, rfl⟩
          · exact hb'
          · have := (hPside j (by omega)).2 hjmod; omega
        have hin : (⟨ae, hae⟩, ⟨be, hbe⟩) ∈ Finset.univ.filter
            (fun p : Fin nA × Fin nB => 0 < allocFn nA nB f p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg_valid ae be hmem_neg⟩
        rw [← heq, Finset.mem_filter] at hin
        have hpos_f' : 0 < allocFn nA nB f' ⟨ae, hae⟩ ⟨be, hbe⟩ := hin.2
        have hzero : allocFn nA nB f' ⟨ae, hae⟩ ⟨be, hbe⟩ = 0 := by
          rw [hf'_eval]
          simp only [hmem_neg, ↓reduceIte, allocFn, hceq, Nat.sub_self]
        omega

/-- **Correctness of executable Lemma 1**: `acyclicAlloc nA nB f` outputs an
`nA × nB` allocation preserving edge support, capacity constraints, demand constraints, and every
row/column sum, whose positive-weight support graph is acyclic. -/
theorem acyclicAlloc_spec {nA nB : ℕ} {G : SimpleGraph (Fin nA ⊕ Fin nB)}
    {w_a : Fin nA → ℕ} {w_b : Fin nB → ℕ} {f : List (List ℕ)}
    (hf : IsEdgeWeight G (allocFn nA nB f))
    (hcap : SatisfiesCapacity w_b (allocFn nA nB f))
    (hdem : SatisfiesDemand w_a (allocFn nA nB f)) :
    let f' := acyclicAlloc nA nB f
    f'.length = nA ∧ (∀ row ∈ f', row.length = nB) ∧
    IsEdgeWeight G (allocFn nA nB f') ∧
    SatisfiesCapacity w_b (allocFn nA nB f') ∧
    SatisfiesDemand w_a (allocFn nA nB f') ∧
    (∀ a, ∑ b, allocFn nA nB f' a b = ∑ b, allocFn nA nB f a b) ∧
    (∀ b, ∑ a, allocFn nA nB f' a b = ∑ a, allocFn nA nB f a b) ∧
    (supportGraph (allocFn nA nB f')).IsAcyclic := by
  intro f'
  have hnorm_fn : ∀ a b, allocFn nA nB (normAlloc nA nB f) a b = allocFn nA nB f a b := by
    intro a b
    have hrow : (normAlloc nA nB f).getD a.1 [] =
        (List.range nB).map fun b' => (f.getD a.1 []).getD b' 0 := by
      rw [normAlloc, List.getD_eq_getElem _ _ (by simp [a.isLt]), List.getElem_map,
        List.getElem_range]
    dsimp only [allocFn]
    rw [hrow, List.getD_eq_getElem _ _ (by simp [b.isLt]), List.getElem_map, List.getElem_range]
  have hiter : ∀ k,
      let fk := (acyclicAllocStep nA nB)^[k] (normAlloc nA nB f)
      fk.length = nA ∧ (∀ row ∈ fk, row.length = nB) ∧
      (∀ a b, allocFn nA nB f a b = 0 → allocFn nA nB fk a b = 0) ∧
      (∀ a, ∑ b, allocFn nA nB fk a b = ∑ b, allocFn nA nB f a b) ∧
      (∀ b, ∑ a, allocFn nA nB fk a b = ∑ a, allocFn nA nB f a b) ∧
      ((supportGraph (allocFn nA nB fk)).IsAcyclic ∨
        allocSupportCard nA nB fk + k ≤ allocSupportCard nA nB f) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [normAlloc], fun row hrow => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrow; simp,
        fun a b h => by simp only [Function.iterate_zero, id_eq]; rw [hnorm_fn]; exact h,
        fun a => Finset.sum_congr rfl fun b _ => by
          simp only [Function.iterate_zero, id_eq]; exact hnorm_fn a b,
        fun b => Finset.sum_congr rfl fun a _ => by
          simp only [Function.iterate_zero, id_eq]; exact hnorm_fn a b,
        Or.inr (by simp [allocSupportCard, hnorm_fn])⟩
    | succ k ih =>
      obtain ⟨hlen, hrows, hsupp, hrow, hcol, hprog⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hlen', hrows', hsupp', hrow', hcol', hstep⟩ := acyclicAllocStep_spec hlen hrows
      refine ⟨hlen', hrows', fun a b h => hsupp' a b (hsupp a b h),
        fun a => (hrow' a).trans (hrow a), fun b => (hcol' b).trans (hcol b), ?_⟩
      have hnot_some_of_acyc : ∀ (g : List (List ℕ)),
          (supportGraph (allocFn nA nB g)).IsAcyclic → findCycleEdge nA nB g = none := by
        intro g hacyc_g
        cases hfe : findCycleEdge nA nB g with
        | none => rfl
        | some p =>
          exfalso
          have hp_pred := List.find?_some hfe
          have hp_mem := List.mem_of_find?_eq_some hfe
          simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hp_mem
          obtain ⟨a', ha', b', hb', hpeq⟩ := hp_mem
          subst hpeq
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hp_pred
          obtain ⟨hpos', v', hv', hveq⟩ := hp_pred
          have hr := (mem_reachIn_iff (List.mem_range.mpr (by omega))).mp (hveq ▸ hv')
          obtain ⟨_, ⟨w⟩⟩ := hr
          let iso := supportGraphIso nA nB g
          let hom : ((deleteBipEdge nA (supportGraphOfAlloc nA nB g) a' b').toSimpleGraph.induce
              {x | x ∈ List.range (nA + nB)}) →g (supportGraph (allocFn nA nB g)) :=
            ⟨fun x => iso.symm x, fun h => iso.symm.map_rel_iff.mpr
              ((deleteBipEdge_adj_iff nA _ a' b' _ _).mp h).1⟩
          let w' := (w.map hom).toPath
          have he_not : s(Sum.inl ⟨a', ha'⟩, Sum.inr ⟨b', hb'⟩) ∉ w'.1.edges := by
            intro hmem
            have hmem2 := SimpleGraph.Walk.edges_toPath_subset_edges (w.map hom) hmem
            rw [SimpleGraph.Walk.edges_map] at hmem2
            obtain ⟨e, hew, he_eq⟩ := List.mem_map.mp hmem2
            rcases e with ⟨x, y⟩
            have hxy : ((deleteBipEdge nA (supportGraphOfAlloc nA nB g) a' b').toSimpleGraph.induce
                {x | x ∈ List.range (nA + nB)}).Adj x y := w.edges_subset_edgeSet hew
            have hnot := ((deleteBipEdge_adj_iff nA _ a' b' x.1 y.1).mp hxy).2
            have he_eq' : s(hom x, hom y) = s(Sum.inl ⟨a', ha'⟩, Sum.inr ⟨b', hb'⟩) := by
              simpa using he_eq
            rw [Sym2.eq_iff] at he_eq'
            rcases he_eq' with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact hnot (Or.inl ⟨congrArg Subtype.val ((iso.symm_apply_eq).mp hx),
                congrArg Subtype.val ((iso.symm_apply_eq).mp hy)⟩)
            · exact hnot (Or.inr ⟨congrArg Subtype.val ((iso.symm_apply_eq).mp hx),
                congrArg Subtype.val ((iso.symm_apply_eq).mp hy)⟩)
          have hstart : iso.symm ⟨a', List.mem_range.mpr (by omega)⟩ = .inl ⟨a', ha'⟩ := by
            simp [iso, supportGraphIso, ha']
          have hend : iso.symm ⟨nA + b', List.mem_range.mpr (by omega)⟩ = .inr ⟨b', hb'⟩ := by
            simp [iso, supportGraphIso, show ¬ (nA + b' < nA) by omega]
          let p' := w'.1.copy hstart hend
          have hp'_path : p'.IsPath := by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
            exact w'.2.support_nodup
          have he_not' : s(Sum.inr ⟨b', hb'⟩, Sum.inl ⟨a', ha'⟩) ∉ p'.edges := by
            rw [Sym2.eq_swap]; simpa [p'] using he_not
          have hadj' : (supportGraph (allocFn nA nB g)).Adj (.inr ⟨b', hb'⟩) (.inl ⟨a', ha'⟩) :=
            hpos'
          have hcyc' : (SimpleGraph.Walk.cons hadj' p').IsCycle :=
            (SimpleGraph.Walk.cons_isCycle_iff p' hadj').mpr ⟨hp'_path, he_not'⟩
          exact hacyc_g _ hcyc'
      rcases hprog with hacyc | hle
      · left
        have hfe := hnot_some_of_acyc _ hacyc
        simpa [acyclicAllocStep, hfe] using hacyc
      · rcases hstep with hacyc | hlt
        · left
          have hfe := hnot_some_of_acyc _ hacyc
          simpa [acyclicAllocStep, hfe] using hacyc
        · right; omega
  have hiter_fin := hiter (nA * nB)
  change f'.length = nA ∧ (∀ row ∈ f', row.length = nB) ∧
      (∀ a b, allocFn nA nB f a b = 0 → allocFn nA nB f' a b = 0) ∧
      (∀ a, ∑ b, allocFn nA nB f' a b = ∑ b, allocFn nA nB f a b) ∧
      (∀ b, ∑ a, allocFn nA nB f' a b = ∑ a, allocFn nA nB f a b) ∧
      ((supportGraph (allocFn nA nB f')).IsAcyclic ∨
        allocSupportCard nA nB f' + nA * nB ≤ allocSupportCard nA nB f) at hiter_fin
  obtain ⟨hlen, hrows, hsupp, hrow, hcol, hprog⟩ := hiter_fin
  have hacyc : (supportGraph (allocFn nA nB f')).IsAcyclic := by
    rcases hprog with h | hle
    · exact h
    · have hcard_le : allocSupportCard nA nB f ≤ nA * nB := by
        simpa [allocSupportCard] using Finset.card_le_univ
          (Finset.univ.filter fun p : Fin nA × Fin nB => 0 < allocFn nA nB f p.1 p.2)
      have hcard0 : allocSupportCard nA nB f' = 0 := by omega
      intro v p hp
      cases p with
      | nil => exact hp.ne_nil rfl
      | @cons v w _ hadj _ =>
        have hpos : ∃ a b, 0 < allocFn nA nB f' a b := by
          cases v with
          | inl a => cases w with
            | inl a' => exact absurd hadj ((isBipartiteOn_supportGraph _).not_adj_inl a a')
            | inr b => exact ⟨a, b, hadj⟩
          | inr b => cases w with
            | inl a => exact ⟨a, b, hadj⟩
            | inr b' => exact absurd hadj ((isBipartiteOn_supportGraph _).not_adj_inr b b')
        obtain ⟨a, b, hpos⟩ := hpos
        have hmem : (a, b) ∈ Finset.univ.filter
            (fun p : Fin nA × Fin nB => 0 < allocFn nA nB f' p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        have hpos_card : 0 < allocSupportCard nA nB f' := Finset.card_pos.mpr ⟨(a, b), hmem⟩
        omega
  refine ⟨hlen, hrows, ?_, ?_, ?_, hrow, hcol, hacyc⟩
  · rw [isEdgeWeight_iff] at hf ⊢
    exact fun a b hna => hsupp a b (hf a b hna)
  · rw [satisfiesCapacity_iff] at hcap ⊢
    intro b; rw [hcol b]; exact hcap b
  · rw [satisfiesDemand_iff] at hdem ⊢
    intro a; rw [hrow a]; exact hdem a

end AcyclicCorrectness

end Papers.arxiv_1610_04711
