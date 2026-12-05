module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Hema, K. S. Easwarakumar, "An Optimal
   Algorithm for Range Search on Multidimensional Points", arXiv:1607.00208,
   https://arxiv.org/abs/1607.00208, DOI: https://doi.org/10.3923/ajit.2016.1723.1730. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.DataStructure.AVLTree.Basic
public import CslibFrontier.DataStructure.AVLTree.Erase
public import CslibFrontier.DataStructure.OrderedSet.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1607_00208.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-!
# Multi-Level BITS kd-Trees: Structure, Height, Space, and AVL Updates (`arXiv:1607.00208`)

This module formalizes the multi-level `BITS` `k`d-tree from Section 2.3 (Definition 6,
`main.tex:151-168`) and proves its sound structural, height, space, and AVL
deletion/insertion properties using `Cslib.DataStructure.AVLTree`:

- `avlInorder_sorted`, `avlInorder_nodup`, `mem_avlInorder_iff`: inorder traversal of any valid
  `AVLTree` yields the strictly sorted, duplicate-free sequence of stored keys (`main.tex:103-104`).
- `BitsKDTree`: `k`-level structure storing `S_1, …, S_k` in valid `AVLTree (LexPoint j)` trees.
- `BitsKDTree.crossLink`, `crossLink_exists`, `rootCrossLink_eq_head?`,
  `fiber_contiguous_inorder`: exact verification of cross links, unique level-1 cross-link node,
  and contiguous collinear fibers (Definition 6, items 2–5, `main.tex:158-165`).
- `BitsKDTree.level_height_le`: logarithmic height `≤ 2 * Nat.log 2 (n + 1)` at every level
  (`main.tex:165`).
- `BitsKDTree.totalNodes_le`, `BitsKDTree.totalNodes_2d_le`, `BitsKDTree.totalCrossLinks_le`:
  linear `O_k(n)` space bounds for tree nodes and cross links (space halves of Lemma 1,
  `main.tex:187-188`, and Lemma `\ref{t1}`, `main.tex:201-208`).
- `BitsKDTree.delete`, `mem_delete_points`, `deleteVisits_le`: exact deletion in
  `≤ 2 k log₂(n + 1)` node visits (sound `O(log n)` deletion half of Lemma `\ref{ins}`,
  `main.tex:235-240`).
- `BitsKDTree.insert`, `mem_insert_points`, `insertVisits_le`: exact AVL insertion in
  `≤ 2 k log₂(n + 1)` node visits (honest logarithmic bound; the claimed `Θ(1)` insertion and
  `O(n)` construction bounds are refuted in `LowerBounds.lean`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1607_00208

open Cslib.DataStructure Cslib.DataStructure.OrderedSet

/-! ## Inorder Traversal & Build Lemmas for `Cslib.DataStructure.AVLTree` -/

section AVLInorder

variable {α : Type*} [LinearOrder α]

/-- Membership in `avlInorder t` agrees with membership in `AVLTree.elements t`. -/
theorem mem_avlInorder_iff {t : AVLTree α} {x : α} :
    x ∈ avlInorder t ↔ x ∈ AVLTree.elements t := by
  induction t with
  | nil => simp only [avlInorder_nil, AVLTree.elements_nil, List.not_mem_nil, Finset.notMem_empty]
  | node a h l r ihl ihr =>
    simp only [avlInorder_node, List.mem_append, List.mem_singleton, AVLTree.mem_elements_node,
      ihl, ihr]
    tauto

/-- For any ordered `AVLTree`, its inorder sequence is strictly increasing (`main.tex:104`). -/
theorem avlInorder_sorted {t : AVLTree α} (ho : AVLTree.Ordered t) :
    (avlInorder t).Pairwise (· < ·) := by
  induction t with
  | nil => exact List.Pairwise.nil
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hl_lt, hr_gt⟩ := ho
    rw [avlInorder_node, List.pairwise_append]
    refine ⟨?_, ihr hor, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨ihl hol, List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      exact hl_lt x (mem_avlInorder_iff.mp hx)
    · intro x hx y hy
      rw [List.mem_append, List.mem_singleton] at hx
      have hy' : y ∈ AVLTree.elements r := mem_avlInorder_iff.mp hy
      rcases hx with hxl | rfl
      · exact (hl_lt x (mem_avlInorder_iff.mp hxl)).trans (hr_gt y hy')
      · exact hr_gt y hy'

/-- For any ordered `AVLTree`, all stored keys in `avlInorder t` are pairwise distinct
(`main.tex:103`). -/
theorem avlInorder_nodup {t : AVLTree α} (ho : AVLTree.Ordered t) :
    (avlInorder t).Nodup :=
  (avlInorder_sorted ho).imp fun h ↦ ne_of_lt h

/-- The `toFinset` of `avlInorder t` equals `AVLTree.elements t`. -/
theorem avlInorder_toFinset (t : AVLTree α) :
    (avlInorder t).toFinset = AVLTree.elements t := by
  ext x
  simp only [List.mem_toFinset, mem_avlInorder_iff]

/-- The head of `avlInorder t` agrees with `OrderedSet.least (AVLTree.elements t)` for ordered
AVL trees (`main.tex:159`). -/
theorem avlInorder_head?_eq_least {t : AVLTree α} (ho : AVLTree.Ordered t) :
    (avlInorder t).head? = OrderedSet.least (AVLTree.elements t) := by
  apply OrderedSet.LeastResult.eq_least
  cases hxs : avlInorder t with
  | nil =>
    simp only [List.head?_nil, LeastResult]
    ext x
    simp only [Finset.notMem_empty, ← mem_avlInorder_iff, hxs, List.not_mem_nil]
  | cons a rest =>
    simp only [List.head?_cons, LeastResult]
    have hsort := avlInorder_sorted ho
    rw [hxs, List.pairwise_cons] at hsort
    refine ⟨mem_avlInorder_iff.mp (hxs ▸ List.mem_cons_self), ?_⟩
    intro y hy
    have hy' : y ∈ a :: rest := hxs ▸ mem_avlInorder_iff.mpr hy
    rw [List.mem_cons] at hy'
    rcases hy' with rfl | hrest
    · exact le_rfl
    · exact le_of_lt (hsort.1 y hrest)

/-- Construct a valid `AVLTree` from a list by repeated `AVLTree.insert`. -/
@[expose] def avlBuildList (xs : List α) : AVLTree α :=
  xs.foldl (fun t x ↦ AVLTree.insert x t) .nil

private theorem avlBuildList_valid_aux (xs : List α) (t : AVLTree α) (ht : t.Valid) :
    (xs.foldl (fun acc x ↦ AVLTree.insert x acc) t).Valid := by
  induction xs generalizing t with
  | nil => exact ht
  | cons x xs ih => exact ih (AVLTree.insert x t) (AVLTree.valid_insert ht x)

private theorem avlBuildList_elements_aux (xs : List α) (t : AVLTree α) :
    (xs.foldl (fun acc x ↦ AVLTree.insert x acc) t).elements = t.elements ∪ xs.toFinset := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, AVLTree.elements_insert, List.toFinset_cons]
    ext y
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

/-- `avlBuildList xs` always produces a valid height-balanced ordered AVL tree. -/
theorem avlBuildList_valid (xs : List α) : (avlBuildList xs).Valid :=
  avlBuildList_valid_aux xs .nil AVLTree.valid_nil

/-- `avlBuildList xs` stores exactly the set of elements of `xs`. -/
@[simp]
theorem avlBuildList_elements (xs : List α) : (avlBuildList xs).elements = xs.toFinset := by
  rw [avlBuildList]
  simpa only [AVLTree.elements_nil, Finset.empty_union] using avlBuildList_elements_aux xs .nil

/-- Noncomputably build a valid `AVLTree` storing a `Finset α`. -/
noncomputable def avlBuild (S : Finset α) : AVLTree α :=
  avlBuildList S.toList

/-- `avlBuild S` is always a valid AVL tree. -/
theorem avlBuild_valid (S : Finset α) : (avlBuild S).Valid :=
  avlBuildList_valid S.toList

/-- `avlBuild S` stores exactly `S`. -/
@[simp]
theorem avlBuild_elements (S : Finset α) : (avlBuild S).elements = S := by
  rw [avlBuild, avlBuildList_elements]
  ext x
  simp only [List.mem_toFinset, Finset.mem_toList]

/-- Total node visits performed when building an `AVLTree` via sequential `AVLTree.insert`. -/
@[expose] def avlBuildVisitsAux (xs : List α) (t : AVLTree α) : ℕ :=
  match xs with
  | [] => 0
  | x :: rest => AVLTree.searchVisits x t + avlBuildVisitsAux rest (AVLTree.insert x t)

/-- Total node visits for `avlBuildList xs`. -/
@[expose] def avlBuildVisits (xs : List α) : ℕ :=
  avlBuildVisitsAux xs .nil

private theorem avlBuildVisitsAux_le (xs : List α) (t : AVLTree α) (ht : t.Valid) :
    avlBuildVisitsAux xs t ≤
      xs.length * (2 * Nat.log 2 (t.elements.card + xs.length + 1)) := by
  induction xs generalizing t with
  | nil => simp [avlBuildVisitsAux]
  | cons x rest ih =>
    simp only [avlBuildVisitsAux, List.length_cons]
    have hstep : AVLTree.searchVisits x t ≤ 2 * Nat.log 2 (t.elements.card + 1) :=
      (AVLTree.searchVisits_le_cachedHeight ht.heightConsistent x).trans
        ht.cachedHeight_le_two_mul_log
    have hstep' : AVLTree.searchVisits x t ≤
        2 * Nat.log 2 (t.elements.card + (rest.length + 1) + 1) :=
      hstep.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
    have hcard_ins : (AVLTree.insert x t).elements.card ≤ t.elements.card + 1 := by
      rw [AVLTree.elements_insert]
      exact Finset.card_insert_le x t.elements
    have hrest := ih (AVLTree.insert x t) (AVLTree.valid_insert ht x)
    have hrest' : avlBuildVisitsAux rest (AVLTree.insert x t) ≤
        rest.length * (2 * Nat.log 2 (t.elements.card + (rest.length + 1) + 1)) :=
      hrest.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2
        (Nat.log_mono_right (by omega))))
    calc
      AVLTree.searchVisits x t + avlBuildVisitsAux rest (AVLTree.insert x t)
        ≤ 2 * Nat.log 2 (t.elements.card + (rest.length + 1) + 1) +
            rest.length * (2 * Nat.log 2 (t.elements.card + (rest.length + 1) + 1)) :=
          Nat.add_le_add hstep' hrest'
      _ = (rest.length + 1) * (2 * Nat.log 2 (t.elements.card + (rest.length + 1) + 1)) := by
          ring

/-- Honest `O(n log n)` AVL tree construction node-visit bound. -/
theorem avlBuildVisits_le (xs : List α) :
    avlBuildVisits xs ≤ 2 * xs.length * Nat.log 2 (xs.length + 1) := by
  have h := avlBuildVisitsAux_le xs .nil AVLTree.valid_nil
  simp only [AVLTree.elements_nil, Finset.card_empty, zero_add] at h
  calc
    avlBuildVisits xs ≤ xs.length * (2 * Nat.log 2 (xs.length + 1)) := h
    _ = 2 * xs.length * Nat.log 2 (xs.length + 1) := by ring

end AVLInorder

/-! ## Multi-Level BITS kd-Tree Structure (Definition 6) -/

/-- A multi-level `BITS` `k`d-tree (`k ≥ 1`) storing a finite set `points ⊆ ℝ^k`
(Definition 6, `main.tex:151-163`): for each `1 ≤ j ≤ k`, level `j` maintains a
valid height-balanced ordered binary search tree (`Cslib.DataStructure.AVLTree`) whose stored keys
are the prefix set `S_j = levelSet points j` in lexicographic order. -/
structure BitsKDTree (k : ℕ) (hk : 1 ≤ k) where
  /-- The stored finite set `S ⊆ ℝ^k` of `k`-dimensional points. -/
  points : Finset (Point k)
  /-- Level trees `T_1, …, T_k`: `levels j` is the `(j + 1)`-st level tree `T_{j+1}`. -/
  levels : (j : Fin k) → AVLTree (LexPoint (j.val + 1))
  /-- Every level tree is a valid height-balanced ordered AVL tree. -/
  valid : ∀ j : Fin k, (levels j).Valid
  /-- Level `j + 1` stores the exact prefix set `S_{j+1}` (`main.tex:139, 157`). -/
  coherent : ∀ (j : Fin k) (q : LexPoint (j.val + 1)),
    q ∈ (levels j).elements ↔
      ofLex q ∈ levelSet points (j.val + 1) (Nat.succ_le_of_lt j.isLt)

namespace BitsKDTree

/-- Helper: lift a `Finset (Point m)` into `Finset (LexPoint m)`. -/
private noncomputable def toLexFinset {m : ℕ} (S : Finset (Point m)) : Finset (LexPoint m) := by
  classical
  exact S.image toLex

private theorem mem_toLexFinset {m : ℕ} (S : Finset (Point m)) (q : LexPoint m) :
    q ∈ toLexFinset S ↔ ofLex q ∈ S := by
  classical
  simp only [toLexFinset, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hq
    exact ⟨ofLex q, hq, rfl⟩

/-- Construct a valid `BitsKDTree` for any finite point set `S ⊆ ℝ^k` (`k ≥ 1`). -/
noncomputable def ofFinset {k : ℕ} (hk : 1 ≤ k) (S : Finset (Point k)) : BitsKDTree k hk where
  points := S
  levels j := avlBuild (toLexFinset (levelSet S (j.val + 1) (Nat.succ_le_of_lt j.isLt)))
  valid j := avlBuild_valid _
  coherent j q := by
    rw [avlBuild_elements, mem_toLexFinset]

/-- The point set stored in `BitsKDTree.ofFinset hk S` is `S`. -/
@[simp]
theorem ofFinset_points {k : ℕ} (hk : 1 ≤ k) (S : Finset (Point k)) :
    (ofFinset hk S).points = S := by
  rfl

/-- Membership of `q : LexPoint (j + 1)` in level `j` of a `BitsKDTree`. -/
theorem mem_level_elements_iff {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (j : Fin k)
    (q : LexPoint (j.val + 1)) :
    q ∈ (T.levels j).elements ↔
      ofLex q ∈ levelSet T.points (j.val + 1) (Nat.succ_le_of_lt j.isLt) :=
  T.coherent j q

/-- Number of nodes at level `j` equals `|S_{j+1}|`. -/
theorem level_numNodes_eq {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (j : Fin k) :
    (T.levels j).numNodes = (levelSet T.points (j.val + 1) (Nat.succ_le_of_lt j.isLt)).card := by
  rw [← AVLTree.card_elements (T.valid j).ordered]
  refine Finset.card_bij (fun q _ ↦ ofLex q) ?_ ?_ ?_
  · intro q hq
    exact (T.coherent j q).mp hq
  · intro q₁ _ q₂ _ h
    exact ofLex.injective h
  · intro p hp
    exact ⟨toLex p, (T.coherent j (toLex p)).mpr hp, rfl⟩

/-- Monotonicity of level node counts `N(T_i) ≤ N(T_j)` for `i ≤ j` (`main.tex:206`). -/
theorem level_numNodes_mono {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) {i j : Fin k}
    (hij : i ≤ j) : (T.levels i).numNodes ≤ (T.levels j).numNodes := by
  rw [T.level_numNodes_eq i, T.level_numNodes_eq j]
  exact card_levelSet_mono T.points (Nat.add_le_add_right hij 1) (Nat.succ_le_of_lt j.isLt)

/-- Top-level tree `T_k` has exact node count `N(T_k) = |S|` (`main.tex:206`). -/
theorem topLevel_numNodes {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) :
    (T.levels ⟨k - 1, by omega⟩).numNodes = T.points.card := by
  rw [T.level_numNodes_eq]
  symm
  refine Finset.card_bij (fun p _ ↦ pointHead p (k - 1 + 1) (by omega)) ?_ ?_ ?_
  · intro p hp
    exact mem_levelSet.mpr ⟨p, hp, rfl⟩
  · intro p₁ _ p₂ _ h
    funext i
    have hi : i.val < k - 1 + 1 := by omega
    exact congrFun h ⟨i.val, hi⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_levelSet.mp hq
    exact ⟨p, hp, rfl⟩

/-- Logarithmic height bound at every level (`main.tex:165`): every level tree `T_j` has height
at most `2 * Nat.log 2 (|S| + 1)`. -/
theorem level_height_le {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (j : Fin k) :
    (T.levels j).cachedHeight ≤ 2 * Nat.log 2 (T.points.card + 1) := by
  have h1 := (T.valid j).cachedHeight_le_two_mul_log
  have h2 : (T.levels j).elements.card ≤ T.points.card := by
    rw [AVLTree.card_elements (T.valid j).ordered, T.level_numNodes_eq j]
    exact card_levelSet_le T.points _
  exact h1.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right h2 1)))

/-- Total number of tree nodes across all `k` levels `T_1, …, T_k`. -/
@[expose] def totalNodes {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) : ℕ :=
  ∑ j : Fin k, (T.levels j).numNodes

/-- Total number of cross links from `T_1, …, T_{k-1}` to subsequent levels. -/
@[expose] def totalCrossLinks {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) : ℕ :=
  ∑ j : Fin (k - 1), (T.levels ⟨j.val, by omega⟩).numNodes

/-- **Space bound for BITS kd-tree nodes** (space half of Lemma `\ref{t1}`, `main.tex:203, 206`):
the total number of tree nodes across all `k` levels is at most `k * |S|` (linear in `n` for
fixed `k`). -/
theorem totalNodes_le {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) :
    T.totalNodes ≤ k * T.points.card := by
  simp only [totalNodes, T.level_numNodes_eq]
  exact sum_card_levelSet_le T.points

/-- **Space bound for BITS 2d-tree nodes** (space half of Lemma 1, `main.tex:186-188`):
a `BITS` 2d-tree has at most `2 * |S|` tree nodes across `T_1` and `T_2`. -/
theorem totalNodes_2d_le (T : BitsKDTree 2 (by decide)) :
    T.totalNodes ≤ 2 * T.points.card :=
  T.totalNodes_le

/-- **Cross-link count bound** (`main.tex:184, 206`): total cross links across levels `1 .. k - 1`
is at most `(k - 1) * |S|` (in particular `≤ |S|` for `k = 2`). -/
theorem totalCrossLinks_le {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) :
    T.totalCrossLinks ≤ (k - 1) * T.points.card := by
  calc
    T.totalCrossLinks
      = ∑ j : Fin (k - 1),
          (levelSet T.points (j.val + 1) (Nat.succ_le_of_lt (by omega : j.val < k))).card := by
        simp only [totalCrossLinks, T.level_numNodes_eq]
    _ ≤ ∑ _j : Fin (k - 1), T.points.card :=
        Finset.sum_le_sum fun j _ ↦ card_levelSet_le T.points _
    _ = (k - 1) * T.points.card := by simp

/-! ## Cross Links, Root Cross-Link Node, and Contiguous Collinear Fibers -/

/-- The collinear fiber in `T_{j+2}` of points sharing prefix `p ∈ S_{j+1}`
(Definition 6, item 5, `main.tex:161`). -/
noncomputable def fiber {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk)
    (j : Fin k) (hj : j.val + 1 < k) (p : Point (j.val + 1)) :
    Finset (LexPoint (j.val + 2)) := by
  classical
  exact (T.levels ⟨j.val + 1, hj⟩).elements.filter
    (fun q ↦ pointHead (ofLex q) (j.val + 1) (Nat.le_succ _) = p)

/-- Membership characterization for `fiber`. -/
theorem mem_fiber_iff {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk)
    (j : Fin k) (hj : j.val + 1 < k) (p : Point (j.val + 1)) (q : LexPoint (j.val + 2)) :
    q ∈ T.fiber j hj p ↔
      q ∈ (T.levels ⟨j.val + 1, hj⟩).elements ∧
        pointHead (ofLex q) (j.val + 1) (Nat.le_succ _) = p := by
  classical
  simp only [fiber, Finset.mem_filter]

/-- The cross link from node `p` in `T_{j+1}` to the minimum-coordinate extension
`(p, x'_{j+2})` in `T_{j+2}` (Definition 6, item 2, `main.tex:158`). -/
noncomputable def crossLink {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk)
    (j : Fin k) (hj : j.val + 1 < k) (p : Point (j.val + 1)) :
    Option (LexPoint (j.val + 2)) :=
  OrderedSet.least (T.fiber j hj p)

/-- Existence and minimality of cross links (Definition 6, item 2, `main.tex:158, 165`):
every point `p ∈ S_{j+1}` has a cross link to a unique node `q ∈ T_{j+2}` sharing prefix `p`
with minimum `(j+2)`-nd coordinate (dimensional value). -/
theorem crossLink_exists {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk)
    (j : Fin k) (hj : j.val + 1 < k) {p : Point (j.val + 1)}
    (hp : p ∈ levelSet T.points (j.val + 1) (Nat.succ_le_of_lt j.isLt)) :
    ∃ q : LexPoint (j.val + 2),
      T.crossLink j hj p = some q ∧
      q ∈ T.fiber j hj p ∧
      ∀ r ∈ T.fiber j hj p,
        dimValue (Nat.succ_pos _) (ofLex q) ≤ dimValue (Nat.succ_pos _) (ofLex r) := by
  obtain ⟨pt, hpt, rfl⟩ := mem_levelSet.mp hp
  let q₀ : LexPoint (j.val + 2) := toLex (pointHead pt (j.val + 2) (Nat.succ_le_of_lt hj))
  have hq₀ : q₀ ∈ T.fiber j hj (pointHead pt (j.val + 1) (Nat.succ_le_of_lt j.isLt)) := by
    rw [T.mem_fiber_iff]
    refine ⟨(T.coherent ⟨j.val + 1, hj⟩ q₀).mpr ?_, ?_⟩
    · exact mem_levelSet.mpr ⟨pt, hpt, rfl⟩
    · exact pointHead_pointHead pt (Nat.succ_le_of_lt hj) (Nat.le_succ _)
  have hspec := OrderedSet.least_spec
    (T.fiber j hj (pointHead pt (j.val + 1) (Nat.succ_le_of_lt j.isLt)))
  cases hcl : T.crossLink j hj (pointHead pt (j.val + 1) (Nat.succ_le_of_lt j.isLt)) with
  | none =>
    rw [crossLink] at hcl
    rw [hcl] at hspec
    exact absurd (hspec ▸ hq₀) (Finset.notMem_empty _)
  | some q =>
    rw [crossLink] at hcl
    rw [hcl] at hspec
    refine ⟨q, rfl, hspec.1, fun r hr ↦ ?_⟩
    have hle : q ≤ r := hspec.2 r hr
    have hq_head := (T.mem_fiber_iff j hj _ q).mp hspec.1 |>.2
    have hr_head := (T.mem_fiber_iff j hj _ r).mp hr |>.2
    have hprefix : ∀ i : Fin (j.val + 2), i < ⟨j.val + 1, Nat.lt_succ_self _⟩ →
        ofLex q i = ofLex r i := by
      intro i hi
      have h1 := congrFun hq_head ⟨i.val, hi⟩
      have h2 := congrFun hr_head ⟨i.val, hi⟩
      exact h1.trans h2.symm
    exact Pi.apply_le_of_toLex (x := ofLex q) (y := ofLex r) hle hprefix

/-- The unique cross-link node of `T_1`: the first node in the inorder sequence of `T_1`
(Definition 6, item 3, `main.tex:159`). -/
noncomputable def rootCrossLink {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) :
    Option (LexPoint 1) :=
  OrderedSet.least (T.levels ⟨0, by omega⟩).elements

/-- `rootCrossLink T` equals the head (first node) of the inorder sequence of `T_1`
(Definition 6, item 3, `main.tex:159`). -/
theorem rootCrossLink_eq_head? {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) :
    T.rootCrossLink = (avlInorder (T.levels ⟨0, by omega⟩)).head? :=
  (avlInorder_head?_eq_least (T.valid ⟨0, by omega⟩).ordered).symm

/-- Predicate characterizing cross-link nodes in level `j` (`T_{j+1}`), which are precisely the
nodes carrying a threaded trie (Definition 6, items 3–4, `main.tex:159-160`). -/
def isCrossLinkNode {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) :
    (j : Fin k) → LexPoint (j.val + 1) → Prop
  | ⟨0, _⟩, q => some q = T.rootCrossLink
  | ⟨m + 1, hm⟩, q =>
      ∃ p ∈ levelSet T.points (m + 1) (Nat.le_of_lt hm),
        T.crossLink ⟨m, Nat.lt_of_succ_lt hm⟩ hm p = some q

/-- **Contiguity of collinear fibers in inorder traversal** (`main.tex:161, 173`): if nodes at
inorder positions `a ≤ b ≤ c` in `T_{j+2}` have the endpoints `a` and `c` in the same prefix
fiber `p`, then the intermediate node `b` also lies in the fiber `p`. -/
theorem fiber_contiguous_inorder {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk)
    (j : Fin k) (hj : j.val + 1 < k) (p : Point (j.val + 1))
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c < (avlInorder (T.levels ⟨j.val + 1, hj⟩)).length)
    (ha : pointHead (ofLex (avlInorder (T.levels ⟨j.val + 1, hj⟩))[a]) (j.val + 1)
      (Nat.le_succ _) = p)
    (hc_eq : pointHead (ofLex (avlInorder (T.levels ⟨j.val + 1, hj⟩))[c]) (j.val + 1)
      (Nat.le_succ _) = p) :
    pointHead (ofLex (avlInorder (T.levels ⟨j.val + 1, hj⟩))[b]) (j.val + 1)
      (Nat.le_succ _) = p := by
  have hpair := List.pairwise_iff_getElem.mp (avlInorder_sorted (T.valid ⟨j.val + 1, hj⟩).ordered)
  have hle₁ : (avlInorder (T.levels ⟨j.val + 1, hj⟩))[a] ≤
      (avlInorder (T.levels ⟨j.val + 1, hj⟩))[b] := by
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hpair a b (by omega) (by omega) hlt)
  have hle₂ : (avlInorder (T.levels ⟨j.val + 1, hj⟩))[b] ≤
      (avlInorder (T.levels ⟨j.val + 1, hj⟩))[c] := by
    rcases hbc.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hpair b c (by omega) hc hlt)
  have hm₁ :
      (toLex (pointHead (ofLex (avlInorder (T.levels ⟨j.val + 1, hj⟩))[a]) (j.val + 1)
        (Nat.le_succ _)) : LexPoint (j.val + 1)) ≤
      toLex (pointHead (ofLex (avlInorder (T.levels ⟨j.val + 1, hj⟩))[b]) (j.val + 1)
        (Nat.le_succ _)) :=
    pointHead_lex_mono (Nat.le_succ (j.val + 1)) hle₁
  have hm₂ :
      (toLex (pointHead (ofLex (avlInorder (T.levels ⟨j.val + 1, hj⟩))[b]) (j.val + 1)
        (Nat.le_succ _)) : LexPoint (j.val + 1)) ≤
      toLex (pointHead (ofLex (avlInorder (T.levels ⟨j.val + 1, hj⟩))[c]) (j.val + 1)
        (Nat.le_succ _)) :=
    pointHead_lex_mono (Nat.le_succ (j.val + 1)) hle₂
  rw [ha] at hm₁
  rw [hc_eq] at hm₂
  exact congrArg ofLex (le_antisymm hm₂ hm₁)

/-! ## Exact AVL Deletion (`O(log n)` Sound Half of Lemma `\ref{ins}`) and AVL Insertion -/

private theorem levelSet_erase_of_mem {k j : ℕ} (hj : j ≤ k) (S : Finset (Point k)) (p : Point k)
    (hmem : pointHead p j hj ∈ levelSet (S.erase p) j hj) :
    levelSet (S.erase p) j hj = levelSet S j hj := by
  ext q
  simp only [mem_levelSet, Finset.mem_erase]
  constructor
  · rintro ⟨r, ⟨_, hrS⟩, rfl⟩
    exact ⟨r, hrS, rfl⟩
  · rintro ⟨r, hrS, rfl⟩
    by_cases hrp : r = p
    · subst hrp
      obtain ⟨r', hr', heq⟩ := mem_levelSet.mp hmem
      rw [Finset.mem_erase] at hr'
      exact ⟨r', hr', heq⟩
    · exact ⟨r, ⟨hrp, hrS⟩, rfl⟩

private theorem levelSet_erase_of_notMem {k j : ℕ} (hj : j ≤ k) (S : Finset (Point k))
    (p : Point k) (hnot : pointHead p j hj ∉ levelSet (S.erase p) j hj) (q : Point j) :
    q ∈ levelSet (S.erase p) j hj ↔ q ∈ levelSet S j hj ∧ q ≠ pointHead p j hj := by
  simp only [mem_levelSet, Finset.mem_erase]
  constructor
  · rintro ⟨r, ⟨hrne, hrS⟩, rfl⟩
    refine ⟨⟨r, hrS, rfl⟩, ?_⟩
    intro heq
    exact hnot (mem_levelSet.mpr ⟨r, Finset.mem_erase.mpr ⟨hrne, hrS⟩, heq⟩)
  · rintro ⟨⟨r, hrS, rfl⟩, hne⟩
    refine ⟨r, ⟨?_, hrS⟩, rfl⟩
    rintro rfl
    exact hne rfl

/-- Delete a point `p ∈ ℝ^k` from a `BitsKDTree` by erasing `head(p, j+1)` from each level
`T_{j+1}` whose prefix no longer appears in `S \ {p}` (using `Cslib.DataStructure.AVLTree.erase`,
Lemma `\ref{ins}`, `main.tex:235-240`). -/
noncomputable def delete {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (p : Point k) :
    BitsKDTree k hk where
  points := T.points.erase p
  levels j :=
    if pointHead p (j.val + 1) (Nat.succ_le_of_lt j.isLt) ∈
        levelSet (T.points.erase p) (j.val + 1) (Nat.succ_le_of_lt j.isLt) then
      T.levels j
    else
      AVLTree.erase (toLex (pointHead p (j.val + 1) (Nat.succ_le_of_lt j.isLt))) (T.levels j)
  valid j := by
    split_ifs
    · exact T.valid j
    · exact AVLTree.valid_erase (T.valid j) _
  coherent j q := by
    split_ifs with hmem
    · rw [T.coherent j q, levelSet_erase_of_mem _ T.points p hmem]
    · rw [AVLTree.elements_erase (T.valid j).ordered]
      rw [@Finset.mem_erase _ LinearOrder.toDecidableEq, T.coherent j q,
        levelSet_erase_of_notMem _ T.points p hmem]
      constructor
      · intro ⟨hne, hm⟩
        exact ⟨hm, fun h ↦ hne (ofLex.injective h)⟩
      · intro ⟨hm, hne⟩
        exact ⟨fun h ↦ hne (congrArg ofLex h), hm⟩

/-- Exact semantic correctness of `BitsKDTree.delete`. -/
@[simp]
theorem delete_points {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (p : Point k) :
    (T.delete p).points = T.points.erase p := by
  rfl

/-- Total AVL node visits performed by `BitsKDTree.delete` across all `k` levels. -/
noncomputable def deleteVisits {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (p : Point k) : ℕ :=
  ∑ j : Fin k,
    AVLTree.eraseVisits (toLex (pointHead p (j.val + 1) (Nat.succ_le_of_lt j.isLt))) (T.levels j)

/-- **Sound `O(log n)` deletion bound** (deletion half of Lemma `\ref{ins}`, `main.tex:235-240`):
deleting a point `p` from a `BitsKDTree` visits at most `2 * k * Nat.log 2 (|S| + 1)` nodes
across all `k` levels (i.e., `O(log n)` for fixed dimension `k`). -/
theorem deleteVisits_le {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (p : Point k) :
    T.deleteVisits p ≤ 2 * k * Nat.log 2 (T.points.card + 1) := by
  calc
    T.deleteVisits p
      ≤ ∑ j : Fin k, (T.levels j).cachedHeight :=
        Finset.sum_le_sum fun j _ ↦
          AVLTree.eraseVisits_le_cachedHeight (T.valid j).heightConsistent _
    _ ≤ ∑ _j : Fin k, (2 * Nat.log 2 (T.points.card + 1)) :=
        Finset.sum_le_sum fun j _ ↦ T.level_height_le j
    _ = k * (2 * Nat.log 2 (T.points.card + 1)) := by simp
    _ = 2 * k * Nat.log 2 (T.points.card + 1) := by ring

/-- Insert a point `p ∈ ℝ^k` into a `BitsKDTree` using `Cslib.DataStructure.AVLTree.insert`
at each level. -/
noncomputable def insert {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (p : Point k) :
    BitsKDTree k hk where
  points := Insert.insert p T.points
  levels j :=
    AVLTree.insert (toLex (pointHead p (j.val + 1) (Nat.succ_le_of_lt j.isLt))) (T.levels j)
  valid j := AVLTree.valid_insert (T.valid j) _
  coherent j q := by
    rw [AVLTree.elements_insert, @Finset.mem_insert _ LinearOrder.toDecidableEq,
      T.coherent j q, mem_levelSet, mem_levelSet]
    constructor
    · rintro (rfl | ⟨r, hr, hreq⟩)
      · exact ⟨p, Finset.mem_insert_self p T.points, rfl⟩
      · exact ⟨r, Finset.mem_insert_of_mem hr, hreq⟩
    · rintro ⟨r, hr, hreq⟩
      rw [Finset.mem_insert] at hr
      rcases hr with rfl | hr
      · exact Or.inl (ofLex.injective hreq.symm)
      · exact Or.inr ⟨r, hr, hreq⟩

/-- Exact semantic correctness of `BitsKDTree.insert`. -/
@[simp]
theorem insert_points {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (p : Point k) :
    (T.insert p).points = Insert.insert p T.points := by
  rfl

/-- Total AVL node visits performed by `BitsKDTree.insert` across all `k` levels. -/
noncomputable def insertVisits {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (p : Point k) : ℕ :=
  ∑ j : Fin k,
    AVLTree.searchVisits (toLex (pointHead p (j.val + 1) (Nat.succ_le_of_lt j.isLt))) (T.levels j)

/-- Honest `O(k log n)` AVL insertion visit bound (contrasted with the refuted `Θ(1)` insertion
claim of Lemma `\ref{ins}` in `LowerBounds.lean`). -/
theorem insertVisits_le {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (p : Point k) :
    T.insertVisits p ≤ 2 * k * Nat.log 2 (T.points.card + 1) := by
  calc
    T.insertVisits p
      ≤ ∑ j : Fin k, (T.levels j).cachedHeight :=
        Finset.sum_le_sum fun j _ ↦
          AVLTree.searchVisits_le_cachedHeight (T.valid j).heightConsistent _
    _ ≤ ∑ _j : Fin k, (2 * Nat.log 2 (T.points.card + 1)) :=
        Finset.sum_le_sum fun j _ ↦ T.level_height_le j
    _ = k * (2 * Nat.log 2 (T.points.card + 1)) := by simp
    _ = 2 * k * Nat.log 2 (T.points.card + 1) := by ring

/-- Non-vacuity witness for `BitsKDTree`: a valid 2D `BITS` kd-tree storing three non-degenerate
points `(2, 2)`, `(2, 6)`, and `(6, 2)` with two distinct first coordinates and strict space
bounds. -/
theorem bitsKDTree_nonvacuous :
    ∃ T : BitsKDTree 2 (by decide),
      T.points.card = 3 ∧
      (T.levels ⟨0, by decide⟩).numNodes = 2 ∧
      (T.levels ⟨1, by decide⟩).numNodes = 3 := by
  classical
  let p₁ : Point 2 := fun i ↦ if i.val = 0 then 2 else 2
  let p₂ : Point 2 := fun i ↦ if i.val = 0 then 2 else 6
  let p₃ : Point 2 := fun i ↦ if i.val = 0 then 6 else 2
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    have := congrFun h ⟨1, by decide⟩; norm_num [p₁, p₂] at this
  have h13 : p₁ ≠ p₃ := fun h ↦ by
    have := congrFun h ⟨0, by decide⟩; norm_num [p₁, p₃] at this
  have h23 : p₂ ≠ p₃ := fun h ↦ by
    have := congrFun h ⟨0, by decide⟩; norm_num [p₂, p₃] at this
  let S : Finset (Point 2) := {p₁, p₂, p₃}
  have hcardS : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  refine ⟨ofFinset (by decide) S, hcardS, ?_, ?_⟩
  · rw [(ofFinset (by decide) S).level_numNodes_eq ⟨0, by decide⟩]
    change (levelSet S 1 (by decide)).card = 2
    have hq12 : pointHead p₁ 1 (by decide) = pointHead p₂ 1 (by decide) := by
      funext i
      simp [pointHead_apply, p₁, p₂]
    have hq13 : pointHead p₁ 1 (by decide) ≠ pointHead p₃ 1 (by decide) := fun h ↦ by
      have := congrFun h ⟨0, by decide⟩; norm_num [pointHead_apply, p₁, p₃] at this
    have hset : levelSet S 1 (by decide) =
        {pointHead p₁ 1 (by decide), pointHead p₃ 1 (by decide)} := by
      ext q
      simp only [mem_levelSet, S, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨p, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inl hq12.symm
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨p₁, Or.inl rfl, rfl⟩
        · exact ⟨p₃, Or.inr (Or.inr rfl), rfl⟩
    rw [hset, Finset.card_pair hq13]
  · simpa only [ofFinset, hcardS] using (ofFinset (by decide) S).topLevel_numNodes

end BitsKDTree

end Papers.arxiv_1607_00208
