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
public import CslibFrontier.DataStructure.OrderedSet.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.PiLex

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for BITS kd-Trees and Threaded Tries (`arXiv:1607.00208`)

This module formalizes the foundational definitions from Sections 2.1–2.3 of
T. Hema and K. S. Easwarakumar, *"An Optimal Algorithm for Range Search on Multidimensional Points"*
(`arXiv:1607.00208`):

- `Point` / `LexPoint`: `k`-dimensional real points with canonical Mathlib lexicographic order
  `Lex (Fin k → ℝ)` (Definition 2, `main.tex:106-116`).
- `pointHead`, `pointTail`, `concatPoint`: coordinate prefix/suffix decomposition and
  `(head(p, l), tail(p, k - l)) = p` (Definition 3, `main.tex:131-136`).
- `levelSet`, `dimValue`: prefix sets `S_j` and dimensional values `x_j`, with monotonicity
  `|S_i| ≤ |S_j|` and `∑ |S_j| ≤ k |S|` (Definitions 4–5, `main.tex:137-143`).
- `SegmentNode`, `SegmentBitsTree`, `avlInorder`: original height-balanced inorder-threaded
  segment BITS-tree on `Cslib.DataStructure.AVLTree` and verification of its endpoint-overlap
  and span-containment properties (Definition 1, `main.tex:69-88`).
- `ThreadedTrie`: uniform-width base-`b` threaded trie (`main.tex:119-127`), with exact
  one-pass successor lookup in `≤ w` steps, fixed-width node bound, and the capacity/height
  lower bound `|keys| ≤ b ^ w` and `Nat.clog b n ≤ w`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1607_00208

open Cslib.DataStructure Cslib.DataStructure.OrderedSet

/-! ## Multidimensional Points, Head/Tail, Prefix Sets, and Lexicographic Order -/

/-- A point in `k`-dimensional real space `ℝ^k` (`main.tex:106-116`). -/
abbrev Point (k : ℕ) := Fin k → ℝ

/-- A `k`-dimensional point equipped with Mathlib's canonical lexicographic linear order
(`Mathlib.Order.PiLex`, corresponding to Definition 2, `main.tex:106-116`). -/
abbrev LexPoint (k : ℕ) := Lex (Point k)

/-- The length-`l` coordinate prefix `head(p, l) = (x_1, …, x_l)` of `p ∈ ℝ^k` for `l ≤ k`
(Definition 3, `main.tex:131-136`). -/
@[expose] def pointHead {k : ℕ} (p : Point k) (l : ℕ) (hl : l ≤ k) : Point l :=
  fun i ↦ p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl⟩

/-- The length-`l` coordinate suffix `tail(p, l) = (x_{k-l+1}, …, x_k)` of `p ∈ ℝ^k` for `l ≤ k`
(Definition 3, `main.tex:131-136`). -/
@[expose] def pointTail {k : ℕ} (p : Point k) (l : ℕ) (hl : l ≤ k) : Point l :=
  fun i ↦ p ⟨k - l + i.val, by omega⟩

/-- Concatenation `(p, q)` of an `l`-dimensional point and an `m`-dimensional point
(Definition 3, `main.tex:134-135`). -/
@[expose] def concatPoint {l m : ℕ} (p : Point l) (q : Point m) : Point (l + m) :=
  fun i ↦ if h : i.val < l then p ⟨i.val, h⟩ else q ⟨i.val - l, by omega⟩

/-- Coordinate evaluation of `pointHead`. -/
@[simp]
theorem pointHead_apply {k : ℕ} (p : Point k) (l : ℕ) (hl : l ≤ k) (i : Fin l) :
    pointHead p l hl i = p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl⟩ := rfl

/-- Coordinate evaluation of `pointTail`. -/
@[simp]
theorem pointTail_apply {k : ℕ} (p : Point k) (l : ℕ) (hl : l ≤ k) (i : Fin l) :
    pointTail p l hl i = p ⟨k - l + i.val, by omega⟩ := rfl

/-- Taking the full prefix `head(p, k)` recovers `p`. -/
@[simp]
theorem pointHead_self {k : ℕ} (p : Point k) : pointHead p k le_rfl = p := by
  funext i
  rfl

/-- Prefix composition: `head(head(p, j), i) = head(p, i)`. -/
@[simp]
theorem pointHead_pointHead {k j i : ℕ} (p : Point k) (hj : j ≤ k) (hi : i ≤ j) :
    pointHead (pointHead p j hj) i hi = pointHead p i (hi.trans hj) := by
  funext m
  rfl

/-- Prefix-suffix reconstruction `(head(p, l), tail(p, k - l)) = p` coordinatewise
(Definition 3, `main.tex:135`). -/
theorem concatPoint_head_tail_apply {k l : ℕ} (hl : l ≤ k) (p : Point k) (i : Fin k) :
    concatPoint (pointHead p l hl) (pointTail p (k - l) (Nat.sub_le k l))
      ⟨i.val, by omega⟩ = p i := by
  dsimp only [concatPoint, pointHead, pointTail]
  split_ifs with h
  · rfl
  · exact congrArg p (Fin.ext (by dsimp only; omega))

/-- Prefix-suffix reconstruction `(head(p, l), tail(p, m)) = p` when `k = l + m`
(Definition 3, `main.tex:135`). -/
theorem concatPoint_head_tail {l m : ℕ} (p : Point (l + m)) :
    concatPoint (pointHead p l (Nat.le_add_right l m))
      (pointTail p m (Nat.le_add_left m l)) = p := by
  funext i
  dsimp only [concatPoint, pointHead, pointTail]
  split_ifs with h
  · rfl
  · exact congrArg p (Fin.ext (by dsimp only; omega))

/-- Coordinate equality characterization for `LexPoint k`
(Definition 2(a), `main.tex:112`). -/
theorem lexPoint_eq_iff {k : ℕ} (p₁ p₂ : Point k) :
    (toLex p₁ : LexPoint k) = toLex p₂ ↔ ∀ j : Fin k, p₁ j = p₂ j := by
  constructor
  · intro h j
    exact congrFun (congrArg ofLex h) j
  · intro h
    exact congrArg toLex (funext h)

/-- Prefix-based lexicographic order characterization for `LexPoint k`:
`p₁ < p₂` iff there exists an index `j` with `head(p₁, j) = head(p₂, j)` and `p₁ j < p₂ j`
(Definition 2(b), `main.tex:113`). -/
theorem lexPoint_lt_iff_head {k : ℕ} (p₁ p₂ : Point k) :
    (toLex p₁ : LexPoint k) < toLex p₂ ↔
      ∃ j : Fin k,
        pointHead p₁ j.val (Nat.le_of_lt j.isLt) = pointHead p₂ j.val (Nat.le_of_lt j.isLt) ∧
          p₁ j < p₂ j := by
  constructor
  · rintro ⟨j, heq, hlt⟩
    refine ⟨j, ?_, hlt⟩
    funext i
    exact heq ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ i.isLt
  · rintro ⟨j, hhead, hlt⟩
    refine ⟨j, ?_, hlt⟩
    intro i hi
    exact congrFun hhead ⟨i.val, hi⟩

/-- Lexicographic monotonicity of `pointHead`: if `p₁ ≤ p₂` lexicographically, then
`head(p₁, l) ≤ head(p₂, l)` lexicographically. -/
theorem pointHead_lex_mono {k l : ℕ} (hl : l ≤ k) {p₁ p₂ : Point k}
    (h : (toLex p₁ : LexPoint k) ≤ toLex p₂) :
    (toLex (pointHead p₁ l hl) : LexPoint l) ≤ toLex (pointHead p₂ l hl) := by
  rcases h.eq_or_lt with heq | hlt
  · have hp : p₁ = p₂ := congrArg ofLex heq
    subst hp
    exact le_rfl
  · obtain ⟨j, hhead, hltj⟩ := (lexPoint_lt_iff_head p₁ p₂).mp hlt
    by_cases hj : j.val < l
    · exact le_of_lt ((lexPoint_lt_iff_head _ _).mpr ⟨⟨j.val, hj⟩, by
        funext i
        exact congrFun hhead i, hltj⟩)
    · have heql : pointHead p₁ l hl = pointHead p₂ l hl := by
        funext i
        exact congrFun hhead ⟨i.val, by omega⟩
      rw [heql]

/-- If `head(p₁, l) < head(p₂, l)` lexicographically, then `p₁ < p₂` lexicographically. -/
theorem lexPoint_lt_of_head_lt {k l : ℕ} (hl : l ≤ k) {p₁ p₂ : Point k}
    (h : (toLex (pointHead p₁ l hl) : LexPoint l) < toLex (pointHead p₂ l hl)) :
    (toLex p₁ : LexPoint k) < toLex p₂ := by
  obtain ⟨j, hhead, hltj⟩ := (lexPoint_lt_iff_head _ _).mp h
  refine (lexPoint_lt_iff_head p₁ p₂).mpr ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hl⟩, ?_, hltj⟩
  funext i
  exact congrFun hhead i

/-- The dimensional value `x_j` of a point `p = (x_1, …, x_j) ∈ S_j` (`j ≥ 1`)
(Definition 5, `main.tex:141-143`). -/
@[expose] def dimValue {j : ℕ} (hj : 1 ≤ j) (p : Point j) : ℝ :=
  p ⟨j - 1, by omega⟩

/-- The `j`-th prefix point set `S_j = { head(p, j) | p ∈ S }` for `S ⊆ ℝ^k` and `j ≤ k`
(Definition 4, `main.tex:137-140`). -/
noncomputable def levelSet {k : ℕ} (S : Finset (Point k)) (j : ℕ) (hj : j ≤ k) :
    Finset (Point j) := by
  classical
  exact S.image (fun p ↦ pointHead p j hj)

/-- Membership characterization for `levelSet`. -/
theorem mem_levelSet {k : ℕ} {S : Finset (Point k)} {j : ℕ} {hj : j ≤ k} {q : Point j} :
    q ∈ levelSet S j hj ↔ ∃ p ∈ S, pointHead p j hj = q := by
  classical
  simp only [levelSet, Finset.mem_image]

/-- Empty point set has empty `levelSet`. -/
@[simp]
theorem levelSet_empty {k j : ℕ} (hj : j ≤ k) :
    levelSet (∅ : Finset (Point k)) j hj = ∅ := by
  ext q
  simp [mem_levelSet]

/-- Top-level prefix set `S_k` equals `S`. -/
@[simp]
theorem levelSet_self {k : ℕ} (S : Finset (Point k)) : levelSet S k le_rfl = S := by
  ext q
  simp [mem_levelSet]

/-- Iterated prefix projection: `(S_j)_i = S_i` for `i ≤ j ≤ k`. -/
theorem levelSet_levelSet {k j i : ℕ} (S : Finset (Point k)) (hj : j ≤ k) (hi : i ≤ j) :
    levelSet (levelSet S j hj) i hi = levelSet S i (hi.trans hj) := by
  ext q
  simp only [mem_levelSet]
  constructor
  · rintro ⟨r, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, pointHead_pointHead p hj hi⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨pointHead p j hj, ⟨p, hp, rfl⟩, pointHead_pointHead p hj hi⟩

/-- Monotonicity of level sizes `|S_i| ≤ |S_j|` for `i ≤ j ≤ k` (`main.tex:206`). -/
theorem card_levelSet_mono {k i j : ℕ} (S : Finset (Point k)) (hij : i ≤ j) (hj : j ≤ k) :
    (levelSet S i (hij.trans hj)).card ≤ (levelSet S j hj).card := by
  classical
  rw [← levelSet_levelSet S hj hij]
  exact Finset.card_image_le

/-- Top-level cardinality `|S_k| = |S|` (`main.tex:206`). -/
theorem card_levelSet_self {k : ℕ} (S : Finset (Point k)) :
    (levelSet S k le_rfl).card = S.card := by
  rw [levelSet_self]

/-- Every level set has cardinality at most `|S|`. -/
theorem card_levelSet_le {k j : ℕ} (S : Finset (Point k)) (hj : j ≤ k) :
    (levelSet S j hj).card ≤ S.card := by
  simpa only [card_levelSet_self] using card_levelSet_mono S hj le_rfl

/-- Total node count across all `k` levels is at most `k * |S|` (`main.tex:186, 206`). -/
theorem sum_card_levelSet_le {k : ℕ} (S : Finset (Point k)) :
    (∑ j : Fin k, (levelSet S (j.val + 1) (Nat.succ_le_of_lt j.isLt)).card) ≤ k * S.card := by
  calc
    (∑ j : Fin k, (levelSet S (j.val + 1) (Nat.succ_le_of_lt j.isLt)).card)
      ≤ ∑ _j : Fin k, S.card := Finset.sum_le_sum fun j _ ↦ card_levelSet_le S _
    _ = k * S.card := by simp

/-! ## Inorder Traversal on `Cslib.DataStructure.AVLTree` and Original Segment BITS-Tree -/

/-- Inorder traversal sequence of an `AVLTree α` (`main.tex:70, 84, 104`). -/
@[expose] def avlInorder {α : Type*} : AVLTree α → List α
  | .nil => []
  | .node a _ l r => avlInorder l ++ [a] ++ avlInorder r

/-- Inorder traversal of `.nil` is empty. -/
@[simp]
theorem avlInorder_nil {α : Type*} : avlInorder (.nil : AVLTree α) = [] := rfl

/-- Inorder traversal of `.node`. -/
@[simp]
theorem avlInorder_node {α : Type*} (a : α) (h : ℕ) (l r : AVLTree α) :
    avlInorder (.node a h l r) = avlInorder l ++ [a] ++ avlInorder r := rfl

/-- The inorder sequence has length equal to `numNodes`. -/
theorem length_avlInorder {α : Type*} (t : AVLTree α) :
    (avlInorder t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node a h l r ihl ihr =>
    simp only [avlInorder_node, List.length_append, List.length_singleton,
      AVLTree.numNodes_node, ihl, ihr]
    omega

/-- Inorder predecessor at 0-based index `i`, returning `none` (the dummy node `D`) at index `0`
(`main.tex:85-86`). -/
@[expose] def inPredAt {α : Type*} (xs : List α) (i : ℕ) : Option α :=
  if i = 0 then none else xs[i - 1]?

/-- Inorder successor at 0-based index `i`, returning `none` (the dummy node `D`) at the last
index (`main.tex:85-86`). -/
@[expose] def inSuccAt {α : Type*} (xs : List α) (i : ℕ) : Option α :=
  xs[i + 1]?

/-- At index `0` (the first inorder node), `InPred` points to the dummy node `none`. -/
@[simp]
theorem inPredAt_zero {α : Type*} (xs : List α) : inPredAt xs 0 = none := rfl

/-- At the last inorder index `xs.length - 1`, `InSucc` points to the dummy node `none`. -/
theorem inSuccAt_last {α : Type*} (xs : List α) (hne : xs ≠ []) :
    inSuccAt xs (xs.length - 1) = none := by
  have hlen : 0 < xs.length := List.length_pos_of_ne_nil hne
  simp only [inSuccAt]
  exact List.getElem?_eq_none (by omega)

/-- A node `v([a, b], L)` of an original segment BITS-tree (Definition 1, item 1,
`main.tex:74`), storing a closed interval `[lo, hi]` and a list `segments` of containing
segments. -/
@[ext]
structure SegmentNode where
  /-- Left endpoint `a` of the node interval `[a, b]`. -/
  lo : ℝ
  /-- Right endpoint `b` of the node interval `[a, b]`. -/
  hi : ℝ
  /-- Well-formedness `a ≤ b` of `[a, b]`. -/
  lo_le_hi : lo ≤ hi
  /-- List `L` of segments `[c, d]` containing `[a, b]`. -/
  segments : List (ℝ × ℝ)
  /-- Containment invariant: every `[c, d] ∈ L` satisfies `[a, b] ⊆ [c, d]`. -/
  segments_cover : ∀ s ∈ segments, s.1 ≤ lo ∧ hi ≤ s.2

/-- The closed real interval `[a, b]` associated with a `SegmentNode`. -/
@[expose] def SegmentNode.interval (v : SegmentNode) : Set ℝ :=
  Set.Icc v.lo v.hi

/-- Every stored segment `[c, d] ∈ v.segments` contains `v.interval` (`main.tex:74`). -/
theorem SegmentNode.interval_subset_segment (v : SegmentNode) {s : ℝ × ℝ} (hs : s ∈ v.segments) :
    v.interval ⊆ Set.Icc s.1 s.2 := by
  intro x hx
  have hcov := v.segments_cover s hs
  exact ⟨hcov.1.trans hx.1, hx.2.trans hcov.2⟩

/-- An original segment BITS-tree (Definition 1, `main.tex:69-88`): a height-balanced binary tree
on `SegmentNode` whose inorder sequence has non-overlapping interiors `b₁ ≤ a₂`. -/
structure SegmentBitsTree where
  /-- Underlying height-balanced binary tree (`Cslib.DataStructure.AVLTree`). -/
  tree : AVLTree SegmentNode
  /-- Accurate cached heights. -/
  heightConsistent : tree.HeightConsistent
  /-- AVL height-balance invariant (`±1` sibling height difference). -/
  balanced : tree.Balanced
  /-- Inorder range monotonicity: if `v₁` precedes `v₂` in inorder, then `v₁.hi ≤ v₂.lo`
  (Definition 1, item 3, `main.tex:84`). -/
  inorder_mono : (avlInorder tree).Pairwise (fun v₁ v₂ ↦ v₁.hi ≤ v₂.lo)

/-- Endpoint-only intersection property (Definition 1, item 2, `main.tex:75-82`): for any two
distinct inorder positions `i ≠ j` in a `SegmentBitsTree`, their intervals intersect in `{b₁}`
if `a₂ = b₁`, `{b₂}` if `a₁ = b₂`, and `∅` otherwise. -/
theorem SegmentBitsTree.interval_inter_eq (T : SegmentBitsTree)
    {i j : ℕ} (hi : i < (avlInorder T.tree).length) (hj : j < (avlInorder T.tree).length)
    (hne : i ≠ j) :
    let v₁ := (avlInorder T.tree)[i]
    let v₂ := (avlInorder T.tree)[j]
    v₁.interval ∩ v₂.interval =
      if v₂.lo = v₁.hi then {v₁.hi} else if v₁.lo = v₂.hi then {v₂.hi} else ∅ := by
  dsimp only
  have hpair := List.pairwise_iff_getElem.mp T.inorder_mono
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hle : (avlInorder T.tree)[i].hi ≤ (avlInorder T.tree)[j].lo := hpair i j hi hj hij
    split_ifs with heq hne2
    · ext x
      simp only [SegmentNode.interval, Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · intro ⟨⟨_, hx1⟩, ⟨hx2, _⟩⟩
        linarith
      · rintro rfl
        exact ⟨⟨(avlInorder T.tree)[i].lo_le_hi, le_rfl⟩,
          ⟨le_of_eq heq, heq ▸ (avlInorder T.tree)[j].lo_le_hi⟩⟩
    · exfalso
      have h1 := (avlInorder T.tree)[i].lo_le_hi
      have h2 := (avlInorder T.tree)[j].lo_le_hi
      have hlt : (avlInorder T.tree)[i].hi < (avlInorder T.tree)[j].lo :=
        lt_of_le_of_ne hle (Ne.symm heq)
      linarith
    · have hlt : (avlInorder T.tree)[i].hi < (avlInorder T.tree)[j].lo :=
        lt_of_le_of_ne hle (Ne.symm heq)
      ext x
      simp only [SegmentNode.interval, Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨_, hx1⟩ hx2 _
      linarith
  · have hle : (avlInorder T.tree)[j].hi ≤ (avlInorder T.tree)[i].lo := hpair j i hj hi hji
    split_ifs with heq1 heq2
    · have hlo_i := (avlInorder T.tree)[i].lo_le_hi
      have hlo_j := (avlInorder T.tree)[j].lo_le_hi
      ext x
      simp only [SegmentNode.interval, Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · intro ⟨⟨hx1, hx2⟩, _⟩
        linarith
      · rintro rfl
        exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, by linarith⟩⟩
    · ext x
      simp only [SegmentNode.interval, Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · intro ⟨⟨hx1, _⟩, ⟨_, hx2⟩⟩
        linarith
      · rintro rfl
        exact ⟨⟨le_of_eq heq2, heq2 ▸ (avlInorder T.tree)[i].lo_le_hi⟩,
          ⟨(avlInorder T.tree)[j].lo_le_hi, le_rfl⟩⟩
    · have hlt : (avlInorder T.tree)[j].hi < (avlInorder T.tree)[i].lo :=
        lt_of_le_of_ne hle (Ne.symm heq2)
      ext x
      simp only [SegmentNode.interval, Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨hx1, _⟩ _ hx2
      linarith

/-- Span containment property (Definition 1, item 5, `main.tex:86`): every node interval `[a, b]`
is contained in `[a_1, b_n]` spanned by the first and last nodes in inorder sequence. -/
theorem SegmentBitsTree.interval_subset_span (T : SegmentBitsTree)
    (hne : avlInorder T.tree ≠ [])
    {i : ℕ} (hi : i < (avlInorder T.tree).length) :
    let xs := avlInorder T.tree
    have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
    xs[i].interval ⊆ Set.Icc xs[0].lo xs[xs.length - 1].hi := by
  dsimp only
  have hpos : 0 < (avlInorder T.tree).length := List.length_pos_of_ne_nil hne
  have hpair := List.pairwise_iff_getElem.mp T.inorder_mono
  intro x hx
  have hleft : (avlInorder T.tree)[0].lo ≤ x := by
    by_cases h0 : i = 0
    · subst h0; exact hx.1
    · have h0lt : 0 < i := Nat.pos_of_ne_zero h0
      have h1 : (avlInorder T.tree)[0].hi ≤ (avlInorder T.tree)[i].lo := hpair 0 i hpos hi h0lt
      exact ((avlInorder T.tree)[0].lo_le_hi.trans h1).trans hx.1
  have hright : x ≤ (avlInorder T.tree)[(avlInorder T.tree).length - 1].hi := by
    by_cases hlast : i = (avlInorder T.tree).length - 1
    · subst hlast; exact hx.2
    · have hilt : i < (avlInorder T.tree).length - 1 := by omega
      have h2 : (avlInorder T.tree)[i].hi ≤
          (avlInorder T.tree)[(avlInorder T.tree).length - 1].lo :=
        hpair i ((avlInorder T.tree).length - 1) hi (by omega) hilt
      exact hx.2.trans (h2.trans (avlInorder T.tree)[(avlInorder T.tree).length - 1].lo_le_hi)
  exact ⟨hleft, hright⟩

/-- Non-vacuity witness for `SegmentBitsTree`: a valid 3-node height-balanced segment BITS-tree
covering `[0, 2]`, `[2, 5]`, and `[7, 9]`. -/
theorem segmentBitsTree_nonvacuous :
    ∃ T : SegmentBitsTree, (avlInorder T.tree).length = 3 := by
  let v₁ : SegmentNode := ⟨0, 2, by norm_num, [(0, 10)], fun s hs ↦ by
    simp only [List.mem_singleton] at hs; subst hs; norm_num⟩
  let v₂ : SegmentNode := ⟨2, 5, by norm_num, [(0, 10)], fun s hs ↦ by
    simp only [List.mem_singleton] at hs; subst hs; norm_num⟩
  let v₃ : SegmentNode := ⟨7, 9, by norm_num, [(0, 10)], fun s hs ↦ by
    simp only [List.mem_singleton] at hs; subst hs; norm_num⟩
  let t : AVLTree SegmentNode :=
    .node v₂ 2 (.node v₁ 1 .nil .nil) (.node v₃ 1 .nil .nil)
  refine ⟨⟨t, ?_, ?_, ?_⟩, rfl⟩
  · simp [t, AVLTree.HeightConsistent]
  · simp [t, AVLTree.Balanced]
  · simp only [t, avlInorder, List.nil_append, List.cons_append, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil,
      and_true, v₁, v₂, v₃]
    norm_num

/-! ## Uniform-Width Base-`b` Threaded Trie -/

/-- A uniform-width base-`b` digit key of length `w`, ordered lexicographically
(`main.tex:126`: e.g., decimal width `w = 2` representing `8` as `08` and `42` as `42`). -/
abbrev DigitKey (b w : ℕ) := Lex (Fin w → Fin b)

/-- A uniform-width base-`b` threaded trie of height `w` storing values in `α` (`main.tex:119-127`).
At depth `0` sits a data node (`Option α`). At depth `w + 1` sits an internal trie node mapping
each digit `d : Fin b` to either a child pointer (`.inl sub`, tag `1`) or a thread pointer
(`.inr next`, tag `0`) pointing to the next valid data node in sorted order (or `none`). -/
@[expose] def ThreadedTrie (b : ℕ) (α : Type*) : ℕ → Type _
  | 0 => Option α
  | w + 1 => Fin b → ThreadedTrie b α w ⊕ Option α

namespace ThreadedTrie

/-- The finite set of data values stored at the data-node leaves of a `ThreadedTrie`. -/
@[expose] def keys {b : ℕ} {α : Type*} [DecidableEq α] :
    {w : ℕ} → ThreadedTrie b α w → Finset α
  | 0, none => ∅
  | 0, some a => {a}
  | _ + 1, slots =>
      Finset.univ.biUnion fun d ↦
        match slots d with
        | .inl sub => keys sub
        | .inr _ => ∅

/-- Total number of nodes (internal trie nodes plus data nodes) in a `ThreadedTrie`. -/
@[expose] def nodeCount {b : ℕ} {α : Type*} : {w : ℕ} → ThreadedTrie b α w → ℕ
  | 0, _ => 1
  | _ + 1, slots =>
      1 + ∑ d : Fin b,
        match slots d with
        | .inl sub => nodeCount sub
        | .inr _ => 0

/-- One-pass successor lookup in a threaded trie (`main.tex:126, 171`): follows digit `q 0` at
each trie node, descending on tag `1` (`.inl sub`) and immediately returning the thread target on
tag `0` (`.inr next`). -/
@[expose] def lookupSucc {b : ℕ} {α : Type*} :
    {w : ℕ} → ThreadedTrie b α w → (Fin w → Fin b) → Option α
  | 0, v, _ => v
  | _ + 1, slots, q =>
      match slots (q 0) with
      | .inl sub => lookupSucc sub (Fin.tail q)
      | .inr next => next

/-- Number of trie node dereferences performed by `lookupSucc`. -/
@[expose] def lookupSteps {b : ℕ} {α : Type*} :
    {w : ℕ} → ThreadedTrie b α w → (Fin w → Fin b) → ℕ
  | 0, _, _ => 0
  | _ + 1, slots, q =>
      1 + match slots (q 0) with
        | .inl sub => lookupSteps sub (Fin.tail q)
        | .inr _ => 0

/-- Every `lookupSucc` query in a height-`w` threaded trie takes at most `w` steps. -/
theorem lookupSteps_le {b : ℕ} {α : Type*} :
    ∀ {w : ℕ} (t : ThreadedTrie b α w) (q : Fin w → Fin b), lookupSteps t q ≤ w
  | 0, _, _ => le_rfl
  | w + 1, slots, q => by
    dsimp only [lookupSteps]
    cases h : slots (q 0) with
    | inl sub =>
      dsimp only
      have ih := lookupSteps_le sub (Fin.tail q)
      omega
    | inr _ =>
      dsimp only
      omega

/-- **Capacity bound for a fixed-radix uniform-width threaded trie**: a base-`b` threaded trie of
height `w` stores at most `b ^ w` distinct keys. -/
theorem card_keys_le {b : ℕ} {α : Type*} [DecidableEq α] :
    ∀ {w : ℕ} (t : ThreadedTrie b α w), (keys t).card ≤ b ^ w
  | 0, none => by simp [keys]
  | 0, some a => by simp [keys]
  | w + 1, slots => by
    dsimp only [keys]
    calc
      (Finset.univ.biUnion fun d : Fin b ↦
          match slots d with
          | .inl sub => keys sub
          | .inr _ => ∅).card
        ≤ ∑ d : Fin b,
            (match slots d with
            | .inl sub => keys sub
            | .inr _ => ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _d : Fin b, b ^ w := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          cases h : slots d with
          | inl sub => exact card_keys_le sub
          | inr _ => simp
      _ = b * b ^ w := by simp
      _ = b ^ (w + 1) := by rw [pow_succ']

/-- **Height lower bound for a fixed-radix threaded trie**: any base-`b` threaded trie
storing at least `n` distinct keys has height `w ≥ Nat.clog b n = Ω(log n)`. -/
theorem height_ge_clog {b w n : ℕ} {α : Type*} [DecidableEq α]
    (t : ThreadedTrie b α w) (hn : n ≤ (keys t).card) : Nat.clog b n ≤ w :=
  Nat.clog_le_of_le_pow (hn.trans (card_keys_le t))

/-- Helper: test whether a digit key `x` matches prefix `pref` of length `i ≤ w`. -/
private def hasPrefix {b w i : ℕ} (hi : i ≤ w) (pref : Fin i → Fin b) (x : DigitKey b w) :
    Prop :=
  ∀ j : Fin i, ofLex x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hi⟩ = pref j

/-- Helper: `pref` (of length `i ≤ w`) is lexicographically strictly less than the
length-`i` prefix of `x`. -/
private def prefixLt {b w i : ℕ} (hi : i ≤ w) (pref : Fin i → Fin b) (x : DigitKey b w) :
    Prop :=
  ∃ j : Fin i,
    (∀ m : Fin i, m < j → ofLex x ⟨m.val, Nat.lt_of_lt_of_le m.isLt hi⟩ = pref m) ∧
      pref j < ofLex x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hi⟩

/-- Construct a threaded trie of height `w` for a finite set `S : Finset (DigitKey b w)` with
exact global next-key thread pointers (`main.tex:126`). -/
noncomputable def buildAux {b w : ℕ} (S : Finset (DigitKey b w)) :
    (r : ℕ) → (hr : r ≤ w) → (Fin (w - r) → Fin b) → ThreadedTrie b (DigitKey b w) r
  | 0, _, pref => by
    classical
    let key : DigitKey b w := toLex fun i ↦ pref ⟨i.val, by omega⟩
    exact if key ∈ S then some key else none
  | r + 1, hr, pref => by
    classical
    intro d
    let pref' : Fin (w - r) → Fin b :=
      fun j ↦ if hj : j.val < w - (r + 1) then pref ⟨j.val, hj⟩ else d
    let bucket := S.filter (fun x ↦ hasPrefix (Nat.sub_le w r) pref' x)
    exact if bucket.Nonempty then
      .inl (buildAux S r (Nat.le_of_succ_le hr) pref')
    else
      .inr (OrderedSet.least (S.filter (fun x ↦ prefixLt (Nat.sub_le w r) pref' x)))

/-- Build the canonical threaded trie for a finite set `S : Finset (DigitKey b w)`. -/
noncomputable def build {b w : ℕ} (S : Finset (DigitKey b w)) :
    ThreadedTrie b (DigitKey b w) w :=
  buildAux S w le_rfl (fun i ↦ Fin.elim0 (Fin.cast (Nat.sub_self w) i))

private lemma buildAux_lookupSucc_spec {b w : ℕ} (S : Finset (DigitKey b w)) :
    ∀ (r : ℕ) (hr : r ≤ w) (pref : Fin (w - r) → Fin b) (q : Fin r → Fin b),
      (r = w ∨ ∃ x ∈ S, hasPrefix (Nat.sub_le w r) pref x) →
      lookupSucc (buildAux S r hr pref) q =
        OrderedSet.least (S.filter (fun x ↦
          (toLex fun i : Fin w ↦
            if hi : i.val < w - r then pref ⟨i.val, hi⟩
            else q ⟨i.val - (w - r), by omega⟩) ≤ x)) := by
  intro r
  induction r with
  | zero =>
    intro hr pref q hnonempty
    classical
    dsimp only [buildAux, lookupSucc]
    set key : DigitKey b w := toLex fun i ↦ pref ⟨i.val, by omega⟩
    have hfull_eq : (toLex fun i : Fin w ↦
        if hi : i.val < w - 0 then pref ⟨i.val, hi⟩ else q ⟨i.val - (w - 0), by omega⟩) = key := by
      apply congrArg toLex
      funext i
      have hi : i.val < w - 0 := by omega
      simp only [hi, ↓reduceDIte]
    rw [hfull_eq]
    by_cases hmem : key ∈ S
    · simp only [hmem, ↓reduceIte]
      apply OrderedSet.LeastResult.eq_least
      simp only [LeastResult, Finset.mem_filter]
      exact ⟨⟨hmem, le_rfl⟩, fun y hy ↦ hy.2⟩
    · simp only [hmem, ↓reduceIte]
      rcases hnonempty with hw0 | ⟨x, hxS, hxpref⟩
      · have h0 : w = 0 := hw0.symm
        subst h0
        apply OrderedSet.LeastResult.eq_least
        simp only [LeastResult, Finset.filter_eq_empty_iff]
        intro y hy _
        have hyk : y = key := by
          apply ofLex.injective
          funext i
          exact Fin.elim0 i
        exact hmem (hyk ▸ hy)
      · have hxk : x = key := by
          apply ofLex.injective
          funext i
          have hi : i.val < w - 0 := by omega
          exact hxpref ⟨i.val, hi⟩
        exact absurd (hxk ▸ hxS) hmem
  | succ r ih =>
    intro hr pref q _
    classical
    dsimp only [buildAux, lookupSucc]
    set pref' : Fin (w - r) → Fin b :=
      fun j ↦ if hj : j.val < w - (r + 1) then pref ⟨j.val, hj⟩ else q 0
    set full : DigitKey b w := toLex fun i ↦
      if hi : i.val < w - (r + 1) then pref ⟨i.val, hi⟩
      else q ⟨i.val - (w - (r + 1)), by omega⟩
    have hfull_step :
        (toLex fun i : Fin w ↦
          if hi : i.val < w - r then pref' ⟨i.val, hi⟩
          else Fin.tail q ⟨i.val - (w - r), by omega⟩) = full := by
      apply congrArg toLex
      funext i
      by_cases h1 : i.val < w - (r + 1)
      · have h2 : i.val < w - r := by omega
        simp only [h1, h2, ↓reduceDIte, pref']
      · by_cases h2 : i.val < w - r
        · simp only [h1, h2, ↓reduceDIte, pref']
          exact congrArg q (Fin.ext (by simp only [Fin.val_zero]; omega))
        · simp only [h1, h2, ↓reduceDIte, Fin.tail]
          exact congrArg q (Fin.ext (by simp only [Fin.val_succ]; omega))
    by_cases hne : (S.filter (fun x ↦ hasPrefix (Nat.sub_le w r) pref' x)).Nonempty
    · simp only [hne, ↓reduceIte]
      obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_filter] at hx
      rw [ih (Nat.le_of_succ_le hr) pref' (Fin.tail q) (Or.inr ⟨x, hx⟩), hfull_step]
    · simp only [hne, ↓reduceIte]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      have hfull_pref : ∀ (m : Fin w) (hm : m.val < w - r),
          ofLex full m = pref' ⟨m.val, hm⟩ := by
        intro m hm
        have h := (congrFun (congrArg ofLex hfull_step) m).symm
        change ofLex full m =
          (if hi : m.val < w - r then pref' ⟨m.val, hi⟩
           else Fin.tail q ⟨m.val - (w - r), by omega⟩) at h
        simpa only [hm, ↓reduceDIte] using h
      constructor
      · intro ⟨hxS, hplt⟩
        refine ⟨hxS, ?_⟩
        obtain ⟨j, heq, hlt⟩ := hplt
        refine le_of_lt ?_
        refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩, ?_, ?_⟩
        · intro m hm
          have hm' : m.val < w - r := Nat.lt_trans hm j.isLt
          change ofLex full m = ofLex x m
          rw [hfull_pref m hm', heq ⟨m.val, hm'⟩ hm]
        · change ofLex full ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩ <
            ofLex x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩
          rw [hfull_pref ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩ j.isLt]
          exact hlt
      · intro ⟨hxS, hle⟩
        refine ⟨hxS, ?_⟩
        have hnotpref : ¬ hasPrefix (Nat.sub_le w r) pref' x := by
          intro hp
          exact hne ⟨x, Finset.mem_filter.mpr ⟨hxS, hp⟩⟩
        have hlt : full < x := by
          rcases hle.eq_or_lt with rfl | hlt
          · exfalso
            apply hnotpref
            intro j
            exact hfull_pref ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩ j.isLt
          · exact hlt
        obtain ⟨m, heqm, hltm⟩ := hlt
        by_cases hm : m.val < w - r
        · refine ⟨⟨m.val, hm⟩, ?_, ?_⟩
          · intro j hj
            have h1 : ofLex full ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩ =
                ofLex x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩ :=
              heqm ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩ hj
            rw [← hfull_pref ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩ j.isLt]
            exact h1.symm
          · rw [← hfull_pref m hm]
            exact hltm
        · exfalso
          apply hnotpref
          intro j
          have hjm : (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩ : Fin w) < m := by
            change j.val < m.val
            omega
          have h1 : ofLex full ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩ =
              ofLex x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩ :=
            heqm ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩ hjm
          rw [← hfull_pref ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le w r)⟩ j.isLt]
          exact h1.symm

/-- **Correctness of threaded trie successor lookup** (`main.tex:126, 171`): for any finite set `S`
of width-`w` base-`b` keys and any query `q`, `lookupSucc (build S) q` returns the exact smallest
key in `S` greater than or equal to `q` (or `none` if no such key exists). -/
theorem build_lookupSucc_spec {b w : ℕ} (S : Finset (DigitKey b w)) (q : Fin w → Fin b) :
    lookupSucc (build S) q = OrderedSet.least (S.filter (fun x ↦ toLex q ≤ x)) := by
  have h := buildAux_lookupSucc_spec S w le_rfl
    (fun i ↦ Fin.elim0 (Fin.cast (Nat.sub_self w) i)) q (Or.inl rfl)
  have hq : (toLex fun i : Fin w ↦
      if hi : i.val < w - w then
        (fun j ↦ Fin.elim0 (Fin.cast (Nat.sub_self w) j)) ⟨i.val, hi⟩
      else q ⟨i.val - (w - w), by omega⟩) = toLex q := by
    apply congrArg toLex
    funext i
    have hi : ¬ i.val < w - w := by omega
    simp only [hi, ↓reduceDIte]
    exact congrArg q (Fin.ext (by dsimp only; omega))
  simpa only [build, hq] using h

private lemma buildAux_keys {b w : ℕ} (S : Finset (DigitKey b w)) :
    ∀ (r : ℕ) (hr : r ≤ w) (pref : Fin (w - r) → Fin b),
      let _ := Classical.decPred (hasPrefix (Nat.sub_le w r) pref)
      keys (buildAux S r hr pref) = S.filter (fun x ↦ hasPrefix (Nat.sub_le w r) pref x) := by
  intro r
  induction r with
  | zero =>
    intro hr pref
    classical
    dsimp only [buildAux]
    set key : DigitKey b w := toLex fun i ↦ pref ⟨i.val, by omega⟩
    have hfilt : ∀ x : DigitKey b w, hasPrefix (Nat.sub_le w 0) pref x ↔ x = key := by
      intro x
      constructor
      · intro hp
        apply ofLex.injective
        funext i
        have hi : i.val < w - 0 := by omega
        exact hp ⟨i.val, hi⟩
      · rintro rfl j
        rfl
    by_cases hmem : key ∈ S
    · simp only [hmem, ↓reduceIte]
      ext x
      simp only [keys, Finset.mem_singleton, Finset.mem_filter, hfilt]
      exact ⟨fun h ↦ ⟨h ▸ hmem, h⟩, fun h ↦ h.2⟩
    · simp only [hmem, ↓reduceIte]
      ext x
      simp only [keys, Finset.notMem_empty, Finset.mem_filter, hfilt, false_iff, not_and]
      rintro hx rfl
      exact hmem hx
  | succ r ih =>
    intro hr pref
    classical
    dsimp only [buildAux, keys]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨d, hxd⟩
      set pref' : Fin (w - r) → Fin b :=
        fun j ↦ if hj : j.val < w - (r + 1) then pref ⟨j.val, hj⟩ else d
      by_cases hne : (S.filter (fun y ↦ hasPrefix (Nat.sub_le w r) pref' y)).Nonempty
      · simp only [hne, ↓reduceIte] at hxd
        rw [ih (Nat.le_of_succ_le hr) pref', Finset.mem_filter] at hxd
        refine ⟨hxd.1, fun j ↦ ?_⟩
        have h := hxd.2 ⟨j.val, by omega⟩
        simpa only [pref', j.isLt, ↓reduceDIte] using h
      · simp only [hne, ↓reduceIte, Finset.notMem_empty] at hxd
    · rintro ⟨hxS, hpx⟩
      have hidx : w - (r + 1) < w := by omega
      let d : Fin b := ofLex x ⟨w - (r + 1), hidx⟩
      refine ⟨d, ?_⟩
      set pref' : Fin (w - r) → Fin b :=
        fun j ↦ if hj : j.val < w - (r + 1) then pref ⟨j.val, hj⟩ else d
      have hpx' : hasPrefix (Nat.sub_le w r) pref' x := by
        intro j
        by_cases hlt : j.val < w - (r + 1)
        · simp only [pref', hlt, ↓reduceDIte]
          exact hpx ⟨j.val, hlt⟩
        · simp only [pref', hlt, ↓reduceDIte, d]
          exact congrArg (ofLex x) (Fin.ext (by dsimp only; omega))
      have hne : (S.filter (fun y ↦ hasPrefix (Nat.sub_le w r) pref' y)).Nonempty :=
        ⟨x, Finset.mem_filter.mpr ⟨hxS, hpx'⟩⟩
      simp only [hne, ↓reduceIte]
      rw [ih (Nat.le_of_succ_le hr) pref', Finset.mem_filter]
      exact ⟨hxS, hpx'⟩

/-- The canonical threaded trie `build S` stores exactly the key set `S`. -/
@[simp]
theorem build_keys {b w : ℕ} (S : Finset (DigitKey b w)) : keys (build S) = S := by
  classical
  rw [build, buildAux_keys]
  ext x
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro _ j
  exact False.elim (by have := j.isLt; omega)

private lemma buildAux_nodeCount_le {b w : ℕ} (S : Finset (DigitKey b w)) :
    ∀ (r : ℕ) (hr : r ≤ w) (pref : Fin (w - r) → Fin b),
      let _ := Classical.decPred (hasPrefix (Nat.sub_le w r) pref)
      nodeCount (buildAux S r hr pref) ≤
        1 + r * (S.filter (fun x ↦ hasPrefix (Nat.sub_le w r) pref x)).card := by
  intro r
  induction r with
  | zero =>
    intro hr pref
    simp [nodeCount]
  | succ r ih =>
    intro hr pref
    classical
    dsimp only [buildAux, nodeCount]
    set B := S.filter (fun x ↦ hasPrefix (Nat.sub_le w (r + 1)) pref x)
    let bucketOf : Fin b → Finset (DigitKey b w) := fun d ↦
      S.filter (fun x ↦ hasPrefix (Nat.sub_le w r)
        (fun j ↦ if hj : j.val < w - (r + 1) then pref ⟨j.val, hj⟩ else d) x)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin b)) : Set (Fin b)) bucketOf := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [bucketOf, Finset.mem_filter] at hx₁ hx₂
      have h1 := hx₁.2 ⟨w - (r + 1), by omega⟩
      have h2 := hx₂.2 ⟨w - (r + 1), by omega⟩
      simp only [lt_irrefl, ↓reduceDIte] at h1 h2
      exact hne (h1.symm.trans h2)
    have hsub : Finset.univ.biUnion bucketOf ⊆ B := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucketOf,
        Finset.mem_filter] at hx
      rcases hx with ⟨d, hxS, hpx⟩
      refine Finset.mem_filter.mpr ⟨hxS, fun j ↦ ?_⟩
      have h := hpx ⟨j.val, by omega⟩
      simpa only [j.isLt, ↓reduceDIte] using h
    have hsum_card : (∑ d : Fin b, (bucketOf d).card) ≤ B.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    refine Nat.add_le_add_left ?_ 1
    calc
      (∑ d : Fin b, _)
        ≤ ∑ d : Fin b, (r + 1) * (bucketOf d).card := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          split_ifs with hne
          · have hbeq :
                {x ∈ S | hasPrefix (Nat.sub_le w r)
                  (fun j ↦ if hj : j.val < w - (r + 1) then pref ⟨j.val, hj⟩ else d) x} =
                bucketOf d := by
              ext x
              simp only [bucketOf, Finset.mem_filter]
            have hne' : (bucketOf d).Nonempty := hbeq ▸ hne
            have hpos : 1 ≤ (bucketOf d).card := Finset.Nonempty.card_pos hne'
            have hih := ih (Nat.le_of_succ_le hr)
              (fun j ↦ if hj : j.val < w - (r + 1) then pref ⟨j.val, hj⟩ else d)
            have hih' : nodeCount (buildAux S r (Nat.le_of_succ_le hr)
                (fun j ↦ if hj : j.val < w - (r + 1) then pref ⟨j.val, hj⟩ else d)) ≤
                1 + r * (bucketOf d).card := by
              simpa only [hbeq] using hih
            nlinarith
          · exact Nat.zero_le _
      _ = (r + 1) * ∑ d : Fin b, (bucketOf d).card := by rw [Finset.mul_sum]
      _ ≤ (r + 1) * B.card := Nat.mul_le_mul_left _ hsum_card

/-- **Fixed-width trie node bound** (`main.tex:186, 206`): for a fixed key width `w`, the
canonical threaded trie storing `S` has at most `1 + w * |S|` nodes. -/
theorem build_nodeCount_le {b w : ℕ} (S : Finset (DigitKey b w)) :
    nodeCount (build S) ≤ 1 + w * S.card := by
  classical
  have h := buildAux_nodeCount_le S w le_rfl (fun i ↦ Fin.elim0 (Fin.cast (Nat.sub_self w) i))
  have hfilt : S.filter (fun x ↦ hasPrefix (Nat.sub_le w w)
      (fun i ↦ Fin.elim0 (Fin.cast (Nat.sub_self w) i)) x) = S := by
    ext x
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _ j
    exact False.elim (by have := j.isLt; omega)
  simpa only [build, hfilt] using h

/-- Two-digit vector `(d₀, d₁)` in base `b` (used for the decimal width-2 example from
`main.tex:126`). -/
@[expose] def digit2 {b : ℕ} (d₀ d₁ : Fin b) : Fin 2 → Fin b :=
  fun i ↦ if i.val = 0 then d₀ else d₁

/-- Non-vacuity witness for `ThreadedTrie`: a decimal width-2 trie storing `{08, 42}`
(matching `main.tex:126`) locates `08` for query `05`, `42` for query `10`, and `none` for `50`. -/
theorem threadedTrie_nonvacuous :
    ∃ (S : Finset (DigitKey 10 2)),
      S.card = 2 ∧
      lookupSucc (build S) (digit2 ⟨0, by decide⟩ ⟨5, by decide⟩) =
        some (toLex (digit2 ⟨0, by decide⟩ ⟨8, by decide⟩)) ∧
      lookupSucc (build S) (digit2 ⟨1, by decide⟩ ⟨0, by decide⟩) =
        some (toLex (digit2 ⟨4, by decide⟩ ⟨2, by decide⟩)) ∧
      lookupSucc (build S) (digit2 ⟨5, by decide⟩ ⟨0, by decide⟩) = none := by
  let k8 : DigitKey 10 2 := toLex (digit2 ⟨0, by decide⟩ ⟨8, by decide⟩)
  let k42 : DigitKey 10 2 := toLex (digit2 ⟨4, by decide⟩ ⟨2, by decide⟩)
  have hne : k8 ≠ k42 := by
    intro h
    have h0 := congrFun (congrArg ofLex h) 0
    simp [k8, k42, digit2] at h0
  refine ⟨{k8, k42}, Finset.card_pair hne, ?_, ?_, ?_⟩
  · rw [build_lookupSucc_spec]
    symm
    apply OrderedSet.LeastResult.eq_least
    have hlt1 : toLex (digit2 ⟨0, by decide⟩ ⟨5, by decide⟩) ≤ k8 := by
      refine le_of_lt ⟨⟨1, by decide⟩, ?_, by decide⟩
      intro j hj
      have hj0 : j.val = 0 := by change j.val < 1 at hj; omega
      simp [k8, digit2, hj0]
    have hlt2 : k8 ≤ k42 :=
      le_of_lt ⟨⟨0, by decide⟩, fun j hj ↦ False.elim (by change j.val < 0 at hj; omega), by decide⟩
    simp only [LeastResult, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨⟨Or.inl rfl, hlt1⟩, ?_⟩
    rintro y ⟨rfl | rfl, _⟩
    · exact le_rfl
    · exact hlt2
  · rw [build_lookupSucc_spec]
    symm
    apply OrderedSet.LeastResult.eq_least
    have hnot : ¬ (toLex (digit2 ⟨1, by decide⟩ ⟨0, by decide⟩) ≤ k8) := by
      rw [not_le]
      exact ⟨⟨0, by decide⟩, fun j hj ↦ False.elim (by change j.val < 0 at hj; omega), by decide⟩
    have hlt : toLex (digit2 ⟨1, by decide⟩ ⟨0, by decide⟩) ≤ k42 :=
      le_of_lt ⟨⟨0, by decide⟩, fun j hj ↦ False.elim (by change j.val < 0 at hj; omega), by decide⟩
    simp only [LeastResult, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨⟨Or.inr rfl, hlt⟩, ?_⟩
    rintro y ⟨rfl | rfl, hy⟩
    · exact absurd hy hnot
    · exact le_rfl
  · rw [build_lookupSucc_spec]
    symm
    apply OrderedSet.LeastResult.eq_least
    simp only [LeastResult, Finset.filter_eq_empty_iff, Finset.mem_insert, Finset.mem_singleton]
    rintro y (rfl | rfl)
    · rw [not_le]
      exact ⟨⟨0, by decide⟩, fun j hj ↦ False.elim (by change j.val < 0 at hj; omega), by decide⟩
    · rw [not_le]
      exact ⟨⟨0, by decide⟩, fun j hj ↦ False.elim (by change j.val < 0 at hj; omega), by decide⟩

end ThreadedTrie

end Papers.arxiv_1607_00208
