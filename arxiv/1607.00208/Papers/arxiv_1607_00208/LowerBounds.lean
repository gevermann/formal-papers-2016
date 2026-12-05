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

public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.Query.Sort.Insertion.Defs
public import Cslib.Algorithms.Lean.Query.Sort.IsSort
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import CslibFrontier.Computability.PointerMachine.Defs
public import CslibFrontier.DataStructure.AVLTree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1607_00208.BitsKDTree
public import Papers.arxiv_1607_00208.Defs

import Cslib.Algorithms.Lean.Query.Sort.Insertion.Lemmas
import Cslib.Algorithms.Lean.Query.Sort.LowerBound
import CslibFrontier.Computability.PointerMachine.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Case-2 Refutations of Claimed `O(n)` Construction and `Θ(1)` Insertion (`arXiv:1607.00208`)

This module proves three independent, standard-Lean-axioms refutations of the claimed `O(n)`
construction time (Lemma 1, `main.tex:187-188`; Lemma `\ref{t1}`, `main.tex:201-208`) and
claimed `Θ(1)` insertion time (Lemma `\ref{ins}`, `main.tex:235-240`) of T. Hema and
K. S. Easwarakumar, *"An Optimal Algorithm for Range Search on Multidimensional Points"*
(`arXiv:1607.00208`):

1. **Comparison-model `Ω(n log n)` construction & non-`O(1)` insertion lower bounds** (via
   `Cslib.Query.IsSort.lowerBound_infinite`): because `BITS` `k`d-tree construction produces a
   tree whose inorder traversal is the lexicographically sorted sequence of points (`main.tex:65,
   104`), every comparison-based construction algorithm performs at least `⌈log₂(n!)⌉` comparisons
   in the worst case (`refute_linear_time_construction_kd`, `refute_linear_time_construction_2d`),
   and no comparison-based online insertion algorithm can run in `O(1)` worst-case or amortized
   comparisons (`refute_constant_time_insertion_comparison_kd`).
2. **Height-balanced (AVL) ancestor height-update lower bound** (directly refuting `main.tex:207`'s
   *"at most one rotation, so constant time"* argument on `Cslib.DataStructure.AVLTree`): even
   given an `O(1)` pointer to the leaf insertion site, inserting a key into a perfect AVL tree of
   height `h` (`n = 2^h - 1` nodes) strictly increases the cached height of all `h = log₂(n + 1)`
   ancestors on the root-to-leaf path while performing zero rotations
   (`perfectAVL_insert_heightChanges`, `refute_constant_time_avl_height_maintenance`).
3. **Constant-height fixed-radix threaded trie impossibility & `Cslib.PointerMachine` reachability
   lower bound** (refuting the constant-height trie premise in `main.tex:126, 184, 186, 206` and
   pointer-machine `O(1)` access in `main.tex:40, 243`): a base-`b` trie of constant height `w`
   holds at most `b^w` keys (`refute_constant_height_trie_unbounded`), and in any
   `Cslib.PointerMachine` with fixed layout `L`, at most `L.ptrRegs * (L.ptrFields + 1)^t`
   pre-existing heap records are reachable in `t` execution steps
   (`pm_runs_reg_subset_reachable`, `refute_constant_time_pointerMachine_access`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1607_00208

open Cslib Cslib.Query Cslib.DataStructure Cslib.PointerMachine

/-! ## 1. Comparison-Model Construction & Insertion Lower Bounds (via `Cslib.Query`) -/

private lemma pow_mul_factorial_le (m j : ℕ) :
    m ^ j * Nat.factorial m ≤ Nat.factorial (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma pow_le_factorial_two_mul (m : ℕ) : m ^ m ≤ Nat.factorial (2 * m) := by
  have h := pow_mul_factorial_le m m
  have h1 : m ^ m ≤ m ^ m * Nat.factorial m := Nat.le_mul_of_pos_right _ (Nat.factorial_pos m)
  rw [show m + m = 2 * m by omega] at h
  exact h1.trans h

private lemma lt_two_pow_self (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

/-- `⌈log₂(n!)⌉` grows strictly super-linearly: for every `C : ℕ`, there exists `n : ℕ` with
`C * n + C < Nat.clog 2 (Nat.factorial n)`. -/
theorem clog_two_factorial_superlinear (C : ℕ) :
    ∃ n : ℕ, C * n + C < Nat.clog 2 (Nat.factorial n) := by
  let m : ℕ := 2 ^ (2 * C + 3)
  refine ⟨2 * m, ?_⟩
  rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
  have hm_gt : 2 * C + 3 < m := lt_two_pow_self (2 * C + 3)
  have hexp : C * (2 * m) + C < (2 * C + 3) * m := by nlinarith
  have hpow : 2 ^ (C * (2 * m) + C) < 2 ^ ((2 * C + 3) * m) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hexp
  have hfac : 2 ^ ((2 * C + 3) * m) ≤ Nat.factorial (2 * m) := by
    rw [pow_mul]
    exact pow_le_factorial_two_mul m
  exact hpow.trans_le hfac

/-- `LexPoint k` is infinite whenever `1 ≤ k`. -/
theorem infinite_lexPoint {k : ℕ} (hk : 1 ≤ k) : Infinite (LexPoint k) := by
  refine Infinite.of_injective (fun n : ℕ ↦ (toLex (fun _ : Fin k ↦ (n : ℝ)) : LexPoint k)) ?_
  intro n m h
  have h0 : (n : ℝ) = (m : ℝ) := congrFun (congrArg ofLex h) ⟨0, hk⟩
  exact_mod_cast h0

/-- Specification of a comparison-based `BITS` tree construction algorithm (`main.tex:65, 104`):
given a list `xs` of points, `build xs` makes only pairwise `LEQuery` comparisons and produces a
tree `T` whose comparison-free inorder traversal `inorder` is a permutation of `xs` sorted under
any total-order oracle. -/
structure IsBitsTreeConstructor (α : Type) (T : Type)
    (build : List α → FreeM (LEQuery α) T) (inorder : T → List α) : Prop where
  /-- The inorder traversal of the constructed tree is a permutation of the input list. -/
  perm : ∀ (xs : List α) (oracle : {ι : Type} → LEQuery α ι → ι),
    (inorder ((build xs).eval oracle)).Perm xs
  /-- Under any total-order oracle, the inorder traversal is sorted (`main.tex:65, 104`). -/
  sorted : ∀ (xs : List α) (oracle : {ι : Type} → LEQuery α ι → ι)
    (r : α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r],
    (∀ a b, oracle (.le a b) = decide (r a b)) →
    (inorder ((build xs).eval oracle)).Pairwise r

/-- **Information-theoretic comparison lower bound for BITS kd-tree construction**:
for any `k ≥ 1`, every comparison-based `BITS` tree constructor on `LexPoint k` performs at least
`⌈log₂(n!)⌉` comparisons in the worst case (via `Cslib.Query.IsSort.lowerBound_infinite`). -/
theorem bitsTreeConstructor_comparison_lowerBound {k : ℕ} (hk : 1 ≤ k) {T : Type}
    {build : List (LexPoint k) → FreeM (LEQuery (LexPoint k)) T}
    {inorder : T → List (LexPoint k)}
    (hbuild : IsBitsTreeConstructor (LexPoint k) T build inorder) :
    LowerBound build List.length (fun n ↦ Nat.clog 2 (Nat.factorial n)) := by
  have : Infinite (LexPoint k) := infinite_lexPoint hk
  let sort : List (LexPoint k) → FreeM (LEQuery (LexPoint k)) (List (LexPoint k)) :=
    fun xs ↦ inorder <$> build xs
  have hsort : IsSort sort :=
    { perm := fun xs oracle ↦ by
        simpa only [sort, FreeM.eval_map] using hbuild.perm xs oracle
      sorted := fun xs oracle r _ _ _ horacle ↦ by
        simpa only [sort, FreeM.eval_map] using hbuild.sorted xs oracle r horacle }
  have hlb := hsort.lowerBound_infinite
  intro n
  obtain ⟨xs, hlen, oracle, hcnt⟩ := hlb n
  refine ⟨xs, hlen, oracle, ?_⟩
  simpa only [sort, FreeM.countQueries_map] using hcnt

/-- **Case-2 Refutation of Lemma `\ref{t1}` (`main.tex:201-208`) — `O(n)` construction time**:
for every dimension `k ≥ 1`, NO comparison-based `BITS` `k`d-tree construction algorithm on
`LexPoint k` can run in `O(n)` comparisons (for any constant `C : ℕ`). -/
theorem refute_linear_time_construction_kd {k : ℕ} (hk : 1 ≤ k) {T : Type}
    {build : List (LexPoint k) → FreeM (LEQuery (LexPoint k)) T}
    {inorder : T → List (LexPoint k)}
    (hbuild : IsBitsTreeConstructor (LexPoint k) T build inorder) :
    ¬ ∃ C : ℕ, UpperBound build List.length (fun n ↦ C * n + C) := by
  rintro ⟨C, hC⟩
  have hlb := bitsTreeConstructor_comparison_lowerBound hk hbuild
  obtain ⟨n, hn⟩ := clog_two_factorial_superlinear C
  have hle := hlb.le_upperBound hC n
  omega

/-- **Case-2 Refutation of Lemma 1 (`main.tex:187-188`) — `O(n)` construction time in 2D**:
NO comparison-based `BITS` 2d-tree construction algorithm can run in `O(n)` comparisons. -/
theorem refute_linear_time_construction_2d {T : Type}
    {build : List (LexPoint 2) → FreeM (LEQuery (LexPoint 2)) T}
    {inorder : T → List (LexPoint 2)}
    (hbuild : IsBitsTreeConstructor (LexPoint 2) T build inorder) :
    ¬ ∃ C : ℕ, UpperBound build List.length (fun n ↦ C * n + C) :=
  refute_linear_time_construction_kd (by decide) hbuild

/-- Sequential construction from an empty state and a comparison-based online insertion step
(`main.tex:207`: "construction of BITS kd-tree is considered as a sequence of insertions"). -/
@[expose] def buildByInsertions {α T : Type} (empty : T)
    (ins : α → T → FreeM (LEQuery α) T) : List α → FreeM (LEQuery α) T
  | [] => pure empty
  | x :: xs => buildByInsertions empty ins xs >>= ins x

private theorem countQueries_buildByInsertions_le {α T : Type} (empty : T)
    (ins : α → T → FreeM (LEQuery α) T) (C : ℕ)
    (hC : ∀ (oracle : {ι : Type} → LEQuery α ι → ι) (x : α) (t : T),
      (ins x t).countQueries oracle ≤ C)
    (oracle : {ι : Type} → LEQuery α ι → ι) (xs : List α) :
    (buildByInsertions empty ins xs).countQueries oracle ≤ C * xs.length := by
  induction xs with
  | nil => simp [buildByInsertions]
  | cons x rest ih =>
    simp only [buildByInsertions, FreeM.countQueries_bind, List.length_cons]
    have hstep := hC oracle x ((buildByInsertions empty ins rest).eval oracle)
    nlinarith

/-- **Case-2 Refutation of Lemma `\ref{ins}` (`main.tex:235-237`) — `Θ(1)` insertion time in the
comparison model**: for every `k ≥ 1`, NO comparison-based online insertion routine producing a
valid sorted inorder sequence can run in `O(1)` comparisons per insertion (nor even `O(1)`
amortized comparisons over `n` insertions). -/
theorem refute_constant_time_insertion_comparison_kd {k : ℕ} (hk : 1 ≤ k) {T : Type}
    {empty : T} {ins : LexPoint k → T → FreeM (LEQuery (LexPoint k)) T}
    {inorder : T → List (LexPoint k)}
    (hins : IsBitsTreeConstructor (LexPoint k) T (buildByInsertions empty ins) inorder) :
    ¬ ∃ C : ℕ, ∀ (oracle : {ι : Type} → LEQuery (LexPoint k) ι → ι)
      (x : LexPoint k) (t : T), (ins x t).countQueries oracle ≤ C := by
  rintro ⟨C, hC⟩
  apply refute_linear_time_construction_kd hk hins
  refine ⟨C, UpperBound.of_pointwise (fun a b hab ↦ by nlinarith) fun oracle xs ↦ ?_⟩
  exact (countQueries_buildByInsertions_le empty ins C hC oracle xs).trans (Nat.le_add_right _ C)

/-- **Standing-hypothesis non-vacuity witness for comparison-based BITS tree constructors and
inserters**: `Cslib.Query.orderedInsert` (`Cslib.Algorithms.Lean.Query.Sort.Insertion`) inhabits
`IsBitsTreeConstructor (LexPoint k)` via `buildByInsertions`. -/
theorem bitsTreeConstructor_nonvacuous (k : ℕ) :
    IsBitsTreeConstructor (LexPoint k) (List (LexPoint k))
      (buildByInsertions [] orderedInsert) id := by
  have heval : ∀ (xs : List (LexPoint k))
      (oracle : {ι : Type} → LEQuery (LexPoint k) ι → ι),
      (buildByInsertions ([] : List (LexPoint k)) orderedInsert xs).eval oracle =
        (insertionSort xs).eval oracle := by
    intro xs oracle
    induction xs with
    | nil =>
      rw [buildByInsertions, FreeM.eval_pure, eval_insertionSort, List.insertionSort_nil]
    | cons x rest ih =>
      rw [buildByInsertions, FreeM.eval_bind, ih, eval_orderedInsert, eval_insertionSort,
        eval_insertionSort, List.insertionSort_cons]
  exact
    { perm := fun xs oracle ↦ by
        simpa only [id_eq, heval] using insertionSort_isSort.perm xs oracle
      sorted := fun xs oracle r _ _ _ horacle ↦ by
        simpa only [id_eq, heval] using insertionSort_isSort.sorted xs oracle r horacle }

/-! ## 2. AVL Ancestor Height-Update Lower Bound (Refuting `main.tex:207` / Lemma `\ref{ins}`) -/

/-- A perfect (complete) binary search tree of height `h` storing the `2^h - 1` consecutive
natural numbers `{offset, …, offset + 2^h - 2}` in strict BST order. -/
@[expose] def perfectAVL : (h : ℕ) → (offset : ℕ) → AVLTree ℕ
  | 0, _ => .nil
  | h + 1, offset =>
      .node (offset + 2 ^ h - 1) (h + 1)
        (perfectAVL h offset)
        (perfectAVL h (offset + 2 ^ h))

/-- `perfectAVL h offset` has cached height `h`. -/
@[simp]
theorem perfectAVL_cachedHeight (h offset : ℕ) :
    (perfectAVL h offset).cachedHeight = h := by
  cases h <;> rfl

/-- `perfectAVL h offset` has `2^h - 1` nodes. -/
theorem perfectAVL_numNodes (h offset : ℕ) :
    (perfectAVL h offset).numNodes = 2 ^ h - 1 := by
  induction h generalizing offset with
  | zero => rfl
  | succ h ih =>
    simp only [perfectAVL, AVLTree.numNodes_node, ih]
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- `perfectAVL h offset` is height-consistent. -/
theorem perfectAVL_heightConsistent (h offset : ℕ) :
    (perfectAVL h offset).HeightConsistent := by
  induction h generalizing offset with
  | zero => trivial
  | succ h ih =>
    exact ⟨by simp only [perfectAVL_cachedHeight, max_self]; omega, ih offset, ih (offset + 2 ^ h)⟩

/-- `perfectAVL h offset` is AVL-balanced (every node has balance factor `0`). -/
theorem perfectAVL_balanced (h offset : ℕ) :
    (perfectAVL h offset).Balanced := by
  induction h generalizing offset with
  | zero => trivial
  | succ h ih =>
    refine ⟨?_, ?_, ih offset, ih (offset + 2 ^ h)⟩ <;>
      simp only [perfectAVL_cachedHeight] <;> omega

/-- Exact element set stored in `perfectAVL h offset`: `{ x | offset ≤ x ∧ x + 1 < offset + 2^h }`.
-/
theorem mem_perfectAVL_elements (h offset x : ℕ) :
    x ∈ (perfectAVL h offset).elements ↔ offset ≤ x ∧ x + 1 < offset + 2 ^ h := by
  induction h generalizing offset with
  | zero =>
    simp only [perfectAVL, AVLTree.elements_nil, Finset.notMem_empty, pow_zero, false_iff, not_and]
    omega
  | succ h ih =>
    simp only [perfectAVL, AVLTree.mem_elements_node, ih]
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- `perfectAVL h offset` is strictly BST-ordered. -/
theorem perfectAVL_ordered (h offset : ℕ) :
    (perfectAVL h offset).Ordered := by
  induction h generalizing offset with
  | zero => trivial
  | succ h ih =>
    have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    refine ⟨ih offset, ih (offset + 2 ^ h), ?_, ?_⟩
    · intro x hx
      have hx' := (mem_perfectAVL_elements h offset x).mp hx
      omega
    · intro x hx
      have hx' := (mem_perfectAVL_elements h (offset + 2 ^ h) x).mp hx
      omega

/-- `perfectAVL h offset` is a valid AVL tree for all `h` and `offset`. -/
theorem perfectAVL_valid (h offset : ℕ) :
    (perfectAVL h offset).Valid :=
  ⟨perfectAVL_ordered h offset, perfectAVL_heightConsistent h offset, perfectAVL_balanced h offset⟩

/-- Number of existing ancestor nodes along the insertion path of `x` in `t` whose cached height
strictly increases upon `AVLTree.insert x t` (measuring the unavoidable bottom-up height/balance
updates even if the leaf insertion position is known in `O(1)` time). -/
@[expose] def avlInsertHeightChanges {α : Type*} [LinearOrder α] (x : α) : AVLTree α → ℕ
  | .nil => 0
  | .node a h l r =>
      let childChanges :=
        if x < a then avlInsertHeightChanges x l
        else if a < x then avlInsertHeightChanges x r
        else 0
      (if h < (AVLTree.insert x (.node a h l r)).cachedHeight then 1 else 0) + childChanges

private theorem perfectAVL_insert_zero_height (h : ℕ) :
    (AVLTree.insert 0 (perfectAVL h 1)).cachedHeight = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have hlt : 0 < 1 + 2 ^ h - 1 := by
      have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      omega
    have hbal :
        AVLTree.insert 0 (perfectAVL (h + 1) 1) =
          .node (1 + 2 ^ h - 1) (h + 2)
            (AVLTree.insert 0 (perfectAVL h 1))
            (perfectAVL h (1 + 2 ^ h)) := by
      simp only [perfectAVL, AVLTree.insert, hlt, ↓reduceIte]
      exact AVLTree.balance_eq_node (a := 1 + 2 ^ h - 1) (h := h + 2)
        (l := AVLTree.insert 0 (perfectAVL h 1)) (r := perfectAVL h (1 + 2 ^ h))
        (by rw [ih, perfectAVL_cachedHeight]; omega)
        (by rw [ih, perfectAVL_cachedHeight])
        (by rw [ih, perfectAVL_cachedHeight]; omega)
    rw [hbal, AVLTree.cachedHeight_node]

/-- **Exact `Θ(log n)` ancestor height-update theorem**: inserting `0` into the perfect AVL tree
`perfectAVL h 1` (with `n = 2^h - 1` nodes) performs zero rotations yet strictly increases the
cached height of all `h = Nat.log 2 (n + 1)` ancestors on the root-to-leaf path. -/
theorem perfectAVL_insert_heightChanges (h : ℕ) :
    avlInsertHeightChanges 0 (perfectAVL h 1) = h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have hlt : 0 < 1 + 2 ^ h - 1 := by
      have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      omega
    have hinc : h + 1 < (AVLTree.insert 0
        (.node (1 + 2 ^ h - 1) (h + 1) (perfectAVL h 1)
          (perfectAVL h (1 + 2 ^ h)))).cachedHeight := by
      have h0 := perfectAVL_insert_zero_height (h + 1)
      change (AVLTree.insert 0
        (.node (1 + 2 ^ h - 1) (h + 1) (perfectAVL h 1) (perfectAVL h (1 + 2 ^ h)))).cachedHeight =
        h + 2 at h0
      omega
    simp only [perfectAVL, avlInsertHeightChanges, hlt, hinc, ↓reduceIte, ih]
    omega

/-- **Case-2 Refutation of `main.tex:207`'s `Θ(1)` AVL insertion maintenance argument (Lemma
`\ref{t1}` & Lemma `\ref{ins}`)**: there is NO constant `C` bounding the number of ancestor
height/balance updates required by `AVLTree.insert` on valid height-balanced trees, even given an
`O(1)` pointer to the insertion leaf. -/
theorem refute_constant_time_avl_height_maintenance :
    ¬ ∃ C : ℕ, ∀ (t : AVLTree ℕ), t.Valid → ∀ x : ℕ, avlInsertHeightChanges x t ≤ C := by
  rintro ⟨C, hC⟩
  have h := hC (perfectAVL (C + 1) 1) (perfectAVL_valid (C + 1) 1) 0
  rw [perfectAVL_insert_heightChanges (C + 1)] at h
  omega

/-! ## 3. Constant-Height Trie Impossibility & `Cslib.PointerMachine` Reachability Lower Bound -/

/-- **Refutation of the constant-height fixed-radix threaded trie premise**
(`main.tex:126, 184, 186, 206`): for any fixed radix `b`, fixed trie height `w`, and dimension
`k ≥ 1`, there exists a finite set `S ⊆ ℝ^k` of size `b^w + 1` whose first-coordinate level set
`S_1` strictly exceeds the capacity `b^w` of any `ThreadedTrie b (Point 1) w`. -/
theorem refute_constant_height_trie_unbounded (b w k : ℕ) (hk : 1 ≤ k) :
    ∃ S : Finset (Point k),
      S.card = b ^ w + 1 ∧
      ∀ t : ThreadedTrie b (Point 1) w,
        (ThreadedTrie.keys t).card < (levelSet S 1 hk).card := by
  let pt : ℕ → Point k := fun i _ ↦ (i : ℝ)
  have hpt_inj : Function.Injective pt := by
    intro i j h
    have h0 : (i : ℝ) = (j : ℝ) := congrFun h ⟨0, hk⟩
    exact_mod_cast h0
  let S : Finset (Point k) := (Finset.range (b ^ w + 1)).image pt
  refine ⟨S, ?_, fun t ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
  · have hcard1 : (levelSet S 1 hk).card = b ^ w + 1 := by
      have hinj : Function.Injective (fun i : ℕ ↦ pointHead (pt i) 1 hk) := by
        intro i j h
        have h0 : (i : ℝ) = (j : ℝ) := congrFun h ⟨0, by decide⟩
        exact_mod_cast h0
      have hset : levelSet S 1 hk =
          (Finset.range (b ^ w + 1)).image (fun i ↦ pointHead (pt i) 1 hk) := by
        ext q
        simp only [mem_levelSet, S, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨i, hi, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨pt i, ⟨i, hi, rfl⟩, rfl⟩
      rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hcap := ThreadedTrie.card_keys_le t
    omega

section PointerMachineLowerBound

variable {M : Model} {L : Layout}

/-- Addresses directly pointed to by the pointer registers of a `Cslib.PointerMachine.State`. -/
@[expose] def pmRegAddrs (x : State M L) : Finset ℕ :=
  Finset.univ.biUnion fun r : Fin L.ptrRegs ↦ (x.ptr r).toFinset

/-- Addresses directly reachable in one pointer-field hop from a record in `heap`. -/
@[expose] def pmNeighbors (heap : List (Record M L)) (a : ℕ) : Finset ℕ :=
  match heap[a]? with
  | none => ∅
  | some rec => Finset.univ.biUnion fun f : Fin L.ptrFields ↦ (rec.ptr f).toFinset

/-- Pre-existing heap addresses reachable in at most `r` pointer hops from `roots`. -/
@[expose] def pmReachable (heap : List (Record M L)) (roots : Finset ℕ) : ℕ → Finset ℕ
  | 0 => roots
  | r + 1 => pmReachable heap roots r ∪ (pmReachable heap roots r).biUnion (pmNeighbors heap)

private theorem pmRegAddrs_card_le (x : State M L) : (pmRegAddrs x).card ≤ L.ptrRegs := by
  calc
    (pmRegAddrs x).card
      ≤ ∑ r : Fin L.ptrRegs, (x.ptr r).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin L.ptrRegs, 1 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        cases x.ptr r <;> simp
    _ = L.ptrRegs := by simp

private theorem pmNeighbors_card_le (heap : List (Record M L)) (a : ℕ) :
    (pmNeighbors heap a).card ≤ L.ptrFields := by
  unfold pmNeighbors
  cases heap[a]? with
  | none => simp
  | some rec =>
    calc
      (Finset.univ.biUnion fun f : Fin L.ptrFields ↦ (rec.ptr f).toFinset).card
        ≤ ∑ f : Fin L.ptrFields, (rec.ptr f).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _f : Fin L.ptrFields, 1 := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          cases rec.ptr f <;> simp
      _ = L.ptrFields := by simp

/-- **Bounded-degree reachability cardinality bound** for `Cslib.PointerMachine`: from `roots`,
at most `roots.card * (L.ptrFields + 1) ^ r` heap addresses are reachable in `r` pointer hops. -/
theorem pmReachable_card_le (heap : List (Record M L)) (roots : Finset ℕ) (r : ℕ) :
    (pmReachable heap roots r).card ≤ roots.card * (L.ptrFields + 1) ^ r := by
  induction r with
  | zero => simp [pmReachable]
  | succ r ih =>
    simp only [pmReachable]
    have hunion :
        (pmReachable heap roots r ∪ (pmReachable heap roots r).biUnion (pmNeighbors heap)).card ≤
          (pmReachable heap roots r).card +
            ((pmReachable heap roots r).biUnion (pmNeighbors heap)).card :=
      Finset.card_union_le _ _
    have hbi :
        ((pmReachable heap roots r).biUnion (pmNeighbors heap)).card ≤
          (pmReachable heap roots r).card * L.ptrFields := by
      calc
        ((pmReachable heap roots r).biUnion (pmNeighbors heap)).card
          ≤ ∑ a ∈ pmReachable heap roots r, (pmNeighbors heap a).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ pmReachable heap roots r, L.ptrFields :=
            Finset.sum_le_sum fun a _ ↦ pmNeighbors_card_le heap a
        _ = (pmReachable heap roots r).card * L.ptrFields := by simp
    have hstep :
        (pmReachable heap roots r).card + (pmReachable heap roots r).card * L.ptrFields =
          (pmReachable heap roots r).card * (L.ptrFields + 1) := by ring
    calc
      (pmReachable heap roots r ∪ (pmReachable heap roots r).biUnion (pmNeighbors heap)).card
        ≤ (pmReachable heap roots r).card * (L.ptrFields + 1) := by linarith
      _ ≤ (roots.card * (L.ptrFields + 1) ^ r) * (L.ptrFields + 1) :=
          Nat.mul_le_mul_right _ ih
      _ = roots.card * (L.ptrFields + 1) ^ (r + 1) := by rw [pow_succ, mul_assoc]

private theorem pmReachable_subset_succ (heap : List (Record M L)) (roots : Finset ℕ) (r : ℕ) :
    pmReachable heap roots r ⊆ pmReachable heap roots (r + 1) :=
  Finset.subset_union_left

private theorem pmReachable_step_mem {heap : List (Record M L)} {roots : Finset ℕ} {r m a : ℕ}
    {rec : Record M L} {f : Fin L.ptrFields}
    (hm : m ∈ pmReachable heap roots r) (hrec : heap[m]? = some rec) (hf : rec.ptr f = some a) :
    a ∈ pmReachable heap roots (r + 1) := by
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨m, hm, ?_⟩
  simp only [pmNeighbors, hrec, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨f, by simp [hf]⟩

/-- Execution invariant tracking that any pre-existing address (`< x₀.heap.length`) in a pointer
register or copied into a modified/new record after `t` steps belongs to `pmReachable x₀ ... t`. -/
private def pmReachInv (x₀ y : State M L) (t : ℕ) : Prop :=
  x₀.heap.length ≤ y.heap.length ∧
  (∀ (reg : Fin L.ptrRegs) (a : ℕ),
    y.ptr reg = some a → a < x₀.heap.length → a ∈ pmReachable x₀.heap (pmRegAddrs x₀) t) ∧
  (∀ (m : ℕ) (rec : Record M L), y.heap[m]? = some rec →
    ∀ (f : Fin L.ptrFields) (a : ℕ), rec.ptr f = some a → a < x₀.heap.length →
      (∃ rec₀, x₀.heap[m]? = some rec₀ ∧ rec₀.ptr f = some a) ∨
        a ∈ pmReachable x₀.heap (pmRegAddrs x₀) t)

private theorem pmReachInv_zero (x₀ : State M L) : pmReachInv x₀ x₀ 0 := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro reg a hreg _
    simp only [pmReachable, pmRegAddrs, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨reg, by simp [hreg]⟩
  · intro m rec hrec f a hf _
    exact Or.inl ⟨rec, hrec, hf⟩

private theorem getElem?_modify_eq {α : Type*} (xs : List α) (k : ℕ) (g : α → α) (m : ℕ) :
    (xs.modify k g)[m]? = if m = k then (xs[m]?).map g else xs[m]? := by
  induction xs generalizing k m with
  | nil => simp
  | cons x rest ih =>
    cases k with
    | zero =>
      cases m with
      | zero => simp
      | succ m => simp
    | succ k =>
      cases m with
      | zero => simp
      | succ m =>
        simpa only [List.modify, List.modifyTailIdx, List.modifyTailIdx.go,
          List.getElem?_cons_succ, Nat.succ.injEq] using ih k m

private theorem pmReachInv_effect {x₀ y : State M L} {t : ℕ} (i : Instr M L)
    (hinv : pmReachInv x₀ y t) : pmReachInv x₀ (i.effect y) (t + 1) := by
  obtain ⟨hlen, hreg, hheap⟩ := hinv
  have hsub := pmReachable_subset_succ x₀.heap (pmRegAddrs x₀) t
  have hlen' : x₀.heap.length ≤ (i.effect y).heap.length := hlen.trans (Instr.effect_length.1)
  refine ⟨hlen', ?_, ?_⟩
  · intro reg a hreg' ha
    rcases Instr.effect_provenance hreg' with ⟨r', hr'⟩ | ⟨base, rec, f, hderef, hf⟩ | ⟨haeq, _⟩
    · exact hsub (hreg r' a hr' ha)
    · rw [State.deref_eq_some] at hderef
      obtain ⟨m, hmptr, hmrec⟩ := hderef
      rcases hheap m rec hmrec f a hf ha with ⟨rec₀, hrec₀, hf₀⟩ | hreach
      · have hm_lt : m < x₀.heap.length := by
          by_contra hge
          have hnone : x₀.heap[m]? = none := List.getElem?_eq_none (not_lt.mp hge)
          rw [hnone] at hrec₀
          cases hrec₀
        exact pmReachable_step_mem (hreg base m hmptr hm_lt) hrec₀ hf₀
      · exact hsub hreach
    · omega
  · intro m rec hmrec f a hf ha
    cases i with
    | null _ | movePtr _ _ | moveData _ _ | op _ _ _ _ | goto _ | ifPtrEq _ _ _ | ifTest _ _ _ _
    | halt =>
      rcases hheap m rec hmrec f a hf ha with h0 | hreach
      · exact Or.inl h0
      · exact Or.inr (hsub hreach)
    | loadPtr _ _ base | loadData _ _ base =>
      cases h : y.deref base <;> simp only [Instr.effect, h] at hmrec <;>
        (rcases hheap m rec hmrec f a hf ha with h0 | hreach
         · exact Or.inl h0
         · exact Or.inr (hsub hreach))
    | storeData f' base s =>
      simp only [Instr.effect, State.modify] at hmrec
      cases hptr : y.ptr base with
      | none =>
        simp only [hptr] at hmrec
        rcases hheap m rec hmrec f a hf ha with h0 | hreach
        · exact Or.inl h0
        · exact Or.inr (hsub hreach)
      | some k =>
        simp only [hptr, getElem?_modify_eq] at hmrec
        split_ifs at hmrec with hmk
        · cases hget : y.heap[m]? with
          | none => simp [hget] at hmrec
          | some rec' =>
            simp only [hget, Option.map_some, Option.some.injEq] at hmrec
            rw [← hmrec] at hf
            rcases hheap m rec' hget f a hf ha with h0 | hreach
            · exact Or.inl h0
            · exact Or.inr (hsub hreach)
        · rcases hheap m rec hmrec f a hf ha with h0 | hreach
          · exact Or.inl h0
          · exact Or.inr (hsub hreach)
    | storePtr f' base r =>
      simp only [Instr.effect, State.modify] at hmrec
      cases hptr : y.ptr base with
      | none =>
        simp only [hptr] at hmrec
        rcases hheap m rec hmrec f a hf ha with h0 | hreach
        · exact Or.inl h0
        · exact Or.inr (hsub hreach)
      | some k =>
        simp only [hptr, getElem?_modify_eq] at hmrec
        split_ifs at hmrec with hmk
        · cases hget : y.heap[m]? with
          | none => simp [hget] at hmrec
          | some rec' =>
            simp only [hget, Option.map_some, Option.some.injEq] at hmrec
            rw [← hmrec] at hf
            simp only [Function.update] at hf
            split_ifs at hf with hff
            · subst hff
              exact Or.inr (hsub (hreg r a hf ha))
            · rcases hheap m rec' hget f a hf ha with h0 | hreach
              · exact Or.inl h0
              · exact Or.inr (hsub hreach)
        · rcases hheap m rec hmrec f a hf ha with h0 | hreach
          · exact Or.inl h0
          · exact Or.inr (hsub hreach)
    | create r =>
      simp only [Instr.effect] at hmrec
      by_cases hm : m < y.heap.length
      · rw [List.getElem?_append_left hm] at hmrec
        rcases hheap m rec hmrec f a hf ha with h0 | hreach
        · exact Or.inl h0
        · exact Or.inr (hsub hreach)
      · rw [List.getElem?_append_right (not_lt.mp hm)] at hmrec
        have hlen1 : m - y.heap.length < 1 := by
          by_contra hge
          have hnone : ([Record.blank] : List (Record M L))[m - y.heap.length]? = none :=
            List.getElem?_eq_none (by simpa only [List.length_singleton] using not_lt.mp hge)
          rw [hnone] at hmrec
          cases hmrec
        have hzero : m - y.heap.length = 0 := by omega
        rw [hzero] at hmrec
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hmrec
        rw [← hmrec] at hf
        cases hf

/-- **Pointer-Machine Reachability Theorem** (directly on `Cslib.PointerMachine.Runs`):
after `t` execution steps of any pointer-machine program `code` from state `x₀`, every
pre-existing heap address `a < x₀.heap.length` loaded into any pointer register lies in
`pmReachable x₀.heap (pmRegAddrs x₀) t`. -/
theorem pm_runs_reg_subset_reachable {code : List (Instr M L)} {x₀ y : State M L} {t : ℕ}
    (hrun : Runs code x₀ y t) :
    ∀ (reg : Fin L.ptrRegs) (a : ℕ),
      y.ptr reg = some a → a < x₀.heap.length → a ∈ pmReachable x₀.heap (pmRegAddrs x₀) t := by
  have hinv : pmReachInv x₀ y t := by
    induction hrun with
    | refl => exact pmReachInv_zero x₀
    | tail _ _ _ _ hstep ih =>
      rw [step_eq_some_iff] at hstep
      obtain ⟨i, _, _, rfl⟩ := hstep
      have h1 := pmReachInv_effect i ih
      simpa only [pmReachInv] using h1
  exact hinv.2.1

/-- **Case-2 Refutation of `O(1)` Pointer-Machine Access (`main.tex:40, 243`)**:
for any fixed `Cslib.PointerMachine.Layout` `L`, any constant time budget `T : ℕ`, and any state
`x₀` storing `n > L.ptrRegs * (L.ptrFields + 1) ^ T` heap records, there exists an existing
record `a < x₀.heap.length` that NO pointer-machine program running for `t ≤ T` steps from `x₀`
can load into any pointer register. -/
theorem refute_constant_time_pointerMachine_access (x₀ : State M L) (T : ℕ)
    (hn : L.ptrRegs * (L.ptrFields + 1) ^ T < x₀.heap.length) :
    ∃ a : ℕ, a < x₀.heap.length ∧
      ∀ (code : List (Instr M L)) (y : State M L) (t : ℕ),
        t ≤ T → Runs code x₀ y t → ∀ reg : Fin L.ptrRegs, y.ptr reg ≠ some a := by
  have hcard :
      (pmReachable x₀.heap (pmRegAddrs x₀) T).card < (Finset.range x₀.heap.length).card := by
    rw [Finset.card_range]
    have h1 := pmReachable_card_le x₀.heap (pmRegAddrs x₀) T
    have h2 := pmRegAddrs_card_le x₀
    have h3 : (pmRegAddrs x₀).card * (L.ptrFields + 1) ^ T ≤ L.ptrRegs * (L.ptrFields + 1) ^ T :=
      Nat.mul_le_mul_right _ h2
    omega
  obtain ⟨a, ha_range, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_range] at ha_range
  refine ⟨a, ha_range, fun code y t ht hrun reg hreg ↦ ?_⟩
  have hmem : a ∈ pmReachable x₀.heap (pmRegAddrs x₀) t :=
    pm_runs_reg_subset_reachable hrun reg a hreg ha_range
  have hmono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ →
      pmReachable x₀.heap (pmRegAddrs x₀) r₁ ⊆ pmReachable x₀.heap (pmRegAddrs x₀) r₂ := by
    intro r₁ r₂ hle
    induction hle with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (pmReachable_subset_succ _ _ _)
  exact ha_not (hmono ht hmem)

end PointerMachineLowerBound

end Papers.arxiv_1607_00208
