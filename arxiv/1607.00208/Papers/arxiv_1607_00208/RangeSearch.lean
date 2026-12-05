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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_1607_00208.BitsKDTree
public import Papers.arxiv_1607_00208.Defs

import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Range Search on BITS kd-Trees: Correctness, Example 1, and Refutation of `Θ(t)` Time

This module formalizes the `2d` and `k`d orthogonal range search algorithm from Sections 2.4–2.5
and 3.1–3.2 of T. Hema and K. S. Easwarakumar, *"An Optimal Algorithm for Range Search on
Multidimensional Points"* (`arXiv:1607.00208`, `main.tex:169-200`):

- `RectQuery`, `rangePoints`: closed `k`-dimensional rectangular window query
  `[lo_1, hi_1] × … × [lo_k, hi_k]`.
- `levelCandidates`, `rangeSearch`: exact level-by-level candidate enumeration using cross links
  and inorder threads (`main.tex:171-180`).
- `rangeSearch_correct`, `rangeSearch_nodup`, `rangeSearch_length_eq`: **soundness and
  completeness** (correctness half of Lemma `\ref{rangeq}`, `main.tex:197-200`) — `rangeSearch`
  reports all and only the points of `S` inside `Q`, without duplicates.
- `example1_verified`: verification of Example 1 (`main.tex:174-176`) on
  `Q_1 = [1, 8] × [5, 7]` and `Q_2 = [5, 8] × [12, 14]`.
- `rangeSearchVisits`, `rangeSearchVisits_ge_two_mul_level1`: optimistic tree-node and cross-link
  visit count (granting a free `O(1)` trie oracle).
- `refute_rangeSearch_theta_t_2d`, `refute_rangeSearch_theta_t_kd`,
  `refute_rangeSearch_empty_output_kd`, `refute_rangeSearch_strict_theta_t_1d`: **Case-2
  refutations** of Lemma 2 (`main.tex:190-193`) and Lemma `\ref{rangeq}` (`main.tex:197-200`),
  proving that even with an `O(1)` trie oracle and strictly positive output `t = 1` (as well as
  `t = 0`), for every `k ≥ 2` the algorithm visits `≥ 2 n + 1 = Ω(n)` nodes while reporting only
  `t = 1` (or `t = 0`) points.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1607_00208

open Cslib.DataStructure

/-! ## Rectangular Query Window and Specification -/

/-- A nonempty closed `k`-dimensional orthogonal query rectangle
`[lo 0, hi 0] × … × [lo (k-1), hi (k-1)]` (`main.tex:171, 179`). -/
@[ext]
structure RectQuery (k : ℕ) where
  /-- Lower coordinate bounds `x_i`. -/
  lo : Fin k → ℝ
  /-- Upper coordinate bounds `x_i'`. -/
  hi : Fin k → ℝ
  /-- Non-emptiness `lo i ≤ hi i` in every coordinate. -/
  valid : ∀ i : Fin k, lo i ≤ hi i

/-- Point membership in a rectangular query `Q`. -/
@[expose] def RectQuery.mem {k : ℕ} (Q : RectQuery k) (p : Point k) : Prop :=
  ∀ i : Fin k, Q.lo i ≤ p i ∧ p i ≤ Q.hi i

/-- Prefix membership: `p ∈ ℝ^j` (`j ≤ k`) lies in the first `j` coordinate intervals of `Q`. -/
@[expose] def RectQuery.memPrefix {k : ℕ} (Q : RectQuery k) {j : ℕ} (hj : j ≤ k)
    (p : Point j) : Prop :=
  ∀ i : Fin j,
    Q.lo ⟨i.val, Nat.lt_of_lt_of_le i.isLt hj⟩ ≤ p i ∧
      p i ≤ Q.hi ⟨i.val, Nat.lt_of_lt_of_le i.isLt hj⟩

/-- The exact set of points in `S` lying inside the rectangular query `Q`. -/
noncomputable def rangePoints {k : ℕ} (S : Finset (Point k)) (Q : RectQuery k) :
    Finset (Point k) := by
  classical
  exact S.filter (fun p ↦ Q.mem p)

/-- Membership characterization for `rangePoints`. -/
theorem mem_rangePoints {k : ℕ} {S : Finset (Point k)} {Q : RectQuery k} {p : Point k} :
    p ∈ rangePoints S Q ↔ p ∈ S ∧ Q.mem p := by
  classical
  simp only [rangePoints, Finset.mem_filter]

/-! ## Interval-Scanning Helper on Sorted Lists -/

private theorem mem_dropWhile_of_pairwise {α : Type*} {f : α → ℝ} {lo : ℝ}
    {xs : List α} (hsort : xs.Pairwise (fun a b ↦ f a ≤ f b)) (x : α) :
    x ∈ xs.dropWhile (fun a ↦ decide (f a < lo)) ↔ x ∈ xs ∧ lo ≤ f x := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    simp only [List.dropWhile_cons]
    by_cases hlt : f a < lo
    · simp only [hlt, decide_true, ↓reduceIte, ih hsort.2, List.mem_cons]
      constructor
      · intro ⟨hmem, hle⟩
        exact ⟨Or.inr hmem, hle⟩
      · rintro ⟨rfl | hmem, hle⟩
        · linarith
        · exact ⟨hmem, hle⟩
    · have hle_a : lo ≤ f a := not_lt.mp hlt
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · intro hx
        refine ⟨hx, ?_⟩
        rcases hx with rfl | hrest
        · exact hle_a
        · exact hle_a.trans (hsort.1 x hrest)
      · exact fun h ↦ h.1

private theorem pairwise_dropWhile {α : Type*} {r : α → α → Prop} {p : α → Bool}
    {xs : List α} (h : xs.Pairwise r) : (xs.dropWhile p).Pairwise r := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    rw [List.pairwise_cons] at h
    simp only [List.dropWhile_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.pairwise_cons.mpr h
    · simp only [↓reduceIte]
      exact ih h.2

private theorem mem_takeWhile_of_pairwise {α : Type*} {f : α → ℝ} {hi : ℝ}
    {xs : List α} (hsort : xs.Pairwise (fun a b ↦ f a ≤ f b)) (x : α) :
    x ∈ xs.takeWhile (fun a ↦ decide (f a ≤ hi)) ↔ x ∈ xs ∧ f x ≤ hi := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    simp only [List.takeWhile_cons]
    by_cases hle : f a ≤ hi
    · simp only [hle, decide_true, ↓reduceIte, List.mem_cons, ih hsort.2]
      constructor
      · rintro (rfl | ⟨hmem, hxle⟩)
        · exact ⟨Or.inl rfl, hle⟩
        · exact ⟨Or.inr hmem, hxle⟩
      · rintro ⟨rfl | hmem, hxle⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hmem, hxle⟩
    · have hgt : hi < f a := not_le.mp hle
      simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff,
        not_and, List.mem_cons]
      rintro (rfl | hrest) hxle
      · linarith
      · have := hsort.1 x hrest
        linarith

private theorem nodup_dropWhile {α : Type*} {p : α → Bool} {xs : List α} (h : xs.Nodup) :
    (xs.dropWhile p).Nodup :=
  pairwise_dropWhile h

private theorem mem_of_mem_takeWhile {α : Type*} {p : α → Bool} {xs : List α} {x : α}
    (h : x ∈ xs.takeWhile p) : x ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.takeWhile_cons] at h
    cases hp : p a
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at h
    · simp only [hp, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hrest)

private theorem nodup_takeWhile {α : Type*} {p : α → Bool} {xs : List α} (h : xs.Nodup) :
    (xs.takeWhile p).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    simp only [List.takeWhile_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.Pairwise.nil
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hmem ↦ h.1 (mem_of_mem_takeWhile hmem), ih h.2⟩

/-! ## Multi-Level Range Search Algorithm (`main.tex:169-180`) -/

/-- Scan the collinear fiber of prefix `c` in `T_{j+2}`: follow the cross link of `c` into
`T_{j+2}`, jump via the cross-link node / threaded trie to the first extension with
`(j+2)`-nd coordinate `≥ Q.lo (j+1)`, and scan inorder threads while `≤ Q.hi (j+1)`
(`main.tex:173, 179`). -/
noncomputable def scanFiber {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k)
    (j : Fin k) (hj : j.val + 1 < k) (c : LexPoint (j.val + 1)) :
    List (LexPoint (j.val + 2)) := by
  classical
  let xs := avlInorder (T.levels ⟨j.val + 1, hj⟩)
  let fib := xs.filter (fun q ↦ decide (pointHead (ofLex q) (j.val + 1) (Nat.le_succ _) = ofLex c))
  exact (fib.dropWhile
    (fun q ↦ decide (dimValue (Nat.succ_pos _) (ofLex q) < Q.lo ⟨j.val + 1, hj⟩))).takeWhile
    (fun q ↦ decide (dimValue (Nat.succ_pos _) (ofLex q) ≤ Q.hi ⟨j.val + 1, hj⟩))

/-- Candidate list `C_{m+1}` identified at level `m + 1` (`T_{m+1}`) during `BITS` `k`d-tree
range search (`main.tex:171-180`). -/
noncomputable def levelCandidates {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k) :
    (m : ℕ) → (hm : m < k) → List (LexPoint (m + 1))
  | 0, hm => by
    classical
    let xs : List (LexPoint 1) := avlInorder (T.levels ⟨0, hm⟩)
    exact (xs.dropWhile
      (fun (q : LexPoint 1) ↦ decide (ofLex q ⟨0, by decide⟩ < Q.lo ⟨0, hm⟩))).takeWhile
      (fun (q : LexPoint 1) ↦ decide (ofLex q ⟨0, by decide⟩ ≤ Q.hi ⟨0, hm⟩))
  | m + 1, hm =>
    (levelCandidates T Q m (Nat.lt_of_succ_lt hm)).flatMap
      (fun c ↦ scanFiber T Q ⟨m, Nat.lt_of_succ_lt hm⟩ hm c)

/-- The points in `ℝ^k` reported by `BITS` `k`d-tree range search (`main.tex:169-180`). -/
noncomputable def rangeSearch {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k) :
    List (Point k) :=
  (levelCandidates T Q (k - 1) (by omega)).map
    (fun (q : LexPoint (k - 1 + 1)) (i : Fin k) ↦ ofLex q ⟨i.val, by omega⟩)

/-- Optimistic count of tree-node and cross-link visits performed up through level `m + 1`
(counting `1` initial lookup at `T_1`, every candidate scanned via inorder threads, and every
cross-link hop from `T_{m+1}` to `T_{m+2}`, while granting a free `O(1)` trie oracle). -/
noncomputable def levelVisits {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k) :
    (m : ℕ) → (hm : m < k) → ℕ
  | 0, hm => 1 + (levelCandidates T Q 0 hm).length
  | m + 1, hm =>
      levelVisits T Q m (Nat.lt_of_succ_lt hm) +
        (levelCandidates T Q m (Nat.lt_of_succ_lt hm)).length +
        (levelCandidates T Q (m + 1) hm).length

/-- Total tree-node and cross-link visits of `BITS` `k`d-tree range search on `(T, Q)`. -/
noncomputable def rangeSearchVisits {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k) :
    ℕ :=
  levelVisits T Q (k - 1) (by omega)

/-! ## Correctness of BITS kd-Tree Range Search (Correctness Half of Lemma `\ref{rangeq}`) -/

private theorem mem_scanFiber_iff {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k)
    (j : Fin k) (hj : j.val + 1 < k) (c : LexPoint (j.val + 1)) (q : LexPoint (j.val + 2)) :
    q ∈ scanFiber T Q j hj c ↔
      q ∈ (T.levels ⟨j.val + 1, hj⟩).elements ∧
        pointHead (ofLex q) (j.val + 1) (Nat.le_succ _) = ofLex c ∧
        Q.lo ⟨j.val + 1, hj⟩ ≤ dimValue (Nat.succ_pos _) (ofLex q) ∧
        dimValue (Nat.succ_pos _) (ofLex q) ≤ Q.hi ⟨j.val + 1, hj⟩ := by
  classical
  unfold scanFiber
  set xs := avlInorder (T.levels ⟨j.val + 1, hj⟩)
  set fib := xs.filter
    (fun r ↦ decide (pointHead (ofLex r) (j.val + 1) (Nat.le_succ _) = ofLex c))
  have hxs_sort : xs.Pairwise (· < ·) := avlInorder_sorted (T.valid ⟨j.val + 1, hj⟩).ordered
  have hfib_sort : fib.Pairwise (fun a b ↦
      dimValue (Nat.succ_pos _) (ofLex a) ≤ dimValue (Nat.succ_pos _) (ofLex b)) := by
    have hfilt : fib.Pairwise (· < ·) := List.Pairwise.filter _ hxs_sort
    refine List.Pairwise.imp_of_mem ?_ hfilt
    intro a b ha hb hlt
    have ha_head : pointHead (ofLex a) (j.val + 1) (Nat.le_succ _) = ofLex c := by
      simpa only [fib, List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2
    have hb_head : pointHead (ofLex b) (j.val + 1) (Nat.le_succ _) = ofLex c := by
      simpa only [fib, List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hb).2
    have hpref : ∀ i : Fin (j.val + 2), i < ⟨j.val + 1, Nat.lt_succ_self _⟩ →
        ofLex a i = ofLex b i := by
      intro i hi
      exact (congrFun ha_head ⟨i.val, hi⟩).trans (congrFun hb_head ⟨i.val, hi⟩).symm
    exact Pi.apply_le_of_toLex (x := ofLex a) (y := ofLex b) (le_of_lt hlt) hpref
  have hdw_sort := pairwise_dropWhile (p := fun r ↦
    decide (dimValue (Nat.succ_pos _) (ofLex r) < Q.lo ⟨j.val + 1, hj⟩)) hfib_sort
  rw [mem_takeWhile_of_pairwise hdw_sort, mem_dropWhile_of_pairwise hfib_sort]
  simp only [fib, xs, List.mem_filter, decide_eq_true_eq, mem_avlInorder_iff]
  tauto

private theorem scanFiber_nodup {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k)
    (j : Fin k) (hj : j.val + 1 < k) (c : LexPoint (j.val + 1)) :
    (scanFiber T Q j hj c).Nodup := by
  classical
  unfold scanFiber
  have hnodup : (avlInorder (T.levels ⟨j.val + 1, hj⟩)).Nodup :=
    avlInorder_nodup (T.valid ⟨j.val + 1, hj⟩).ordered
  exact nodup_takeWhile (nodup_dropWhile (List.Nodup.filter _ hnodup))

/-- Exact characterization of candidates at every level `m + 1`: `levelCandidates T Q m hm`
contains precisely those points in `T_{m+1}` satisfying the first `m + 1` coordinate bounds of `Q`.
-/
theorem mem_levelCandidates_iff {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k) :
    ∀ (m : ℕ) (hm : m < k) (q : LexPoint (m + 1)),
      q ∈ levelCandidates T Q m hm ↔
        q ∈ (T.levels ⟨m, hm⟩).elements ∧
          Q.memPrefix (Nat.succ_le_of_lt hm) (ofLex q) := by
  intro m
  induction m with
  | zero =>
    intro hm q
    classical
    unfold levelCandidates
    set xs : List (LexPoint 1) := avlInorder (T.levels ⟨0, hm⟩)
    have hsort : xs.Pairwise (fun (a b : LexPoint 1) ↦
        ofLex a ⟨0, by decide⟩ ≤ ofLex b ⟨0, by decide⟩) := by
      refine (avlInorder_sorted (T.valid ⟨0, hm⟩).ordered).imp ?_
      intro a b hlt
      exact Pi.apply_le_of_toLex (x := ofLex a) (y := ofLex b) (le_of_lt hlt)
        (fun i hi ↦ False.elim (by change i.val < 0 at hi; omega))
    have hdw_sort := pairwise_dropWhile
      (p := fun (r : LexPoint 1) ↦ decide (ofLex r ⟨0, by decide⟩ < Q.lo ⟨0, hm⟩)) hsort
    rw [mem_takeWhile_of_pairwise hdw_sort, mem_dropWhile_of_pairwise hsort]
    simp only [xs, mem_avlInorder_iff, RectQuery.memPrefix]
    constructor
    · rintro ⟨⟨hq, hlo⟩, hhi⟩
      refine ⟨hq, fun i ↦ ?_⟩
      have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hi0
      exact ⟨hlo, hhi⟩
    · rintro ⟨hq, hpref⟩
      have h0 := hpref ⟨0, by decide⟩
      exact ⟨⟨hq, h0.1⟩, h0.2⟩
  | succ m ih =>
    intro hm q
    simp only [levelCandidates, List.mem_flatMap, mem_scanFiber_iff, ih (Nat.lt_of_succ_lt hm)]
    constructor
    · rintro ⟨c, ⟨_, hcpref⟩, hqel, hhead, hlo, hhi⟩
      refine ⟨hqel, fun i ↦ ?_⟩
      by_cases hi : i.val < m + 1
      · have hci := hcpref ⟨i.val, hi⟩
        have hqi : ofLex q i = ofLex c ⟨i.val, hi⟩ := by
          simpa only [pointHead_apply] using congrFun hhead ⟨i.val, hi⟩
        simpa only [hqi] using hci
      · have hieq : i = ⟨m + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
        subst hieq
        exact ⟨hlo, hhi⟩
    · rintro ⟨hqel, hqpref⟩
      let c : LexPoint (m + 1) := toLex (pointHead (ofLex q) (m + 1) (Nat.le_succ _))
      refine ⟨c, ⟨?_, ?_⟩, hqel, rfl, ?_, ?_⟩
      · rw [T.coherent ⟨m, Nat.lt_of_succ_lt hm⟩ c]
        obtain ⟨p, hp, hpq⟩ := mem_levelSet.mp ((T.coherent ⟨m + 1, hm⟩ q).mp hqel)
        refine mem_levelSet.mpr ⟨p, hp, ?_⟩
        change pointHead p (m + 1) _ = pointHead (ofLex q) (m + 1) (Nat.le_succ _)
        rw [← hpq]
        exact pointHead_pointHead p (Nat.succ_le_of_lt hm) (Nat.le_succ _)
      · intro i
        exact hqpref ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      · exact (hqpref ⟨m + 1, Nat.lt_succ_self _⟩).1
      · exact (hqpref ⟨m + 1, Nat.lt_succ_self _⟩).2

/-- Every level candidate list is duplicate-free. -/
theorem levelCandidates_nodup {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k) :
    ∀ (m : ℕ) (hm : m < k), (levelCandidates T Q m hm).Nodup
  | 0, hm => by
    classical
    unfold levelCandidates
    exact nodup_takeWhile (nodup_dropWhile (avlInorder_nodup (T.valid ⟨0, hm⟩).ordered))
  | m + 1, hm => by
    simp only [levelCandidates]
    rw [List.nodup_flatMap]
    refine ⟨fun c _ ↦ scanFiber_nodup T Q ⟨m, Nat.lt_of_succ_lt hm⟩ hm c, ?_⟩
    refine (levelCandidates_nodup T Q m (Nat.lt_of_succ_lt hm)).imp ?_
    intro c₁ c₂ hne
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro q hq₁ hq₂
    rw [mem_scanFiber_iff] at hq₁ hq₂
    exact hne (ofLex.injective (hq₁.2.1.symm.trans hq₂.2.1))

/-- **Exact correctness of BITS kd-tree range search** (correctness half of Lemma `\ref{rangeq}`,
`main.tex:198`): `rangeSearch T Q` reports precisely the points of `T.points` lying in `Q`. -/
theorem mem_rangeSearch_iff {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k)
    (p : Point k) :
    p ∈ rangeSearch T Q ↔ p ∈ rangePoints T.points Q := by
  simp only [rangeSearch, List.mem_map, mem_levelCandidates_iff, mem_rangePoints]
  constructor
  · rintro ⟨q, ⟨hqel, hqpref⟩, rfl⟩
    obtain ⟨r, hrS, hrq⟩ := mem_levelSet.mp ((T.coherent ⟨k - 1, by omega⟩ q).mp hqel)
    have hr_eq : (fun i : Fin k ↦ ofLex q ⟨i.val, by omega⟩) = r := by
      funext i
      have hi : i.val < k - 1 + 1 := by omega
      have h := congrFun hrq ⟨i.val, hi⟩
      exact h.symm
    rw [hr_eq]
    refine ⟨hrS, fun i ↦ ?_⟩
    have hi := hqpref ⟨i.val, by omega⟩
    have hri : ofLex q ⟨i.val, by omega⟩ = r i := congrFun hr_eq i
    simpa only [hri] using hi
  · rintro ⟨hpS, hpQ⟩
    let q : LexPoint (k - 1 + 1) := toLex (pointHead p (k - 1 + 1) (by omega))
    refine ⟨q, ⟨?_, ?_⟩, ?_⟩
    · rw [T.coherent ⟨k - 1, by omega⟩ q]
      exact mem_levelSet.mpr ⟨p, hpS, rfl⟩
    · intro i
      exact hpQ ⟨i.val, by omega⟩
    · funext i
      rfl

/-- `rangeSearch T Q` reports each matching point at most once. -/
theorem rangeSearch_nodup {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k) :
    (rangeSearch T Q).Nodup := by
  refine List.Nodup.map ?_ (levelCandidates_nodup T Q (k - 1) (by omega))
  intro q₁ q₂ h
  apply ofLex.injective
  funext i
  have h' := congrFun h ⟨i.val, by omega⟩
  exact h'

/-- **Set-level correctness of BITS kd-tree range search** (`main.tex:198`):
`(rangeSearch T Q).toFinset = rangePoints T.points Q`. -/
theorem rangeSearch_correct {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k) :
    (rangeSearch T Q).toFinset = rangePoints T.points Q := by
  ext p
  simp only [List.mem_toFinset, mem_rangeSearch_iff]

/-- The number of reported points `(rangeSearch T Q).length` equals `(rangePoints T.points Q).card`.
-/
theorem rangeSearch_length_eq {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k) :
    (rangeSearch T Q).length = (rangePoints T.points Q).card := by
  rw [← rangeSearch_correct, List.toFinset_card_of_nodup (rangeSearch_nodup T Q)]

/-! ## Lower Bounds on `rangeSearchVisits` and Verification of Example 1 -/

private theorem levelVisits_mono {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k)
    {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (hm₂ : m₂ < k) :
    levelVisits T Q m₁ (Nat.lt_of_le_of_lt h12 hm₂) ≤ levelVisits T Q m₂ hm₂ := by
  induction m₂ with
  | zero =>
    have h0 : m₁ = 0 := by omega
    subst h0
    exact le_rfl
  | succ m₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hle : m₁ ≤ m₂ := Nat.le_of_lt_succ hlt
      have h1 := ih hle (Nat.lt_of_succ_lt hm₂)
      simp only [levelVisits]
      omega

/-- Every range search performs at least `1` probe (checking `T_1`'s root cross-link node). -/
theorem rangeSearchVisits_pos {k : ℕ} {hk : 1 ≤ k} (T : BitsKDTree k hk) (Q : RectQuery k) :
    1 ≤ rangeSearchVisits T Q := by
  have h := levelVisits_mono T Q (Nat.zero_le (k - 1)) (by omega : k - 1 < k)
  simp only [levelVisits] at h
  exact (Nat.le_add_right 1 _).trans h

/-- **Level-1 candidate lower bound (`k ≥ 2`)**: whenever `k ≥ 2`, `BITS` `k`d-tree range search
visits at least `1 + 2 * t₁` nodes (the `t₁` candidate nodes in `T_1` plus the `t₁` cross-link
hops into `T_2`), regardless of how small the final output count `t` is (`main.tex:173, 189`). -/
theorem rangeSearchVisits_ge_two_mul_level1 {k : ℕ} (hk : 2 ≤ k)
    (T : BitsKDTree k (by omega)) (Q : RectQuery k) :
    1 + 2 * (levelCandidates T Q 0 (by omega)).length ≤ rangeSearchVisits T Q := by
  have h1 : 1 ≤ k - 1 := by omega
  have hm := levelVisits_mono T Q h1 (by omega : k - 1 < k)
  simp only [levelVisits] at hm
  unfold rangeSearchVisits
  omega

/-- Helper building a 2D point `(x, y)`. -/
@[expose] def pt2 (x y : ℝ) : Point 2 :=
  fun i ↦ if i.val = 0 then x else y

/-- **Verification of Example 1 (`main.tex:174-176`)**: on the five sample points
`(2, 2), (2, 6), (6, 2), (6, 6), (8, 10)`:
- Query `Q₁ = [1, 8] × [5, 7]` reports exactly `{(2, 6), (6, 6)}` (`t = 2`), while enumerating
  `t₁ = 3` level-1 candidates (`2, 6, 8`) and following all `3` cross links (including `(8, 10)`).
- Query `Q₂ = [5, 8] × [12, 14]` reports `∅` (`t = 0`), while still enumerating `t₁ = 2` level-1
  candidates (`6, 8`) and incurring `≥ 5` visits. -/
theorem example1_verified :
    let S : Finset (Point 2) := {pt2 2 2, pt2 2 6, pt2 6 2, pt2 6 6, pt2 8 10}
    let T := BitsKDTree.ofFinset (by decide) S
    let Q₁ : RectQuery 2 :=
      ⟨fun i ↦ if i.val = 0 then 1 else 5, fun i ↦ if i.val = 0 then 8 else 7,
        fun i ↦ by fin_cases i <;> norm_num⟩
    let Q₂ : RectQuery 2 :=
      ⟨fun i ↦ if i.val = 0 then 5 else 12, fun i ↦ if i.val = 0 then 8 else 14,
        fun i ↦ by fin_cases i <;> norm_num⟩
    (rangeSearch T Q₁).toFinset = {pt2 2 6, pt2 6 6} ∧
      (rangeSearch T Q₂).toFinset = ∅ ∧
      5 ≤ rangeSearchVisits T Q₂ := by
  dsimp only
  set S : Finset (Point 2) := {pt2 2 2, pt2 2 6, pt2 6 2, pt2 6 6, pt2 8 10}
  set T := BitsKDTree.ofFinset (by decide) S
  set Q₁ : RectQuery 2 :=
    ⟨fun i ↦ if i.val = 0 then 1 else 5, fun i ↦ if i.val = 0 then 8 else 7,
      fun i ↦ by fin_cases i <;> norm_num⟩
  set Q₂ : RectQuery 2 :=
    ⟨fun i ↦ if i.val = 0 then 5 else 12, fun i ↦ if i.val = 0 then 8 else 14,
      fun i ↦ by fin_cases i <;> norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [rangeSearch_correct]
    ext p
    simp only [mem_rangePoints, T, BitsKDTree.ofFinset_points, S, Finset.mem_insert,
      Finset.mem_singleton, RectQuery.mem]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hQ⟩
      · have := (hQ ⟨1, by decide⟩).1; norm_num [Q₁, pt2] at this
      · exact Or.inl rfl
      · have := (hQ ⟨1, by decide⟩).1; norm_num [Q₁, pt2] at this
      · exact Or.inr rfl
      · have := (hQ ⟨1, by decide⟩).2; norm_num [Q₁, pt2] at this
    · rintro (rfl | rfl)
      · refine ⟨Or.inr (Or.inl rfl), fun i ↦ ?_⟩
        fin_cases i <;> norm_num [Q₁, pt2]
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun i ↦ ?_⟩
        fin_cases i <;> norm_num [Q₁, pt2]
  · rw [rangeSearch_correct]
    ext p
    simp only [mem_rangePoints, T, BitsKDTree.ofFinset_points, S, Finset.mem_insert,
      Finset.mem_singleton, RectQuery.mem, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl | rfl | rfl) hQ
    · have := (hQ ⟨0, by decide⟩).1; norm_num [Q₂, pt2] at this
    · have := (hQ ⟨0, by decide⟩).1; norm_num [Q₂, pt2] at this
    · have := (hQ ⟨1, by decide⟩).1; norm_num [Q₂, pt2] at this
    · have := (hQ ⟨1, by decide⟩).1; norm_num [Q₂, pt2] at this
    · have := (hQ ⟨1, by decide⟩).1; norm_num [Q₂, pt2] at this
  · have hv := rangeSearchVisits_ge_two_mul_level1 (k := 2) (by decide) T Q₂
    let c6 : LexPoint 1 := toLex (pointHead (pt2 6 2) 1 (by decide))
    let c8 : LexPoint 1 := toLex (pointHead (pt2 8 10) 1 (by decide))
    have hc68 : c6 ≠ c8 := fun h ↦ by
      have := congrFun (congrArg ofLex h) ⟨0, by decide⟩
      norm_num [c6, c8, pointHead_apply, pt2] at this
    have hc6_mem : c6 ∈ levelCandidates T Q₂ 0 (by decide) := by
      rw [mem_levelCandidates_iff]
      refine ⟨(T.coherent ⟨0, by decide⟩ c6).mpr ?_, fun i ↦ ?_⟩
      · exact mem_levelSet.mpr ⟨pt2 6 2, by simp [T, S], rfl⟩
      · fin_cases i
        change (5 : ℝ) ≤ 6 ∧ (6 : ℝ) ≤ 8
        norm_num
    have hc8_mem : c8 ∈ levelCandidates T Q₂ 0 (by decide) := by
      rw [mem_levelCandidates_iff]
      refine ⟨(T.coherent ⟨0, by decide⟩ c8).mpr ?_, fun i ↦ ?_⟩
      · exact mem_levelSet.mpr ⟨pt2 8 10, by simp [T, S], rfl⟩
      · fin_cases i
        change (5 : ℝ) ≤ 8 ∧ (8 : ℝ) ≤ 8
        norm_num
    have hsub :
        ({c6, c8} : Finset (LexPoint 1)) ⊆ (levelCandidates T Q₂ 0 (by decide)).toFinset := by
      intro x hx
      rw [List.mem_toFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hlen : 2 ≤ (levelCandidates T Q₂ 0 (by decide)).length := by
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hc68,
        List.toFinset_card_of_nodup (levelCandidates_nodup T Q₂ 0 (by decide))] at hcard
      exact hcard
    omega

/-! ## Case-2 Refutations of Claimed `Θ(t)` Range Search Time (Lemma 2 & Lemma `\ref{rangeq}`) -/

/-- Counterexample point family in `ℝ^k`: `i = 0` gives `(1, 1, …, 1)` (inside the query box),
while `i ≥ 1` gives `(i + 1, 0, …, 0)` (matching the first coordinate range `[1, n]` but failing
every remaining coordinate `[1, 2]`). -/
@[expose] def rangeCounterexamplePoint (k : ℕ) (i : ℕ) : Point k :=
  fun d ↦ if d.val = 0 then (i + 1 : ℝ) else if i = 0 then 1 else 0

/-- Counterexample point set of `n` distinct points in `ℝ^k`. -/
noncomputable def rangeCounterexampleSet (k n : ℕ) : Finset (Point k) :=
  (Finset.range n).image (rangeCounterexamplePoint k)

/-- Non-degenerate rectangular query `[1, n] × [1, 2]^{k-1}` (for `n ≥ 1`). -/
@[expose] def rangeCounterexampleQuery (k n : ℕ) (hn : 1 ≤ n) : RectQuery k where
  lo _ := 1
  hi d := if d.val = 0 then (n : ℝ) else 2
  valid d := by
    split_ifs
    · exact_mod_cast hn
    · norm_num

private theorem rangeCounterexamplePoint_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (rangeCounterexamplePoint k) := by
  intro i j h
  have h0 := congrFun h ⟨0, hk⟩
  simp only [rangeCounterexamplePoint, ↓reduceIte] at h0
  exact_mod_cast add_right_cancel h0

private theorem rangeCounterexample_stats {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    let S := rangeCounterexampleSet k n
    let T := BitsKDTree.ofFinset (by omega) S
    let Q := rangeCounterexampleQuery k n hn
    S.card = n ∧
      (rangeSearch T Q).length = 1 ∧
      2 * n + 1 ≤ rangeSearchVisits T Q := by
  dsimp only
  set S := rangeCounterexampleSet k n
  set T := BitsKDTree.ofFinset (by omega) S
  set Q := rangeCounterexampleQuery k n hn
  have hcardS : S.card = n := by
    dsimp only [S, rangeCounterexampleSet]
    rw [Finset.card_image_of_injective _
      (rangeCounterexamplePoint_injective (by omega)), Finset.card_range]
  have hrange : rangePoints S Q = {rangeCounterexamplePoint k 0} := by
    ext p
    simp only [mem_rangePoints, S, rangeCounterexampleSet, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton, RectQuery.mem]
    constructor
    · rintro ⟨⟨i, _, rfl⟩, hQ⟩
      by_cases hi0 : i = 0
      · subst hi0; rfl
      · have h1 := (hQ ⟨1, hk⟩).1
        simp only [Q, rangeCounterexampleQuery, rangeCounterexamplePoint, hi0,
          Nat.one_ne_zero, ↓reduceIte] at h1
        norm_num at h1
    · rintro rfl
      refine ⟨⟨0, hn, rfl⟩, fun d ↦ ?_⟩
      simp only [Q, rangeCounterexampleQuery, rangeCounterexamplePoint]
      split_ifs
      · constructor
        · norm_num
        · exact_mod_cast hn
      · norm_num
  have hlen_out : (rangeSearch T Q).length = 1 := by
    rw [rangeSearch_length_eq, BitsKDTree.ofFinset_points, hrange, Finset.card_singleton]
  have hlen1 : n ≤ (levelCandidates T Q 0 (by omega)).length := by
    let f : ℕ → LexPoint 1 := fun i ↦ toLex (pointHead (rangeCounterexamplePoint k i) 1 (by omega))
    have hfinj : Function.Injective f := by
      intro i j h
      have h0 : (i + 1 : ℝ) = (j + 1 : ℝ) := congrFun (congrArg ofLex h) ⟨0, by decide⟩
      exact_mod_cast add_right_cancel h0
    have hsub : (Finset.range n).image f ⊆ (levelCandidates T Q 0 (by omega)).toFinset := by
      intro q hq
      rw [List.mem_toFinset, mem_levelCandidates_iff]
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.mem_range] at hi
      refine ⟨(T.coherent ⟨0, by omega⟩ (f i)).mpr ?_, fun d ↦ ?_⟩
      · rw [BitsKDTree.ofFinset_points]
        refine mem_levelSet.mpr ⟨rangeCounterexamplePoint k i, ?_, rfl⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      · have hd0 : d = ⟨0, by decide⟩ := Fin.ext (by omega)
        subst hd0
        change (1 : ℝ) ≤ (i + 1 : ℝ) ∧ (i + 1 : ℝ) ≤ (n : ℝ)
        exact ⟨by linarith [show (0 : ℝ) ≤ i by exact_mod_cast Nat.zero_le i],
          by exact_mod_cast Nat.succ_le_of_lt hi⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range,
      List.toFinset_card_of_nodup (levelCandidates_nodup T Q 0 (by omega))] at hcard
    exact hcard
  have hv := rangeSearchVisits_ge_two_mul_level1 hk T Q
  exact ⟨hcardS, hlen_out, by omega⟩

/-- **Case-2 Refutation of Lemma `\ref{rangeq}` (`main.tex:197-200`) for all `k ≥ 2`**:
there is NO constant `C` such that `BITS` `k`d-tree range search visits at most `C * (t + 1)`
nodes (and a fortiori no `O(t)` or `Θ(t)` bound), even on nonempty outputs (`t = 1`) and even
granting a free `O(1)` trie oracle. -/
theorem refute_rangeSearch_theta_t_kd (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ C : ℕ, ∀ (S : Finset (Point k)) (Q : RectQuery k),
      rangeSearchVisits (BitsKDTree.ofFinset (by omega) S) Q ≤
        C * ((rangeSearch (BitsKDTree.ofFinset (by omega) S) Q).length + 1) := by
  rintro ⟨C, hC⟩
  have hn : 1 ≤ C + 1 := Nat.succ_pos C
  have ⟨_, ht, hv⟩ := rangeCounterexample_stats hk hn
  have hbound := hC (rangeCounterexampleSet k (C + 1)) (rangeCounterexampleQuery k (C + 1) hn)
  rw [ht] at hbound
  omega

/-- **Case-2 Refutation of Lemma 2 (`main.tex:190-193`)**: `BITS` 2d-tree range search cannot be
answered in `Θ(t)` (or even `O(t + 1)`) time; for any constant `C`, an explicit `n`-point 2D
instance with `t = 1` reported point incurs `≥ 2 n + 1 > C * (t + 1)` visits. -/
theorem refute_rangeSearch_theta_t_2d :
    ¬ ∃ C : ℕ, ∀ (S : Finset (Point 2)) (Q : RectQuery 2),
      rangeSearchVisits (BitsKDTree.ofFinset (by decide) S) Q ≤
        C * ((rangeSearch (BitsKDTree.ofFinset (by decide) S) Q).length + 1) :=
  refute_rangeSearch_theta_t_kd 2 le_rfl

/-- **Worst-case `Ω(n)` visits on empty output (`t = 0`) for every `k ≥ 2`**: for every `n ≥ 1`,
there exists an `n`-point set `S ⊆ ℝ^k` and valid non-degenerate query `Q` reporting `0` points
yet incurring at least `2 * n + 1` visits. -/
theorem refute_rangeSearch_empty_output_kd (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (S : Finset (Point k)) (Q : RectQuery k),
      S.card = n ∧
      rangeSearch (BitsKDTree.ofFinset (by omega) S) Q = [] ∧
      2 * n + 1 ≤ rangeSearchVisits (BitsKDTree.ofFinset (by omega) S) Q := by
  let pt : ℕ → Point k := fun i d ↦ if d.val = 0 then (i + 1 : ℝ) else 0
  have hpt_inj : Function.Injective pt := by
    intro i j h
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [pt, ↓reduceIte] at h0
    exact_mod_cast add_right_cancel h0
  let S : Finset (Point k) := (Finset.range n).image pt
  let Q : RectQuery k := rangeCounterexampleQuery k n hn
  set T := BitsKDTree.ofFinset (by omega) S
  refine ⟨S, Q, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
  · rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    rw [mem_rangeSearch_iff, mem_rangePoints, BitsKDTree.ofFinset_points] at hp
    obtain ⟨hpS, hQ⟩ := hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpS
    have h1 := (hQ ⟨1, hk⟩).1
    simp only [Q, rangeCounterexampleQuery, pt, Nat.one_ne_zero, ↓reduceIte] at h1
    norm_num at h1
  · have hlen1 : n ≤ (levelCandidates T Q 0 (by omega)).length := by
      let f : ℕ → LexPoint 1 := fun i ↦ toLex (pointHead (pt i) 1 (by omega))
      have hfinj : Function.Injective f := by
        intro i j h
        have h0 : (i + 1 : ℝ) = (j + 1 : ℝ) := congrFun (congrArg ofLex h) ⟨0, by decide⟩
        exact_mod_cast add_right_cancel h0
      have hsub : (Finset.range n).image f ⊆ (levelCandidates T Q 0 (by omega)).toFinset := by
        intro q hq
        rw [List.mem_toFinset, mem_levelCandidates_iff]
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        rw [Finset.mem_range] at hi
        refine ⟨(T.coherent ⟨0, by omega⟩ (f i)).mpr ?_, fun d ↦ ?_⟩
        · rw [BitsKDTree.ofFinset_points]
          exact mem_levelSet.mpr ⟨pt i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩, rfl⟩
        · have hd0 : d = ⟨0, by decide⟩ := Fin.ext (by omega)
          subst hd0
          change (1 : ℝ) ≤ (i + 1 : ℝ) ∧ (i + 1 : ℝ) ≤ (n : ℝ)
          exact ⟨by linarith [show (0 : ℝ) ≤ i by exact_mod_cast Nat.zero_le i],
            by exact_mod_cast Nat.succ_le_of_lt hi⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_range,
        List.toFinset_card_of_nodup (levelCandidates_nodup T Q 0 (by omega))] at hcard
      exact hcard
    have hv := rangeSearchVisits_ge_two_mul_level1 hk T Q
    change 2 * n + 1 ≤ rangeSearchVisits T Q
    omega

/-- **Refutation of strict `O(t)` at `k = 1`**: even in 1 dimension, an empty-output query visits
at least `1` node while `t = 0`, so no constant `C` satisfies `rangeSearchVisits ≤ C * t`. -/
theorem refute_rangeSearch_strict_theta_t_1d :
    ¬ ∃ C : ℕ, ∀ (S : Finset (Point 1)) (Q : RectQuery 1),
      rangeSearchVisits (BitsKDTree.ofFinset le_rfl S) Q ≤
        C * (rangeSearch (BitsKDTree.ofFinset le_rfl S) Q).length := by
  rintro ⟨C, hC⟩
  let S : Finset (Point 1) := {fun _ ↦ 0}
  let Q : RectQuery 1 := ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ by norm_num⟩
  have hnil : rangeSearch (BitsKDTree.ofFinset le_rfl S) Q = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    rw [mem_rangeSearch_iff, mem_rangePoints, BitsKDTree.ofFinset_points] at hp
    have hp0 : p = fun _ ↦ 0 := Finset.mem_singleton.mp hp.1
    have h1 := (hp.2 ⟨0, by decide⟩).1
    norm_num [hp0, Q] at h1
  have hpos := rangeSearchVisits_pos (BitsKDTree.ofFinset le_rfl S) Q
  have hbound := hC S Q
  rw [hnil, List.length_nil, Nat.mul_zero] at hbound
  omega

/-- **Standing-hypothesis non-vacuity witness for range-search refutations**: exhibits a concrete
non-degenerate 2D instance (`n = 5` distinct points, strict query box `lo i < hi i`, valid
`BitsKDTree`, strictly positive output `t = 1 < n`) incurring `≥ 11` visits. -/
theorem rangeSearch_standing_hyps_nonvacuous :
    ∃ (S : Finset (Point 2)) (Q : RectQuery 2),
      S.card = 5 ∧
      (∀ i : Fin 2, Q.lo i < Q.hi i) ∧
      (rangeSearch (BitsKDTree.ofFinset (by decide) S) Q).length = 1 ∧
      11 ≤ rangeSearchVisits (BitsKDTree.ofFinset (by decide) S) Q := by
  have ⟨hcard, ht, hv⟩ := rangeCounterexample_stats (k := 2) (n := 5) le_rfl (by decide)
  refine ⟨rangeCounterexampleSet 2 5, rangeCounterexampleQuery 2 5 (by decide),
    hcard, ?_, ht, hv⟩
  intro i
  fin_cases i <;> norm_num [rangeCounterexampleQuery]

end Papers.arxiv_1607_00208
