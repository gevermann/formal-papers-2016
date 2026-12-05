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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1607_02184.RealRAM
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static Multi-Axis Doubly-Linked Lists for Vaidya's All-Nearest-Neighbors Algorithm

Provides the static array-backed doubly-linked list representation (`AxisDLL`, `MultiAxisDLL`) used
by Vaidya's box-splitting all-nearest-neighbors algorithm (`main.tex:526-527`). Active boxes form a
partition of `Fin n`, so all boxes share one `O(d · n)` array of `prev`/`next` pointers while each
box stores only its `d` `(head, tail)` endpoints.

## Main definitions

* `AxisDLL`, `AxisDLL.empty`, `AxisDLL.Represents`: single-axis static doubly-linked list over
  `Fin n` and its relational specification against a `Nodup` list `L : List (Fin n)`.
* `AxisDLL.remove`, `dllRemoveListM`: `O(1)` single-element and `O(|xs|)` batch removal preserving
  relative order and leaving all entries outside the box untouched.
* `dllLinkListM`: `O(|L|)` linking of a `Nodup` list into `AxisDLL`, touching only indices in `L`.
* `dllScanSplitM`: two-ended lockstep scan finding the smaller half (`m = min |L_≤| |L_>|`) of a
  sorted box along its split axis in `O(m)` Real-RAM queries.
* `dllSplitAxesM`: extracts the smaller half from all `d` axes and rebuilds sorted `d`-axis DLLs
  for the smaller half via `mergeSortM` in `O(d · m log (m + 2))` queries.
* `splitPot`: entropy potential `p ↦ p * log p` bounding the total smaller-half sizes across all
  splits by `n * log n / log 2`.

## Main results

* `AxisDLL.remove_spec`, `dllRemoveListM_spec_and_cost`, `dllLinkListM_spec_and_cost`.
* `dllScanSplitM_spec_and_cost`, `dllSplitAxesM_spec_and_cost`.
* `splitPot_drop_ge`: `min a b * log 2 ≤ splitPot (a + b) - (splitPot a + splitPot b)`.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Single-Axis Static Doubly-Linked List & Relational Specification -/

section SingleAxisDLL

/-- Single-axis static doubly-linked list over `Fin n`. -/
structure AxisDLL (n : ℕ) where
  /-- Predecessor pointer (`none` at list head) for each element `Fin n`. -/
  prev : Vector (Option (Fin n)) n
  /-- Successor pointer (`none` at list tail) for each element `Fin n`. -/
  next : Vector (Option (Fin n)) n

/-- Empty `AxisDLL` with all pointers set to `none`. -/
def AxisDLL.empty (n : ℕ) : AxisDLL n :=
  ⟨Vector.replicate n none, Vector.replicate n none⟩

/-- `dll.Represents h t L` states that `(h, t)` and the `prev`/`next` pointers of `dll` on the
elements of `L` faithfully encode the `Nodup` list `L`. -/
def AxisDLL.Represents {n : ℕ} (dll : AxisDLL n) (h t : Option (Fin n)) (L : List (Fin n)) :
    Prop :=
  L.Nodup ∧
  h = L.head? ∧
  t = L.getLast? ∧
  (∀ (k : ℕ) (hk : k < L.length),
    vget dll.prev L[k] = if hk0 : 0 < k then some L[k - 1] else none) ∧
  (∀ (k : ℕ) (hk : k < L.length),
    vget dll.next L[k] = if hk1 : k + 1 < L.length then some L[k + 1] else none)

/-- Two `AxisDLL`s agreeing on every index in `L` represent `L` identically. -/
theorem AxisDLL.represents_congr {n : ℕ} {dll₁ dll₂ : AxisDLL n} {h t : Option (Fin n)}
    {L : List (Fin n)}
    (heq : ∀ x ∈ L, vget dll₁.prev x = vget dll₂.prev x ∧ vget dll₁.next x = vget dll₂.next x)
    (hrep : dll₁.Represents h t L) :
    dll₂.Represents h t L := by
  obtain ⟨hnd, hh, ht, hp, hn⟩ := hrep
  refine ⟨hnd, hh, ht, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [← (heq L[k] (List.getElem_mem hk)).1]; exact hp k hk
  · rw [← (heq L[k] (List.getElem_mem hk)).2]; exact hn k hk

theorem AxisDLL.Represents.nodup {n : ℕ} {dll : AxisDLL n} {h t : Option (Fin n)}
    {L : List (Fin n)} (hrep : dll.Represents h t L) : L.Nodup :=
  hrep.1

theorem AxisDLL.Represents.head_eq {n : ℕ} {dll : AxisDLL n} {h t : Option (Fin n)}
    {L : List (Fin n)} (hrep : dll.Represents h t L) : h = L.head? :=
  hrep.2.1

theorem AxisDLL.Represents.tail_eq {n : ℕ} {dll : AxisDLL n} {h t : Option (Fin n)}
    {L : List (Fin n)} (hrep : dll.Represents h t L) : t = L.getLast? :=
  hrep.2.2.1

/-- Remove one element `x` from the segment `(h, t)` of `dll` in `O(1)` time. -/
def AxisDLL.remove {n : ℕ} (dll : AxisDLL n) (h t : Option (Fin n)) (x : Fin n) :
    AxisDLL n × Option (Fin n) × Option (Fin n) :=
  let p := vget dll.prev x
  let q := vget dll.next x
  let next1 := match p with | some pv => vset dll.next pv q | none => dll.next
  let h1 := match p with | some _ => h | none => q
  let prev1 := match q with | some qv => vset dll.prev qv p | none => dll.prev
  let t1 := match q with | some _ => t | none => p
  (⟨vset prev1 x none, vset next1 x none⟩, h1, t1)

private theorem list_erase_getElem_of_nodup {α : Type*} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {idx : ℕ} (hidx : idx < L.length) :
    (L.erase L[idx]).length = L.length - 1 ∧
    ∀ (j : ℕ) (hj : j < L.length - 1),
      (L.erase L[idx])[j]'(by
        have hlen : (L.erase L[idx]).length = L.length - 1 := by
          rw [List.length_erase_of_mem (List.getElem_mem hidx)]
        omega) = if hlt : j < idx then L[j] else L[j + 1] := by
  have hlen : (L.erase L[idx]).length = L.length - 1 := by
    rw [List.length_erase_of_mem (List.getElem_mem hidx)]
  have hsplit : L = L.take idx ++ L[idx] :: L.drop (idx + 1) := by
    have h1 := List.take_append_drop idx L
    have h2 : L.drop idx = L[idx] :: L.drop (idx + 1) := List.drop_eq_getElem_cons hidx
    rw [← h2, h1]
  have hnotmem : L[idx] ∉ L.take idx := by
    intro hmem
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨j, hj, hjeq⟩ := hmem
    rw [List.length_take] at hj
    have hj_lt : j < idx := by omega
    rw [List.getElem_take] at hjeq
    have := (List.Nodup.getElem_inj_iff hnd).mp hjeq
    omega
  have herase : L.erase L[idx] = L.take idx ++ L.drop (idx + 1) := by
    have h1 : (L.take idx ++ L[idx] :: L.drop (idx + 1)).erase L[idx] =
        L.take idx ++ L.drop (idx + 1) := by
      rw [List.erase_append_right _ hnotmem, List.erase_cons_head]
    rw [← h1]
    exact congrArg (fun M ↦ M.erase L[idx]) hsplit
  refine ⟨hlen, fun j hj ↦ ?_⟩
  have hlt_take : (L.take idx).length = idx := by rw [List.length_take]; omega
  by_cases hlt : j < idx
  · simp only [dite_eq_left hlt]
    have heq : (L.erase L[idx])[j]'(by omega) = (L.take idx ++ L.drop (idx + 1))[j]'(by
        rw [← herase]; omega) := by congr 1
    rw [heq, List.getElem_append_left (by omega), List.getElem_take]
  · simp only [dite_eq_right hlt]
    have heq : (L.erase L[idx])[j]'(by omega) = (L.take idx ++ L.drop (idx + 1))[j]'(by
        rw [← herase]; omega) := by congr 1
    rw [heq, List.getElem_append_right (by omega), List.getElem_drop]
    congr 1; omega

/-- `AxisDLL.remove` updates `(dll, h, t)` to represent `L.erase x` while leaving all indices
outside `L` completely untouched. -/
theorem AxisDLL.remove_spec {n : ℕ} {dll : AxisDLL n} {h t : Option (Fin n)} {L : List (Fin n)}
    (hrep : dll.Represents h t L) {x : Fin n} (hx : x ∈ L) :
    let res := dll.remove h t x
    res.1.Represents res.2.1 res.2.2 (L.erase x) ∧
    (∀ y ∉ L, vget res.1.prev y = vget dll.prev y ∧ vget res.1.next y = vget dll.next y) := by
  obtain ⟨hnd, hh, ht, hp, hn⟩ := hrep
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨hlen, hget⟩ := list_erase_getElem_of_nodup hnd hidx
  have hp_eq := hp idx hidx
  have hn_eq := hn idx hidx
  have hL_ne : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a ≠ b → L[a] ≠ L[b] :=
    fun a b ha hb hab heq ↦ hab ((List.Nodup.getElem_inj_iff hnd).mp heq)
  have hframe : ∀ y ∉ L,
      vget (dll.remove h t L[idx]).1.prev y = vget dll.prev y ∧
      vget (dll.remove h t L[idx]).1.next y = vget dll.next y := by
    intro y hy
    have hyx : L[idx] ≠ y := fun h ↦ hy (h ▸ List.getElem_mem hidx)
    simp only [AxisDLL.remove, vget_vset_ne _ _ hyx]
    constructor
    · cases hq : vget dll.next L[idx] with
      | none => rfl
      | some qv =>
        have hqv_mem : qv ∈ L := by
          rw [hn_eq] at hq
          split_ifs at hq with h1
          cases Option.some.inj hq; exact List.getElem_mem _
        have hyq : qv ≠ y := fun h ↦ hy (h ▸ hqv_mem)
        exact vget_vset_ne _ _ hyq
    · cases hp' : vget dll.prev L[idx] with
      | none => rfl
      | some pv =>
        have hpv_mem : pv ∈ L := by
          rw [hp_eq] at hp'
          split_ifs at hp' with h0
          cases Option.some.inj hp'; exact List.getElem_mem _
        have hyp : pv ≠ y := fun h ↦ hy (h ▸ hpv_mem)
        exact vget_vset_ne _ _ hyp
  refine ⟨⟨hnd.erase _, ?_, ?_, ?_, ?_⟩, hframe⟩
  · -- head?
    dsimp only [AxisDLL.remove]
    rw [hp_eq]
    by_cases h0 : 0 < idx
    · rw [dite_eq_left h0]
      dsimp only
      rw [hh]
      have hlen_pos : 0 < (L.erase L[idx]).length := by omega
      rw [List.head?_eq_getElem?, List.head?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : 0 < L.length),
        List.getElem?_eq_getElem hlen_pos]
      congr 1
      have hg0 := hget 0 (by omega)
      rw [dite_eq_left h0] at hg0
      exact hg0.symm
    · rw [dite_eq_right h0]
      dsimp only
      rw [hn_eq]
      by_cases h1 : idx + 1 < L.length
      · rw [dite_eq_left h1]
        have hlen_pos : 0 < (L.erase L[idx]).length := by omega
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen_pos]
        congr 1
        have hg0 := hget 0 (by omega)
        rw [dite_eq_right (by omega)] at hg0
        rw [hg0]; congr 1; omega
      · rw [dite_eq_right h1]
        have hlen0 : (L.erase L[idx]).length = 0 := by omega
        rw [List.eq_nil_of_length_eq_zero hlen0]
        rfl
  · -- getLast?
    dsimp only [AxisDLL.remove]
    rw [hn_eq]
    by_cases h1 : idx + 1 < L.length
    · rw [dite_eq_left h1]
      dsimp only
      rw [ht]
      have hlen_pos : 0 < (L.erase L[idx]).length := by omega
      rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : L.length - 1 < L.length),
        List.getElem?_eq_getElem (by omega : (L.erase L[idx]).length - 1 < (L.erase L[idx]).length)]
      congr 1
      have hgl := hget (L.length - 2) (by omega)
      rw [dite_eq_right (by omega)] at hgl
      have hidx_eq : (L.erase L[idx]).length - 1 = L.length - 2 := by omega
      have hget_eq : (L.erase L[idx])[(L.erase L[idx]).length - 1]'(by omega) =
          (L.erase L[idx])[L.length - 2]'(by omega) := by congr 1
      rw [hget_eq, hgl]; congr 1; omega
    · rw [dite_eq_right h1]
      dsimp only
      rw [hp_eq]
      by_cases h0 : 0 < idx
      · rw [dite_eq_left h0]
        have hlen_pos : 0 < (L.erase L[idx]).length := by omega
        rw [List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem
            (by omega : (L.erase L[idx]).length - 1 < (L.erase L[idx]).length)]
        congr 1
        have hgl := hget (idx - 1) (by omega)
        rw [dite_eq_left (by omega)] at hgl
        have hidx_eq : (L.erase L[idx]).length - 1 = idx - 1 := by omega
        have hget_eq : (L.erase L[idx])[(L.erase L[idx]).length - 1]'(by omega) =
            (L.erase L[idx])[idx - 1]'(by omega) := by congr 1
        rw [hget_eq, hgl]
      · rw [dite_eq_right h0]
        have hlen0 : (L.erase L[idx]).length = 0 := by omega
        rw [List.eq_nil_of_length_eq_zero hlen0]
        rfl
  · -- prev
    intro j hj
    have hj' : j < L.length - 1 := by omega
    have hgj := hget j hj'
    dsimp only [AxisDLL.remove]
    by_cases hlt : j < idx
    · rw [dite_eq_left hlt] at hgj
      rw [hgj]
      have hne_x : L[idx] ≠ L[j] := hL_ne idx j hidx (by omega) (by omega)
      rw [vget_vset_ne _ _ hne_x]
      rw [hn_eq]
      by_cases h1 : idx + 1 < L.length
      · rw [dite_eq_left h1]
        dsimp only
        have hne_q : L[idx + 1] ≠ L[j] := hL_ne (idx + 1) j h1 (by omega) (by omega)
        rw [vget_vset_ne _ _ hne_q, hp j (by omega)]
        by_cases hj0 : 0 < j
        · rw [dite_eq_left hj0, dite_eq_left hj0]
          congr 1
          have hgm := hget (j - 1) (by omega)
          rw [dite_eq_left (by omega)] at hgm
          exact hgm.symm
        · rw [dite_eq_right hj0, dite_eq_right hj0]
      · rw [dite_eq_right h1]
        dsimp only
        rw [hp j (by omega)]
        by_cases hj0 : 0 < j
        · rw [dite_eq_left hj0, dite_eq_left hj0]
          congr 1
          have hgm := hget (j - 1) (by omega)
          rw [dite_eq_left (by omega)] at hgm
          exact hgm.symm
        · rw [dite_eq_right hj0, dite_eq_right hj0]
    · rw [dite_eq_right hlt] at hgj
      rw [hgj]
      have hne_x : L[idx] ≠ L[j + 1] := hL_ne idx (j + 1) hidx (by omega) (by omega)
      rw [vget_vset_ne _ _ hne_x]
      have h1 : idx + 1 < L.length := by omega
      rw [hn_eq, dite_eq_left h1]
      dsimp only
      by_cases hjeq : j = idx
      · subst hjeq
        rw [vget_vset_self, hp_eq]
        by_cases hj0 : 0 < j
        · rw [dite_eq_left hj0, dite_eq_left hj0]
          congr 1
          have hgm := hget (j - 1) (by omega)
          rw [dite_eq_left (by omega)] at hgm
          exact hgm.symm
        · rw [dite_eq_right hj0, dite_eq_right hj0]
      · have hne_q : L[idx + 1] ≠ L[j + 1] := hL_ne (idx + 1) (j + 1) h1 (by omega) (by omega)
        rw [vget_vset_ne _ _ hne_q, hp (j + 1) (by omega)]
        have hj0 : 0 < j := by omega
        rw [dite_eq_left (by omega), dite_eq_left hj0]
        congr 1
        have hgm := hget (j - 1) (by omega)
        rw [dite_eq_right (by omega)] at hgm
        rw [hgm]; congr 1; omega
  · -- next
    intro j hj
    have hj' : j < L.length - 1 := by omega
    have hgj := hget j hj'
    dsimp only [AxisDLL.remove]
    by_cases hlt : j < idx
    · rw [dite_eq_left hlt] at hgj
      rw [hgj]
      have hne_x : L[idx] ≠ L[j] := hL_ne idx j hidx (by omega) (by omega)
      rw [vget_vset_ne _ _ hne_x]
      have h0 : 0 < idx := by omega
      rw [hp_eq, dite_eq_left h0]
      dsimp only
      by_cases hjeq : j + 1 = idx
      · have hjeq' : idx - 1 = j := by omega
        have hself : L[idx - 1] = L[j] := by congr 1
        rw [hself, vget_vset_self, hn_eq]
        by_cases h1 : idx + 1 < L.length
        · have hj1 : j + 1 < (L.erase L[idx]).length := by omega
          rw [dite_eq_left h1, dite_eq_left hj1]
          congr 1
          have hgp := hget (j + 1) (by omega)
          rw [dite_eq_right (by omega)] at hgp
          rw [hgp]; congr 1; omega
        · have hj1 : ¬ j + 1 < (L.erase L[idx]).length := by omega
          rw [dite_eq_right h1, dite_eq_right hj1]
      · have hne_p : L[idx - 1] ≠ L[j] := hL_ne (idx - 1) j (by omega) (by omega) (by omega)
        rw [vget_vset_ne _ _ hne_p, hn j (by omega)]
        have hj1 : j + 1 < (L.erase L[idx]).length := by omega
        rw [dite_eq_left (by omega), dite_eq_left hj1]
        congr 1
        have hgp := hget (j + 1) (by omega)
        rw [dite_eq_left (by omega)] at hgp
        exact hgp.symm
    · rw [dite_eq_right hlt] at hgj
      rw [hgj]
      have hne_x : L[idx] ≠ L[j + 1] := hL_ne idx (j + 1) hidx (by omega) (by omega)
      rw [vget_vset_ne _ _ hne_x]
      rw [hp_eq]
      by_cases h0 : 0 < idx
      · rw [dite_eq_left h0]
        dsimp only
        have hne_p : L[idx - 1] ≠ L[j + 1] :=
          hL_ne (idx - 1) (j + 1) (by omega) (by omega) (by omega)
        rw [vget_vset_ne _ _ hne_p, hn (j + 1) (by omega)]
        by_cases hj1 : j + 1 < (L.erase L[idx]).length
        · rw [dite_eq_left (by omega), dite_eq_left hj1]
          congr 1
          have hgp := hget (j + 1) (by omega)
          rw [dite_eq_right (by omega)] at hgp
          exact hgp.symm
        · rw [dite_eq_right (by omega), dite_eq_right hj1]
      · rw [dite_eq_right h0]
        dsimp only
        rw [hn (j + 1) (by omega)]
        by_cases hj1 : j + 1 < (L.erase L[idx]).length
        · rw [dite_eq_left (by omega), dite_eq_left hj1]
          congr 1
          have hgp := hget (j + 1) (by omega)
          rw [dite_eq_right (by omega)] at hgp
          exact hgp.symm
        · rw [dite_eq_right (by omega), dite_eq_right hj1]

/-- Counted batch removal of a list `xs` from a single axis DLL segment `(h, t)`. -/
def dllRemoveListM {R Q : Type} {n : ℕ} :
    List (Fin n) → AxisDLL n → Option (Fin n) → Option (Fin n) →
    RealM R Q (AxisDLL n × Option (Fin n) × Option (Fin n))
  | [], dll, h, t => pure (dll, h, t)
  | x :: rest, dll, h, t => do
    let _ ← rStep
    let res := dll.remove h t x
    dllRemoveListM rest res.1 res.2.1 res.2.2

theorem cost_dllRemoveListM {Q : Type} (inp : Q → ℝ) {n : ℕ}
    (xs : List (Fin n)) (dll : AxisDLL n) (h t : Option (Fin n)) :
    (dllRemoveListM (R := ℝ) (Q := Q) xs dll h t).countQueries (RealOp.honest inp) = xs.length := by
  induction xs generalizing dll h t with
  | nil => simp [dllRemoveListM]
  | cons x rest ih =>
    simp only [dllRemoveListM, FreeM.countQueries_bind, cost_rStep, List.length_cons]
    have h1 := ih (dll.remove h t x).1 (dll.remove h t x).2.1 (dll.remove h t x).2.2
    omega

/-- Spec and exact `O(|xs|)` cost of `dllRemoveListM`: removing a `Nodup` sublist `xs ⊆ L` yields
a valid representation of `L.filter (· ∉ xs)` while leaving all indices outside `L` untouched. -/
theorem dllRemoveListM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n : ℕ}
    (xs : List (Fin n)) (dll : AxisDLL n) (h t : Option (Fin n)) (L : List (Fin n))
    (hrep : dll.Represents h t L) (hxs_nd : xs.Nodup) (hxs_sub : ∀ x ∈ xs, x ∈ L) :
    let out := (dllRemoveListM (R := ℝ) (Q := Q) xs dll h t).eval (RealOp.honest inp)
    out.1.Represents out.2.1 out.2.2 (L.filter fun y ↦ decide (y ∉ xs)) ∧
    (∀ y ∉ L, vget out.1.prev y = vget dll.prev y ∧ vget out.1.next y = vget dll.next y) ∧
    (dllRemoveListM (R := ℝ) (Q := Q) xs dll h t).countQueries (RealOp.honest inp) =
      xs.length := by
  induction xs generalizing dll h t L with
  | nil =>
    simp only [dllRemoveListM, FreeM.eval_pure, FreeM.countQueries_pure, List.length_nil]
    have hfilt : (L.filter fun y ↦ decide (y ∉ ([] : List (Fin n)))) = L := by simp
    rw [hfilt]
    exact ⟨hrep, fun _ _ ↦ ⟨trivial, trivial⟩, trivial⟩
  | cons x rest ih =>
    obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hxs_nd
    have hx_in : x ∈ L := hxs_sub x List.mem_cons_self
    obtain ⟨hrep1, hframe1⟩ := AxisDLL.remove_spec hrep hx_in
    have hrest_sub : ∀ z ∈ rest, z ∈ L.erase x := fun z hz ↦ by
      have hne : z ≠ x := fun heq ↦ hx_not (heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hxs_sub z (List.mem_cons_of_mem _ hz))
    set res1 := dll.remove h t x
    obtain ⟨hrep2, hframe2, hcost2⟩ := ih res1.1 res1.2.1 res1.2.2 (L.erase x) hrep1
      hrest_nd hrest_sub
    have hfilt_eq : ((L.erase x).filter fun y ↦ decide (y ∉ rest)) =
        L.filter fun y ↦ decide (y ∉ x :: rest) := by
      have hnd := hrep.1
      clear ih hrep hrep1 hframe1 hrep2 hframe2 hcost2 res1 hxs_sub hx_in hrest_sub
      induction L with
      | nil => simp
      | cons a as iha =>
        obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
        by_cases hax : a = x
        · subst hax
          simp only [List.erase_cons_head, List.filter_cons, List.mem_cons, true_or,
            not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine List.filter_congr fun y hy ↦ ?_
          have hyx : y ≠ a := fun h ↦ ha_not (h ▸ hy)
          simp [hyx]
        · have hax' : ¬ (a == x) = true := by simp [hax]
          rw [List.erase_cons_tail hax', List.filter_cons, List.filter_cons, iha has_nd]
          by_cases har : a ∈ rest
          · simp [hax, har]
          · simp [hax, har]
    rw [hfilt_eq] at hrep2
    refine ⟨?_, ?_, ?_⟩
    · simpa [dllRemoveListM, res1] using hrep2
    · intro y hy
      have hy1 : y ∉ L.erase x := fun h ↦ hy (List.mem_of_mem_erase h)
      have h2 := hframe2 y hy1
      have h1 := hframe1 y hy
      simp only [dllRemoveListM, FreeM.eval_bind]
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · simp only [dllRemoveListM, FreeM.countQueries_bind, cost_rStep, List.length_cons]
      change 1 + (dllRemoveListM (R := ℝ) (Q := Q) rest res1.1 res1.2.1 res1.2.2).countQueries
        (RealOp.honest inp) = rest.length + 1
      omega

/-- Helper linking a list `L` with predecessor `p` into `dll` in `O(|L|)` steps. -/
def dllLinkAuxM {R Q : Type} {n : ℕ} :
    Option (Fin n) → List (Fin n) → AxisDLL n → RealM R Q (AxisDLL n × Option (Fin n))
  | p, [], dll => pure (dll, p)
  | p, [x], dll => do
    let _ ← rStep
    pure (⟨vset dll.prev x p, vset dll.next x none⟩, some x)
  | p, x :: y :: rest, dll => do
    let _ ← rStep
    dllLinkAuxM (some x) (y :: rest) ⟨vset dll.prev x p, vset dll.next x (some y)⟩

/-- Link a `Nodup` list `L` into `dll` in `O(|L|)` steps, returning `(dll', head?, getLast?)`. -/
def dllLinkListM {R Q : Type} {n : ℕ} (L : List (Fin n)) (dll : AxisDLL n) :
    RealM R Q (AxisDLL n × Option (Fin n) × Option (Fin n)) := do
  let res ← dllLinkAuxM none L dll
  pure (res.1, L.head?, res.2)

private theorem dllLinkAuxM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n : ℕ} :
    ∀ (L : List (Fin n)) (p : Option (Fin n)) (dll : AxisDLL n), L.Nodup →
      let out := (dllLinkAuxM (R := ℝ) (Q := Q) p L dll).eval (RealOp.honest inp)
      out.2 = (match L.getLast? with | some z => some z | none => p) ∧
      (∀ (k : ℕ) (hk : k < L.length),
        vget out.1.prev L[k] = if hk0 : 0 < k then some L[k - 1] else p) ∧
      (∀ (k : ℕ) (hk : k < L.length),
        vget out.1.next L[k] = if hk1 : k + 1 < L.length then some L[k + 1] else none) ∧
      (∀ y ∉ L, vget out.1.prev y = vget dll.prev y ∧ vget out.1.next y = vget dll.next y) ∧
      (dllLinkAuxM (R := ℝ) (Q := Q) p L dll).countQueries (RealOp.honest inp) = L.length
  | [], p, dll, _ => by
    simp only [dllLinkAuxM, FreeM.eval_pure, FreeM.countQueries_pure, List.getLast?_nil,
      List.length_nil]
    exact ⟨trivial, fun k hk ↦ by omega, fun k hk ↦ by omega, fun _ _ ↦ ⟨trivial, trivial⟩,
      trivial⟩
  | [x], p, dll, _ => by
    simp only [dllLinkAuxM, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind, cost_rStep,
      FreeM.countQueries_pure, add_zero, List.getLast?_singleton, List.length_singleton]
    refine ⟨trivial, fun k hk ↦ ?_, fun k hk ↦ ?_, fun y hy ↦ ?_, trivial⟩
    · have hk0 : k = 0 := by omega
      subst hk0; simp [vget_vset_self]
    · have hk0 : k = 0 := by omega
      subst hk0; simp [vget_vset_self]
    · have hxy : x ≠ y := fun h ↦ hy (by simp [h])
      simp [vget_vset_ne _ _ hxy]
  | x :: y :: rest, p, dll, hnd => by
    obtain ⟨hx_not, htail_nd⟩ := List.nodup_cons.mp hnd
    set dll1 : AxisDLL n := ⟨vset dll.prev x p, vset dll.next x (some y)⟩
    obtain ⟨hlast, hp, hn, hframe, hcost⟩ :=
      dllLinkAuxM_spec_and_cost inp (y :: rest) (some x) dll1 htail_nd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [dllLinkAuxM, FreeM.eval_bind]
      have hgl : (x :: y :: rest).getLast? = (y :: rest).getLast? := by
        simp [List.getLast?_cons]
      have hne : (y :: rest).getLast?.isSome := by
        rw [Option.isSome_iff_ne_none]; simp [List.getLast?_eq_none_iff]
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hne
      rw [hgl, hz]
      simpa [dll1, hz] using hlast
    · intro k hk
      simp only [dllLinkAuxM, FreeM.eval_bind]
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.lt_irrefl, ↓reduceDIte]
        have hfx := (hframe x hx_not).1
        simpa [dll1, vget_vset_self] using hfx
      | succ k =>
        simp only [List.getElem_cons_succ, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
        have hk' : k < (y :: rest).length := by simpa using hk
        have hpk := hp k hk'
        cases k with
        | zero => simpa [dll1] using hpk
        | succ k => simpa [dll1] using hpk
    · intro k hk
      simp only [dllLinkAuxM, FreeM.eval_bind]
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.length_cons, zero_add, List.getElem_cons_succ]
        rw [dite_eq_left (by omega)]
        have hfx := (hframe x hx_not).2
        simpa [dll1, vget_vset_self] using hfx
      | succ k =>
        simp only [List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right]
        have hk' : k < (y :: rest).length := by simpa using hk
        have hnk := hn k hk'
        simpa [dll1] using hnk
    · intro z hz
      have hzx : x ≠ z := fun h ↦ hz (h ▸ List.mem_cons_self)
      have hzt : z ∉ y :: rest := fun h ↦ hz (List.mem_cons_of_mem _ h)
      have hf := hframe z hzt
      simp only [dllLinkAuxM, FreeM.eval_bind]
      exact ⟨hf.1.trans (vget_vset_ne _ _ hzx), hf.2.trans (vget_vset_ne _ _ hzx)⟩
    · simp only [dllLinkAuxM, FreeM.countQueries_bind, cost_rStep, List.length_cons]
      rw [List.length_cons] at hcost
      change 1 + (dllLinkAuxM (R := ℝ) (Q := Q) (some x) (y :: rest) dll1).countQueries
        (RealOp.honest inp) = rest.length + 1 + 1
      omega

theorem dllLinkListM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n : ℕ}
    (L : List (Fin n)) (dll : AxisDLL n) (hnd : L.Nodup) :
    let out := (dllLinkListM (R := ℝ) (Q := Q) L dll).eval (RealOp.honest inp)
    out.1.Represents out.2.1 out.2.2 L ∧
    (∀ y ∉ L, vget out.1.prev y = vget dll.prev y ∧ vget out.1.next y = vget dll.next y) ∧
    (dllLinkListM (R := ℝ) (Q := Q) L dll).countQueries (RealOp.honest inp) = L.length := by
  obtain ⟨hlast, hp, hn, hframe, hcost⟩ := dllLinkAuxM_spec_and_cost inp L none dll hnd
  have hlast' : ((dllLinkAuxM (R := ℝ) (Q := Q) none L dll).eval (RealOp.honest inp)).2 =
      L.getLast? := by
    rw [hlast]; cases L.getLast? <;> rfl
  refine ⟨⟨hnd, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [dllLinkListM]
  · simpa [dllLinkListM] using hlast'
  · simpa [dllLinkListM] using hp
  · simpa [dllLinkListM] using hn
  · simpa [dllLinkListM] using hframe
  · simp [dllLinkListM, hcost]

end SingleAxisDLL

/-! ### Two-Ended Lockstep Scan Split (`O(min(|L_≤|, |L_>|))`) -/

section ScanSplit

/-- Two-ended lockstep scan on a sorted axis DLL segment, discovering the smaller half
(`m = min(|S_L|, |S_R|)`) in `m + 1` iterations (`O(m)` Real-RAM queries). Returns
`(isLeftSmaller, smallList)`. -/
def dllScanSplitAuxM {R Q : Type} {n : ℕ}
    (dll : AxisDLL n) (keyM : Fin n → RealM R Q R) (mid : R) :
    ℕ → Option (Fin n) → Option (Fin n) → List (Fin n) → List (Fin n) →
    RealM R Q (Bool × List (Fin n))
  | 0, _, _, lAcc, _ => pure (true, lAcc)
  | fuel + 1, some l, some r, lAcc, rAcc => do
    let _ ← rStep
    let kl ← keyM l
    let lDone ← rLt mid kl
    if lDone then
      pure (true, lAcc)
    else do
      let kr ← keyM r
      let rDone ← rLe kr mid
      if rDone then
        pure (false, rAcc)
      else
        dllScanSplitAuxM dll keyM mid fuel (vget dll.next l) (vget dll.prev r)
          (l :: lAcc) (r :: rAcc)
  | _ + 1, _, _, lAcc, _ => pure (true, lAcc)

/-- Top-level two-ended lockstep scan split starting from `(h, t)` with `fuel = cnt`. -/
def dllScanSplitM {R Q : Type} {n : ℕ}
    (dll : AxisDLL n) (keyM : Fin n → RealM R Q R) (mid : R) (cnt : ℕ)
    (h t : Option (Fin n)) : RealM R Q (Bool × List (Fin n)) :=
  dllScanSplitAuxM dll keyM mid cnt h t [] []

private theorem sorted_threshold_prefix {α : Type*} {L : List α} {f : α → ℝ}
    (hsort : L.Pairwise fun a b ↦ f a ≤ f b) (mid : ℝ) :
    let mL := (L.filter fun x ↦ decide (f x ≤ mid)).length
    (∀ (k : ℕ) (hk : k < L.length), f L[k] ≤ mid ↔ k < mL) ∧
    (L.take mL).length = mL ∧
    (∀ x, x ∈ L.take mL ↔ x ∈ L ∧ f x ≤ mid) ∧
    (∀ x, x ∈ L.drop mL ↔ x ∈ L ∧ mid < f x) := by
  classical
  have hmono : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → f L[i] ≤ f L[j] :=
    fun i j hi hj hij ↦ List.pairwise_iff_getElem.mp hsort i j hi hj hij
  have hsplit : ∃ m : ℕ, m ≤ L.length ∧
      (∀ (k : ℕ) (hk : k < L.length), f L[k] ≤ mid ↔ k < m) := by
    by_cases hall : ∀ (k : ℕ) (hk : k < L.length), f L[k] ≤ mid
    · exact ⟨L.length, le_rfl, fun k hk ↦ ⟨fun _ ↦ hk, fun _ ↦ hall k hk⟩⟩
    · push Not at hall
      let P : ℕ → Prop := fun k ↦ ∃ hk : k < L.length, mid < f L[k]
      have hex : ∃ k, P k := by
        obtain ⟨k, hk, hgt⟩ := hall; exact ⟨k, hk, hgt⟩
      let m := Nat.find hex
      have hm_spec : P m := Nat.find_spec hex
      have hm_le : m ≤ L.length := hm_spec.1.le
      refine ⟨m, hm_le, fun k hk ↦ ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩⟩
      · by_contra hge
        have hkm : m ≤ k := Nat.le_of_not_lt hge
        rcases eq_or_lt_of_le hkm with rfl | hlt'
        · linarith [hm_spec.2]
        · have := hmono m k hm_spec.1 hk hlt'
          linarith [hm_spec.2]
      · by_contra hgt
        push Not at hgt
        exact Nat.find_min hex hlt ⟨hk, hgt⟩
  obtain ⟨m, hm_le, hm_iff⟩ := hsplit
  have hfilt_eq : (L.filter fun x ↦ decide (f x ≤ mid)) = L.take m := by
    have h1 : L = L.take m ++ L.drop m := (List.take_append_drop m L).symm
    have htake_ok : ∀ x ∈ L.take m, decide (f x ≤ mid) = true := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.length_take] at hk
      rw [List.getElem_take, decide_eq_true_eq, hm_iff k (by omega)]
      omega
    have hdrop_no : ∀ x ∈ L.drop m, decide (f x ≤ mid) = false := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.length_drop] at hk
      rw [List.getElem_drop, decide_eq_false_iff_not, hm_iff (m + k) (by omega)]
      omega
    conv_lhs => rw [h1]
    rw [List.filter_append, List.filter_eq_self.mpr htake_ok,
      List.filter_eq_nil_iff.mpr (fun x hx ↦ by rw [hdrop_no x hx]; decide), List.append_nil]
  have hmL_eq : (L.filter fun x ↦ decide (f x ≤ mid)).length = m := by
    rw [hfilt_eq, List.length_take]; omega
  dsimp only
  rw [hmL_eq]
  refine ⟨hm_iff, by rw [List.length_take]; omega, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← hfilt_eq, List.mem_filter, decide_eq_true_eq]
  · constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.length_drop] at hk
      rw [List.getElem_drop]
      refine ⟨List.getElem_mem (by omega), ?_⟩
      by_contra hle
      push Not at hle
      have := (hm_iff (m + k) (by omega)).mp hle
      omega
    · rintro ⟨hx, hgt⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have hkm : m ≤ k := by
        by_contra hlt
        have := (hm_iff k hk).mpr (Nat.lt_of_not_ge hlt)
        linarith
      rw [List.mem_iff_getElem]
      refine ⟨k - m, by rw [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]; congr 1; omega

/-- Full specification and `O(min(|S_L|, |S_R|))` query complexity of `dllScanSplitM`. -/
theorem dllScanSplitM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n Bk : ℕ}
    {dll : AxisDLL n} {h t : Option (Fin n)} {L : List (Fin n)}
    (hrep : dll.Represents h t L)
    {f : Fin n → ℝ} (hsort : L.Pairwise fun a b ↦ f a ≤ f b)
    {keyM : Fin n → RealM ℝ Q ℝ}
    (hk_ev : ∀ x, (keyM x).eval (RealOp.honest inp) = f x)
    (hkB : ∀ x, (keyM x).countQueries (RealOp.honest inp) ≤ Bk)
    {mid : ℝ}
    (hL_ne : ∃ x ∈ L, f x ≤ mid) (hR_ne : ∃ x ∈ L, mid < f x) :
    let mL := (L.filter fun x ↦ decide (f x ≤ mid)).length
    let mR := L.length - mL
    let res := (dllScanSplitM dll keyM mid L.length h t).eval (RealOp.honest inp)
    1 ≤ mL ∧ 1 ≤ mR ∧
    res.2.Nodup ∧
    res.2.length = min mL mR ∧
    (res.1 = true → ∀ x, x ∈ res.2 ↔ x ∈ L ∧ f x ≤ mid) ∧
    (res.1 = false → ∀ x, x ∈ res.2 ↔ x ∈ L ∧ mid < f x) ∧
    (dllScanSplitM dll keyM mid L.length h t).countQueries (RealOp.honest inp) ≤
      (min mL mR + 1) * (2 * Bk + 3) := by
  classical
  obtain ⟨hnd, hh, ht, hp, hn⟩ := hrep
  obtain ⟨hm_iff, _, htake_mem, hdrop_mem⟩ := sorted_threshold_prefix hsort mid
  set mL := (L.filter fun x ↦ decide (f x ≤ mid)).length
  set mR := L.length - mL
  have hmL_pos : 1 ≤ mL := by
    obtain ⟨x, hx, hle⟩ := hL_ne
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have := (hm_iff k hk).mp hle
    omega
  have hmL_lt : mL < L.length := by
    obtain ⟨x, hx, hgt⟩ := hR_ne
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hnot : ¬ k < mL := fun hlt ↦ by linarith [(hm_iff k hk).mpr hlt]
    omega
  have hmR_pos : 1 ≤ mR := by omega
  have haux : ∀ (rem : ℕ) (k : ℕ) (fuel : ℕ) (lAcc rAcc : List (Fin n))
      (_hkr : k + rem = min mL mR)
      (_hfuel : rem + 1 ≤ fuel),
      lAcc.Nodup → lAcc.length = k → (∀ x, x ∈ lAcc ↔ x ∈ L.take k) →
      rAcc.Nodup → rAcc.length = k → (∀ x, x ∈ rAcc ↔ x ∈ L.drop (L.length - k)) →
      let out := (dllScanSplitAuxM dll keyM mid fuel
        (some (L[k]'(by omega))) (some (L[L.length - 1 - k]'(by omega))) lAcc rAcc).eval
        (RealOp.honest inp)
      out.2.Nodup ∧
      out.2.length = min mL mR ∧
      (out.1 = true → ∀ x, x ∈ out.2 ↔ x ∈ L ∧ f x ≤ mid) ∧
      (out.1 = false → ∀ x, x ∈ out.2 ↔ x ∈ L ∧ mid < f x) ∧
      (dllScanSplitAuxM dll keyM mid fuel
        (some (L[k]'(by omega))) (some (L[L.length - 1 - k]'(by omega))) lAcc rAcc).countQueries
        (RealOp.honest inp) ≤ (rem + 1) * (2 * Bk + 3) := by
    intro rem
    induction rem with
    | zero =>
      intro k fuel lAcc rAcc hkr hfuel hl_nd hl_len hl_mem hr_nd hr_len hr_mem
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      have hk_eq : k = min mL mR := by omega
      by_cases hle_m : mL ≤ mR
      · have hkm : k = mL := by omega
        have hgt : mid < f (L[k]'(by omega)) := by
          by_contra hle; push Not at hle
          have := (hm_iff k (by omega)).mp hle
          omega
        have hev : (dllScanSplitAuxM dll keyM mid (fuel' + 1)
            (some (L[k]'(by omega))) (some (L[L.length - 1 - k]'(by omega))) lAcc rAcc).eval
            (RealOp.honest inp) = (true, lAcc) := by
          simp [dllScanSplitAuxM, hk_ev, hgt]
        have hcost : (dllScanSplitAuxM dll keyM mid (fuel' + 1)
            (some (L[k]'(by omega))) (some (L[L.length - 1 - k]'(by omega))) lAcc rAcc).countQueries
            (RealOp.honest inp) ≤ 2 * Bk + 3 := by
          simp only [dllScanSplitAuxM, FreeM.countQueries_bind, cost_rStep, hk_ev, eval_rLt,
            cost_rLt, decide_eq_true hgt, ↓reduceIte, FreeM.countQueries_pure, add_zero]
          have h1 := hkB (L[k]'(by omega))
          omega
        dsimp only
        rw [hev]
        refine ⟨hl_nd, by dsimp only; omega, fun _ x ↦ ?_, fun h ↦ Bool.noConfusion h,
          by simpa using hcost⟩
        rw [hl_mem, hkm]; exact htake_mem x
      · have hkm : k = mR := by omega
        have hkl : f (L[k]'(by omega)) ≤ mid := (hm_iff k (by omega)).mpr (by omega)
        have hkr' : f (L[L.length - 1 - k]'(by omega)) ≤ mid :=
          (hm_iff (L.length - 1 - k) (by omega)).mpr (by omega)
        have hnot_gt : ¬ mid < f (L[k]'(by omega)) := by linarith
        have hev : (dllScanSplitAuxM dll keyM mid (fuel' + 1)
            (some (L[k]'(by omega))) (some (L[L.length - 1 - k]'(by omega))) lAcc rAcc).eval
            (RealOp.honest inp) = (false, rAcc) := by
          simp [dllScanSplitAuxM, hk_ev, hnot_gt, hkr']
        have hcost : (dllScanSplitAuxM dll keyM mid (fuel' + 1)
            (some (L[k]'(by omega))) (some (L[L.length - 1 - k]'(by omega))) lAcc rAcc).countQueries
            (RealOp.honest inp) ≤ 2 * Bk + 3 := by
          simp only [dllScanSplitAuxM, FreeM.countQueries_bind, cost_rStep, hk_ev, eval_rLt,
            cost_rLt, decide_eq_false hnot_gt, Bool.false_eq_true, ↓reduceIte, eval_rLe, cost_rLe,
            decide_eq_true hkr', FreeM.countQueries_pure, add_zero]
          have h1 := hkB (L[k]'(by omega))
          have h2 := hkB (L[L.length - 1 - k]'(by omega))
          omega
        dsimp only
        rw [hev]
        refine ⟨hr_nd, by dsimp only; omega, fun h ↦ Bool.noConfusion h, fun _ x ↦ ?_,
          by simpa using hcost⟩
        have hsub : L.length - k = mL := by omega
        rw [hr_mem, hsub]; exact hdrop_mem x
    | succ rem ih =>
      intro k fuel lAcc rAcc hkr hfuel hl_nd hl_len hl_mem hr_nd hr_len hr_mem
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      have hkl : f (L[k]'(by omega)) ≤ mid := (hm_iff k (by omega)).mpr (by omega)
      have hnot_l : ¬ mid < f (L[k]'(by omega)) := by linarith
      have hkr_gt : mid < f (L[L.length - 1 - k]'(by omega)) := by
        by_contra hle; push Not at hle
        have := (hm_iff (L.length - 1 - k) (by omega)).mp hle
        omega
      have hnot_r : ¬ f (L[L.length - 1 - k]'(by omega)) ≤ mid := by linarith
      have hnext_eq : vget dll.next (L[k]'(by omega)) = some (L[k + 1]'(by omega)) := by
        rw [hn k (by omega), dite_eq_left (by omega)]
      have hprev_eq : vget dll.prev (L[L.length - 1 - k]'(by omega)) =
          some (L[L.length - 1 - (k + 1)]'(by omega)) := by
        rw [hp (L.length - 1 - k) (by omega), dite_eq_left (by omega)]
        congr 2
      have hxl_not : L[k]'(by omega) ∉ lAcc := by
        rw [hl_mem]
        intro hm
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
        rw [List.length_take] at hj
        rw [List.getElem_take] at hjeq
        have := (List.Nodup.getElem_inj_iff hnd).mp hjeq
        omega
      have hxr_not : L[L.length - 1 - k]'(by omega) ∉ rAcc := by
        rw [hr_mem]
        intro hm
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
        rw [List.length_drop] at hj
        rw [List.getElem_drop] at hjeq
        have := (List.Nodup.getElem_inj_iff hnd).mp hjeq
        omega
      have hl_mem' : ∀ x, x ∈ L[k]'(by omega) :: lAcc ↔ x ∈ L.take (k + 1) := fun x ↦ by
        rw [List.mem_cons, hl_mem, List.take_succ_eq_append_getElem (by omega), List.mem_append,
          List.mem_singleton]
        tauto
      have hr_mem' : ∀ x, x ∈ L[L.length - 1 - k]'(by omega) :: rAcc ↔
          x ∈ L.drop (L.length - (k + 1)) := fun x ↦ by
        have hdrop_eq : L.drop (L.length - (k + 1)) =
            L[L.length - 1 - k]'(by omega) :: L.drop (L.length - k) := by
          have h1 := List.drop_eq_getElem_cons (i := L.length - (k + 1)) (l := L) (by omega)
          have h2 : L.length - (k + 1) = L.length - 1 - k := by omega
          have h3 : L.length - (k + 1) + 1 = L.length - k := by omega
          rw [h1, h3]
          congr 1; simp [h2]
        rw [hdrop_eq, List.mem_cons, List.mem_cons, hr_mem]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (k + 1) fuel' (L[k]'(by omega) :: lAcc)
        (L[L.length - 1 - k]'(by omega) :: rAcc) (by omega) (by omega)
        (List.nodup_cons.mpr ⟨hxl_not, hl_nd⟩) (by simp [hl_len]) hl_mem'
        (List.nodup_cons.mpr ⟨hxr_not, hr_nd⟩) (by simp [hr_len]) hr_mem'
      have hev : (dllScanSplitAuxM dll keyM mid (fuel' + 1)
          (some (L[k]'(by omega))) (some (L[L.length - 1 - k]'(by omega))) lAcc rAcc).eval
          (RealOp.honest inp) =
          (dllScanSplitAuxM dll keyM mid fuel'
            (some (L[k + 1]'(by omega))) (some (L[L.length - 1 - (k + 1)]'(by omega)))
            (L[k]'(by omega) :: lAcc) (L[L.length - 1 - k]'(by omega) :: rAcc)).eval
          (RealOp.honest inp) := by
        simp [dllScanSplitAuxM, hk_ev, hnot_l, hnot_r, hnext_eq, hprev_eq]
      have hcost : (dllScanSplitAuxM dll keyM mid (fuel' + 1)
          (some (L[k]'(by omega))) (some (L[L.length - 1 - k]'(by omega))) lAcc rAcc).countQueries
          (RealOp.honest inp) ≤
          (2 * Bk + 3) + (dllScanSplitAuxM dll keyM mid fuel'
            (some (L[k + 1]'(by omega))) (some (L[L.length - 1 - (k + 1)]'(by omega)))
            (L[k]'(by omega) :: lAcc) (L[L.length - 1 - k]'(by omega) :: rAcc)).countQueries
          (RealOp.honest inp) := by
        simp only [dllScanSplitAuxM, FreeM.countQueries_bind, cost_rStep, hk_ev, eval_rLt,
          cost_rLt, decide_eq_false hnot_l, Bool.false_eq_true, ↓reduceIte, eval_rLe, cost_rLe,
          decide_eq_false hnot_r, hnext_eq, hprev_eq]
        have hb1 := hkB (L[k]'(by omega))
        have hb2 := hkB (L[L.length - 1 - k]'(by omega))
        omega
      rw [hev]
      refine ⟨h1, h2, h3, h4, ?_⟩
      calc
        _ ≤ (2 * Bk + 3) + (rem + 1) * (2 * Bk + 3) := by omega
        _ = (rem + 1 + 1) * (2 * Bk + 3) := by ring
  have hh_eq : h = some (L[0]'(by omega)) := by
    rw [hh, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have ht_eq : t = some (L[L.length - 1 - 0]'(by omega)) := by
    rw [ht, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 2
  obtain ⟨h1, h2, h3, h4, h5⟩ := haux (min mL mR) 0 L.length [] [] (by omega) (by omega)
    List.nodup_nil rfl (by simp) List.nodup_nil rfl (by simp)
  exact ⟨hmL_pos, hmR_pos, by simpa [dllScanSplitM, hh_eq, ht_eq] using h1,
    by simpa [dllScanSplitM, hh_eq, ht_eq] using h2,
    by simpa [dllScanSplitM, hh_eq, ht_eq] using h3,
    by simpa [dllScanSplitM, hh_eq, ht_eq] using h4,
    by simpa [dllScanSplitM, hh_eq, ht_eq] using h5⟩

end ScanSplit

/-! ### Multi-Axis DLL Build, Split, and Entropy Potential -/

section MultiAxisDLL

/-- Attach keys to a list of vertices in `RealM`. -/
def attachKeysM {R Q : Type} {n : ℕ} (keyM : Fin n → RealM R Q R) :
    List (Fin n) → RealM R Q (List (Fin n × R))
  | [] => pure []
  | x :: rest => do
    let _ ← rStep
    let k ← keyM x
    let rest' ← attachKeysM keyM rest
    pure ((x, k) :: rest')

/-- Strip keys from a list of `(vertex, key)` pairs in `RealM`. -/
def stripKeysM {R Q : Type} {n : ℕ} : List (Fin n × R) → RealM R Q (List (Fin n))
  | [] => pure []
  | p :: rest => do
    let _ ← rStep
    let rest' ← stripKeysM rest
    pure (p.1 :: rest')

private theorem attachKeysM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n Bk : ℕ}
    {f : Fin n → ℝ} {keyM : Fin n → RealM ℝ Q ℝ}
    (hk_ev : ∀ x, (keyM x).eval (RealOp.honest inp) = f x)
    (hkB : ∀ x, (keyM x).countQueries (RealOp.honest inp) ≤ Bk) (xs : List (Fin n)) :
    (attachKeysM keyM xs).eval (RealOp.honest inp) = xs.map (fun x ↦ (x, f x)) ∧
    (attachKeysM keyM xs).countQueries (RealOp.honest inp) ≤ xs.length * (Bk + 1) := by
  induction xs with
  | nil => simp [attachKeysM]
  | cons x rest ih =>
    simp only [attachKeysM, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
      cost_rStep, FreeM.countQueries_pure, add_zero, hk_ev, ih.1, List.map_cons, List.length_cons]
    refine ⟨trivial, ?_⟩
    have hb := hkB x
    have h2 := ih.2
    nlinarith

private theorem stripKeysM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n : ℕ}
    (xs : List (Fin n × ℝ)) :
    (stripKeysM (Q := Q) xs).eval (RealOp.honest inp) = xs.map Prod.fst ∧
    (stripKeysM (Q := Q) xs).countQueries (RealOp.honest inp) = xs.length := by
  induction xs with
  | nil => simp [stripKeysM]
  | cons p rest ih =>
    simp only [stripKeysM, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
      cost_rStep, FreeM.countQueries_pure, add_zero, ih.1, ih.2, List.map_cons, List.length_cons]
    exact ⟨trivial, by omega⟩

/-- Sort a `Nodup` list `xs` by `coordM · a` and link it into axis `a` of `dlls`, returning the
updated `AxisDLL` and `(head, tail)` endpoints. -/
def sortAndLinkAxisM {R Q : Type} {n : ℕ} (keyM : Fin n → RealM R Q R) (xs : List (Fin n))
    (dll : AxisDLL n) : RealM R Q (AxisDLL n × Option (Fin n) × Option (Fin n)) := do
  let keyed ← attachKeysM keyM xs
  let sorted ← mergeSortM keyed
  let ordered ← stripKeysM sorted
  dllLinkListM ordered dll

theorem sortAndLinkAxisM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n Bk : ℕ}
    {f : Fin n → ℝ} {keyM : Fin n → RealM ℝ Q ℝ}
    (hk_ev : ∀ x, (keyM x).eval (RealOp.honest inp) = f x)
    (hkB : ∀ x, (keyM x).countQueries (RealOp.honest inp) ≤ Bk)
    {xs : List (Fin n)} (hnd : xs.Nodup) (dll : AxisDLL n) :
    let out := (sortAndLinkAxisM keyM xs dll).eval (RealOp.honest inp)
    (∃ L : List (Fin n), L.Perm xs ∧ (L.Pairwise fun a b ↦ f a ≤ f b) ∧
      out.1.Represents out.2.1 out.2.2 L) ∧
    (∀ y ∉ xs, vget out.1.prev y = vget dll.prev y ∧ vget out.1.next y = vget dll.next y) ∧
    (sortAndLinkAxisM keyM xs dll).countQueries (RealOp.honest inp) ≤
      xs.length * (Bk + 3 + 2 * Nat.clog 2 xs.length) := by
  obtain ⟨hat_ev, hat_c⟩ := attachKeysM_spec_and_cost inp hk_ev hkB xs
  set keyed := xs.map fun x ↦ (x, f x)
  set sorted := (mergeSortM (Q := Q) keyed).eval (RealOp.honest inp)
  have hperm_k : sorted.Perm keyed := mergeSortM_perm inp keyed
  have hsort_k : sorted.Pairwise fun a b ↦ a.2 ≤ b.2 := mergeSortM_sorted inp keyed
  have hcost_m : (mergeSortM (Q := Q) keyed).countQueries (RealOp.honest inp) ≤
      2 * keyed.length * Nat.clog 2 keyed.length := mergeSortM_cost inp keyed
  have hkey_len : keyed.length = xs.length := by simp [keyed]
  have hsort_len : sorted.length = xs.length := hperm_k.length_eq.trans hkey_len
  set L := sorted.map Prod.fst
  have hperm_L : L.Perm xs := by
    have h1 : L.Perm (keyed.map Prod.fst) := hperm_k.map Prod.fst
    have h2 : keyed.map Prod.fst = xs := by simp [keyed, Function.comp_def]
    rwa [h2] at h1
  have hL_nd : L.Nodup := hperm_L.nodup_iff.mpr hnd
  have hL_sort : L.Pairwise fun a b ↦ f a ≤ f b := by
    have hmem_snd : ∀ p ∈ sorted, p.2 = f p.1 := fun p hp ↦ by
      have hp' := hperm_k.subset hp
      simp only [keyed, List.mem_map] at hp'
      obtain ⟨x, _, rfl⟩ := hp'
      rfl
    have h1 : sorted.Pairwise fun a b ↦ f a.1 ≤ f b.1 := by
      have hpw := List.pairwise_iff_getElem.mp hsort_k
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hle := hpw i j hi hj hij
      rw [hmem_snd _ (List.getElem_mem hi), hmem_snd _ (List.getElem_mem hj)] at hle
      exact hle
    exact List.pairwise_map.mpr h1
  obtain ⟨hst_ev, hst_c⟩ := stripKeysM_spec_and_cost inp sorted
  obtain ⟨hlink_rep, hlink_frame, hlink_c⟩ := dllLinkListM_spec_and_cost inp L dll hL_nd
  have hev : (sortAndLinkAxisM keyM xs dll).eval (RealOp.honest inp) =
      (dllLinkListM (R := ℝ) (Q := Q) L dll).eval (RealOp.honest inp) := by
    simp [sortAndLinkAxisM, hat_ev, keyed, sorted, hst_ev, L]
  refine ⟨⟨L, hperm_L, hL_sort, by rw [hev]; exact hlink_rep⟩, ?_, ?_⟩
  · intro y hy
    rw [hev]
    exact hlink_frame y (fun h ↦ hy (hperm_L.subset h))
  · simp only [sortAndLinkAxisM, FreeM.countQueries_bind, hat_ev]
    have hL_len : L.length = xs.length := hperm_L.length_eq
    have hst_ev' : (stripKeysM (Q := Q) sorted).eval (RealOp.honest inp) = L := hst_ev
    rw [show (mergeSortM (Q := Q) keyed).eval (RealOp.honest inp) = sorted from rfl, hst_ev']
    rw [hst_c, hlink_c, hsort_len, hL_len]
    rw [hkey_len] at hcost_m
    have hmul : xs.length * (Bk + 3 + 2 * Nat.clog 2 xs.length) =
        xs.length * (Bk + 1) + 2 * xs.length * Nat.clog 2 xs.length + xs.length + xs.length := by
      ring
    omega

/-- Multi-axis split: remove `small` from the parent's `d` DLLs in-place (yielding the larger half's
endpoints) and sort+link `small` across all `d` axes (yielding the smaller half's endpoints). -/
def dllSplitAxesM {R Q : Type} {n d : ℕ}
    (coordM : Fin n → Fin d → RealM R Q R) (small : List (Fin n))
    (dlls : Vector (AxisDLL n) d)
    (heads tails : Vector (Option (Fin n)) d) :
    RealM R Q (Vector (AxisDLL n) d ×
      (Vector (Option (Fin n)) d × Vector (Option (Fin n)) d) ×
      (Vector (Option (Fin n)) d × Vector (Option (Fin n)) d)) :=
  forFinM d
    (dlls, (heads, tails), (Vector.replicate d none, Vector.replicate d none))
    fun a st ↦ do
      let remRes ← dllRemoveListM small (vget st.1 a) (vget st.2.1.1 a) (vget st.2.1.2 a)
      let lnkRes ← sortAndLinkAxisM (fun x ↦ coordM x a) small remRes.1
      pure (vset st.1 a lnkRes.1,
        (vset st.2.1.1 a remRes.2.1, vset st.2.1.2 a remRes.2.2),
        (vset st.2.2.1 a lnkRes.2.1, vset st.2.2.2 a lnkRes.2.2))

theorem dllSplitAxesM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d Bc : ℕ}
    {coords : Fin n → Fin d → ℝ}
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc_ev : ∀ v a, (coordM v a).eval (RealOp.honest inp) = coords v a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    {small : List (Fin n)} (hsm_nd : small.Nodup)
    (dlls : Vector (AxisDLL n) d)
    (heads tails : Vector (Option (Fin n)) d)
    {Ls : Fin d → List (Fin n)}
    (hrep : ∀ a, (vget dlls a).Represents (vget heads a) (vget tails a) (Ls a))
    (hsort : ∀ a, (Ls a).Pairwise fun u v ↦ coords u a ≤ coords v a)
    (hsub : ∀ a, ∀ x ∈ small, x ∈ Ls a) :
    let out := (dllSplitAxesM coordM small dlls heads tails).eval (RealOp.honest inp)
    (∀ a,
      (vget out.1 a).Represents (vget out.2.1.1 a) (vget out.2.1.2 a)
        ((Ls a).filter fun y ↦ decide (y ∉ small)) ∧
      (((Ls a).filter fun y ↦ decide (y ∉ small)).Pairwise fun u v ↦ coords u a ≤ coords v a) ∧
      (∃ Lsm : List (Fin n), Lsm.Perm small ∧
        (Lsm.Pairwise fun u v ↦ coords u a ≤ coords v a) ∧
        (vget out.1 a).Represents (vget out.2.2.1 a) (vget out.2.2.2 a) Lsm) ∧
      (∀ y ∉ Ls a, vget (vget out.1 a).prev y = vget (vget dlls a).prev y ∧
        vget (vget out.1 a).next y = vget (vget dlls a).next y)) ∧
    (dllSplitAxesM coordM small dlls heads tails).countQueries (RealOp.honest inp) ≤
      d * (small.length * (Bc + 4 + 2 * Nat.clog 2 small.length) + 1) := by
  let step : Fin d →
      (Vector (AxisDLL n) d ×
        (Vector (Option (Fin n)) d × Vector (Option (Fin n)) d) ×
        (Vector (Option (Fin n)) d × Vector (Option (Fin n)) d)) →
      RealM ℝ Q (Vector (AxisDLL n) d ×
        (Vector (Option (Fin n)) d × Vector (Option (Fin n)) d) ×
        (Vector (Option (Fin n)) d × Vector (Option (Fin n)) d)) := fun a st ↦ do
    let remRes ← dllRemoveListM small (vget st.1 a) (vget st.2.1.1 a) (vget st.2.1.2 a)
    let lnkRes ← sortAndLinkAxisM (fun x ↦ coordM x a) small remRes.1
    pure (vset st.1 a lnkRes.1,
      (vset st.2.1.1 a remRes.2.1, vset st.2.1.2 a remRes.2.2),
      (vset st.2.2.1 a lnkRes.2.1, vset st.2.2.2 a lnkRes.2.2))
  let init : Vector (AxisDLL n) d ×
      (Vector (Option (Fin n)) d × Vector (Option (Fin n)) d) ×
      (Vector (Option (Fin n)) d × Vector (Option (Fin n)) d) :=
    (dlls, (heads, tails), (Vector.replicate d none, Vector.replicate d none))
  have hinv : ∀ (k : ℕ) (hk : k ≤ d),
      let st := (forFinAux d step k hk init).eval (RealOp.honest inp)
      (∀ a : Fin d, k ≤ a.val →
        vget st.1 a = vget dlls a ∧ vget st.2.1.1 a = vget heads a ∧
          vget st.2.1.2 a = vget tails a) ∧
      (∀ a : Fin d, a.val < k →
        (vget st.1 a).Represents (vget st.2.1.1 a) (vget st.2.1.2 a)
          ((Ls a).filter fun y ↦ decide (y ∉ small)) ∧
        (((Ls a).filter fun y ↦ decide (y ∉ small)).Pairwise fun u v ↦
          coords u a ≤ coords v a) ∧
        (∃ Lsm : List (Fin n), Lsm.Perm small ∧
          (Lsm.Pairwise fun u v ↦ coords u a ≤ coords v a) ∧
          (vget st.1 a).Represents (vget st.2.2.1 a) (vget st.2.2.2 a) Lsm) ∧
        (∀ y ∉ Ls a, vget (vget st.1 a).prev y = vget (vget dlls a).prev y ∧
          vget (vget st.1 a).next y = vget (vget dlls a).next y)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [eval_forFinAux_zero]
      exact ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun a ha ↦ by omega⟩
    | succ k ih =>
      obtain ⟨hrest, hdone⟩ := ih (Nat.le_of_succ_le hk)
      set prev := (forFinAux d step k (Nat.le_of_succ_le hk) init).eval (RealOp.honest inp)
      let ak : Fin d := ⟨k, hk⟩
      have hpre_ak := hrest ak (by dsimp only [ak]; omega)
      have hrep_ak : (vget prev.1 ak).Represents (vget prev.2.1.1 ak) (vget prev.2.1.2 ak)
          (Ls ak) := by
        rw [hpre_ak.1, hpre_ak.2.1, hpre_ak.2.2]; exact hrep ak
      obtain ⟨hrem_rep, hrem_fr, _⟩ :=
        dllRemoveListM_spec_and_cost inp small (vget prev.1 ak) (vget prev.2.1.1 ak)
          (vget prev.2.1.2 ak) (Ls ak) hrep_ak hsm_nd (hsub ak)
      set remRes := (dllRemoveListM (R := ℝ) (Q := Q) small (vget prev.1 ak)
        (vget prev.2.1.1 ak) (vget prev.2.1.2 ak)).eval (RealOp.honest inp)
      obtain ⟨⟨Lsm, hLsm_perm, hLsm_sort, hLsm_rep⟩, hlnk_fr, _⟩ :=
        sortAndLinkAxisM_spec_and_cost inp (f := fun x ↦ coords x ak)
          (fun x ↦ hc_ev x ak) (fun x ↦ hcB x ak) hsm_nd remRes.1
      set lnkRes := (sortAndLinkAxisM (fun x ↦ coordM x ak) small remRes.1).eval (RealOp.honest inp)
      have hev : (forFinAux d step (k + 1) hk init).eval (RealOp.honest inp) =
          (vset prev.1 ak lnkRes.1,
            (vset prev.2.1.1 ak remRes.2.1, vset prev.2.1.2 ak remRes.2.2),
            (vset prev.2.2.1 ak lnkRes.2.1, vset prev.2.2.2 ak lnkRes.2.2)) := by
        rw [eval_forFinAux_succ]
        simp only [step, FreeM.eval_bind, FreeM.eval_pure]
        rfl
      refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · have hne : ak ≠ a := fun h ↦ by have := congrArg Fin.val h; dsimp only [ak] at this; omega
        rw [hev]
        simp only [vget_vset_ne _ _ hne]
        exact hrest a (by omega)
      · rw [hev]
        by_cases hak : a = ak
        · subst hak
          simp only [vget_vset_self]
          have hbig_rep : lnkRes.1.Represents remRes.2.1 remRes.2.2
              ((Ls ak).filter fun y ↦ decide (y ∉ small)) := by
            refine AxisDLL.represents_congr (fun y hy ↦ ?_) hrem_rep
            have hy_not : y ∉ small := by
              rw [List.mem_filter, decide_eq_true_eq] at hy; exact hy.2
            have hfr := hlnk_fr y hy_not
            exact ⟨hfr.1.symm, hfr.2.symm⟩
          have hbig_sort : ((Ls ak).filter fun y ↦ decide (y ∉ small)).Pairwise
              fun u v ↦ coords u ak ≤ coords v ak :=
            (hsort ak).filter _
          refine ⟨hbig_rep, hbig_sort, ⟨Lsm, hLsm_perm, hLsm_sort, hLsm_rep⟩, fun y hy ↦ ?_⟩
          have hy_sm : y ∉ small := fun h ↦ hy (hsub ak y h)
          have h1 := hlnk_fr y hy_sm
          have h2 := hrem_fr y hy
          rw [hpre_ak.1] at h2
          exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        · have hne : ak ≠ a := Ne.symm hak
          have ha_lt : a.val < k := by
            have : a.val ≠ k := fun h ↦ hak (Fin.ext h)
            omega
          simp only [vget_vset_ne _ _ hne]
          exact hdone a ha_lt
  refine ⟨fun a ↦ ?_, ?_⟩
  · have h := (hinv d le_rfl).2 a a.isLt
    change _ at h
    simpa [dllSplitAxesM, eval_forFinM, step, init] using h
  · have hcost := cost_forFinM_le (Q := Q) inp (n := d) (init := init) (f := step)
      (B := small.length * (Bc + 4 + 2 * Nat.clog 2 small.length)) (fun a st ↦ by
        simp only [step, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
        have h1 := cost_dllRemoveListM (Q := Q) inp small (vget st.1 a) (vget st.2.1.1 a)
          (vget st.2.1.2 a)
        have h2 := (sortAndLinkAxisM_spec_and_cost inp (f := fun x ↦ coords x a)
          (fun x ↦ hc_ev x a) (fun x ↦ hcB x a) hsm_nd
          ((dllRemoveListM (R := ℝ) (Q := Q) small (vget st.1 a) (vget st.2.1.1 a)
            (vget st.2.1.2 a)).eval (RealOp.honest inp)).1).2.2
        have hmul : small.length * (Bc + 4 + 2 * Nat.clog 2 small.length) =
            small.length + small.length * (Bc + 3 + 2 * Nat.clog 2 small.length) := by ring
        omega)
    simpa [dllSplitAxesM, step, init] using hcost

/-! ### Entropy Potential for Amortized Smaller-Half Split Work -/

/-- Entropy potential `p * log p` (with `0 * log 0 = 0`) for bounding total smaller-half split
sizes across any binary split tree of `n` points. -/
noncomputable def splitPot (p : ℕ) : ℝ :=
  (p : ℝ) * Real.log (p : ℝ)

theorem splitPot_eq (p : ℕ) : splitPot p = (p : ℝ) * Real.log (p : ℝ) := by
  rfl

theorem splitPot_nonneg (p : ℕ) : 0 ≤ splitPot p := by
  unfold splitPot
  cases p with
  | zero => simp
  | succ k =>
    have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)

theorem splitPot_zero : splitPot 0 = 0 := by
  simp [splitPot]

theorem splitPot_one : splitPot 1 = 0 := by
  simp [splitPot]

/-- Fundamental potential drop on any split `a + b → (a, b)` (`1 ≤ a, 1 ≤ b`):
`min a b * log 2 ≤ splitPot (a + b) - (splitPot a + splitPot b)`. -/
theorem splitPot_drop_ge {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (min a b : ℝ) * Real.log 2 ≤ splitPot (a + b) - (splitPot a + splitPot b) := by
  unfold splitPot
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rcases le_total a b with hab | hba
  · rw [min_eq_left (Nat.cast_le.mpr hab)]
    have h2a : (2 : ℝ) * (a : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * a ≤ a + b)
    have h1 : Real.log 2 + Real.log (a : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) := by
      rw [← Real.log_mul (by norm_num) ha_pos.ne']
      exact Real.log_le_log (by positivity) h2a
    have h2 : Real.log (b : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) :=
      Real.log_le_log hb_pos (by exact_mod_cast (by omega : b ≤ a + b))
    have hm1 := mul_le_mul_of_nonneg_left h1 ha_pos.le
    have hm2 := mul_le_mul_of_nonneg_left h2 hb_pos.le
    rw [Nat.cast_add] at hm1 hm2 ⊢
    nlinarith
  · rw [min_eq_right (Nat.cast_le.mpr hba)]
    have h2b : (2 : ℝ) * (b : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ a + b)
    have h1 : Real.log 2 + Real.log (b : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) := by
      rw [← Real.log_mul (by norm_num) hb_pos.ne']
      exact Real.log_le_log (by positivity) h2b
    have h2 : Real.log (a : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) :=
      Real.log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + b))
    have hm1 := mul_le_mul_of_nonneg_left h1 hb_pos.le
    have hm2 := mul_le_mul_of_nonneg_left h2 ha_pos.le
    rw [Nat.cast_add] at hm1 hm2 ⊢
    nlinarith

end MultiAxisDLL

end Papers.arxiv_1607_02184
