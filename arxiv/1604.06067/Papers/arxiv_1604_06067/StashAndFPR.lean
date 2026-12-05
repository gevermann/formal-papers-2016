module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Cuckoo Filter:
   Simplification and Analysis", arXiv:1604.06067v1, https://arxiv.org/abs/1604.06067v1. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.ApproximateMembership.Spec
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Multiset.Count
public import Papers.arxiv_1604_06067.Defs
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cuckoo Filter with a Stash and False Positive Rate Analysis

This module formalizes Section 5 (*"Cuckoo filter with a stash"*, `main.tex:211-239`) of David
Eppstein's *"Cuckoo Filter: Simplification and Analysis"* (`arXiv:1604.06067v1`), including:

* the per-subtable stash data structure storing `(min(h₁(x), h₁(x) ⊕ φ(x)) mod 2^f, φ(x))` pairs
  (`main.tex:214-221`),
* query, insertion, and deletion operations with zero false negatives and exact representation
  preservation even under fingerprint collisions (`main.tex:118, 124, 221`),
* **Theorem 5.1** (`main.tex:231-237`): the false positive rate of a cuckoo filter with `b`
  fingerprints per cell, `n` elements, `N` cells, fingerprint size `f`, and load factor
  `1 - δ = n / (N * b)`, regardless of whether it uses a stash or not (and for both simplified
  and original cuckoo filters), is at most `2n / (N * (2^f - 1)) = 2b(1 - δ) / (2^f - 1)`,
* direct connection to `Cslib.DataStructure.ApproximateMembership.spec`.

## Main definitions

* `Papers.arxiv_1604_06067.stashEntry`: canonical stash pair
  `(min (localCellOf u) (localCellOf (xorCell u φ)), φ)`.
* `Papers.arxiv_1604_06067.CuckooFilterWithStash`: simplified cuckoo filter state with block
  size `b` and per-subtable stashes.
* `Papers.arxiv_1604_06067.queryWithStash`, `insertToStash`, `deleteWithStash`,
  `RepresentsWithStash`: filter operations and representation invariant.
* `Papers.arxiv_1604_06067.OriginalCuckooFilterState`, `queryOriginal`, `RepresentsOriginal`:
  original cuckoo filter state (with second hash `h₂`) and representation invariant.

## Main results

* `Papers.arxiv_1604_06067.queryWithStash_eq_true_of_mem`: zero false negatives.
* `Papers.arxiv_1604_06067.representsWithStash_delete`: deletion soundness under collisions.
* `Papers.arxiv_1604_06067.queryWithStash_eq_true_iff`: exact collision characterization
  independent of stash vs. table placement.
* `Papers.arxiv_1604_06067.theorem_false_positive_rate_simplified`,
  `theorem_false_positive_rate_original`, `theorem_false_positive_rate_random_query`:
  **Theorem 5.1** (`main.tex:231-237`) for simplified (with or without stash) and original cuckoo
  filters.
* `Papers.arxiv_1604_06067.cuckooFilter_satisfies_approximateMembership_spec`:
  satisfaction of `Cslib.DataStructure.ApproximateMembership.spec`.
* `Papers.arxiv_1604_06067.witness_stashAndFPR_theorem4`: unconditional non-degenerate
  joint-hypothesis witness for Theorem 5.1 with both non-empty table cells and non-empty stashes.
-/

public section

namespace Papers.arxiv_1604_06067

open Finset
open scoped ENNReal

/-! ### Stash entries and canonical pair equivalence (`main.tex:215-219`) -/

/-- Canonical per-subtable stash entry `(min (localCellOf u) (localCellOf (u ⊕ φ)), φ)`
(`main.tex:215-219`). -/
@[expose] def stashEntry {M f : ℕ} (u : Fin (M * 2 ^ f)) (φ : NonzeroFP f) :
    Fin (2 ^ f) × NonzeroFP f :=
  (min (localCellOf u) (localCellOf (xorCell u φ)), φ)

/-- The stash entry is invariant under replacing `u` by its partner cell `xorCell u φ`. -/
@[simp]
theorem stashEntry_xorCell {M f : ℕ} (u : Fin (M * 2 ^ f)) (φ : NonzeroFP f) :
    stashEntry (xorCell u φ) φ = stashEntry u φ := by
  simp only [stashEntry, xorCell_xorCell, min_comm]

/-- Two `(cell, fingerprint)` pairs land in the same subtable with the same stash entry iff they
share the same fingerprint and the same pair of cells (`main.tex:218-219, 236`). -/
theorem subtable_and_stashEntry_eq_iff {M f : ℕ}
    (u₁ u₂ : Fin (M * 2 ^ f)) (φ₁ φ₂ : NonzeroFP f) :
    (subtableOf u₁ = subtableOf u₂ ∧ stashEntry u₁ φ₁ = stashEntry u₂ φ₂) ↔
      (φ₁ = φ₂ ∧ (u₁ = u₂ ∨ u₁ = xorCell u₂ φ₂)) := by
  constructor
  · rintro ⟨hsub, hst⟩
    have hφ : φ₁ = φ₂ := (Prod.mk.inj hst).2
    subst hφ
    refine ⟨rfl, ?_⟩
    have hmin :
        min (localCellOf u₁) (xorLocal (localCellOf u₁) φ₁) =
        min (localCellOf u₂) (xorLocal (localCellOf u₂) φ₁) := by
      simpa only [stashEntry, localCellOf_xorCell] using (Prod.mk.inj hst).1
    have hloc : localCellOf u₁ = localCellOf u₂ ∨
        localCellOf u₁ = xorLocal (localCellOf u₂) φ₁ := by
      rcases min_choice (localCellOf u₁) (xorLocal (localCellOf u₁) φ₁) with h1 | h1 <;>
      rcases min_choice (localCellOf u₂) (xorLocal (localCellOf u₂) φ₁) with h2 | h2
      · rw [h1, h2] at hmin; exact Or.inl hmin
      · rw [h1, h2] at hmin; exact Or.inr hmin
      · rw [h1, h2] at hmin
        right
        have := congrArg (fun r => xorLocal r φ₁) hmin
        simpa only [xorLocal_xorLocal] using this
      · rw [h1, h2] at hmin
        left
        have := congrArg (fun r => xorLocal r φ₁) hmin
        simpa only [xorLocal_xorLocal] using this
    rcases hloc with hl | hl
    · left
      apply (cellEquivSubtableLocal M f).injective
      exact Prod.ext hsub hl
    · right
      apply (cellEquivSubtableLocal M f).injective
      change (subtableOf u₁, localCellOf u₁) =
        (subtableOf (xorCell u₂ φ₁), localCellOf (xorCell u₂ φ₁))
      rw [subtableOf_xorCell, localCellOf_xorCell]
      exact Prod.ext hsub hl
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨subtableOf_xorCell u₂ φ₁, stashEntry_xorCell u₂ φ₁⟩

/-! ### Simplified cuckoo filter state with per-subtable stash (`main.tex:213-221`) -/

/-- State of a simplified cuckoo filter with `M * 2 ^ f` cells of capacity `b` and a separate
stash per subtable (`main.tex:214-221`). A stashless filter is the special case `HasEmptyStash`. -/
@[ext]
structure CuckooFilterWithStash (M f b : ℕ) where
  /-- Multiset of fingerprints stored in each hash table cell (at most `b` per cell). -/
  cells : Fin (M * 2 ^ f) → Multiset (NonzeroFP f)
  /-- Per-subtable stash storing `(min local cell, fingerprint)` pairs. -/
  stash : Fin M → Multiset (Fin (2 ^ f) × NonzeroFP f)
  /-- Every cell holds at most `b` fingerprints. -/
  cell_cap : ∀ c, (cells c).card ≤ b

/-- Empty simplified cuckoo filter with empty cells and empty stashes. -/
@[expose] def CuckooFilterWithStash.empty (M f b : ℕ) : CuckooFilterWithStash M f b where
  cells := fun _ => 0
  stash := fun _ => 0
  cell_cap := fun _ => by simp

/-- Predicate asserting that the filter uses no stash (every subtable stash is empty). -/
def CuckooFilterWithStash.HasEmptyStash {M f b : ℕ} (st : CuckooFilterWithStash M f b) : Prop :=
  ∀ s : Fin M, st.stash s = 0

/-- Membership query in a simplified cuckoo filter with a stash (`main.tex:221`): check both cells
`u` and `u ⊕ φ`, and if absent check the per-subtable stash for `stashEntry u φ`. -/
@[expose] def queryWithStash {M f b : ℕ} (st : CuckooFilterWithStash M f b)
    (u : Fin (M * 2 ^ f)) (φ : NonzeroFP f) : Bool :=
  decide (φ ∈ st.cells u ∨ φ ∈ st.cells (xorCell u φ) ∨ stashEntry u φ ∈ st.stash (subtableOf u))

/-- Fallback insertion adding `(u, φ)` to the stash for `subtableOf u` (`main.tex:221`). -/
@[expose] def insertToStash {M f b : ℕ} (st : CuckooFilterWithStash M f b)
    (u : Fin (M * 2 ^ f)) (φ : NonzeroFP f) : CuckooFilterWithStash M f b where
  cells := st.cells
  stash := Function.update st.stash (subtableOf u) (stashEntry u φ ::ₘ st.stash (subtableOf u))
  cell_cap := st.cell_cap

/-- Deletion of one matching copy of `(u, φ)` from cell `u`, else cell `u ⊕ φ`, else the
per-subtable stash (`main.tex:124, 221`). -/
@[expose] def deleteWithStash {M f b : ℕ} (st : CuckooFilterWithStash M f b)
    (u : Fin (M * 2 ^ f)) (φ : NonzeroFP f) : CuckooFilterWithStash M f b :=
  if φ ∈ st.cells u then
    { cells := Function.update st.cells u ((st.cells u).erase φ)
      stash := st.stash
      cell_cap := fun c => by
        by_cases hc : c = u
        · subst hc
          rw [Function.update_self]
          exact (Multiset.card_le_card (Multiset.erase_le φ _)).trans (st.cell_cap c)
        · rw [Function.update_of_ne hc]
          exact st.cell_cap c }
  else if φ ∈ st.cells (xorCell u φ) then
    { cells := Function.update st.cells (xorCell u φ) ((st.cells (xorCell u φ)).erase φ)
      stash := st.stash
      cell_cap := fun c => by
        by_cases hc : c = xorCell u φ
        · subst hc
          rw [Function.update_self]
          exact (Multiset.card_le_card (Multiset.erase_le φ _)).trans (st.cell_cap (xorCell u φ))
        · rw [Function.update_of_ne hc]
          exact st.cell_cap c }
  else
    { cells := st.cells
      stash := Function.update st.stash (subtableOf u)
        ((st.stash (subtableOf u)).erase (stashEntry u φ))
      cell_cap := st.cell_cap }

/-- Valid representation invariant: `st` represents finite set `S` under hashes `(h₁, φ)` iff
each element `x ∈ S` is placed either in one of its two cells (`some c`) or in its subtable's
stash (`none`), with exact multiset multiplicity in every cell and every stash. -/
def RepresentsWithStash {α : Type*} {M f b : ℕ}
    (st : CuckooFilterWithStash M f b) (S : Finset α)
    (h₁ : α → Fin (M * 2 ^ f)) (φ : α → NonzeroFP f) : Prop :=
  ∃ place : α → Option (Fin (M * 2 ^ f)),
    (∀ x ∈ S, ∀ c, place x = some c → c = h₁ x ∨ c = xorCell (h₁ x) (φ x)) ∧
    (∀ c : Fin (M * 2 ^ f), st.cells c = (S.filter fun x => place x = some c).val.map φ) ∧
    (∀ s : Fin M, st.stash s =
      (S.filter fun x => place x = none ∧ subtableOf (h₁ x) = s).val.map
        (fun x => stashEntry (h₁ x) (φ x)))

/-- The empty filter represents the empty set. -/
theorem representsWithStash_empty {α : Type*} {M f b : ℕ}
    (h₁ : α → Fin (M * 2 ^ f)) (φ : α → NonzeroFP f) :
    RepresentsWithStash (CuckooFilterWithStash.empty M f b) (∅ : Finset α) h₁ φ :=
  ⟨fun _ => none, by simp, by simp [CuckooFilterWithStash.empty],
    by simp [CuckooFilterWithStash.empty]⟩

/-- **Exact collision characterization (Section 5, `main.tex:236`)**: for any valid representation
of `S` (with or without a stash), querying `(u, ψ)` returns `true` iff some `x ∈ S` has the same
fingerprint `φ x = ψ` and maps to one of the same two cells `h₁ x ∈ {u, u ⊕ ψ}`. -/
theorem queryWithStash_eq_true_iff {α : Type*} {M f b : ℕ}
    {st : CuckooFilterWithStash M f b} {S : Finset α}
    {h₁ : α → Fin (M * 2 ^ f)} {φ : α → NonzeroFP f}
    (hrep : RepresentsWithStash st S h₁ φ) (u : Fin (M * 2 ^ f)) (ψ : NonzeroFP f) :
    queryWithStash st u ψ = true ↔
      ∃ x ∈ S, φ x = ψ ∧ (h₁ x = u ∨ h₁ x = xorCell u ψ) := by
  rcases hrep with ⟨place, hloc, hcells, hstash⟩
  simp only [queryWithStash, decide_eq_true_eq, hcells, hstash, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter]
  constructor
  · rintro (⟨x, ⟨hxS, hpx⟩, hφ⟩ | ⟨x, ⟨hxS, hpx⟩, hφ⟩ | ⟨x, ⟨hxS, _, hsub⟩, hst⟩)
    · refine ⟨x, hxS, hφ, ?_⟩
      rcases hloc x hxS u hpx with hu | hu
      · exact Or.inl hu.symm
      · right
        have := congrArg (fun c => xorCell c ψ) hu
        simpa only [hφ, xorCell_xorCell] using this.symm
    · refine ⟨x, hxS, hφ, ?_⟩
      rcases hloc x hxS (xorCell u ψ) hpx with hu | hu
      · exact Or.inr hu.symm
      · left
        have := congrArg (fun c => xorCell c ψ) hu
        simpa only [hφ, xorCell_xorCell] using this.symm
    · have heq := (subtable_and_stashEntry_eq_iff (h₁ x) u (φ x) ψ).mp ⟨hsub, hst⟩
      exact ⟨x, hxS, heq⟩
  · rintro ⟨x, hxS, hφ, hcell⟩
    cases hpx : place x with
    | none =>
      right; right
      refine ⟨x, ⟨hxS, hpx, ?_⟩, ?_⟩
      · rcases hcell with hu | hu
        · rw [hu]
        · rw [hu, subtableOf_xorCell]
      · rcases hcell with hu | hu
        · rw [hu, hφ]
        · rw [hu, hφ, stashEntry_xorCell]
    | some c =>
      rcases hloc x hxS c hpx with hc | hc
      · rcases hcell with hu | hu
        · left; exact ⟨x, ⟨hxS, by rw [hpx, hc, hu]⟩, hφ⟩
        · right; left; exact ⟨x, ⟨hxS, by rw [hpx, hc, hu]⟩, hφ⟩
      · rcases hcell with hu | hu
        · right; left; exact ⟨x, ⟨hxS, by rw [hpx, hc, hu, hφ]⟩, hφ⟩
        · left; exact ⟨x, ⟨hxS, by rw [hpx, hc, hu, hφ, xorCell_xorCell]⟩, hφ⟩

/-- **Zero false negatives (`main.tex:120, 221`)**: every element `x ∈ S` always queries `true`. -/
theorem queryWithStash_eq_true_of_mem {α : Type*} {M f b : ℕ}
    {st : CuckooFilterWithStash M f b} {S : Finset α}
    {h₁ : α → Fin (M * 2 ^ f)} {φ : α → NonzeroFP f}
    (hrep : RepresentsWithStash st S h₁ φ) {x : α} (hx : x ∈ S) :
    queryWithStash st (h₁ x) (φ x) = true :=
  (queryWithStash_eq_true_iff hrep (h₁ x) (φ x)).mpr ⟨x, hx, rfl, Or.inl rfl⟩

/-- Inserting a fresh element `x ∉ S` into the stash preserves the valid representation invariant
(`main.tex:221`). -/
theorem representsWithStash_insertToStash {α : Type*} [DecidableEq α] {M f b : ℕ}
    {st : CuckooFilterWithStash M f b} {S : Finset α}
    {h₁ : α → Fin (M * 2 ^ f)} {φ : α → NonzeroFP f}
    (hrep : RepresentsWithStash st S h₁ φ) {x : α} (hx : x ∉ S) :
    RepresentsWithStash (insertToStash st (h₁ x) (φ x)) (insert x S) h₁ φ := by
  rcases hrep with ⟨place, hloc, hcells, hstash⟩
  refine ⟨Function.update place x none, ?_, ?_, ?_⟩
  · intro y hy c hpc
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · simp only [Function.update_self, reduceCtorEq] at hpc
    · have hne : y ≠ x := fun h => hx (h ▸ hyS)
      rw [Function.update_of_ne hne] at hpc
      exact hloc y hyS c hpc
  · intro c
    change st.cells c = _
    rw [hcells c]
    congr 1
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hyS, hpy⟩
      have hne : y ≠ x := fun h => hx (h ▸ hyS)
      exact ⟨Or.inr hyS, by rwa [Function.update_of_ne hne]⟩
    · rintro ⟨rfl | hyS, hpy⟩
      · simp only [Function.update_self, reduceCtorEq] at hpy
      · have hne : y ≠ x := fun h => hx (h ▸ hyS)
        rw [Function.update_of_ne hne] at hpy
        exact ⟨hyS, hpy⟩
  · intro s
    change Function.update st.stash (subtableOf (h₁ x)) _ s = _
    by_cases hs : s = subtableOf (h₁ x)
    · subst hs
      rw [Function.update_self, hstash]
      have hfil :
          ((insert x S).filter fun y =>
            Function.update place x none y = none ∧ subtableOf (h₁ y) = subtableOf (h₁ x)) =
          insert x (S.filter fun y => place y = none ∧ subtableOf (h₁ y) = subtableOf (h₁ x)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hyS, hpy, hsub⟩
          · exact Or.inl rfl
          · have hne : y ≠ x := fun h => hx (h ▸ hyS)
            rw [Function.update_of_ne hne] at hpy
            exact Or.inr ⟨hyS, hpy, hsub⟩
        · rintro (rfl | ⟨hyS, hpy, hsub⟩)
          · exact ⟨Or.inl rfl, Function.update_self _ _ _, rfl⟩
          · have hne : y ≠ x := fun h => hx (h ▸ hyS)
            exact ⟨Or.inr hyS, by rwa [Function.update_of_ne hne], hsub⟩
      have hxnot : x ∉ S.filter (fun y => place y = none ∧ subtableOf (h₁ y) = subtableOf (h₁ x)) :=
        fun h => hx (Finset.mem_filter.mp h).1
      rw [hfil, Finset.insert_val_of_notMem hxnot, Multiset.map_cons]
    · rw [Function.update_of_ne hs, hstash]
      congr 1
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hyS, hpy, hsub⟩
        have hne : y ≠ x := fun h => hx (h ▸ hyS)
        exact ⟨Or.inr hyS, by rwa [Function.update_of_ne hne], hsub⟩
      · rintro ⟨rfl | hyS, hpy, hsub⟩
        · exact absurd hsub.symm hs
        · have hne : y ≠ x := fun h => hx (h ▸ hyS)
          rw [Function.update_of_ne hne] at hpy
          exact ⟨hyS, hpy, hsub⟩

private theorem multiset_map_erase_of_mem {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {f : α → β} {a : α} (ha : a ∈ S) :
    (S.val.map f).erase (f a) = (S.erase a).val.map f := by
  have h1 : S.val = a ::ₘ (S.erase a).val := by
    have := Finset.insert_erase ha
    have hnot : a ∉ S.erase a := Finset.notMem_erase a S
    conv_lhs => rw [← this, Finset.insert_val_of_notMem hnot]
  rw [h1, Multiset.map_cons, Multiset.erase_cons_head]

/-- **Deletion soundness (`main.tex:124, 221`)**: deleting any `x ∈ S` via `deleteWithStash`
removes exactly one matching copy and preserves `RepresentsWithStash` for `S.erase x`, even when
multiple elements collide on the same cell pair and fingerprint. -/
theorem representsWithStash_delete {α : Type*} [DecidableEq α] {M f b : ℕ}
    {st : CuckooFilterWithStash M f b} {S : Finset α}
    {h₁ : α → Fin (M * 2 ^ f)} {φ : α → NonzeroFP f}
    (hrep : RepresentsWithStash st S h₁ φ) {x : α} (hx : x ∈ S) :
    RepresentsWithStash (deleteWithStash st (h₁ x) (φ x)) (S.erase x) h₁ φ := by
  rcases hrep with ⟨place, hloc, hcells, hstash⟩
  -- Helper: given a colliding witness `w ∈ S` occupying the removed slot, swap `w`'s placement to
  -- `place x` and delete `x`!
  have hswap : ∀ {w : α} (hwS : w ∈ S) (hφw : φ w = φ x)
      (hcellw : h₁ w = h₁ x ∨ h₁ w = xorCell (h₁ x) (φ x)),
      let place' := Function.update place w (place x)
      (∀ y ∈ S.erase x, ∀ c, place' y = some c → c = h₁ y ∨ c = xorCell (h₁ y) (φ y)) ∧
      (∀ c : Fin (M * 2 ^ f),
        (if place w = some c then (st.cells c).erase (φ x) else st.cells c) =
        ((S.erase x).filter fun y => place' y = some c).val.map φ) ∧
      (∀ s : Fin M,
        (if place w = none ∧ subtableOf (h₁ x) = s then
          (st.stash s).erase (stashEntry (h₁ x) (φ x)) else st.stash s) =
        ((S.erase x).filter fun y => place' y = none ∧ subtableOf (h₁ y) = s).val.map
          (fun y => stashEntry (h₁ y) (φ y))) := by
    intro w hwS hφw hcellw place'
    have hsub_w : subtableOf (h₁ w) = subtableOf (h₁ x) := by
      rcases hcellw with hw | hw
      · rw [hw]
      · rw [hw, subtableOf_xorCell]
    have hst_w : stashEntry (h₁ w) (φ w) = stashEntry (h₁ x) (φ x) := by
      rcases hcellw with hw | hw
      · rw [hw, hφw]
      · rw [hw, hφw, stashEntry_xorCell]
    have hloc' : ∀ y ∈ S.erase x, ∀ c, place' y = some c →
        c = h₁ y ∨ c = xorCell (h₁ y) (φ y) := by
      intro y hy c hpc
      by_cases hyw : y = w
      · subst hyw
        simp only [place', Function.update_self] at hpc
        rcases hloc x hx c hpc with hc | hc <;> rcases hcellw with hw | hw
        · exact Or.inl (hc.trans hw.symm)
        · right; rw [hc, hw, hφw, xorCell_xorCell]
        · right; rw [hc, hw, hφw]
        · left; rw [hc, hw]
      · simp only [place', Function.update_of_ne hyw] at hpc
        exact hloc y (Finset.mem_of_mem_erase hy) c hpc
    refine ⟨hloc', ?_, ?_⟩
    · intro c
      rw [hcells c]
      by_cases hwc : place w = some c
      · simp only [hwc, ↓reduceIte]
        have hw_mem : w ∈ S.filter (fun y => place y = some c) :=
          Finset.mem_filter.mpr ⟨hwS, hwc⟩
        rw [← hφw, multiset_map_erase_of_mem hw_mem]
        by_cases hwx : w = x
        · subst hwx
          congr 2
          ext y
          simp only [Finset.mem_erase, Finset.mem_filter]
          constructor
          · rintro ⟨hyw, hyS, hpy⟩
            exact ⟨⟨hyw, hyS⟩, by simpa [place', Function.update_of_ne hyw] using hpy⟩
          · rintro ⟨⟨hyw, hyS⟩, hpy⟩
            exact ⟨hyw, hyS, by simpa [place', Function.update_of_ne hyw] using hpy⟩
        · by_cases hxc : place x = some c
          · have hx_mem : x ∈ (S.filter (fun y => place y = some c)).erase w :=
              Finset.mem_erase.mpr ⟨Ne.symm hwx, Finset.mem_filter.mpr ⟨hx, hxc⟩⟩
            have hset :
                ((S.erase x).filter fun y => place' y = some c) =
                insert w (((S.filter fun y => place y = some c).erase w).erase x) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
              constructor
              · rintro ⟨⟨hyx, hyS⟩, hpy⟩
                by_cases hyw : y = w
                · exact Or.inl hyw
                · rw [show place' y = place y from Function.update_of_ne hyw _ _] at hpy
                  exact Or.inr ⟨hyx, hyw, hyS, hpy⟩
              · rintro (rfl | ⟨hyx, hyw, hyS, hpy⟩)
                · exact ⟨⟨hwx, hwS⟩, by simpa [place'] using hxc⟩
                · exact ⟨⟨hyx, hyS⟩, by simpa [place', Function.update_of_ne hyw] using hpy⟩
            rw [hset]
            have hwnot : w ∉ ((S.filter fun y => place y = some c).erase w).erase x :=
              fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
            rw [Finset.insert_val_of_notMem hwnot, Multiset.map_cons, hφw]
            have h1 := multiset_map_erase_of_mem (f := φ) hx_mem
            have hx_in : φ x ∈ (((S.filter fun y => place y = some c).erase w).val.map φ) :=
              Multiset.mem_map.mpr ⟨x, Finset.mem_val.mpr hx_mem, rfl⟩
            rw [← h1, Multiset.cons_erase hx_in]
          · congr 2
            ext y
            simp only [Finset.mem_erase, Finset.mem_filter]
            constructor
            · rintro ⟨hyw, hyS, hpy⟩
              have hyx : y ≠ x := fun h => hxc (h ▸ hpy)
              exact ⟨⟨hyx, hyS⟩, by simpa [place', Function.update_of_ne hyw] using hpy⟩
            · rintro ⟨⟨hyx, hyS⟩, hpy⟩
              by_cases hyw : y = w
              · subst hyw
                simp only [place', Function.update_self] at hpy
                exact absurd hpy hxc
              · rw [show place' y = place y from Function.update_of_ne hyw _ _] at hpy
                exact ⟨hyw, hyS, hpy⟩
      · simp only [hwc, ↓reduceIte]
        by_cases hwx : w = x
        · subst hwx
          congr 2
          ext y
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hyS, hpy⟩
            have hyw : y ≠ w := fun h => hwc (h ▸ hpy)
            exact ⟨⟨hyw, hyS⟩, by simpa [place', Function.update_of_ne hyw] using hpy⟩
          · rintro ⟨⟨hyw, hyS⟩, hpy⟩
            rw [show place' y = place y from Function.update_of_ne hyw _ _] at hpy
            exact ⟨hyS, hpy⟩
        · by_cases hxc : place x = some c
          · have hx_mem : x ∈ S.filter (fun y => place y = some c) :=
              Finset.mem_filter.mpr ⟨hx, hxc⟩
            have hset :
                ((S.erase x).filter fun y => place' y = some c) =
                insert w ((S.filter fun y => place y = some c).erase x) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
              constructor
              · rintro ⟨⟨hyx, hyS⟩, hpy⟩
                by_cases hyw : y = w
                · exact Or.inl hyw
                · rw [show place' y = place y from Function.update_of_ne hyw _ _] at hpy
                  exact Or.inr ⟨hyx, hyS, hpy⟩
              · rintro (rfl | ⟨hyx, hyS, hpy⟩)
                · exact ⟨⟨hwx, hwS⟩, by simpa [place'] using hxc⟩
                · have hyw : y ≠ w := fun h => hwc (h ▸ hpy)
                  exact ⟨⟨hyx, hyS⟩, by simpa [place', Function.update_of_ne hyw] using hpy⟩
            rw [hset]
            have hwnot : w ∉ (S.filter fun y => place y = some c).erase x :=
              fun h => hwc (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
            rw [Finset.insert_val_of_notMem hwnot, Multiset.map_cons, hφw,
              ← multiset_map_erase_of_mem hx_mem]
            exact (Multiset.cons_erase
              (Multiset.mem_map.mpr ⟨x, Finset.mem_val.mpr hx_mem, rfl⟩)).symm
          · congr 2
            ext y
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hyS, hpy⟩
              have hyx : y ≠ x := fun h => hxc (h ▸ hpy)
              have hyw : y ≠ w := fun h => hwc (h ▸ hpy)
              exact ⟨⟨hyx, hyS⟩, by simpa [place', Function.update_of_ne hyw] using hpy⟩
            · rintro ⟨⟨hyx, hyS⟩, hpy⟩
              by_cases hyw : y = w
              · subst hyw
                simp only [place', Function.update_self] at hpy
                exact absurd hpy hxc
              · rw [show place' y = place y from Function.update_of_ne hyw _ _] at hpy
                exact ⟨hyS, hpy⟩
    · intro s
      rw [hstash s]
      let g := fun y => stashEntry (h₁ y) (φ y)
      by_cases hws : place w = none ∧ subtableOf (h₁ x) = s
      · simp only [hws]
        have hw_mem : w ∈ S.filter (fun y => place y = none ∧ subtableOf (h₁ y) = s) :=
          Finset.mem_filter.mpr ⟨hwS, hws.1, hsub_w.trans hws.2⟩
        rw [← hst_w, multiset_map_erase_of_mem (f := g) hw_mem]
        by_cases hwx : w = x
        · subst hwx
          change Multiset.map g _ = Multiset.map g _
          congr 2
          ext y
          simp only [Finset.mem_erase, Finset.mem_filter]
          constructor
          · rintro ⟨hyw, hyS, hpy, hsub⟩
            exact ⟨⟨hyw, hyS⟩, by simpa [place', Function.update_of_ne hyw] using hpy, hsub⟩
          · rintro ⟨⟨hyw, hyS⟩, hpy, hsub⟩
            exact ⟨hyw, hyS, by simpa [place', Function.update_of_ne hyw] using hpy, hsub⟩
        · by_cases hxs : place x = none
          · have hx_mem :
                x ∈ (S.filter fun y => place y = none ∧ subtableOf (h₁ y) = s).erase w :=
              Finset.mem_erase.mpr
                ⟨Ne.symm hwx, Finset.mem_filter.mpr ⟨hx, hxs, hws.2⟩⟩
            have hset :
                ((S.erase x).filter fun y => place' y = none ∧ subtableOf (h₁ y) = s) =
                insert w (((S.filter fun y =>
                  place y = none ∧ subtableOf (h₁ y) = s).erase w).erase x) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
              constructor
              · rintro ⟨⟨hyx, hyS⟩, hpy, hsub⟩
                by_cases hyw : y = w
                · exact Or.inl hyw
                · rw [show place' y = place y from Function.update_of_ne hyw _ _] at hpy
                  exact Or.inr ⟨hyx, hyw, hyS, hpy, hsub⟩
              · rintro (rfl | ⟨hyx, hyw, hyS, hpy, hsub⟩)
                · exact ⟨⟨hwx, hwS⟩, by simpa [place'] using hxs, hsub_w.trans hws.2⟩
                · exact ⟨⟨hyx, hyS⟩, by simpa [place', Function.update_of_ne hyw] using hpy, hsub⟩
            rw [hset]
            have hwnot :
                w ∉ ((S.filter fun y => place y = none ∧ subtableOf (h₁ y) = s).erase w).erase x :=
              fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
            rw [Finset.insert_val_of_notMem hwnot, Multiset.map_cons]
            change _ = g w ::ₘ _
            rw [show g w = g x from hst_w, ← multiset_map_erase_of_mem (f := g) hx_mem]
            exact (Multiset.cons_erase
              (Multiset.mem_map.mpr ⟨x, Finset.mem_val.mpr hx_mem, rfl⟩)).symm
          · change Multiset.map g _ = Multiset.map g _
            congr 2
            ext y
            simp only [Finset.mem_erase, Finset.mem_filter]
            constructor
            · rintro ⟨hyw, hyS, hpy, hsub⟩
              have hyx : y ≠ x := fun h => hxs (h ▸ hpy)
              exact ⟨⟨hyx, hyS⟩, by simpa [place', Function.update_of_ne hyw] using hpy, hsub⟩
            · rintro ⟨⟨hyx, hyS⟩, hpy, hsub⟩
              by_cases hyw : y = w
              · subst hyw
                simp only [place', Function.update_self] at hpy
                exact absurd hpy hxs
              · rw [show place' y = place y from Function.update_of_ne hyw _ _] at hpy
                exact ⟨hyw, hyS, hpy, hsub⟩
      · simp only [hws, ↓reduceIte]
        by_cases hwx : w = x
        · subst hwx
          congr 2
          ext y
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hyS, hpy, hsub⟩
            have hyw : y ≠ w := fun h => hws ⟨h ▸ hpy, h ▸ hsub⟩
            exact ⟨⟨hyw, hyS⟩, by simpa [place', Function.update_of_ne hyw] using hpy, hsub⟩
          · rintro ⟨⟨hyw, hyS⟩, hpy, hsub⟩
            rw [show place' y = place y from Function.update_of_ne hyw _ _] at hpy
            exact ⟨hyS, hpy, hsub⟩
        · by_cases hxs : place x = none ∧ subtableOf (h₁ x) = s
          · have hx_mem : x ∈ S.filter (fun y => place y = none ∧ subtableOf (h₁ y) = s) :=
              Finset.mem_filter.mpr ⟨hx, hxs.1, hxs.2⟩
            have hset :
                ((S.erase x).filter fun y => place' y = none ∧ subtableOf (h₁ y) = s) =
                insert w ((S.filter fun y => place y = none ∧ subtableOf (h₁ y) = s).erase x) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
              constructor
              · rintro ⟨⟨hyx, hyS⟩, hpy, hsub⟩
                by_cases hyw : y = w
                · exact Or.inl hyw
                · rw [show place' y = place y from Function.update_of_ne hyw _ _] at hpy
                  exact Or.inr ⟨hyx, hyS, hpy, hsub⟩
              · rintro (rfl | ⟨hyx, hyS, hpy, hsub⟩)
                · exact ⟨⟨hwx, hwS⟩, by simpa [place'] using hxs.1, hsub_w.trans hxs.2⟩
                · have hyw : y ≠ w := fun h => hws ⟨h ▸ hpy, hxs.2⟩
                  exact ⟨⟨hyx, hyS⟩, by simpa [place', Function.update_of_ne hyw] using hpy, hsub⟩
            rw [hset]
            have hwnot : w ∉ (S.filter fun y => place y = none ∧ subtableOf (h₁ y) = s).erase x :=
              fun h => hws ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2.1, hxs.2⟩
            rw [Finset.insert_val_of_notMem hwnot, Multiset.map_cons]
            change _ = g w ::ₘ _
            rw [show g w = g x from hst_w, ← multiset_map_erase_of_mem (f := g) hx_mem]
            exact (Multiset.cons_erase
              (Multiset.mem_map.mpr ⟨x, Finset.mem_val.mpr hx_mem, rfl⟩)).symm
          · congr 2
            ext y
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hyS, hpy, hsub⟩
              have hyx : y ≠ x := fun h => hxs ⟨h ▸ hpy, h ▸ hsub⟩
              have hyw : y ≠ w := fun h => hws ⟨h ▸ hpy, hsub_w.symm.trans (h ▸ hsub)⟩
              exact ⟨⟨hyx, hyS⟩, by simpa [place', Function.update_of_ne hyw] using hpy, hsub⟩
            · rintro ⟨⟨hyx, hyS⟩, hpy, hsub⟩
              by_cases hyw : y = w
              · subst hyw
                simp only [place', Function.update_self] at hpy
                exact absurd ⟨hpy, hsub_w.symm.trans hsub⟩ hxs
              · rw [show place' y = place y from Function.update_of_ne hyw _ _] at hpy
                exact ⟨hyS, hpy, hsub⟩
  unfold deleteWithStash
  split_ifs with h1 h2
  · rw [hcells] at h1
    obtain ⟨w, hwmem, hφw⟩ := Multiset.mem_map.mp h1
    obtain ⟨hwS, hpw⟩ := Finset.mem_filter.mp (Finset.mem_val.mp hwmem)
    have hcellw : h₁ w = h₁ x ∨ h₁ w = xorCell (h₁ x) (φ x) := by
      rcases hloc w hwS (h₁ x) hpw with hw | hw
      · exact Or.inl hw.symm
      · right
        have := congrArg (fun c => xorCell c (φ x)) hw
        simpa only [hφw, xorCell_xorCell] using this.symm
    obtain ⟨hloc', hcells', hstash'⟩ := hswap hwS hφw hcellw
    refine ⟨Function.update place w (place x), hloc', ?_, ?_⟩
    · intro c
      have hc := hcells' c
      by_cases hcu : c = h₁ x
      · subst hcu; simpa only [Function.update_self, hpw, ↓reduceIte] using hc
      · have hne : place w ≠ some c := by rw [hpw]; exact fun h => hcu (Option.some.inj h).symm
        simpa only [Function.update_of_ne hcu, hne, ↓reduceIte] using hc
    · intro s
      simpa only [hpw, reduceCtorEq, false_and, ↓reduceIte] using hstash' s
  · rw [hcells] at h2
    obtain ⟨w, hwmem, hφw⟩ := Multiset.mem_map.mp h2
    obtain ⟨hwS, hpw⟩ := Finset.mem_filter.mp (Finset.mem_val.mp hwmem)
    have hcellw : h₁ w = h₁ x ∨ h₁ w = xorCell (h₁ x) (φ x) := by
      rcases hloc w hwS (xorCell (h₁ x) (φ x)) hpw with hw | hw
      · exact Or.inr hw.symm
      · left
        have := congrArg (fun c => xorCell c (φ x)) hw
        simpa only [hφw, xorCell_xorCell] using this.symm
    obtain ⟨hloc', hcells', hstash'⟩ := hswap hwS hφw hcellw
    refine ⟨Function.update place w (place x), hloc', ?_, ?_⟩
    · intro c
      have hc := hcells' c
      by_cases hcu : c = xorCell (h₁ x) (φ x)
      · subst hcu; simpa only [Function.update_self, hpw, ↓reduceIte] using hc
      · have hne : place w ≠ some c := by rw [hpw]; exact fun h => hcu (Option.some.inj h).symm
        simpa only [Function.update_of_ne hcu, hne, ↓reduceIte] using hc
    · intro s
      simpa only [hpw, reduceCtorEq, false_and, ↓reduceIte] using hstash' s
  · have hpx : place x = none := by
      cases hpx : place x with
      | none => rfl
      | some c =>
        rcases hloc x hx c hpx with hc | hc
        · exfalso; apply h1
          rw [hcells, Multiset.mem_map]
          exact ⟨x, Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨hx, by rw [hpx, hc]⟩), rfl⟩
        · exfalso; apply h2
          rw [hcells, Multiset.mem_map]
          exact ⟨x, Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨hx, by rw [hpx, hc]⟩), rfl⟩
    obtain ⟨hloc', hcells', hstash'⟩ := hswap hx rfl (Or.inl rfl)
    refine ⟨Function.update place x (place x), hloc', ?_, ?_⟩
    · intro c
      simpa only [hpx, reduceCtorEq, ↓reduceIte] using hcells' c
    · intro s
      have hs := hstash' s
      by_cases hsu : s = subtableOf (h₁ x)
      · subst hsu; simpa only [Function.update_self, hpx, and_self, ↓reduceIte] using hs
      · have hne : ¬(place x = none ∧ subtableOf (h₁ x) = s) := fun h => hsu h.2.symm
        simpa only [Function.update_of_ne hsu, hne, ↓reduceIte] using hs

/-! ### Original cuckoo filter state (with arbitrary nonzero `h₂`) -/

/-- State of an original cuckoo filter on `2 ^ k` cells with block size `b` and second hash `h₂`,
optionally equipped with a stash storing `(min(u, u ⊕ h₂(φ)), φ)` pairs
(`main.tex:106-124, 231`). -/
@[ext]
structure OriginalCuckooFilterState (k f b : ℕ) where
  /-- Multiset of fingerprints stored in each hash table cell (at most `b` per cell). -/
  cells : Fin (2 ^ k) → Multiset (NonzeroFP f)
  /-- Optional stash storing `(min(u, u ⊕ h₂(φ)), φ)` pairs. -/
  stash : Multiset (Fin (2 ^ k) × NonzeroFP f)
  /-- Every cell holds at most `b` fingerprints. -/
  cell_cap : ∀ c, (cells c).card ≤ b

/-- Canonical stash entry for an original cuckoo filter with second hash `h₂`. -/
@[expose] def originalStashEntry {k f : ℕ} (h₂ : NonzeroFP f → Fin (2 ^ k))
    (u : Fin (2 ^ k)) (φ : NonzeroFP f) : Fin (2 ^ k) × NonzeroFP f :=
  (min u (originalXorCell h₂ u φ), φ)

/-- Membership query in an original cuckoo filter (with or without stash). -/
@[expose] def queryOriginal {k f b : ℕ} (h₂ : NonzeroFP f → Fin (2 ^ k))
    (st : OriginalCuckooFilterState k f b) (u : Fin (2 ^ k)) (φ : NonzeroFP f) : Bool :=
  decide (φ ∈ st.cells u ∨ φ ∈ st.cells (originalXorCell h₂ u φ) ∨
    originalStashEntry h₂ u φ ∈ st.stash)

/-- Valid representation invariant for an original cuckoo filter with second hash `h₂`. -/
def RepresentsOriginal {α : Type*} {k f b : ℕ}
    (h₂ : NonzeroFP f → Fin (2 ^ k)) (st : OriginalCuckooFilterState k f b) (S : Finset α)
    (h₁ : α → Fin (2 ^ k)) (φ : α → NonzeroFP f) : Prop :=
  ∃ place : α → Option (Fin (2 ^ k)),
    (∀ x ∈ S, ∀ c, place x = some c → c = h₁ x ∨ c = originalXorCell h₂ (h₁ x) (φ x)) ∧
    (∀ c : Fin (2 ^ k), st.cells c = (S.filter fun x => place x = some c).val.map φ) ∧
    (st.stash = (S.filter fun x => place x = none).val.map
      (fun x => originalStashEntry h₂ (h₁ x) (φ x)))

/-- Exact collision characterization for an original cuckoo filter (with or without stash). -/
theorem queryOriginal_eq_true_iff {α : Type*} {k f b : ℕ}
    {h₂ : NonzeroFP f → Fin (2 ^ k)} {st : OriginalCuckooFilterState k f b} {S : Finset α}
    {h₁ : α → Fin (2 ^ k)} {φ : α → NonzeroFP f}
    (hrep : RepresentsOriginal h₂ st S h₁ φ) (u : Fin (2 ^ k)) (ψ : NonzeroFP f) :
    queryOriginal h₂ st u ψ = true ↔
      ∃ x ∈ S, φ x = ψ ∧ (h₁ x = u ∨ h₁ x = originalXorCell h₂ u ψ) := by
  rcases hrep with ⟨place, hloc, hcells, hstash⟩
  simp only [queryOriginal, decide_eq_true_eq, hcells, hstash, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter]
  constructor
  · rintro (⟨x, ⟨hxS, hpx⟩, hφ⟩ | ⟨x, ⟨hxS, hpx⟩, hφ⟩ | ⟨x, ⟨hxS, _⟩, hst⟩)
    · refine ⟨x, hxS, hφ, ?_⟩
      rcases hloc x hxS u hpx with hu | hu
      · exact Or.inl hu.symm
      · right
        have := congrArg (fun c => originalXorCell h₂ c ψ) hu
        simpa only [hφ, originalXorCell_involution] using this.symm
    · refine ⟨x, hxS, hφ, ?_⟩
      rcases hloc x hxS (originalXorCell h₂ u ψ) hpx with hu | hu
      · exact Or.inr hu.symm
      · left
        have := congrArg (fun c => originalXorCell h₂ c ψ) hu
        simpa only [hφ, originalXorCell_involution] using this.symm
    · have hφ : φ x = ψ := (Prod.mk.inj hst).2
      refine ⟨x, hxS, hφ, ?_⟩
      have hmin :
          min (h₁ x) (originalXorCell h₂ (h₁ x) ψ) = min u (originalXorCell h₂ u ψ) := by
        simpa only [originalStashEntry, hφ] using (Prod.mk.inj hst).1
      rcases min_choice (h₁ x) (originalXorCell h₂ (h₁ x) ψ) with h1 | h1 <;>
      rcases min_choice u (originalXorCell h₂ u ψ) with h2 | h2
      · rw [h1, h2] at hmin; exact Or.inl hmin
      · rw [h1, h2] at hmin; exact Or.inr hmin
      · rw [h1, h2] at hmin
        right
        have := congrArg (fun c => originalXorCell h₂ c ψ) hmin
        simpa only [originalXorCell_involution] using this
      · rw [h1, h2] at hmin
        left
        have := congrArg (fun c => originalXorCell h₂ c ψ) hmin
        simpa only [originalXorCell_involution] using this
  · rintro ⟨x, hxS, hφ, hcell⟩
    cases hpx : place x with
    | none =>
      right; right
      refine ⟨x, ⟨hxS, hpx⟩, ?_⟩
      rcases hcell with hu | hu
      · rw [hu, hφ]
      · simp only [originalStashEntry, hu, hφ, originalXorCell_involution, min_comm]
    | some c =>
      rcases hloc x hxS c hpx with hc | hc
      · rcases hcell with hu | hu
        · left; exact ⟨x, ⟨hxS, by rw [hpx, hc, hu]⟩, hφ⟩
        · right; left; exact ⟨x, ⟨hxS, by rw [hpx, hc, hu]⟩, hφ⟩
      · rcases hcell with hu | hu
        · right; left; exact ⟨x, ⟨hxS, by rw [hpx, hc, hu, hφ]⟩, hφ⟩
        · left; exact ⟨x, ⟨hxS, by rw [hpx, hc, hu, hφ, originalXorCell_involution]⟩, hφ⟩

/-! ### Theorem 5.1 (`main.tex:231-237`): False positive rate with or without a stash -/

/-- Exact single-element collision probability `2 / (N * (2 ^ f - 1))` for a simplified cuckoo
filter (`main.tex:236`). -/
theorem single_collision_prob_simplified (M f : ℕ) [NeZero M] (hf : 1 ≤ f)
    (u : Fin (M * 2 ^ f)) (ψ : NonzeroFP f) :
    have : Nonempty (Fin (M * 2 ^ f)) :=
      ⟨⟨0, Nat.mul_pos (NeZero.pos M) (Nat.two_pow_pos f)⟩⟩
    have : Nonempty (NonzeroFP f) := nonempty_nonzeroFP hf
    ((Cslib.Probability.PMF.uniformOfFintype (Fin (M * 2 ^ f) × NonzeroFP f)).toOuterMeasure
      { p | p.2 = ψ ∧ (p.1 = u ∨ p.1 = xorCell u ψ) }).toReal =
      2 / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by
  intro hCell hFP
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  have hset :
      (Finset.univ.filter fun p : Fin (M * 2 ^ f) × NonzeroFP f =>
        p.2 = ψ ∧ (p.1 = u ∨ p.1 = xorCell u ψ)) =
      {(u, ψ), (xorCell u ψ, ψ)} := by
    ext ⟨c, φ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    tauto
  have hne : (u, ψ) ≠ (xorCell u ψ, ψ) := fun h =>
    (xorCell_ne u ψ).symm (Prod.mk.inj h).1
  rw [hset, Finset.card_pair hne, Fintype.card_prod, Fintype.card_fin, card_nonzeroFP]
  push_cast
  rfl

/-- **Theorem 5.1 (`main.tex:231-237`) — Simplified cuckoo filter (with or without a stash)**:
The false positive rate of a simplified cuckoo filter with block size `b`, `n` elements,
`N = M * 2 ^ f` hash table cells, fingerprint size `f ≥ 1`, and load factor `1 - δ = n / (N * b)`,
regardless of whether it uses a stash or not, is at most
`2 * n / (N * (2 ^ f - 1)) = 2 * b * (1 - δ) / (2 ^ f - 1)`. -/
theorem theorem_false_positive_rate_simplified {n M f b : ℕ} [NeZero M] (hf : 1 ≤ f)
    (st : (Fin n → Fin (M * 2 ^ f) × NonzeroFP f) → CuckooFilterWithStash M f b)
    (hrep : ∀ h, RepresentsWithStash (st h) Finset.univ (fun i => (h i).1) (fun i => (h i).2))
    (u : Fin (M * 2 ^ f)) (ψ : NonzeroFP f) :
    ((uniformFilterPMF n M f hf).toOuterMeasure
      { h | queryWithStash (st h) u ψ = true }).toReal ≤
      (2 * (n : ℝ)) / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by
  have hCell : Nonempty (Fin (M * 2 ^ f)) :=
    ⟨⟨0, Nat.mul_pos (NeZero.pos M) (Nat.two_pow_pos f)⟩⟩
  have hFP : Nonempty (NonzeroFP f) := nonempty_nonzeroFP hf
  let μ := uniformFilterPMF n M f hf
  let E : Fin n → Set (Fin n → Fin (M * 2 ^ f) × NonzeroFP f) :=
    fun i => { h | (h i).2 = ψ ∧ ((h i).1 = u ∨ (h i).1 = xorCell u ψ) }
  have hsub : { h | queryWithStash (st h) u ψ = true } ⊆ ⋃ i : Fin n, E i := by
    intro h hh
    obtain ⟨i, _, hφ, hc⟩ := (queryWithStash_eq_true_iff (hrep h) u ψ).mp hh
    exact Set.mem_iUnion.mpr ⟨i, hφ, hc⟩
  have hunion :
      (μ.toOuterMeasure { h | queryWithStash (st h) u ψ = true }).toReal ≤
      ∑ i : Fin n, (μ.toOuterMeasure (E i)).toReal := by
    have h1 : μ.toOuterMeasure { h | queryWithStash (st h) u ψ = true } ≤
        ∑ i : Fin n, μ.toOuterMeasure (E i) :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_iUnion_fintype_le _ _)
    have htop : (∑ i : Fin n, μ.toOuterMeasure (E i)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ => Cslib.Probability.PMF.toOuterMeasure_ne_top μ (E i)
    calc (μ.toOuterMeasure { h | queryWithStash (st h) u ψ = true }).toReal
        ≤ (∑ i : Fin n, μ.toOuterMeasure (E i)).toReal := ENNReal.toReal_mono htop h1
      _ = ∑ i : Fin n, (μ.toOuterMeasure (E i)).toReal :=
          ENNReal.toReal_sum fun i _ => Cslib.Probability.PMF.toOuterMeasure_ne_top μ (E i)
  have heach : ∀ i : Fin n,
      (μ.toOuterMeasure (E i)).toReal =
        2 / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by
    intro i
    have hmap : μ.map (fun h => h i) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (M * 2 ^ f) × NonzeroFP f) := by
      dsimp only [μ]
      rw [uniformFilterPMF_eq_pi]
      exact Cslib.Probability.PMF.pi_map_eval _ i
    rw [← single_collision_prob_simplified M f hf u ψ, ← hmap, PMF.toOuterMeasure_map_apply]
    rfl
  calc (μ.toOuterMeasure { h | queryWithStash (st h) u ψ = true }).toReal
      ≤ ∑ i : Fin n, (μ.toOuterMeasure (E i)).toReal := hunion
    _ = ∑ _i : Fin n, (2 / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ))) :=
        Finset.sum_congr rfl fun i _ => heach i
    _ = (2 * (n : ℝ)) / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

/-- Load-factor form of **Theorem 5.1 (`main.tex:231-233`)**: when `1 - δ = n / (N * b)` with
`N = M * 2 ^ f` and `0 < b`, the bound equals `2 * b * (1 - δ) / (2 ^ f - 1)`. -/
theorem theorem_false_positive_rate_loadFactor {n M f b : ℕ} [NeZero M] (hf : 1 ≤ f) (hb : 0 < b)
    {δ : ℝ} (hδ : 1 - δ = (n : ℝ) / (((M * 2 ^ f : ℕ) : ℝ) * (b : ℝ)))
    (st : (Fin n → Fin (M * 2 ^ f) × NonzeroFP f) → CuckooFilterWithStash M f b)
    (hrep : ∀ h, RepresentsWithStash (st h) Finset.univ (fun i => (h i).1) (fun i => (h i).2))
    (u : Fin (M * 2 ^ f)) (ψ : NonzeroFP f) :
    ((uniformFilterPMF n M f hf).toOuterMeasure
      { h | queryWithStash (st h) u ψ = true }).toReal ≤
      (2 * (b : ℝ) * (1 - δ)) / ((2 ^ f - 1 : ℕ) : ℝ) := by
  have hbase := theorem_false_positive_rate_simplified hf st hrep u ψ
  have hNpos : (0 : ℝ) < ((M * 2 ^ f : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (NeZero.pos M) (Nat.two_pow_pos f)
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hEq :
      (2 * (n : ℝ)) / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) =
      (2 * (b : ℝ) * (1 - δ)) / ((2 ^ f - 1 : ℕ) : ℝ) := by
    rw [hδ]
    field_simp
  exact hEq ▸ hbase

/-- **Theorem 5.1 (`main.tex:231-237`) — Random query variant**: averaging over an independent
uniform query hash `(u, ψ)` preserves the exact bound `2n / (N * (2 ^ f - 1))`. -/
theorem theorem_false_positive_rate_random_query {n M f b : ℕ} [NeZero M] (hf : 1 ≤ f)
    (st : (Fin n → Fin (M * 2 ^ f) × NonzeroFP f) → CuckooFilterWithStash M f b)
    (hrep : ∀ h, RepresentsWithStash (st h) Finset.univ (fun i => (h i).1) (fun i => (h i).2)) :
    have : Nonempty (Fin (M * 2 ^ f)) :=
      ⟨⟨0, Nat.mul_pos (NeZero.pos M) (Nat.two_pow_pos f)⟩⟩
    have : Nonempty (NonzeroFP f) := nonempty_nonzeroFP hf
    ((Cslib.Probability.PMF.uniformOfFintype
      ((Fin n → Fin (M * 2 ^ f) × NonzeroFP f) × (Fin (M * 2 ^ f) × NonzeroFP f))).toOuterMeasure
        { p | queryWithStash (st p.1) p.2.1 p.2.2 = true }).toReal ≤
      (2 * (n : ℝ)) / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by
  intro hCell hFP
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_prod, Nat.cast_mul]
  simp only [Set.mem_ofPred_eq]
  let Q := Fin (M * 2 ^ f) × NonzeroFP f
  let H := Fin n → Q
  have hcard :
      ((Finset.univ.filter fun p : H × Q =>
        queryWithStash (st p.1) p.2.1 p.2.2 = true).card : ℝ) =
      ∑ q : Q, ((Finset.univ.filter fun h : H =>
        queryWithStash (st h) q.1 q.2 = true).card : ℝ) := by
    norm_cast
    rw [← Finset.card_sigma]
    refine Finset.card_nbij (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
    · intro a _ b _ h
      exact Prod.ext (eq_of_heq (Sigma.mk.inj h).2) (congrArg Sigma.fst h)
    · rintro ⟨q, h⟩ hqh
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        true_and] at hqh
      exact ⟨(h, q), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqh⟩), rfl⟩
  rw [hcard, ← div_div, Finset.sum_div]
  have hQpos : (0 : ℝ) < (Fintype.card Q : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Q)
  have hterm : ∀ q : Q,
      ((Finset.univ.filter fun h : H =>
        queryWithStash (st h) q.1 q.2 = true).card : ℝ) / (Fintype.card H : ℝ) ≤
      (2 * (n : ℝ)) / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by
    intro q
    have h := theorem_false_positive_rate_simplified hf st hrep q.1 q.2
    rw [uniformFilterPMF_eq_uniformOfFintype,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at h
    simpa only [Set.mem_ofPred_eq] using h
  calc (∑ q : Q, ((Finset.univ.filter fun h : H =>
          queryWithStash (st h) q.1 q.2 = true).card : ℝ) / (Fintype.card H : ℝ)) /
        (Fintype.card Q : ℝ)
      ≤ (∑ _q : Q, (2 * (n : ℝ)) / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ))) /
        (Fintype.card Q : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => hterm q) hQpos.le
    _ = (2 * (n : ℝ)) / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hQpos.ne']

/-- **Theorem 5.1 (`main.tex:231-237`) — Original cuckoo filter (with arbitrary nonzero `h₂`, with
or without a stash)**: false positive rate is at most `2n / (2^k * (2^f - 1))`. -/
theorem theorem_false_positive_rate_original {n k f b : ℕ} (hf : 1 ≤ f)
    (h₂ : NonzeroFP f → Fin (2 ^ k)) (hh₂ : ∀ φ, (h₂ φ).val ≠ 0)
    (st : (Fin n → Fin (2 ^ k) × NonzeroFP f) → OriginalCuckooFilterState k f b)
    (hrep : ∀ h, RepresentsOriginal h₂ (st h) Finset.univ (fun i => (h i).1) (fun i => (h i).2))
    (u : Fin (2 ^ k)) (ψ : NonzeroFP f) :
    have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, Nat.two_pow_pos k⟩⟩
    have : Nonempty (NonzeroFP f) := nonempty_nonzeroFP hf
    ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin (2 ^ k) × NonzeroFP f)).toOuterMeasure
      { h | queryOriginal h₂ (st h) u ψ = true }).toReal ≤
      (2 * (n : ℝ)) / (((2 ^ k : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by
  intro hCell hFP
  let μ := Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin (2 ^ k) × NonzeroFP f)
  let E : Fin n → Set (Fin n → Fin (2 ^ k) × NonzeroFP f) :=
    fun i => { h | (h i).2 = ψ ∧ ((h i).1 = u ∨ (h i).1 = originalXorCell h₂ u ψ) }
  have hsub : { h | queryOriginal h₂ (st h) u ψ = true } ⊆ ⋃ i : Fin n, E i := by
    intro h hh
    obtain ⟨i, _, hφ, hc⟩ := (queryOriginal_eq_true_iff (hrep h) u ψ).mp hh
    exact Set.mem_iUnion.mpr ⟨i, hφ, hc⟩
  have hunion :
      (μ.toOuterMeasure { h | queryOriginal h₂ (st h) u ψ = true }).toReal ≤
      ∑ i : Fin n, (μ.toOuterMeasure (E i)).toReal := by
    have h1 : μ.toOuterMeasure { h | queryOriginal h₂ (st h) u ψ = true } ≤
        ∑ i : Fin n, μ.toOuterMeasure (E i) :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_iUnion_fintype_le _ _)
    have htop : (∑ i : Fin n, μ.toOuterMeasure (E i)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ => Cslib.Probability.PMF.toOuterMeasure_ne_top μ (E i)
    calc (μ.toOuterMeasure { h | queryOriginal h₂ (st h) u ψ = true }).toReal
        ≤ (∑ i : Fin n, μ.toOuterMeasure (E i)).toReal := ENNReal.toReal_mono htop h1
      _ = ∑ i : Fin n, (μ.toOuterMeasure (E i)).toReal :=
          ENNReal.toReal_sum fun i _ => Cslib.Probability.PMF.toOuterMeasure_ne_top μ (E i)
  have heach : ∀ i : Fin n,
      (μ.toOuterMeasure (E i)).toReal =
        2 / (((2 ^ k : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by
    intro i
    have hmap : μ.map (fun h => h i) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ k) × NonzeroFP f) := by
      dsimp only [μ]
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype]
      exact Cslib.Probability.PMF.pi_map_eval _ i
    have hprob :
        ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ k) × NonzeroFP f)).toOuterMeasure
          { p | p.2 = ψ ∧ (p.1 = u ∨ p.1 = originalXorCell h₂ u ψ) }).toReal =
        2 / (((2 ^ k : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      simp only [Set.mem_ofPred_eq]
      have hset :
          (Finset.univ.filter fun p : Fin (2 ^ k) × NonzeroFP f =>
            p.2 = ψ ∧ (p.1 = u ∨ p.1 = originalXorCell h₂ u ψ)) =
          {(u, ψ), (originalXorCell h₂ u ψ, ψ)} := by
        ext ⟨c, φ⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        tauto
      have hne : (u, ψ) ≠ (originalXorCell h₂ u ψ, ψ) := fun h =>
        (originalXorCell_ne u ψ (hh₂ ψ)).symm (Prod.mk.inj h).1
      rw [hset, Finset.card_pair hne, Fintype.card_prod, Fintype.card_fin, card_nonzeroFP]
      push_cast
      rfl
    rw [← hprob, ← hmap, PMF.toOuterMeasure_map_apply]
    rfl
  calc (μ.toOuterMeasure { h | queryOriginal h₂ (st h) u ψ = true }).toReal
      ≤ ∑ i : Fin n, (μ.toOuterMeasure (E i)).toReal := hunion
    _ = ∑ _i : Fin n, (2 / (((2 ^ k : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ))) :=
        Finset.sum_congr rfl fun i _ => heach i
    _ = (2 * (n : ℝ)) / (((2 ^ k : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

/-! ### Bridge to `Cslib.DataStructure.ApproximateMembership.spec` -/

/-- Execute a single dynamic filter operation on a `CuckooFilterWithStash` using hashes `(h₁, φ)`
(inserts fall back to the stash so every valid operation sequence succeeds pathwise). -/
@[expose] def stepCuckooFilter {U M f b : ℕ}
    (h : Fin U → Fin (M * 2 ^ f) × NonzeroFP f)
    (st : CuckooFilterWithStash M f b) :
    (op : Cslib.DataStructure.ApproximateMembership.Op U) →
      CuckooFilterWithStash M f b × Cslib.DataStructure.ApproximateMembership.Result op
  | .insert u => (insertToStash st (h u).1 (h u).2, PUnit.unit)
  | .delete u => (deleteWithStash st (h u).1 (h u).2, PUnit.unit)
  | .query u => (st, queryWithStash st (h u).1 (h u).2)

/-- Run a sequence of operations from an initial state, returning the transcript. -/
@[expose] def runCuckooFilterFrom {U M f b : ℕ}
    (h : Fin U → Fin (M * 2 ^ f) × NonzeroFP f)
    (st : CuckooFilterWithStash M f b) :
    List (Cslib.DataStructure.ApproximateMembership.Op U) →
      List (Cslib.DataStructure.ApproximateMembership.Label U)
  | [] => []
  | op :: rest =>
    let res := stepCuckooFilter h st op
    ⟨op, res.2⟩ :: runCuckooFilterFrom h res.1 rest

private theorem runCuckooFilterFrom_length {U M f b : ℕ}
    (h : Fin U → Fin (M * 2 ^ f) × NonzeroFP f)
    (st : CuckooFilterWithStash M f b)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) :
    (runCuckooFilterFrom h st ops).length = ops.length := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih => simp [runCuckooFilterFrom, ih]

private theorem runCuckooFilterFrom_matches {U M f b : ℕ}
    (h : Fin U → Fin (M * 2 ^ f) × NonzeroFP f)
    (st : CuckooFilterWithStash M f b)
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) :
    Cslib.DataStructure.TranscriptMatches ops (runCuckooFilterFrom h st ops) := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    simp only [Cslib.DataStructure.TranscriptMatches, runCuckooFilterFrom, List.map_cons,
      List.cons.injEq, true_and]
    exact ih (stepCuckooFilter h st op).1

private theorem runCuckooFilterFrom_query_spec {U M f b n : ℕ}
    (h : Fin U → Fin (M * 2 ^ f) × NonzeroFP f)
    (st : CuckooFilterWithStash M f b) (S : Finset (Fin U))
    (hrep : RepresentsWithStash st S (fun x => (h x).1) (fun x => (h x).2))
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U))
    (hvalid : Cslib.DataStructure.ApproximateMembership.ValidOpSeqFrom n S ops)
    (idx : ℕ) (u : Fin U) (hop : ops[idx]? = some (.query u)) :
    ∃ ans : Bool,
      (runCuckooFilterFrom h st ops)[idx]? = some ⟨.query u, ans⟩ ∧
      (ans = true ↔
        ∃ x ∈ Cslib.DataStructure.ApproximateMembership.activeSetFrom S (ops.take idx),
          (h x).2 = (h u).2 ∧ ((h x).1 = (h u).1 ∨ (h x).1 = xorCell (h u).1 (h u).2)) := by
  induction ops generalizing st S idx with
  | nil => simp at hop
  | cons op rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
      subst hop
      refine ⟨queryWithStash st (h u).1 (h u).2, ?_, ?_⟩
      · simp [runCuckooFilterFrom, stepCuckooFilter]
      · simp only [List.take_zero, Cslib.DataStructure.ApproximateMembership.activeSetFrom_nil]
        exact queryWithStash_eq_true_iff hrep (h u).1 (h u).2
    | succ idx =>
      simp only [List.getElem?_cons_succ] at hop
      simp only [Cslib.DataStructure.ApproximateMembership.validOpSeqFrom_cons] at hvalid
      have hrep_next :
          RepresentsWithStash (stepCuckooFilter h st op).1
            (Cslib.DataStructure.ApproximateMembership.stepSet S op)
            (fun x => (h x).1) (fun x => (h x).2) := by
        cases op with
        | insert v => exact representsWithStash_insertToStash hrep hvalid.1.1
        | delete v => exact representsWithStash_delete hrep hvalid.1
        | query v => exact hrep
      obtain ⟨ans, hans, hiff⟩ :=
        ih (stepCuckooFilter h st op).1
          (Cslib.DataStructure.ApproximateMembership.stepSet S op)
          hrep_next hvalid.2 idx hop
      refine ⟨ans, ?_, ?_⟩
      · simpa only [runCuckooFilterFrom, List.getElem?_cons_succ] using hans
      · simpa only [List.take_succ_cons,
          Cslib.DataStructure.ApproximateMembership.activeSetFrom_cons] using hiff

/-- **Dynamic Approximate-Membership Filter Contract**
(`Cslib.DataStructure.ApproximateMembership`):
Under uniform independent hashes `h : Fin U → Fin (M * 2 ^ f) × NonzeroFP f`, the dynamic
simplified cuckoo filter with stash satisfies `Cslib.DataStructure.ApproximateMembership.spec` with
zero false negatives and per-query false-positive probability at most
`2 * n / ((M * 2 ^ f) * (2 ^ f - 1))` (`main.tex:231-237`). -/
theorem cuckooFilter_satisfies_approximateMembership_spec {U n M f b : ℕ} [NeZero M]
    (hf : 1 ≤ f) (ops : List (Cslib.DataStructure.ApproximateMembership.Op U))
    (hvalid : Cslib.DataStructure.ApproximateMembership.ValidOpSeq n ops) :
    (Cslib.DataStructure.ApproximateMembership.spec U n
      (ENNReal.ofReal ((2 * (n : ℝ)) / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ))))).Contract
      ops
      ((uniformFilterPMF U M f hf).map
        (fun h => runCuckooFilterFrom h (CuckooFilterWithStash.empty M f b) ops)) := by
  have hCell : Nonempty (Fin (M * 2 ^ f)) :=
    ⟨⟨0, Nat.mul_pos (NeZero.pos M) (Nat.two_pow_pos f)⟩⟩
  have hFP : Nonempty (NonzeroFP f) := nonempty_nonzeroFP hf
  constructor
  · intro tr htr
    rw [PMF.mem_support_map_iff] at htr
    obtain ⟨h, _, rfl⟩ := htr
    refine ⟨runCuckooFilterFrom_matches h _ ops, ?_⟩
    intro idx _ u hop hu
    obtain ⟨ans, hans, hiff⟩ := runCuckooFilterFrom_query_spec h
      (CuckooFilterWithStash.empty M f b) ∅ (representsWithStash_empty _ _) ops hvalid idx u hop
    have htrue : ans = true := hiff.mpr ⟨u, hu, rfl, Or.inl rfl⟩
    rw [hans, htrue]
  · intro idx _ u hop hnotMem
    set S := Cslib.DataStructure.ApproximateMembership.activeSetBefore ops idx
    have hScard : S.card ≤ n :=
      Cslib.DataStructure.ApproximateMembership.card_activeSetBefore_le hvalid idx
    rw [PMF.toOuterMeasure_map_apply]
    let μ := uniformFilterPMF U M f hf
    let E : Fin U → Set (Fin U → Fin (M * 2 ^ f) × NonzeroFP f) :=
      fun x => { h | (h x).2 = (h u).2 ∧ ((h x).1 = (h u).1 ∨ (h x).1 = xorCell (h u).1 (h u).2) }
    have hpre :
        (fun h => runCuckooFilterFrom h (CuckooFilterWithStash.empty M f b) ops) ⁻¹'
          { tr | Cslib.DataStructure.ApproximateMembership.FalsePositiveAt tr idx u } ⊆
        ⋃ x ∈ S, E x := by
      intro h hh
      simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        Cslib.DataStructure.ApproximateMembership.FalsePositiveAt] at hh
      obtain ⟨ans, hans, hiff⟩ := runCuckooFilterFrom_query_spec h
        (CuckooFilterWithStash.empty M f b) ∅ (representsWithStash_empty _ _) ops hvalid idx u hop
      rw [hans, Option.some.injEq, Sigma.mk.injEq] at hh
      have htrue : ans = true := eq_of_heq hh.2
      obtain ⟨x, hxS, hxcoll⟩ := hiff.mp htrue
      exact Set.mem_biUnion hxS hxcoll
    have hunion :
        μ.toOuterMeasure
          ((fun h => runCuckooFilterFrom h (CuckooFilterWithStash.empty M f b) ops) ⁻¹'
            { tr | Cslib.DataStructure.ApproximateMembership.FalsePositiveAt tr idx u }) ≤
        ∑ x ∈ S, μ.toOuterMeasure (E x) := by
      refine (MeasureTheory.measure_mono hpre).trans ?_
      exact MeasureTheory.measure_biUnion_finset_le _ _
    have heach : ∀ x ∈ S,
        μ.toOuterMeasure (E x) =
        ENNReal.ofReal (2 / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ))) := by
      intro x hxS
      have hxu : x ≠ u := fun h => hnotMem (h ▸ hxS)
      let Q := Fin (M * 2 ^ f) × NonzeroFP f
      let pairEquiv : (Fin U → Q) ≃ (Q × Q) × ({ y : Fin U // y ≠ x ∧ y ≠ u } → Q) :=
        { toFun := fun h => ((h x, h u), fun y => h y.1)
          invFun := fun p y =>
            if hyx : y = x then p.1.1
            else if hyu : y = u then p.1.2
            else p.2 ⟨y, hyx, hyu⟩
          left_inv := fun h => by
            funext y
            by_cases hyx : y = x
            · subst hyx; simp
            · by_cases hyu : y = u
              · subst hyu; simp [hyx]
              · simp [hyx, hyu]
          right_inv := fun p => by
            apply Prod.ext
            · apply Prod.ext
              · simp
              · simp [Ne.symm hxu]
            · funext y
              simp [y.2.1, y.2.2] }
      have hmap :
          μ.map (fun h => (h x, h u)) = Cslib.Probability.PMF.uniformOfFintype (Q × Q) := by
        have hcomp : (fun h : Fin U → Q => (h x, h u)) = Prod.fst ∘ pairEquiv := rfl
        dsimp only [μ]
        rw [uniformFilterPMF_eq_uniformOfFintype, hcomp, ← PMF.map_comp,
          Cslib.Probability.PMF.uniformOfFintype_map_equiv pairEquiv]
        exact Cslib.Probability.PMF.uniformOfFintype_prod_map_fst
      have hreal :
          (μ.toOuterMeasure (E x)).toReal =
            2 / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by
        have hE : E x = (fun h => (h x, h u)) ⁻¹'
            { p : Q × Q | p.1.2 = p.2.2 ∧ (p.1.1 = p.2.1 ∨ p.1.1 = xorCell p.2.1 p.2.2) } := rfl
        rw [hE, ← PMF.toOuterMeasure_map_apply, hmap,
          Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
          Fintype.card_prod, Nat.cast_mul]
        simp only [Set.mem_ofPred_eq]
        have hcard :
            ((Finset.univ.filter fun p : Q × Q =>
              p.1.2 = p.2.2 ∧ (p.1.1 = p.2.1 ∨ p.1.1 = xorCell p.2.1 p.2.2)).card : ℝ) =
            2 * (Fintype.card Q : ℝ) := by
          norm_cast
          have hbij :
              (Finset.univ.filter fun p : Q × Q =>
                p.1.2 = p.2.2 ∧ (p.1.1 = p.2.1 ∨ p.1.1 = xorCell p.2.1 p.2.2)).card =
              ∑ q : Q, (Finset.univ.filter fun p₁ : Q =>
                p₁.2 = q.2 ∧ (p₁.1 = q.1 ∨ p₁.1 = xorCell q.1 q.2)).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_nbij (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
            · intro a _ b _ h
              exact Prod.ext (eq_of_heq (Sigma.mk.inj h).2) (congrArg Sigma.fst h)
            · rintro ⟨q, p₁⟩ hp
              simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
                true_and] at hp
              exact ⟨(p₁, q), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩),
                rfl⟩
          rw [hbij]
          have h2 : ∀ q : Q,
              (Finset.univ.filter fun p₁ : Q =>
                p₁.2 = q.2 ∧ (p₁.1 = q.1 ∨ p₁.1 = xorCell q.1 q.2)).card = 2 := by
            intro q
            have hset :
                (Finset.univ.filter fun p₁ : Q =>
                  p₁.2 = q.2 ∧ (p₁.1 = q.1 ∨ p₁.1 = xorCell q.1 q.2)) =
                {(q.1, q.2), (xorCell q.1 q.2, q.2)} := by
              ext ⟨c, φ⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨hφ, hc | hc⟩
                · exact Or.inl (Prod.ext hc hφ)
                · exact Or.inr (Prod.ext hc hφ)
              · rintro (h | h)
                · exact ⟨(Prod.mk.inj h).2, Or.inl (Prod.mk.inj h).1⟩
                · exact ⟨(Prod.mk.inj h).2, Or.inr (Prod.mk.inj h).1⟩
            rw [hset, Finset.card_pair (fun h => (xorCell_ne q.1 q.2).symm (Prod.mk.inj h).1)]
          simp [h2, mul_comm]
        rw [hcard]
        have hQpos : (0 : ℝ) < (Fintype.card Q : ℝ) := by
          exact_mod_cast Fintype.card_pos (α := Q)
        rw [mul_div_mul_right _ _ hQpos.ne']
        simp [Q, Fintype.card_prod, Fintype.card_fin, card_nonzeroFP]
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top μ (E x)), hreal]
    calc μ.toOuterMeasure
          ((fun h => runCuckooFilterFrom h (CuckooFilterWithStash.empty M f b) ops) ⁻¹'
            { tr | Cslib.DataStructure.ApproximateMembership.FalsePositiveAt tr idx u })
        ≤ ∑ x ∈ S, μ.toOuterMeasure (E x) := hunion
      _ = ∑ _x ∈ S, ENNReal.ofReal (2 / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ))) :=
          Finset.sum_congr rfl heach
      _ = (S.card : ℝ≥0∞) *
            ENNReal.ofReal (2 / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((S.card : ℝ) *
            (2 / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((2 * (n : ℝ)) / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ))) := by
          apply ENNReal.ofReal_le_ofReal
          have hSn : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hScard
          have hden : (0 : ℝ) ≤ ((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ) := by positivity
          calc (S.card : ℝ) * (2 / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)))
              = (2 * (S.card : ℝ)) / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by ring
            _ ≤ (2 * (n : ℝ)) / (((M * 2 ^ f : ℕ) : ℝ) * ((2 ^ f - 1 : ℕ) : ℝ)) := by gcongr

/-! ### Unconditional non-degenerate joint-hypothesis witness for Section 5 -/

/-- **Non-degenerate joint-hypothesis witness for Theorem 5.1 (`main.tex:231-237`)**:
for concrete `n = 3`, `M = 2` (`N = 8 = 2 ^ 3`), `f = 2`, `b = 2`, there exist explicit
simplified and original filter state families with both non-empty table cells (using primary and
alternate XOR locations) and non-empty stashes satisfying `RepresentsWithStash` and
`RepresentsOriginal` for every hash function `h`, jointly instantiating
`theorem_false_positive_rate_simplified`, `theorem_false_positive_rate_loadFactor`, and
`theorem_false_positive_rate_original`. -/
theorem witness_stashAndFPR_theorem4 :
    ∃ (stS : (Fin 3 → Fin (2 * 2 ^ 2) × NonzeroFP 2) → CuckooFilterWithStash 2 2 2)
      (h₂ : NonzeroFP 2 → Fin (2 ^ 3))
      (stO : (Fin 3 → Fin (2 ^ 3) × NonzeroFP 2) → OriginalCuckooFilterState 3 2 2),
      (∀ φ, (h₂ φ).val ≠ 0) ∧
      (∀ h, RepresentsWithStash (stS h) Finset.univ (fun i => (h i).1) (fun i => (h i).2) ∧
        (stS h).cells (h 0).1 ≠ 0 ∧ (stS h).stash (subtableOf (h 2).1) ≠ 0) ∧
      (∀ h, RepresentsOriginal h₂ (stO h) Finset.univ (fun i => (h i).1) (fun i => (h i).2) ∧
        (stO h).cells (h 0).1 ≠ 0 ∧ (stO h).stash ≠ 0) := by
  let placeS : (Fin 3 → Fin (2 * 2 ^ 2) × NonzeroFP 2) → Fin 3 → Option (Fin (2 * 2 ^ 2)) :=
    fun h i =>
      if i = 0 then some (h 0).1
      else if i = 1 then some (xorCell (h 1).1 (h 1).2)
      else none
  let stS : (Fin 3 → Fin (2 * 2 ^ 2) × NonzeroFP 2) → CuckooFilterWithStash 2 2 2 := fun h =>
    { cells := fun c => (Finset.univ.filter fun i : Fin 3 => placeS h i = some c).val.map
        (fun i => (h i).2)
      stash := fun s =>
        (Finset.univ.filter fun i : Fin 3 =>
          placeS h i = none ∧ subtableOf (h i).1 = s).val.map
          (fun i => stashEntry (h i).1 (h i).2)
      cell_cap := fun c => by
        rw [Multiset.card_map, Finset.card_val]
        have hsub : (Finset.univ.filter fun i : Fin 3 => placeS h i = some c) ⊆ {0, 1} := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, placeS] at hi
          by_cases h0 : i = 0
          · simp [h0]
          · by_cases h1 : i = 1
            · simp [h1]
            · simp [h0, h1] at hi
        exact (Finset.card_le_card hsub).trans (by decide) }
  let h₂ : NonzeroFP 2 → Fin (2 ^ 3) := fun φ => ⟨φ.val, by have := φ.lt; omega⟩
  let placeO : (Fin 3 → Fin (2 ^ 3) × NonzeroFP 2) → Fin 3 → Option (Fin (2 ^ 3)) :=
    fun h i =>
      if i = 0 then some (h 0).1
      else if i = 1 then some (originalXorCell h₂ (h 1).1 (h 1).2)
      else none
  let stO : (Fin 3 → Fin (2 ^ 3) × NonzeroFP 2) → OriginalCuckooFilterState 3 2 2 := fun h =>
    { cells := fun c => (Finset.univ.filter fun i : Fin 3 => placeO h i = some c).val.map
        (fun i => (h i).2)
      stash := (Finset.univ.filter fun i : Fin 3 => placeO h i = none).val.map
        (fun i => originalStashEntry h₂ (h i).1 (h i).2)
      cell_cap := fun c => by
        rw [Multiset.card_map, Finset.card_val]
        have hsub : (Finset.univ.filter fun i : Fin 3 => placeO h i = some c) ⊆ {0, 1} := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, placeO] at hi
          by_cases h0 : i = 0
          · simp [h0]
          · by_cases h1 : i = 1
            · simp [h1]
            · simp [h0, h1] at hi
        exact (Finset.card_le_card hsub).trans (by decide) }
  refine ⟨stS, h₂, stO, fun φ => φ.pos.ne', fun h => ?_, fun h => ?_⟩
  · refine ⟨⟨placeS h, fun i _ c hc => ?_, fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        simp only [placeS, ↓reduceIte, Option.some.injEq] at hc
        exact Or.inl hc.symm
      · by_cases h1 : i = 1
        · subst h1
          simp only [placeS, h0, ↓reduceIte, Option.some.injEq] at hc
          exact Or.inr hc.symm
        · simp [placeS, h0, h1] at hc
    · intro h0
      have hmem : (h 0).2 ∈ (stS h).cells (h 0).1 :=
        Multiset.mem_map.mpr ⟨(0 : Fin 3), Finset.mem_val.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ (0 : Fin 3), by simp [placeS]⟩), rfl⟩
      rw [h0] at hmem
      exact Multiset.notMem_zero _ hmem
    · intro h0
      have hmem : stashEntry (h 2).1 (h 2).2 ∈ (stS h).stash (subtableOf (h 2).1) :=
        Multiset.mem_map.mpr ⟨(2 : Fin 3), Finset.mem_val.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ (2 : Fin 3), by simp [placeS], rfl⟩), rfl⟩
      rw [h0] at hmem
      exact Multiset.notMem_zero _ hmem
  · refine ⟨⟨placeO h, fun i _ c hc => ?_, fun _ => rfl, rfl⟩, ?_, ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        simp only [placeO, ↓reduceIte, Option.some.injEq] at hc
        exact Or.inl hc.symm
      · by_cases h1 : i = 1
        · subst h1
          simp only [placeO, h0, ↓reduceIte, Option.some.injEq] at hc
          exact Or.inr hc.symm
        · simp [placeO, h0, h1] at hc
    · intro h0
      have hmem : (h 0).2 ∈ (stO h).cells (h 0).1 :=
        Multiset.mem_map.mpr ⟨(0 : Fin 3), Finset.mem_val.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ (0 : Fin 3), by simp [placeO]⟩), rfl⟩
      rw [h0] at hmem
      exact Multiset.notMem_zero _ hmem
    · intro h0
      have hmem : originalStashEntry h₂ (h 2).1 (h 2).2 ∈ (stO h).stash :=
        Multiset.mem_map.mpr ⟨(2 : Fin 3), Finset.mem_val.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ (2 : Fin 3), by simp [placeO]⟩), rfl⟩
      rw [h0] at hmem
      exact Multiset.notMem_zero _ hmem

end Papers.arxiv_1604_06067
