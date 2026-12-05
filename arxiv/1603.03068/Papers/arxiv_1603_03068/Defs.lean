module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-!
# Sum-Avoiding Sets, Basic Bounds, and Subadditivity

This module formalizes the foundational definitions and elementary properties from Section 1 of
Terence Tao and Van Vu, *Sum-avoiding sets in groups* (`arXiv:1603.03068`): sum-avoiding
subsets (`IsSumAvoidingIn`), the sum-avoiding number $\phi(A)$ (`sumAvoidingNumber` and
`finsetSumAvoidingNumber`), monotonicity, Freiman/$AddEquiv$ invariance, subadditivity under
union, and non-increase under subgroup intersection.

## Main declarations

* `Papers.arxiv_1603_03068.IsSumAvoidingIn`: `B` is sum-avoiding in `A`.
* `Papers.arxiv_1603_03068.sumAvoidingNumber`,
  `Papers.arxiv_1603_03068.finsetSumAvoidingNumber`: the sum-avoiding number $\phi(A)$.
* `Papers.arxiv_1603_03068.finsetSumAvoidingNumber_union_le`,
  `Papers.arxiv_1603_03068.sumAvoidingNumber_union_le`: subadditivity of $\phi$ under union.
* `Papers.arxiv_1603_03068.finsetSumAvoidingNumber_le_of_inter_addSubgroup`:
  monotonicity of $\phi$ when intersecting with a subgroup.

## Source correspondence

Section 1 of `taovu2016.tex` (`lines 153–243`):
* `\label{phi-def}` (`lines 156–162`): `IsSumAvoidingIn`, `sumAvoidingNumber`,
  `finsetSumAvoidingNumber`, `finsetSumAvoidingNumber_eq_sumAvoidingNumber`,
  `one_le_finsetSumAvoidingNumber_of_nonempty`, `finsetSumAvoidingNumber_le_card`,
  `finsetSumAvoidingNumber_le_iff`, `exists_isSumAvoidingIn_card_eq`,
  `finsetSumAvoidingNumber_le_of_add_mem`, `finsetSumAvoidingNumber_map_addEquiv`.
* `\label{subadd}` (`lines 204–206`): `finsetSumAvoidingNumber_union_le`,
  `sumAvoidingNumber_union_le`.
* Line `242`: `finsetSumAvoidingNumber_le_of_inter_addSubgroup`.

-/

@[expose] public section

namespace Papers.arxiv_1603_03068

/-! ### Sum-avoiding sets and `φ(A)` -/

section AddCommMonoid

variable {G : Type*} [AddCommMonoid G]

/-- A subset `B` of an additive commutative monoid `G` is *sum-avoiding in* `A` if no two distinct
elements of `B` sum to an element of `A`. -/
def IsSumAvoidingIn (B A : Set G) : Prop :=
  ∀ ⦃b₁⦄, b₁ ∈ B → ∀ ⦃b₂⦄, b₂ ∈ B → b₁ ≠ b₂ → b₁ + b₂ ∉ A

/-- Definitional unfolding of `IsSumAvoidingIn`. -/
theorem isSumAvoidingIn_def (B A : Set G) :
    IsSumAvoidingIn B A =
      (∀ ⦃b₁⦄, b₁ ∈ B → ∀ ⦃b₂⦄, b₂ ∈ B → b₁ ≠ b₂ → b₁ + b₂ ∉ A) :=
  rfl

/-- Logical characterization of `IsSumAvoidingIn`. -/
@[simp, grind =]
theorem isSumAvoidingIn_iff {B A : Set G} :
    IsSumAvoidingIn B A ↔ ∀ ⦃b₁⦄, b₁ ∈ B → ∀ ⦃b₂⦄, b₂ ∈ B → b₁ ≠ b₂ → b₁ + b₂ ∉ A :=
  Iff.rfl

/-- Passing to a smaller subset `B₁ ⊆ B₂` preserves the sum-avoiding property in `A`. -/
theorem IsSumAvoidingIn.mono_left {B₁ B₂ A : Set G} (hB : B₁ ⊆ B₂)
    (h : IsSumAvoidingIn B₂ A) : IsSumAvoidingIn B₁ A :=
  fun _ hb₁ _ hb₂ hne ↦ h (hB hb₁) (hB hb₂) hne

/-- Passing to a smaller ambient set `A₁ ⊆ A₂` preserves the sum-avoiding property. -/
theorem IsSumAvoidingIn.mono_right {B A₁ A₂ : Set G} (hA : A₁ ⊆ A₂)
    (h : IsSumAvoidingIn B A₂) : IsSumAvoidingIn B A₁ :=
  fun _ hb₁ _ hb₂ hne hmem ↦ h hb₁ hb₂ hne (hA hmem)

/-- Simultaneous antitonicity of `IsSumAvoidingIn` in both arguments. -/
theorem IsSumAvoidingIn.mono {B₁ B₂ A₁ A₂ : Set G} (hB : B₁ ⊆ B₂) (hA : A₁ ⊆ A₂)
    (h : IsSumAvoidingIn B₂ A₂) : IsSumAvoidingIn B₁ A₁ :=
  (h.mono_left hB).mono_right hA

/-- `IsSumAvoidingIn · A` is antitone in its first argument. -/
theorem isSumAvoidingIn_antitone_left {A : Set G} :
    Antitone (fun B : Set G ↦ IsSumAvoidingIn B A) :=
  fun _ _ hB h ↦ h.mono_left hB

/-- `IsSumAvoidingIn B ·` is antitone in its second argument. -/
theorem isSumAvoidingIn_antitone_right {B : Set G} :
    Antitone (fun A : Set G ↦ IsSumAvoidingIn B A) :=
  fun _ _ hA h ↦ h.mono_right hA

/-- The empty set is sum-avoiding in any set `A`. -/
theorem isSumAvoidingIn_empty_left (A : Set G) : IsSumAvoidingIn (∅ : Set G) A :=
  fun _ h ↦ False.elim (Set.notMem_empty _ h)

/-- Any subsingleton set is sum-avoiding in any set `A`. -/
theorem subsingleton_isSumAvoidingIn {B A : Set G} (hB : B.Subsingleton) :
    IsSumAvoidingIn B A :=
  fun _ hb₁ _ hb₂ hne ↦ False.elim (hne (hB hb₁ hb₂))

/-- Any singleton set is sum-avoiding in any set `A`. -/
theorem isSumAvoidingIn_singleton_left (b : G) (A : Set G) :
    IsSumAvoidingIn ({b} : Set G) A :=
  subsingleton_isSumAvoidingIn Set.subsingleton_singleton

/-- The sum-avoiding number `φ(A)` of a set `A : Set G`, defined as the supremum of cardinalities
of finite subsets `B ⊆ A` that are sum-avoiding in `A`. -/
noncomputable def sumAvoidingNumber (A : Set G) : ℕ :=
  sSup {n : ℕ | ∃ B : Finset G, (B : Set G) ⊆ A ∧ IsSumAvoidingIn (B : Set G) A ∧ B.card = n}

/-- Definitional unfolding of `sumAvoidingNumber`. -/
theorem sumAvoidingNumber_def (A : Set G) :
    sumAvoidingNumber A =
      sSup {n : ℕ | ∃ B : Finset G,
        (B : Set G) ⊆ A ∧ IsSumAvoidingIn (B : Set G) A ∧ B.card = n} :=
  rfl

/-- The sum-avoiding number `φ(A)` for a finite set `A : Finset G`, computed as the maximum
cardinality over sum-avoiding subsets `B ⊆ A`. -/
noncomputable def finsetSumAvoidingNumber (A : Finset G) : ℕ := by
  classical
  exact (A.powerset.filter fun (B : Finset G) ↦
    IsSumAvoidingIn (B : Set G) (A : Set G)).sup Finset.card

/-- Definitional unfolding of `finsetSumAvoidingNumber`. -/
theorem finsetSumAvoidingNumber_def (A : Finset G) :
    finsetSumAvoidingNumber A = by
      classical
      exact (A.powerset.filter fun (B : Finset G) ↦
        IsSumAvoidingIn (B : Set G) (A : Set G)).sup Finset.card :=
  rfl

private theorem finsetSumAvoidingNumber_bddAbove (A : Finset G) :
    BddAbove
      {n : ℕ | ∃ B : Finset G,
        (B : Set G) ⊆ (A : Set G) ∧ IsSumAvoidingIn (B : Set G) (A : Set G) ∧ B.card = n} :=
  ⟨A.card, by rintro n ⟨B, hBA, _, rfl⟩; exact Finset.card_le_card (Finset.coe_subset.mp hBA)⟩

/-- On finite sets, `finsetSumAvoidingNumber A` agrees with `sumAvoidingNumber (A : Set G)`. -/
theorem finsetSumAvoidingNumber_eq_sumAvoidingNumber (A : Finset G) :
    finsetSumAvoidingNumber A = sumAvoidingNumber (A : Set G) := by
  classical
  rw [finsetSumAvoidingNumber_def, sumAvoidingNumber_def]
  apply le_antisymm
  · refine Finset.sup_le fun B hB ↦ ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hB
    exact le_csSup (finsetSumAvoidingNumber_bddAbove A)
      ⟨B, Finset.coe_subset.mpr hB.1, hB.2, rfl⟩
  · refine csSup_le ⟨0, ∅, by simp, ?_, rfl⟩ ?_
    · rw [Finset.coe_empty]; exact isSumAvoidingIn_empty_left _
    · rintro n ⟨B, hBA, hsum, rfl⟩
      refine Finset.le_sup (f := Finset.card) ?_
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.coe_subset.mp hBA, hsum⟩

/-- Every sum-avoiding subset `B ⊆ A` has cardinality at most `finsetSumAvoidingNumber A`. -/
theorem card_le_finsetSumAvoidingNumber {A B : Finset G} (hBA : B ⊆ A)
    (hB : IsSumAvoidingIn (B : Set G) (A : Set G)) :
    B.card ≤ finsetSumAvoidingNumber A := by
  classical
  rw [finsetSumAvoidingNumber_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBA, hB⟩)

/-- Every finite set `A` admits a sum-avoiding subset attaining `finsetSumAvoidingNumber A`. -/
theorem exists_isSumAvoidingIn_card_eq (A : Finset G) :
    ∃ B ⊆ A, IsSumAvoidingIn (B : Set G) (A : Set G) ∧ B.card = finsetSumAvoidingNumber A := by
  classical
  let S : Finset (Finset G) :=
    A.powerset.filter fun (B : Finset G) ↦ IsSumAvoidingIn (B : Set G) (A : Set G)
  obtain ⟨B, hBS, hmax⟩ := Finset.exists_mem_eq_sup S ⟨∅, by simp [S]⟩ Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hBS
  refine ⟨B, hBS.1, hBS.2, ?_⟩
  rw [finsetSumAvoidingNumber_def]
  exact hmax.symm

/-- `sumAvoidingNumber ∅ = 0`. -/
@[simp]
theorem sumAvoidingNumber_empty : sumAvoidingNumber (∅ : Set G) = 0 := by
  rw [sumAvoidingNumber_def]
  refine le_antisymm (csSup_le ⟨0, ∅, by simp, ?_, rfl⟩ ?_) (Nat.zero_le _)
  · rw [Finset.coe_empty]; exact isSumAvoidingIn_empty_left _
  · rintro n ⟨B, hB, _, rfl⟩
    simp [Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hB)]

/-- `finsetSumAvoidingNumber ∅ = 0`. -/
@[simp]
theorem finsetSumAvoidingNumber_empty : finsetSumAvoidingNumber (∅ : Finset G) = 0 := by
  rw [finsetSumAvoidingNumber_eq_sumAvoidingNumber, Finset.coe_empty, sumAvoidingNumber_empty]

/-- For any nonempty finite set `A`, `1 ≤ finsetSumAvoidingNumber A`. -/
theorem one_le_finsetSumAvoidingNumber_of_nonempty {A : Finset G} (hA : A.Nonempty) :
    1 ≤ finsetSumAvoidingNumber A := by
  obtain ⟨a, ha⟩ := hA
  have hsum : IsSumAvoidingIn (({a} : Finset G) : Set G) (A : Set G) := by
    rw [Finset.coe_singleton]; exact isSumAvoidingIn_singleton_left a _
  simpa using card_le_finsetSumAvoidingNumber (Finset.singleton_subset_iff.mpr ha) hsum

/-- `finsetSumAvoidingNumber A ≤ A.card`. -/
theorem finsetSumAvoidingNumber_le_card (A : Finset G) :
    finsetSumAvoidingNumber A ≤ A.card := by
  obtain ⟨B, hBA, _, hcard⟩ := exists_isSumAvoidingIn_card_eq A
  rw [← hcard]; exact Finset.card_le_card hBA

/-- For a singleton `{a}`, `finsetSumAvoidingNumber {a} = 1`. -/
@[simp]
theorem finsetSumAvoidingNumber_singleton (a : G) :
    finsetSumAvoidingNumber ({a} : Finset G) = 1 :=
  le_antisymm (by simpa using finsetSumAvoidingNumber_le_card ({a} : Finset G))
    (one_le_finsetSumAvoidingNumber_of_nonempty (Finset.singleton_nonempty a))

/-- For a singleton `{a} : Set G`, `sumAvoidingNumber {a} = 1`. -/
@[simp]
theorem sumAvoidingNumber_singleton (a : G) :
    sumAvoidingNumber ({a} : Set G) = 1 := by
  rw [← Finset.coe_singleton, ← finsetSumAvoidingNumber_eq_sumAvoidingNumber,
    finsetSumAvoidingNumber_singleton]

/-- Characterization of `finsetSumAvoidingNumber A ≤ k`: every `(k + 1)`-element subset of `A`
contains two distinct elements whose sum lies in `A`. -/
theorem finsetSumAvoidingNumber_le_iff {A : Finset G} {k : ℕ} :
    finsetSumAvoidingNumber A ≤ k ↔
      ∀ B ⊆ A, B.card = k + 1 → ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ b₁ + b₂ ∈ A := by
  constructor
  · intro hle B hBA hcard
    by_contra hnone
    push Not at hnone
    have hle' := card_le_finsetSumAvoidingNumber hBA
      (fun b₁ hb₁ b₂ hb₂ hne ↦ hnone b₁ hb₁ b₂ hb₂ hne)
    omega
  · intro hall
    obtain ⟨B, hBA, hsum, hcard⟩ := exists_isSumAvoidingIn_card_eq A
    by_contra hlt
    obtain ⟨B', hB'B, hB'card⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ B.card)
    obtain ⟨b₁, hb₁, b₂, hb₂, hne, hmem⟩ := hall B' (hB'B.trans hBA) hB'card
    exact hsum (hB'B hb₁) (hB'B hb₂) hne hmem

/-- Monotonicity of `finsetSumAvoidingNumber` onto any subset `A' ⊆ A` closed under sums in `A`. -/
theorem finsetSumAvoidingNumber_le_of_add_mem {A' A : Finset G} (hsub : A' ⊆ A)
    (hclosed : ∀ x ∈ A', ∀ y ∈ A', x + y ∈ A → x + y ∈ A') :
    finsetSumAvoidingNumber A' ≤ finsetSumAvoidingNumber A := by
  obtain ⟨B, hBA', hsum, hcard⟩ := exists_isSumAvoidingIn_card_eq A'
  rw [← hcard]
  exact card_le_finsetSumAvoidingNumber (hBA'.trans hsub)
    (fun b₁ hb₁ b₂ hb₂ hne hmemA ↦ hsum hb₁ hb₂ hne (hclosed b₁ (hBA' hb₁) b₂ (hBA' hb₂) hmemA))

/-- Transport of `finsetSumAvoidingNumber` along an additive equivalence. -/
theorem finsetSumAvoidingNumber_map_addEquiv {H : Type*} [AddCommMonoid H]
    (e : G ≃+ H) (A : Finset G) :
    finsetSumAvoidingNumber (A.map e.toEquiv.toEmbedding) = finsetSumAvoidingNumber A := by
  apply le_antisymm
  · obtain ⟨B, hBA, hsum, hcard⟩ := exists_isSumAvoidingIn_card_eq (A.map e.toEquiv.toEmbedding)
    rw [← hcard]
    let B' : Finset G := B.map e.symm.toEquiv.toEmbedding
    have hB'card : B'.card = B.card := Finset.card_map _
    have hB'sub : B' ⊆ A := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_map.mp (hBA hy) with ⟨a, ha, hae⟩
      simpa [← hae] using ha
    have hB'sum : IsSumAvoidingIn (B' : Set G) (A : Set G) := by
      intro b₁ hb₁ b₂ hb₂ hne hmem
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb₁) with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb₂) with ⟨y₂, hy₂, rfl⟩
      have hyne : y₁ ≠ y₂ := fun h ↦ hne (congrArg e.symm h)
      have hmem' : y₁ + y₂ ∈ (A.map e.toEquiv.toEmbedding : Set H) := by
        rw [Finset.mem_coe, Finset.mem_map]
        refine ⟨e.symm y₁ + e.symm y₂, Finset.mem_coe.mp hmem, ?_⟩
        simp
      exact hsum (Finset.mem_coe.mpr hy₁) (Finset.mem_coe.mpr hy₂) hyne hmem'
    rw [← hB'card]
    exact card_le_finsetSumAvoidingNumber hB'sub hB'sum
  · obtain ⟨B, hBA, hsum, hcard⟩ := exists_isSumAvoidingIn_card_eq A
    rw [← hcard]
    let B' : Finset H := B.map e.toEquiv.toEmbedding
    have hB'card : B'.card = B.card := Finset.card_map _
    have hB'sub : B' ⊆ A.map e.toEquiv.toEmbedding :=
      Finset.map_subset_map.mpr hBA
    have hB'sum : IsSumAvoidingIn (B' : Set H) (A.map e.toEquiv.toEmbedding : Set H) := by
      intro y₁ hy₁ y₂ hy₂ hne hmem
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy₁) with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy₂) with ⟨b₂, hb₂, rfl⟩
      have hbne : b₁ ≠ b₂ := fun h ↦ hne (congrArg e h)
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hmem) with ⟨a, ha, hae⟩
      have hsum_eq : b₁ + b₂ = a := e.injective (by simpa using hae.symm)
      exact hsum (Finset.mem_coe.mpr hb₁) (Finset.mem_coe.mpr hb₂) hbne (hsum_eq ▸ ha)
    rw [← hB'card]
    exact card_le_finsetSumAvoidingNumber hB'sub hB'sum

/-! ### Subadditivity under union -/

/-- Subadditivity of `finsetSumAvoidingNumber` under union. -/
theorem finsetSumAvoidingNumber_union_le [DecidableEq G] (A B : Finset G) :
    finsetSumAvoidingNumber (A ∪ B) ≤ finsetSumAvoidingNumber A + finsetSumAvoidingNumber B := by
  obtain ⟨C, hCAB, hsum, hcard⟩ := exists_isSumAvoidingIn_card_eq (A ∪ B)
  have hleA := card_le_finsetSumAvoidingNumber Finset.inter_subset_right
    (hsum.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
      (Finset.coe_subset.mpr Finset.subset_union_left))
  have hleB := card_le_finsetSumAvoidingNumber Finset.inter_subset_right
    (hsum.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
      (Finset.coe_subset.mpr Finset.subset_union_right))
  have hcov : C ⊆ (C ∩ A) ∪ (C ∩ B) := fun x hx ↦
    (Finset.mem_union.mp (hCAB hx)).elim
      (fun hxA ↦ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxA⟩))
      (fun hxB ↦ Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxB⟩))
  have hcard_le := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  omega

/-- Subadditivity of `sumAvoidingNumber` under union of finite sets. -/
theorem sumAvoidingNumber_union_le {A B : Set G} (hA : A.Finite) (hB : B.Finite) :
    sumAvoidingNumber (A ∪ B) ≤ sumAvoidingNumber A + sumAvoidingNumber B := by
  classical
  have hAB : ((hA.toFinset ∪ hB.toFinset : Finset G) : Set G) = A ∪ B := by ext x; simp
  have hle := finsetSumAvoidingNumber_union_le hA.toFinset hB.toFinset
  rw [finsetSumAvoidingNumber_eq_sumAvoidingNumber, hAB,
    finsetSumAvoidingNumber_eq_sumAvoidingNumber, hA.coe_toFinset,
    finsetSumAvoidingNumber_eq_sumAvoidingNumber, hB.coe_toFinset] at hle
  exact hle

end AddCommMonoid

section AddCommGroup

variable {G : Type*} [AddCommGroup G]

/-- Intersection of a finite set `A` with an `AddSubgroup G` does not increase
`finsetSumAvoidingNumber`. -/
theorem finsetSumAvoidingNumber_le_of_inter_addSubgroup {A' A : Finset G} (H : AddSubgroup G)
    (hA' : (A' : Set G) = (A : Set G) ∩ (H : Set G)) :
    finsetSumAvoidingNumber A' ≤ finsetSumAvoidingNumber A := by
  refine finsetSumAvoidingNumber_le_of_add_mem
    (by rw [← Finset.coe_subset, hA']; exact Set.inter_subset_left) ?_
  intro x hx y hy hmemA
  have hx' : x ∈ (A' : Set G) := hx
  have hy' : y ∈ (A' : Set G) := hy
  rw [hA'] at hx' hy'
  have hxy : x + y ∈ (A : Set G) ∩ (H : Set G) := ⟨hmemA, H.add_mem hx'.2 hy'.2⟩
  simpa [← hA'] using hxy

end AddCommGroup

end Papers.arxiv_1603_03068
