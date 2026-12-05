module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_1603_03068.WanderingAvoidance

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subspaces, Periodicity, Cores, and Involved Subspaces

This module formalizes Definition 3.2 and Example 3.3 from Section 3 of Terence Tao and Van Vu,
*Sum-avoiding sets in groups* (`arXiv:1603.03068`): finite intersections `H_I = ⋂_{i ∈ I} H_i`
of internal finite subgroups, formal subspaces `(x + H_I, I)` with their codimension, hyperplane,
capture, periodicity, and aperiodicity predicates, together with cores, `C`-residual sets,
`C`-involved subspaces, core combination, periodic-subspace absorption, Example 3.3, and the
counterexample documenting the swapped periodicity/aperiodicity wording in the fourth sentence of
Definition 3.2.

## Main declarations

* `Papers.arxiv_1603_03068.interSubgroup`: finite subgroup intersection `H_I = ⋂_{i ∈ I} H_i`.
* `Papers.arxiv_1603_03068.Subspace`: formal subspace pair `(base, indices)` representing
  `(x + H_I, I)` (following Footnote 3 of `taovu2016.tex:578`), together with `Subspace.codim`,
  `Subspace.IsHyperplane`, `Subspace.Mem`, `Subspace.toUltraFinset`, `Subspace.SameCoset`,
  `Subspace.Captures`, `Subspace.IsPeriodic`, and `Subspace.IsAperiodic`.
* `Papers.arxiv_1603_03068.Subspace.isAperiodic_of_codim_eq_zero`,
  `Papers.arxiv_1603_03068.Subspace.hasWanderingProperty_of_isAperiodic`: vacuous aperiodicity of
  codimension-`0` subspaces and the wandering property of aperiodic positive-codimension subspaces.
* `Papers.arxiv_1603_03068.IsCoreTuple`, `Papers.arxiv_1603_03068.coreUnion`,
  `Papers.arxiv_1603_03068.IsCore`, `Papers.arxiv_1603_03068.IsCoreResidual`,
  `Papers.arxiv_1603_03068.IsInvolved`: cores, `C`-residual sets, and `C`-involved subspaces.
* `Papers.arxiv_1603_03068.example_3_3_involved_and_absorbed`: Example 3.3 (`lines 583–584`).
* `Papers.arxiv_1603_03068.errata_subspace_def_swapped_labels`: genuine-carrier counterexample
  for the swapped wording in the fourth sentence of `taovu2016.tex:578`.

## Source correspondence

Section 3 of `taovu2016.tex` (`lines 578–584`, `627–629`):
* Definition 3.2 (`lines 578–581`): `interSubgroup`, `Subspace`, `Subspace.codim`,
  `Subspace.IsHyperplane`, `Subspace.Mem`, `Subspace.Captures`, `Subspace.IsPeriodic`,
  `Subspace.IsAperiodic`, `Subspace.isPeriodic_iff_exists_occupies_iterSumset`,
  `Subspace.isAperiodic_of_codim_eq_zero`, `Subspace.hasWanderingProperty_of_isAperiodic`,
  `IsCoreTuple`, `coreUnion`, `IsCore`, `IsCoreResidual`, `IsInvolved`.
* Example 3.3 (`lines 583–584`): `adjoinBoundedTorsion_singleton_two_nsmul_eq`,
  `example_3_3_involved_and_absorbed`.
* Core combination and periodic hyperplane absorption (`lines 627–629`):
  `exists_sup_coreTuple`, `exists_sup_core`, `exists_coreTuple_absorbing_periodic`.

## Formalization notes

In the fourth sentence of Definition 3.2 (`taovu2016.tex:578`), the terms *aperiodic* and *periodic*
are transposed and `H_1, ..., H_{m+1}` is written in place of `H_i` for `i ∈ I`. Both assertions in
the immediately following sentence ("`G = H_∅` is aperiodic for vacuous reasons, and any aperiodic
subspace of codimension at least one has the wandering property") and Proposition 3.4 (`lines
592–629`) use `IsPeriodic` for `∃ i ∈ I, ∃ n ≥ 1, n • x ∈ H_i` (equivalently, `(H_i)` occupies
`n(x + H_I)` for some `i ∈ I` and `n ≥ 1`) and `IsAperiodic` for its negation; see
`errata_subspace_def_swapped_labels`.
-/

public section

namespace Papers.arxiv_1603_03068

open Filter
open scoped Pointwise

universe u

/-! ### Subgroup Intersections and Coset Intersections -/

section SubgroupIntersections

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

/-- `SemilatticeInf` structure on `UltraAddSubgroup α G` induced by subgroup intersection. -/
noncomputable instance UltraAddSubgroup.instSemilatticeInf :
    SemilatticeInf (UltraAddSubgroup α G) where
  inf := (· ⊓ ·)
  inf_le_left := UltraAddSubgroup.inf_le_left
  inf_le_right := UltraAddSubgroup.inf_le_right
  le_inf H₁ H₂ H₃ h₁ h₂ := by
    change H₁.toUltraFinset ≤ (H₂ ⊓ H₃).toUltraFinset
    rw [UltraAddSubgroup.toUltraFinset_inf, ← UltraFinset.inf_eq_inter]
    exact le_inf h₁ h₂

@[simp]
theorem UltraAddSubgroup.mem_inf_iff {K₁ K₂ : UltraAddSubgroup α G} {x : UltraAddGroup α G} :
    x ∈ K₁ ⊓ K₂ ↔ x ∈ K₁ ∧ x ∈ K₂ := by
  rw [← UltraAddSubgroup.mem_toUltraFinset, UltraAddSubgroup.toUltraFinset_inf,
    UltraFinset.mem_inter, UltraAddSubgroup.mem_toUltraFinset, UltraAddSubgroup.mem_toUltraFinset]

/-- The intersection of two cosets `x₁ + K₁` and `x₂ + K₂` is either empty or a single coset
`w + (K₁ ⊓ K₂)` of the intersection subgroup. -/
theorem coset_inter_coset_eq_empty_or_coset_inf (x₁ x₂ : UltraAddGroup α G)
    (K₁ K₂ : UltraAddSubgroup α G) :
    UltraAddSubgroup.coset x₁ K₁ ∩ UltraAddSubgroup.coset x₂ K₂ = ∅ ∨
      ∃ w ∈ UltraAddSubgroup.coset x₁ K₁ ∩ UltraAddSubgroup.coset x₂ K₂,
        UltraAddSubgroup.coset x₁ K₁ ∩ UltraAddSubgroup.coset x₂ K₂ =
          UltraAddSubgroup.coset w (K₁ ⊓ K₂) := by
  by_cases hne : UltraAddSubgroup.coset x₁ K₁ ∩ UltraAddSubgroup.coset x₂ K₂ = ∅
  · exact Or.inl hne
  · obtain ⟨w, hw⟩ := UltraFinset.ne_empty_iff_nonempty.mp hne
    refine Or.inr ⟨w, hw, ?_⟩
    rw [UltraFinset.mem_inter, UltraAddSubgroup.mem_coset_iff,
      UltraAddSubgroup.mem_coset_iff] at hw
    ext z
    rw [UltraFinset.mem_inter, UltraAddSubgroup.mem_coset_iff, UltraAddSubgroup.mem_coset_iff,
      UltraAddSubgroup.mem_coset_iff, UltraAddSubgroup.mem_inf_iff]
    constructor
    · rintro ⟨hz₁, hz₂⟩
      have h₁ : z - w = (z - x₁) - (w - x₁) := by abel
      have h₂ : z - w = (z - x₂) - (w - x₂) := by abel
      exact ⟨h₁ ▸ sub_mem hz₁ hw.1, h₂ ▸ sub_mem hz₂ hw.2⟩
    · rintro ⟨hzw₁, hzw₂⟩
      have h₁ : z - x₁ = (z - w) + (w - x₁) := by abel
      have h₂ : z - x₂ = (z - w) + (w - x₂) := by abel
      exact ⟨h₁ ▸ add_mem hzw₁ hw.1, h₂ ▸ add_mem hzw₂ hw.2⟩

/-- Finite intersection `H_I := ⋂_{i ∈ I} H_i` of a nonempty family of subgroups indexed by
`I ⊆ Fin (m + 1)`. -/
noncomputable def interSubgroup {m : ℕ} (H : Fin (m + 1) → UltraAddSubgroup α G)
    (I : Finset (Fin (m + 1))) (hI : I.Nonempty) : UltraAddSubgroup α G :=
  I.inf' hI H

/-- Definitional unfolding of `interSubgroup`. -/
theorem interSubgroup_def {m : ℕ} (H : Fin (m + 1) → UltraAddSubgroup α G)
    (I : Finset (Fin (m + 1))) (hI : I.Nonempty) :
    interSubgroup H I hI = I.inf' hI H := by
  rfl

@[simp]
theorem mem_interSubgroup_iff {m : ℕ} {H : Fin (m + 1) → UltraAddSubgroup α G}
    {I : Finset (Fin (m + 1))} (hI : I.Nonempty) {x : UltraAddGroup α G} :
    x ∈ interSubgroup H I hI ↔ ∀ i ∈ I, x ∈ H i := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp [interSubgroup]
  | cons a s ha hs ih =>
    rw [interSubgroup, Finset.inf'_cons hs]
    have hinf : x ∈ H a ⊓ s.inf' hs H ↔ x ∈ H a ∧ x ∈ interSubgroup H s hs :=
      UltraAddSubgroup.mem_inf_iff
    refine hinf.trans ?_
    rw [ih]
    simp

@[simp]
theorem interSubgroup_singleton {m : ℕ} (H : Fin (m + 1) → UltraAddSubgroup α G)
    (i : Fin (m + 1)) :
    interSubgroup H {i} (Finset.singleton_nonempty i) = H i := by
  ext x
  simp

theorem interSubgroup_le {m : ℕ} {H : Fin (m + 1) → UltraAddSubgroup α G}
    {I : Finset (Fin (m + 1))} (hI : I.Nonempty) {i : Fin (m + 1)} (hi : i ∈ I) :
    interSubgroup H I hI ≤ H i :=
  Finset.inf'_le H hi

theorem interSubgroup_anti {m : ℕ} (H : Fin (m + 1) → UltraAddSubgroup α G)
    {I₁ I₂ : Finset (Fin (m + 1))} (hI₁ : I₁.Nonempty) (hI₂ : I₂.Nonempty) (hsub : I₁ ⊆ I₂) :
    interSubgroup H I₂ hI₂ ≤ interSubgroup H I₁ hI₁ := by
  rw [UltraAddSubgroup.le_iff_subset]
  intro x hx
  rw [mem_interSubgroup_iff] at hx ⊢
  exact fun i hi ↦ hx i (hsub hi)

theorem interSubgroup_insert {m : ℕ} (H : Fin (m + 1) → UltraAddSubgroup α G)
    (j : Fin (m + 1)) {I : Finset (Fin (m + 1))} (hI : I.Nonempty) :
    interSubgroup H (insert j I) (Finset.insert_nonempty j I) = H j ⊓ interSubgroup H I hI := by
  ext x
  rw [mem_interSubgroup_iff, UltraAddSubgroup.mem_inf_iff, mem_interSubgroup_iff]
  simp

end SubgroupIntersections

/-! ### Formal Subspaces, Capture, Periodicity, and Aperiodicity -/

/-- A formal *subspace* `(x + H_I, I)` relative to a family of `m + 1` subgroups in
`UltraAddGroup α G`, represented by a base point `base` and an index set
`indices ⊆ Fin (m + 1)` (following Footnote 3 of `taovu2016.tex:578`). -/
@[ext]
structure Subspace (m : ℕ) (α : Ultrafilter ℕ) (G : ℕ → Type u) where
  /-- Chosen coset representative `x` of `x + H_I`. -/
  base : UltraAddGroup α G
  /-- Defining index subset `I ⊆ Fin (m + 1)`. -/
  indices : Finset (Fin (m + 1))

namespace Subspace

section Codim

variable {m : ℕ} {α : Ultrafilter ℕ} {G : ℕ → Type u}

/-- Codimension `|I|` of a subspace `(x + H_I, I)`. -/
def codim (S : Subspace m α G) : ℕ :=
  S.indices.card

/-- Definitional unfolding of `Subspace.codim`. -/
theorem codim_def (S : Subspace m α G) : S.codim = S.indices.card := by
  rfl

/-- Every subspace with `m + 1` defining subgroups has codimension at most `m + 1`. -/
theorem codim_le (S : Subspace m α G) : S.codim ≤ m + 1 := by
  calc S.indices.card ≤ (Finset.univ : Finset (Fin (m + 1))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = m + 1 := by simp

/-- No subspace of codimension strictly greater than `m + 1` exists. -/
theorem not_exists_of_codim_gt {d : ℕ} (hd : m + 1 < d) :
    ¬ ∃ S : Subspace m α G, S.codim = d := by
  rintro ⟨S, rfl⟩
  exact (not_lt_of_ge S.codim_le) hd

@[simp]
theorem codim_eq_zero_iff {S : Subspace m α G} : S.codim = 0 ↔ S.indices = ∅ :=
  Finset.card_eq_zero

theorem codim_pos_iff_nonempty {S : Subspace m α G} : 0 < S.codim ↔ S.indices.Nonempty :=
  Finset.card_pos

/-- A *hyperplane* is a subspace of codimension `1`. -/
def IsHyperplane (S : Subspace m α G) : Prop :=
  S.codim = 1

/-- Definitional unfolding of `Subspace.IsHyperplane`. -/
theorem isHyperplane_def (S : Subspace m α G) : S.IsHyperplane = (S.codim = 1) := by
  rfl

theorem isHyperplane_iff {S : Subspace m α G} :
    S.IsHyperplane ↔ ∃ i : Fin (m + 1), S.indices = {i} :=
  Finset.card_eq_one

end Codim

section Basic

variable {m : ℕ} {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

/-- Membership `z ∈ x + H_I` in a subspace `S = (x, I)`, with the convention `H_∅ = G` handled
uniformly via `∀ i ∈ I, z - x ∈ H_i`. -/
def Mem (H : Fin (m + 1) → UltraAddSubgroup α G) (z : UltraAddGroup α G)
    (S : Subspace m α G) : Prop :=
  ∀ i ∈ S.indices, z - S.base ∈ H i

/-- Definitional unfolding of `Subspace.Mem`. -/
theorem mem_def (H : Fin (m + 1) → UltraAddSubgroup α G) (z : UltraAddGroup α G)
    (S : Subspace m α G) :
    S.Mem H z = (∀ i ∈ S.indices, z - S.base ∈ H i) := by
  rfl

@[simp]
theorem mem_iff (H : Fin (m + 1) → UltraAddSubgroup α G) (z : UltraAddGroup α G)
    (S : Subspace m α G) :
    S.Mem H z ↔ ∀ i ∈ S.indices, z - S.base ∈ H i := by
  rfl

theorem base_mem (H : Fin (m + 1) → UltraAddSubgroup α G) (S : Subspace m α G) :
    S.Mem H S.base := by
  intro i _
  simp

/-- When `S.indices = ∅`, `S.Mem H z` holds for every `z ∈ UltraAddGroup α G` (`H_∅ = G`). -/
theorem mem_iff_true_of_indices_empty (H : Fin (m + 1) → UltraAddSubgroup α G)
    {S : Subspace m α G} (hI : S.indices = ∅) (z : UltraAddGroup α G) :
    S.Mem H z ↔ True := by
  simp [Mem, hI]

/-- Underlying internal finite coset `x + H_I` of a positive-codimension subspace `S`. -/
noncomputable def toUltraFinset (H : Fin (m + 1) → UltraAddSubgroup α G)
    (S : Subspace m α G) (hI : S.indices.Nonempty) : UltraFinset α G :=
  UltraAddSubgroup.coset S.base (interSubgroup H S.indices hI)

/-- Definitional unfolding of `Subspace.toUltraFinset`. -/
theorem toUltraFinset_def (H : Fin (m + 1) → UltraAddSubgroup α G)
    (S : Subspace m α G) (hI : S.indices.Nonempty) :
    S.toUltraFinset H hI = UltraAddSubgroup.coset S.base (interSubgroup H S.indices hI) := by
  rfl

/-- For `hI : S.indices.Nonempty`, `S.Mem H z` coincides with membership in the internal finite
coset `S.toUltraFinset H hI`. -/
theorem mem_iff_mem_toUltraFinset (H : Fin (m + 1) → UltraAddSubgroup α G)
    (S : Subspace m α G) (hI : S.indices.Nonempty) (z : UltraAddGroup α G) :
    S.Mem H z ↔ z ∈ S.toUltraFinset H hI := by
  rw [toUltraFinset, UltraAddSubgroup.mem_coset_iff, mem_interSubgroup_iff, mem_iff]

@[simp]
theorem toUltraFinset_singleton (H : Fin (m + 1) → UltraAddSubgroup α G)
    (x : UltraAddGroup α G) (i : Fin (m + 1)) :
    (Subspace.mk x {i}).toUltraFinset H (Finset.singleton_nonempty i) =
      UltraAddSubgroup.coset x (H i) := by
  simp [toUltraFinset]

/-- Equivalence of subspace representations `(x₁ + H_{I₁}, I₁) = (x₂ + H_{I₂}, I₂)`. -/
def SameCoset (H : Fin (m + 1) → UltraAddSubgroup α G) (S₁ S₂ : Subspace m α G) : Prop :=
  S₁.indices = S₂.indices ∧ ∀ i ∈ S₁.indices, S₁.base - S₂.base ∈ H i

/-- Definitional unfolding of `Subspace.SameCoset`. -/
theorem sameCoset_def (H : Fin (m + 1) → UltraAddSubgroup α G) (S₁ S₂ : Subspace m α G) :
    S₁.SameCoset H S₂ =
      (S₁.indices = S₂.indices ∧ ∀ i ∈ S₁.indices, S₁.base - S₂.base ∈ H i) := by
  rfl

theorem SameCoset.refl (H : Fin (m + 1) → UltraAddSubgroup α G) (S : Subspace m α G) :
    S.SameCoset H S :=
  ⟨rfl, fun _ _ ↦ by simp⟩

theorem SameCoset.symm {H : Fin (m + 1) → UltraAddSubgroup α G} {S₁ S₂ : Subspace m α G}
    (h : S₁.SameCoset H S₂) : S₂.SameCoset H S₁ := by
  refine ⟨h.1.symm, fun i hi ↦ ?_⟩
  rw [← h.1] at hi
  simpa using neg_mem (h.2 i hi)

theorem SameCoset.trans {H : Fin (m + 1) → UltraAddSubgroup α G} {S₁ S₂ S₃ : Subspace m α G}
    (h₁₂ : S₁.SameCoset H S₂) (h₂₃ : S₂.SameCoset H S₃) : S₁.SameCoset H S₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, fun i hi ↦ ?_⟩
  have hsub : S₁.base - S₃.base = (S₁.base - S₂.base) + (S₂.base - S₃.base) := by abel
  rw [hsub]
  exact add_mem (h₁₂.2 i hi) (h₂₃.2 i (h₁₂.1 ▸ hi))

/-- `S_big` (`y + H_J`) *captures* `S_small` (`x + H_I`) if `J ⊆ I` and `x + H_I ⊆ y + H_J`. -/
def Captures (H : Fin (m + 1) → UltraAddSubgroup α G) (S_big S_small : Subspace m α G) : Prop :=
  S_big.indices ⊆ S_small.indices ∧ ∀ j ∈ S_big.indices, S_small.base - S_big.base ∈ H j

/-- Definitional unfolding of `Subspace.Captures`. -/
theorem captures_def (H : Fin (m + 1) → UltraAddSubgroup α G) (S_big S_small : Subspace m α G) :
    S_big.Captures H S_small =
      (S_big.indices ⊆ S_small.indices ∧
        ∀ j ∈ S_big.indices, S_small.base - S_big.base ∈ H j) := by
  rfl

/-- `S_big` captures `S_small` if and only if `{z | S_small.Mem H z} ⊆ {z | S_big.Mem H z}` and
`S_big.indices ⊆ S_small.indices`. -/
theorem captures_iff_subset_and_indices (H : Fin (m + 1) → UltraAddSubgroup α G)
    (S_big S_small : Subspace m α G) :
    S_big.Captures H S_small ↔
      {z | S_small.Mem H z} ⊆ {z | S_big.Mem H z} ∧ S_big.indices ⊆ S_small.indices := by
  constructor
  · rintro ⟨hsub, hbase⟩
    refine ⟨fun z hz j hj ↦ ?_, hsub⟩
    have hdiff : z - S_big.base = (z - S_small.base) + (S_small.base - S_big.base) := by abel
    rw [hdiff]
    exact add_mem (hz j (hsub hj)) (hbase j hj)
  · rintro ⟨hset, hsub⟩
    exact ⟨hsub, hset (base_mem H S_small)⟩

theorem Captures.refl (H : Fin (m + 1) → UltraAddSubgroup α G) (S : Subspace m α G) :
    S.Captures H S :=
  ⟨Finset.Subset.rfl, fun _ _ ↦ by simp⟩

theorem Captures.trans {H : Fin (m + 1) → UltraAddSubgroup α G} {S₁ S₂ S₃ : Subspace m α G}
    (h₁₂ : S₁.Captures H S₂) (h₂₃ : S₂.Captures H S₃) : S₁.Captures H S₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, fun j hj ↦ ?_⟩
  have hsub : S₃.base - S₁.base = (S₃.base - S₂.base) + (S₂.base - S₁.base) := by abel
  rw [hsub]
  exact add_mem (h₂₃.2 j (h₁₂.1 hj)) (h₁₂.2 j hj)

/-- Any codimension-`0` subspace `(y, ∅)` (`G = H_∅`) captures every subspace. -/
theorem captures_of_indices_empty (H : Fin (m + 1) → UltraAddSubgroup α G)
    {S₀ : Subspace m α G} (hJ : S₀.indices = ∅) (S : Subspace m α G) :
    S₀.Captures H S := by
  simp [Captures, hJ]

/-- Inclusion of internal finite cosets induced by `Captures` on nonempty index sets. -/
theorem toUltraFinset_le_of_captures {H : Fin (m + 1) → UltraAddSubgroup α G}
    {S_big S_small : Subspace m α G} (hcap : S_big.Captures H S_small)
    (hbig : S_big.indices.Nonempty) (hsmall : S_small.indices.Nonempty) :
    S_small.toUltraFinset H hsmall ≤ S_big.toUltraFinset H hbig := by
  rw [UltraFinset.le_iff_subset]
  intro z hz
  rw [← mem_iff_mem_toUltraFinset] at hz ⊢
  exact ((captures_iff_subset_and_indices H S_big S_small).mp hcap).1 hz

/-- If `S_big` captures `S_small` and `S_big.codim = S_small.codim`, then `S_big` and `S_small`
represent the same coset pair. -/
theorem sameCoset_of_captures_of_codim_eq {H : Fin (m + 1) → UltraAddSubgroup α G}
    {S_big S_small : Subspace m α G} (hcap : S_big.Captures H S_small)
    (hcodim : S_big.codim = S_small.codim) :
    S_big.SameCoset H S_small := by
  have heq : S_big.indices = S_small.indices :=
    Finset.eq_of_subset_of_card_le hcap.1 hcodim.symm.le
  exact ⟨heq, fun j hj ↦ by simpa using neg_mem (hcap.2 j hj)⟩

/-- A subspace `(x, I)` is *periodic* if `n • x ∈ H_i` for some `i ∈ I` and standard `n ≥ 1`. -/
def IsPeriodic (H : Fin (m + 1) → UltraAddSubgroup α G) (S : Subspace m α G) : Prop :=
  ∃ i ∈ S.indices, ∃ n : ℕ, 1 ≤ n ∧ n • S.base ∈ H i

/-- Definitional unfolding of `Subspace.IsPeriodic`. -/
theorem isPeriodic_def (H : Fin (m + 1) → UltraAddSubgroup α G) (S : Subspace m α G) :
    S.IsPeriodic H = (∃ i ∈ S.indices, ∃ n : ℕ, 1 ≤ n ∧ n • S.base ∈ H i) := by
  rfl

/-- A subspace `(x, I)` is *aperiodic* if it is not periodic, i.e., `n • x ∉ H_i` for all `i ∈ I`
and all standard `n ≥ 1`. -/
def IsAperiodic (H : Fin (m + 1) → UltraAddSubgroup α G) (S : Subspace m α G) : Prop :=
  ¬ S.IsPeriodic H

/-- Definitional unfolding of `Subspace.IsAperiodic`. -/
theorem isAperiodic_def (H : Fin (m + 1) → UltraAddSubgroup α G) (S : Subspace m α G) :
    S.IsAperiodic H = ¬ S.IsPeriodic H := by
  rfl

theorem isAperiodic_iff (H : Fin (m + 1) → UltraAddSubgroup α G) (S : Subspace m α G) :
    S.IsAperiodic H ↔ ∀ i ∈ S.indices, ∀ n : ℕ, 1 ≤ n → n • S.base ∉ H i := by
  simp [IsAperiodic, IsPeriodic]

/-- Every periodic subspace has positive codimension (`S.indices.Nonempty`). -/
theorem IsPeriodic.indices_nonempty {H : Fin (m + 1) → UltraAddSubgroup α G}
    {S : Subspace m α G} (h : S.IsPeriodic H) : S.indices.Nonempty := by
  rcases h with ⟨i, hi, _⟩
  exact ⟨i, hi⟩

/-- Occupation characterization of periodicity for positive-codimension subspaces: `S = (x, I)` is
periodic if and only if some `H_i` (`i ∈ I`) occupies `(n • x) + H_I` for some `n ≥ 1`. -/
theorem isPeriodic_iff_exists_occupies_coset (H : Fin (m + 1) → UltraAddSubgroup α G)
    (S : Subspace m α G) (hI : S.indices.Nonempty) :
    S.IsPeriodic H ↔
      ∃ i ∈ S.indices, ∃ n : ℕ, 1 ≤ n ∧
        Occupies (H i).toUltraFinset
          (UltraAddSubgroup.coset (n • S.base) (interSubgroup H S.indices hI)) := by
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ exists_congr fun n ↦
    and_congr_right fun _ ↦ ?_
  let K := interSubgroup H S.indices hI
  have hKi : K ≤ H i := interSubgroup_le hI hi
  constructor
  · intro hmem
    have hsub : UltraAddSubgroup.coset (n • S.base) K ≤ (H i).toUltraFinset := by
      rw [UltraFinset.le_iff_subset]
      intro z hz
      rw [UltraAddSubgroup.mem_coset_iff] at hz
      rw [UltraAddSubgroup.mem_toUltraFinset]
      have hz' : z - n • S.base ∈ H i := UltraAddSubgroup.le_iff_subset.mp hKi _ hz
      simpa [sub_add_cancel] using add_mem hz' hmem
    have hinter : (H i).toUltraFinset ∩ UltraAddSubgroup.coset (n • S.base) K =
        UltraAddSubgroup.coset (n • S.base) K := by
      rw [← UltraFinset.inf_eq_inter]
      exact inf_of_le_right hsub
    rw [occupies_iff_exists_pos_mul_le]
    refine ⟨UltraAddSubgroup.coset_ne_empty _ _, 1, one_pos, ?_⟩
    rw [hinter]
    have hone : ((1 : ℝ) : UltraReal α) = 1 := rfl
    rw [hone, one_mul]
  · intro hocc
    by_contra hnot
    have hempty : (H i).toUltraFinset ∩ UltraAddSubgroup.coset (n • S.base) K = ∅ := by
      ext z
      simp only [UltraFinset.mem_inter, UltraAddSubgroup.mem_toUltraFinset,
        UltraAddSubgroup.mem_coset_iff, UltraFinset.mem_empty_iff, iff_false, not_and]
      intro hzi hzk
      have hz' : z - n • S.base ∈ H i := UltraAddSubgroup.le_iff_subset.mp hKi _ hzk
      have hnx : n • S.base = z - (z - n • S.base) := by abel
      exact hnot (hnx ▸ sub_mem hzi hz')
    rcases (occupies_iff_exists_pos_mul_le _ _).mp hocc with ⟨hne, c, hc, hle⟩
    rw [hempty, UltraFinset.rcard_empty] at hle
    have hpos : 0 < (c : UltraReal α) * (UltraAddSubgroup.coset (n • S.base) K).rcard :=
      mul_pos (Filter.Germ.const_lt hc) (UltraFinset.rcard_pos_iff_ne_empty.mpr hne)
    exact (not_lt_of_ge hle) hpos

/-- Iterated-sumset occupation characterization of periodicity (`taovu2016.tex:578`, repaired): for
`hI : S.indices.Nonempty`, `S` is periodic if and only if `(H i)` occupies `n • S` for some
`i ∈ S.indices` and `n ≥ 1`. -/
theorem isPeriodic_iff_exists_occupies_iterSumset (H : Fin (m + 1) → UltraAddSubgroup α G)
    (S : Subspace m α G) (hI : S.indices.Nonempty) :
    S.IsPeriodic H ↔
      ∃ i ∈ S.indices, ∃ n : ℕ, 1 ≤ n ∧
        Occupies (H i).toUltraFinset (UltraFinset.iterSumset n (S.toUltraFinset H hI)) := by
  rw [isPeriodic_iff_exists_occupies_coset H S hI]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ exists_congr fun n ↦
    and_congr_right fun hn ↦ ?_
  rw [toUltraFinset, iterSumset_coset hn]

/-- Every codimension-`0` subspace (`G = H_∅`) is vacuously aperiodic (`taovu2016.tex:578`). -/
theorem isAperiodic_of_codim_eq_zero (H : Fin (m + 1) → UltraAddSubgroup α G)
    {S : Subspace m α G} (h0 : S.codim = 0) : S.IsAperiodic H := by
  rw [codim_eq_zero_iff] at h0
  simp [isAperiodic_iff, h0]

/-- Every aperiodic subspace of codimension at least `1` has the wandering property
(`taovu2016.tex:578`). -/
theorem hasWanderingProperty_of_isAperiodic {H : Fin (m + 1) → UltraAddSubgroup α G}
    {S : Subspace m α G} (hI : S.indices.Nonempty) (hap : S.IsAperiodic H) :
    HasWanderingProperty (S.toUltraFinset H hI) := by
  rw [toUltraFinset, hasWanderingProperty_coset_iff]
  intro n hn hmem
  rcases hI with ⟨i₀, hi₀⟩
  rw [mem_interSubgroup_iff ⟨i₀, hi₀⟩] at hmem
  exact (isAperiodic_iff H S).mp hap i₀ hi₀ n hn (hmem i₀ hi₀)

/-- Any subspace captured by a periodic subspace is itself periodic. -/
theorem IsPeriodic.of_captures {H : Fin (m + 1) → UltraAddSubgroup α G}
    {S_big S_small : Subspace m α G} (hper : S_big.IsPeriodic H) (hcap : S_big.Captures H S_small) :
    S_small.IsPeriodic H := by
  rcases hper with ⟨i, hi, n, hn, hmem⟩
  refine ⟨i, hcap.1 hi, n, hn, ?_⟩
  have hdiff : n • S_small.base = n • S_big.base + n • (S_small.base - S_big.base) := by
    rw [← nsmul_add, add_sub_cancel]
  rw [hdiff]
  exact add_mem hmem (nsmul_mem (hcap.2 i hi) n)

/-- Periodicity is invariant under `SameCoset`. -/
theorem IsPeriodic.of_sameCoset {H : Fin (m + 1) → UltraAddSubgroup α G}
    {S₁ S₂ : Subspace m α G} (hper : S₁.IsPeriodic H) (hsame : S₁.SameCoset H S₂) :
    S₂.IsPeriodic H :=
  hper.of_captures ⟨hsame.1.subset, fun j hj ↦ by simpa using neg_mem (hsame.2 j hj)⟩

end Basic

end Subspace

/-! ### Cores, `C`-Residual Sets, and `C`-Involved Subspaces -/

section Cores

variable {m : ℕ} {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

/-- `H'` is a *core tuple* over `H` if each `H' i` contains `H i` as a commensurate subgroup. -/
def IsCoreTuple (H H' : Fin (m + 1) → UltraAddSubgroup α G) : Prop :=
  ∀ i, H i ≤ H' i ∧ Commensurate (H i).toUltraFinset (H' i).toUltraFinset

/-- Definitional unfolding of `IsCoreTuple`. -/
theorem isCoreTuple_def (H H' : Fin (m + 1) → UltraAddSubgroup α G) :
    IsCoreTuple H H' =
      (∀ i, H i ≤ H' i ∧ Commensurate (H i).toUltraFinset (H' i).toUltraFinset) := by
  rfl

/-- Reflexivity of `IsCoreTuple`: `H` is a core tuple over itself. -/
theorem isCoreTuple_refl (H : Fin (m + 1) → UltraAddSubgroup α G) : IsCoreTuple H H := by
  intro i
  refine ⟨le_rfl, (commensurate_le_subgroups_iff le_rfl).mpr ⟨1, le_rfl, ?_⟩⟩
  simp

/-- Union `H'_1 ∪ ⋯ ∪ H'_{m+1}` of an `(m + 1)`-tuple of internal finite subgroups. -/
noncomputable def coreUnion (H' : Fin (m + 1) → UltraAddSubgroup α G) : UltraFinset α G :=
  Finset.univ.sup fun i ↦ (H' i).toUltraFinset

/-- Definitional unfolding of `coreUnion`. -/
theorem coreUnion_def (H' : Fin (m + 1) → UltraAddSubgroup α G) :
    coreUnion H' = Finset.univ.sup fun i ↦ (H' i).toUltraFinset := by
  rfl

@[simp]
theorem mem_coreUnion_iff {H' : Fin (m + 1) → UltraAddSubgroup α G} {x : UltraAddGroup α G} :
    x ∈ coreUnion H' ↔ ∃ i, x ∈ H' i := by
  simp [coreUnion]

theorem le_coreUnion (H' : Fin (m + 1) → UltraAddSubgroup α G) (i : Fin (m + 1)) :
    (H' i).toUltraFinset ≤ coreUnion H' :=
  Finset.le_sup (f := fun j ↦ (H' j).toUltraFinset) (Finset.mem_univ i)

theorem coreUnion_mono {H₁ H₂ : Fin (m + 1) → UltraAddSubgroup α G} (h : ∀ i, H₁ i ≤ H₂ i) :
    coreUnion H₁ ≤ coreUnion H₂ :=
  Finset.sup_le fun i _ ↦
    LE.le.trans (α := UltraFinset α G) (h i) (le_coreUnion H₂ i)

/-- A *core* relative to `H` is a set of the form `H'_1 ∪ ⋯ ∪ H'_{m+1}` for a core tuple `H'`. -/
def IsCore (H : Fin (m + 1) → UltraAddSubgroup α G) (C : UltraFinset α G) : Prop :=
  ∃ H', IsCoreTuple H H' ∧ C = coreUnion H'

/-- Definitional unfolding of `IsCore`. -/
theorem isCore_def (H : Fin (m + 1) → UltraAddSubgroup α G) (C : UltraFinset α G) :
    IsCore H C = (∃ H', IsCoreTuple H H' ∧ C = coreUnion H') := by
  rfl

/-- `coreUnion H` is itself a core relative to `H`. -/
theorem isCore_coreUnion_self (H : Fin (m + 1) → UltraAddSubgroup α G) :
    IsCore H (coreUnion H) :=
  ⟨H, isCoreTuple_refl H, rfl⟩

/-- Coordinatewise sum of two core tuples is a core tuple dominating both (`taovu2016.tex:627`). -/
theorem exists_sup_coreTuple {H H₁ H₂ : Fin (m + 1) → UltraAddSubgroup α G}
    (h₁ : IsCoreTuple H H₁) (h₂ : IsCoreTuple H H₂) :
    ∃ H₃ : Fin (m + 1) → UltraAddSubgroup α G,
      IsCoreTuple H H₃ ∧ (∀ i, H₁ i ≤ H₃ i) ∧ (∀ i, H₂ i ≤ H₃ i) := by
  refine ⟨fun i ↦ H₁ i + H₂ i, fun i ↦ ?_, fun i ↦ UltraAddSubgroup.le_add_left _ _,
    fun i ↦ UltraAddSubgroup.le_add_right _ _⟩
  have hsup := commensurate_sup_of_commensurate_le (h₁ i).1 (h₂ i).1 (h₁ i).2 (h₂ i).2
  exact ⟨(h₁ i).1.trans hsup.1, hsup.2.2⟩

/-- Any two cores `C₁, C₂` are contained in a common larger core `C₃` (`taovu2016.tex:627`). -/
theorem exists_sup_core {H : Fin (m + 1) → UltraAddSubgroup α G} {C₁ C₂ : UltraFinset α G}
    (hC₁ : IsCore H C₁) (hC₂ : IsCore H C₂) :
    ∃ C₃ : UltraFinset α G, IsCore H C₃ ∧ C₁ ≤ C₃ ∧ C₂ ≤ C₃ := by
  rcases hC₁ with ⟨H₁, hH₁, rfl⟩
  rcases hC₂ with ⟨H₂, hH₂, rfl⟩
  obtain ⟨H₃, hH₃, hle₁, hle₂⟩ := exists_sup_coreTuple hH₁ hH₂
  exact ⟨coreUnion H₃, ⟨H₃, hH₃, rfl⟩, coreUnion_mono hle₁, coreUnion_mono hle₂⟩

/-- A *`C`-residual set* is a set of the form `A \ C'` for some core `C' ≥ C`. -/
def IsCoreResidual (H : Fin (m + 1) → UltraAddSubgroup α G) (A C A' : UltraFinset α G) : Prop :=
  ∃ C', IsCore H C' ∧ C ≤ C' ∧ A' = A \ C'

/-- Definitional unfolding of `IsCoreResidual`. -/
theorem isCoreResidual_def (H : Fin (m + 1) → UltraAddSubgroup α G) (A C A' : UltraFinset α G) :
    IsCoreResidual H A C A' = (∃ C', IsCore H C' ∧ C ≤ C' ∧ A' = A \ C') := by
  rfl

/-- For any core `C`, `A \ C` is `C`-residual. -/
theorem isCoreResidual_sdiff_self {H : Fin (m + 1) → UltraAddSubgroup α G}
    (A : UltraFinset α G) {C : UltraFinset α G} (hC : IsCore H C) :
    IsCoreResidual H A C (A \ C) :=
  ⟨C, hC, le_rfl, rfl⟩

theorem IsCoreResidual.le_self {H : Fin (m + 1) → UltraAddSubgroup α G}
    {A C A' : UltraFinset α G} (h : IsCoreResidual H A C A') : A' ≤ A := by
  rcases h with ⟨C', _, _, rfl⟩
  rw [UltraFinset.le_iff_subset]
  intro x hx
  exact ((UltraFinset.mem_sdiff x A C').mp hx).1

theorem IsCoreResidual.mono_core {H : Fin (m + 1) → UltraAddSubgroup α G}
    {A C₁ C₂ A' : UltraFinset α G} (hle : C₁ ≤ C₂) (h : IsCoreResidual H A C₂ A') :
    IsCoreResidual H A C₁ A' := by
  rcases h with ⟨C', hC', hC₂, rfl⟩
  exact ⟨C', hC', hle.trans hC₂, rfl⟩

/-- A subspace `S` is *`C`-involved* (relative to `H` and `A`) if `S` has codimension at least `1`
and `S` occupies some large `C`-residual set `A'`. -/
def IsInvolved (H : Fin (m + 1) → UltraAddSubgroup α G) (A C : UltraFinset α G)
    (S : Subspace m α G) : Prop :=
  ∃ hI : S.indices.Nonempty, ∃ A',
    IsCoreResidual H A C A' ∧ IsLarge A' ∧ Occupies (S.toUltraFinset H hI) A'

/-- Definitional unfolding of `IsInvolved`. -/
theorem isInvolved_def (H : Fin (m + 1) → UltraAddSubgroup α G) (A C : UltraFinset α G)
    (S : Subspace m α G) :
    IsInvolved H A C S =
      (∃ hI : S.indices.Nonempty, ∃ A',
        IsCoreResidual H A C A' ∧ IsLarge A' ∧ Occupies (S.toUltraFinset H hI) A') := by
  rfl

/-- Any `C₂`-involved subspace is also `C₁`-involved for every smaller set `C₁ ≤ C₂`
(`taovu2016.tex:627`). -/
theorem IsInvolved.mono_core {H : Fin (m + 1) → UltraAddSubgroup α G}
    {A C₁ C₂ : UltraFinset α G} {S : Subspace m α G} (hle : C₁ ≤ C₂)
    (h : IsInvolved H A C₂ S) : IsInvolved H A C₁ S := by
  rcases h with ⟨hI, A', hres, hlarge, hocc⟩
  exact ⟨hI, A', hres.mono_core hle, hlarge, hocc⟩

/-- No subspace `S` whose coset is already contained in `C` can be `C`-involved. -/
theorem not_isInvolved_of_toUltraFinset_le {H : Fin (m + 1) → UltraAddSubgroup α G}
    {A C : UltraFinset α G} {S : Subspace m α G} (hI : S.indices.Nonempty)
    (hsub : S.toUltraFinset H hI ≤ C) : ¬ IsInvolved H A C S := by
  rintro ⟨hI', A', ⟨C', _, hCC', rfl⟩, _, hocc⟩
  have hle : S.toUltraFinset H hI' ≤ C' := hsub.trans hCC'
  have hempty : S.toUltraFinset H hI' ∩ (A \ C') = ∅ := by
    ext z
    simp only [UltraFinset.mem_inter, UltraFinset.mem_sdiff, UltraFinset.mem_empty_iff, iff_false,
      not_and]
    intro hzS _ hznot
    exact hznot (UltraFinset.le_iff_subset.mp hle z hzS)
  rcases (occupies_iff_exists_pos_mul_le _ _).mp hocc with ⟨hne, c, hc, hcle⟩
  rw [hempty, UltraFinset.rcard_empty] at hcle
  have hpos : 0 < (c : UltraReal α) * (A \ C').rcard :=
    mul_pos (Filter.Germ.const_lt hc) (UltraFinset.rcard_pos_iff_ne_empty.mpr hne)
  exact (not_lt_of_ge hcle) hpos

/-- Every periodic subspace `W` is contained in a periodic hyperplane `W.base + H_i`, which in turn
is contained in a core (`taovu2016.tex:629`). -/
theorem exists_coreTuple_absorbing_periodic {H : Fin (m + 1) → UltraAddSubgroup α G}
    {W : Subspace m α G} (hper : W.IsPeriodic H) :
    ∃ H' : Fin (m + 1) → UltraAddSubgroup α G,
      IsCoreTuple H H' ∧
      ∀ S : Subspace m α G, (hS : S.indices.Nonempty) → W.Captures H S →
        S.toUltraFinset H hS ≤ coreUnion H' := by
  classical
  rcases hper with ⟨i, hi, n, hn, hmem⟩
  have hxs : ∀ y ∈ ([W.base] : List (UltraAddGroup α G)),
      ∃ k : ℕ, 1 ≤ k ∧ k • y ∈ (H i).toAddSubgroup := by
    intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact ⟨n, hn, hmem⟩
  let H_ext := UltraAddSubgroup.adjoinBoundedTorsion (H i) [W.base] hxs
  let H' : Fin (m + 1) → UltraAddSubgroup α G := fun j ↦ if j = i then H_ext else H j
  refine ⟨H', ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst hji
      simp only [H', ↓reduceIte]
      exact ⟨UltraAddSubgroup.le_adjoinBoundedTorsion (H j) [W.base] hxs,
        commensurate_adjoinBoundedTorsion (H j) [W.base] hxs⟩
    · simp only [H', hji, ↓reduceIte]
      exact isCoreTuple_refl H j
  · intro S hS hcap
    have hw_mem : W.base ∈ H_ext :=
      UltraAddSubgroup.mem_adjoinBoundedTorsion (H i) [W.base] hxs W.base List.mem_cons_self
    have hHi_le : H i ≤ H_ext := UltraAddSubgroup.le_adjoinBoundedTorsion (H i) [W.base] hxs
    have hHi_H' : H_ext.toUltraFinset ≤ coreUnion H' := by
      have heq : H' i = H_ext := by simp [H']
      rw [← heq]
      exact le_coreUnion H' i
    refine (?_ : S.toUltraFinset H hS ≤ H_ext.toUltraFinset).trans hHi_H'
    rw [UltraFinset.le_iff_subset]
    intro z hz
    rw [← Subspace.mem_iff_mem_toUltraFinset] at hz
    have hzS : z - S.base ∈ H i := hz i (hcap.1 hi)
    have hSW : S.base - W.base ∈ H i := hcap.2 i hi
    have hzW : z - W.base ∈ H_ext := by
      have hsum : z - W.base = (z - S.base) + (S.base - W.base) := by abel
      rw [hsum]
      exact UltraAddSubgroup.le_iff_subset.mp hHi_le _ (add_mem hzS hSW)
    rw [UltraAddSubgroup.mem_toUltraFinset]
    simpa [sub_add_cancel] using add_mem hzW hw_mem

end Cores

/-! ### Example 3.3 (`taovu2016.tex:583–584`) -/

section Example33

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

/-- Carrier identity for adjoining a `2`-torsion coset representative `x` (`2 • x ∈ H₁`) to `H₁`:
the enlarged subgroup has carrier `H₁ ∪ (x + H₁) = H₁ + {0, x}`. -/
theorem adjoinBoundedTorsion_singleton_two_nsmul_eq (H₁ : UltraAddSubgroup α G)
    (x : UltraAddGroup α G) (h2x : 2 • x ∈ H₁)
    (hxs : ∀ y ∈ ([x] : List (UltraAddGroup α G)),
      ∃ k : ℕ, 1 ≤ k ∧ k • y ∈ H₁.toAddSubgroup) :
    (UltraAddSubgroup.adjoinBoundedTorsion H₁ [x] hxs).toUltraFinset =
      H₁.toUltraFinset ∪ UltraAddSubgroup.coset x H₁ ∧
    H₁.toUltraFinset ∪ UltraAddSubgroup.coset x H₁ =
      H₁.toUltraFinset + (({0} : UltraFinset α G) ∪ {x}) := by
  classical
  have hadd_eq : H₁.toUltraFinset ∪ UltraAddSubgroup.coset x H₁ =
      H₁.toUltraFinset + (({0} : UltraFinset α G) ∪ {x}) := by
    ext z
    simp only [UltraFinset.mem_union, UltraAddSubgroup.mem_toUltraFinset,
      UltraAddSubgroup.mem_coset_iff, UltraFinset.mem_add, UltraFinset.mem_singleton_iff]
    constructor
    · rintro (hz | hzx)
      · exact ⟨z, hz, 0, Or.inl rfl, add_zero z⟩
      · exact ⟨z - x, hzx, x, Or.inr rfl, sub_add_cancel z x⟩
    · rintro ⟨a, ha, b, rfl | rfl, rfl⟩
      · exact Or.inl (by simpa using ha)
      · exact Or.inr (by simpa using ha)
  refine ⟨le_antisymm ?_ ?_, hadd_eq⟩
  · let hx := hxs x List.mem_cons_self
    let m₀ := hx.choose
    have hm₀ : 1 ≤ m₀ := hx.choose_spec.1
    have h2x_ev : ∀ᶠ n in (α : Filter ℕ), 2 • x.rep n ∈ H₁.rep n := by
      have hmk : UltraAddGroup.mk (fun n ↦ 2 • x.rep n) = 2 • x := by
        rw [← UltraAddGroup.mk_nsmul, UltraAddGroup.mk_rep]
      have hHmk : H₁ = UltraAddSubgroup.mk H₁.rep := (UltraAddSubgroup.mk_rep H₁).symm
      rw [← UltraAddSubgroup.mem_toUltraFinset, hHmk, UltraAddSubgroup.toUltraFinset_mk, ← hmk,
        UltraFinset.mem_mk_iff] at h2x
      exact h2x
    rw [UltraFinset.le_iff_subset]
    intro z hz
    induction z using UltraAddGroup.ind with | _ z_seq => ?_
    let S_seq : ∀ n, Finset (G n) := fun n ↦
      (if h : m₀ • x.rep n ∈ H₁.rep n then
        UltraAddSubgroup.adjoinOneFinAddSubgroup (H₁.rep n) (x.rep n) m₀ hm₀ h
      else H₁.rep n).carrier
    have hz_mk : UltraAddGroup.mk z_seq ∈ (UltraFinset.mk S_seq : UltraFinset α G) := hz
    rw [UltraFinset.mem_mk_iff] at hz_mk
    rw [UltraFinset.mem_union, UltraAddSubgroup.mem_coset_iff, ← UltraAddSubgroup.mem_toUltraFinset,
      ← UltraAddGroup.mk_rep x, UltraAddGroup.mk_sub, ← UltraAddSubgroup.mk_rep H₁,
      UltraAddSubgroup.toUltraFinset_mk, UltraFinset.mem_mk_iff, UltraFinset.mem_mk_iff,
      ← Ultrafilter.eventually_or]
    refine (h2x_ev.and hz_mk).mono fun n ⟨h2xn, hzn⟩ ↦ ?_
    dsimp only [S_seq] at hzn
    by_cases hm₀n : m₀ • x.rep n ∈ H₁.rep n
    · simp only [hm₀n, dite_true] at hzn
      change z_seq n ∈
        ((Finset.range m₀).image fun c : ℕ ↦ c • x.rep n) + (H₁.rep n).carrier at hzn
      rcases Finset.mem_add.mp hzn with ⟨_, hc, h, hh, heq⟩
      rcases Finset.mem_image.mp hc with ⟨c, _, rfl⟩
      rw [← heq]
      have hdiv : 2 * (c / 2) + c % 2 = c := Nat.div_add_mod c 2
      have hmod : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · left
        have hc_eq : c • x.rep n = (c / 2) • (2 • x.rep n) := by
          conv_lhs => rw [← hdiv, h0, add_zero, mul_nsmul]
        rw [hc_eq]
        exact (H₁.rep n).add_mem' (nsmul_mem h2xn (c / 2)) hh
      · right
        have hc_eq : c • x.rep n + h - x.rep n = (c / 2) • (2 • x.rep n) + h := by
          have h1' : c • x.rep n = x.rep n + (c / 2) • (2 • x.rep n) := by
            conv_lhs => rw [← hdiv, h1, add_nsmul, one_nsmul, mul_nsmul, add_comm]
          rw [h1']
          abel
        rw [hc_eq]
        exact (H₁.rep n).add_mem' (nsmul_mem h2xn (c / 2)) hh
    · simp only [hm₀n, dite_false] at hzn
      exact Or.inl hzn
  · have hle : H₁ ≤ UltraAddSubgroup.adjoinBoundedTorsion H₁ [x] hxs :=
      UltraAddSubgroup.le_adjoinBoundedTorsion H₁ [x] hxs
    have hx_mem : x ∈ UltraAddSubgroup.adjoinBoundedTorsion H₁ [x] hxs :=
      UltraAddSubgroup.mem_adjoinBoundedTorsion H₁ [x] hxs x List.mem_cons_self
    change H₁.toUltraFinset ⊔ UltraAddSubgroup.coset x H₁ ≤ _
    refine sup_le hle ?_
    rw [UltraFinset.le_iff_subset]
    intro z hz
    rw [UltraAddSubgroup.mem_coset_iff] at hz
    rw [UltraAddSubgroup.mem_toUltraFinset]
    simpa [sub_add_cancel] using add_mem (UltraAddSubgroup.le_iff_subset.mp hle _ hz) hx_mem

/-- Example 3.3 (`taovu2016.tex:583–584`): if `x ∉ H₁`, `2 • x ∈ H₁`, `A' ≤ x + H₁` is large, and
`A = H₁ ∪ A'`, then relative to `H = (H₁)`:
(1) `A'` is `(coreUnion H)`-residual,
(2) `x + H₁` is a `(coreUnion H)`-involved hyperplane, and
(3) enlarging `H₁` to the core `H₁ + {0, x}` leaves no involved subspaces. -/
theorem example_3_3_involved_and_absorbed (H₁ : UltraAddSubgroup α G)
    {x : UltraAddGroup α G} (hx : x ∉ H₁) (h2x : 2 • x ∈ H₁)
    {A' : UltraFinset α G} (hA'_sub : A' ≤ UltraAddSubgroup.coset x H₁) (hA'_large : IsLarge A') :
    let H : Fin 1 → UltraAddSubgroup α G := fun _ ↦ H₁
    let A : UltraFinset α G := H₁.toUltraFinset ∪ A'
    let S_x : Subspace 0 α G := ⟨x, {0}⟩
    IsCoreResidual H A (coreUnion H) A' ∧
    S_x.IsHyperplane ∧
    IsInvolved H A (coreUnion H) S_x ∧
    ∃ H' : Fin 1 → UltraAddSubgroup α G,
      IsCoreTuple H H' ∧
      coreUnion H' = H₁.toUltraFinset + (({0} : UltraFinset α G) ∪ {x}) ∧
      ¬ ∃ S : Subspace 0 α G, IsInvolved H A (coreUnion H') S := by
  intro H A S_x
  have hcoreH : coreUnion H = H₁.toUltraFinset := by
    ext z
    simp [H]
  have hdisj_coset : Disjoint (UltraAddSubgroup.coset x H₁) H₁.toUltraFinset := by
    rw [← UltraAddSubgroup.coset_zero H₁]
    exact UltraAddSubgroup.coset_disjoint_of_notMem (by simpa using hx)
  have hsdiff : A \ coreUnion H = A' := by
    rw [hcoreH]
    ext z
    simp only [A, UltraFinset.mem_sdiff, UltraFinset.mem_union,
      UltraAddSubgroup.mem_toUltraFinset]
    constructor
    · rintro ⟨hzH | hzA', hznot⟩
      · exact False.elim (hznot hzH)
      · exact hzA'
    · intro hzA'
      refine ⟨Or.inr hzA', fun hzH ↦ ?_⟩
      exact UltraFinset.disjoint_iff_forall_notMem.mp hdisj_coset z
        (UltraFinset.le_iff_subset.mp hA'_sub z hzA') hzH
  have hres : IsCoreResidual H A (coreUnion H) A' :=
    ⟨coreUnion H, isCore_coreUnion_self H, le_rfl, hsdiff.symm⟩
  have hhyp : S_x.IsHyperplane := by
    simp [S_x, Subspace.IsHyperplane, Subspace.codim]
  have hinv : IsInvolved H A (coreUnion H) S_x := by
    refine ⟨Finset.singleton_nonempty 0, A', hres, hA'_large, ?_⟩
    have hSfin : S_x.toUltraFinset H (Finset.singleton_nonempty 0) =
        UltraAddSubgroup.coset x H₁ := by
      simp [S_x, H]
    rw [hSfin, occupies_iff_exists_pos_mul_le]
    have hinter : UltraAddSubgroup.coset x H₁ ∩ A' = A' := by
      rw [← UltraFinset.inf_eq_inter]
      exact inf_of_le_right hA'_sub
    refine ⟨hA'_large.ne_empty, 1, one_pos, ?_⟩
    rw [hinter]
    have hone : ((1 : ℝ) : UltraReal α) = 1 := rfl
    rw [hone, one_mul]
  have hxs : ∀ y ∈ ([x] : List (UltraAddGroup α G)),
      ∃ k : ℕ, 1 ≤ k ∧ k • y ∈ H₁.toAddSubgroup := by
    intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact ⟨2, by omega, h2x⟩
  let H₁' := UltraAddSubgroup.adjoinBoundedTorsion H₁ [x] hxs
  let H' : Fin 1 → UltraAddSubgroup α G := fun _ ↦ H₁'
  have hcarrier := adjoinBoundedTorsion_singleton_two_nsmul_eq H₁ x h2x hxs
  have hcoreH' : coreUnion H' = H₁'.toUltraFinset := by
    ext z
    simp [H']
  refine ⟨hres, hhyp, hinv, H', ?_, ?_, ?_⟩
  · intro _
    exact ⟨UltraAddSubgroup.le_adjoinBoundedTorsion H₁ [x] hxs,
      commensurate_adjoinBoundedTorsion H₁ [x] hxs⟩
  · rw [hcoreH', hcarrier.1, hcarrier.2]
  · rintro ⟨S, _, B, ⟨C', _, hC'le, rfl⟩, hBlarge, _⟩
    have hA_le : A ≤ coreUnion H' := by
      rw [hcoreH', hcarrier.1]
      change H₁.toUltraFinset ⊔ A' ≤ H₁.toUltraFinset ⊔ UltraAddSubgroup.coset x H₁
      exact sup_le le_sup_left (hA'_sub.trans le_sup_right)
    have hAC' : A ≤ C' := hA_le.trans hC'le
    have hempty : A \ C' = ∅ := by
      ext z
      simp only [UltraFinset.mem_sdiff, UltraFinset.mem_empty_iff, iff_false, not_and, not_not]
      exact UltraFinset.le_iff_subset.mp hAC' z
    rw [hempty] at hBlarge
    exact hBlarge isSmall_empty

end Example33

/-! ### Formalization Note Counterexample for Definition 3.2 (`taovu2016.tex:578`) -/

section ErrataDef32

/-- Genuine-carrier counterexample on `G_n = ZMod (n + 1 + 1) × ZMod (n + 1 + 1)` (`α ≤ cofinite`)
with large subgroup `H₁ = ZMod (n + 1 + 1) × {0}` documenting why the fourth sentence of
Definition 3.2 (`taovu2016.tex:578`) transposed *aperiodic* and *periodic*:
(1) the ambient group `G = H_∅` is avoided (not occupied) by every `H_i` across all `l ≥ 1`, so it
would fail the literal fourth-sentence condition rather than satisfying it vacuously; and
(2) the codimension-`1` subspace `0 + H₁ = H₁` has `1 • (0 + H₁)` occupied by `H₁`, yet fails
`HasWanderingProperty`, contradicting the fifth sentence under the literal fourth-sentence
label. -/
theorem errata_subspace_def_swapped_labels {α : Ultrafilter ℕ}
    (hα : (α : Filter ℕ) ≤ Filter.cofinite) :
    ∃ H : Fin 1 → UltraAddSubgroup α (fun n ↦ ZMod (n + 1 + 1) × ZMod (n + 1 + 1)),
      let G_univ : UltraFinset α (fun n ↦ ZMod (n + 1 + 1) × ZMod (n + 1 + 1)) :=
        UltraAddSubgroup.coset 0
          (UltraAddSubgroup.mk fun _ ↦
            ⟨Finset.univ, Finset.mem_univ 0, fun _ _ ↦ Finset.mem_univ _,
              fun _ ↦ Finset.mem_univ _⟩)
      let S₀ : Subspace 0 α (fun n ↦ ZMod (n + 1 + 1) × ZMod (n + 1 + 1)) := ⟨0, {0}⟩
      IsLarge (H 0).toUltraFinset ∧
      Pairwise (fun i j ↦ Transverse (H i).toUltraFinset (H j).toUltraFinset) ∧
      (∀ i : Fin 1, ∀ l : ℕ, 1 ≤ l →
        ¬ Occupies (H i).toUltraFinset (UltraFinset.iterSumset l G_univ)) ∧
      S₀.codim = 1 ∧
      Occupies (H 0).toUltraFinset
        (UltraFinset.iterSumset 1 (S₀.toUltraFinset H (Finset.singleton_nonempty 0))) ∧
      ¬ HasWanderingProperty (S₀.toUltraFinset H (Finset.singleton_nonempty 0)) := by
  have hatTop : (α : Filter ℕ) ≤ Filter.atTop := le_atTop_of_le_cofinite hα
  let K_seq : ∀ n : ℕ, FinAddSubgroup (ZMod (n + 1 + 1) × ZMod (n + 1 + 1)) := fun n ↦
    { carrier := (Finset.univ : Finset (ZMod (n + 1 + 1))) ×ˢ {(0 : ZMod (n + 1 + 1))}
      zero_mem' := Finset.mem_product.mpr ⟨Finset.mem_univ 0, Finset.mem_singleton_self 0⟩
      add_mem' := fun hx hy ↦ by
        rw [Finset.mem_product, Finset.mem_singleton] at hx hy ⊢
        exact ⟨Finset.mem_univ _, by simp [hx.2, hy.2]⟩
      neg_mem' := fun hx ↦ by
        rw [Finset.mem_product, Finset.mem_singleton] at hx ⊢
        exact ⟨Finset.mem_univ _, by simp [hx.2]⟩ }
  let H₁ : UltraAddSubgroup α (fun n ↦ ZMod (n + 1 + 1) × ZMod (n + 1 + 1)) :=
    UltraAddSubgroup.mk K_seq
  let U_sub : UltraAddSubgroup α (fun n ↦ ZMod (n + 1 + 1) × ZMod (n + 1 + 1)) :=
    UltraAddSubgroup.mk fun _ ↦
      ⟨Finset.univ, Finset.mem_univ 0, fun _ _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩
  let H : Fin 1 → UltraAddSubgroup α (fun n ↦ ZMod (n + 1 + 1) × ZMod (n + 1 + 1)) := fun _ ↦ H₁
  have hH_card : H₁.toUltraFinset.card = ((fun n ↦ n + 1 + 1) : UltraNat α) := by
    rw [UltraAddSubgroup.toUltraFinset_mk, UltraFinset.card_mk]
    exact Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ by simp [K_seq, ZMod.card]
  have hU_card : U_sub.toUltraFinset.card = H₁.toUltraFinset.card * H₁.toUltraFinset.card := by
    rw [hH_card, UltraAddSubgroup.toUltraFinset_mk, UltraFinset.card_mk]
    exact Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ by simp [ZMod.card]
  have hH_large : IsLarge H₁.toUltraFinset := by
    rw [isLarge_iff_forall_lt, hH_card]
    intro m
    change ((fun _ ↦ m : ℕ → ℕ) : UltraNat α) < ((fun n ↦ n + 1 + 1) : UltraNat α)
    rw [Filter.Germ.coe_lt]
    exact hatTop ((Filter.eventually_gt_atTop m).mono fun n hn ↦ by omega)
  refine ⟨H, hH_large, ?_, ?_, rfl, ?_, ?_⟩
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro i l hl
    rw [Subsingleton.elim i 0, iterSumset_coset hl, smul_zero, UltraAddSubgroup.coset_zero,
      occupies_iff_not_avoids, not_not, avoids_iff]
    have hle : H₁.toUltraFinset ≤ U_sub.toUltraFinset := by
      rw [UltraAddSubgroup.toUltraFinset_mk, UltraAddSubgroup.toUltraFinset_mk,
        UltraFinset.le_mk_iff]
      exact Filter.Eventually.of_forall fun _ _ _ ↦ Finset.mem_univ _
    have hinter : H₁.toUltraFinset ∩ U_sub.toUltraFinset = H₁.toUltraFinset := by
      rw [← UltraFinset.inf_eq_inter]
      exact inf_of_le_left hle
    have hU_rcard : U_sub.toUltraFinset.rcard =
        H₁.toUltraFinset.rcard * H₁.toUltraFinset.rcard := by
      rw [UltraFinset.rcard_def, UltraFinset.rcard_def, hU_card, UltraNat.toUltraReal_mul]
    rw [show H 0 = H₁ from rfl, hinter, hU_rcard]
    intro ε hε
    have hpos : 0 < H₁.toUltraFinset.rcard := hH_large.rcard_pos
    have hinv := isInfinitesimal_inv_of_isUnbounded
      ((isLarge_iff_isUnbounded_rcard H₁.toUltraFinset).mp hH_large) ε hε
    rw [abs_div, abs_one, abs_of_pos hpos, div_le_iff₀ hpos] at hinv
    rw [UltraFinset.abs_rcard]
    calc H₁.toUltraFinset.rcard = 1 * H₁.toUltraFinset.rcard := (one_mul _).symm
      _ ≤ ((ε : UltraReal α) * H₁.toUltraFinset.rcard) * H₁.toUltraFinset.rcard :=
          mul_le_mul_of_nonneg_right hinv hpos.le
      _ = (ε : UltraReal α) * (H₁.toUltraFinset.rcard * H₁.toUltraFinset.rcard) := mul_assoc _ _ _
  · simp only [Subspace.toUltraFinset_singleton, UltraAddSubgroup.coset_zero,
      UltraFinset.iterSumset_one, occupies_iff_exists_pos_mul_le]
    have hinter : (H 0).toUltraFinset ∩ (H 0).toUltraFinset = (H 0).toUltraFinset := by
      rw [← UltraFinset.inf_eq_inter, inf_idem]
    refine ⟨hH_large.ne_empty, 1, one_pos, ?_⟩
    rw [hinter]
    have hone : ((1 : ℝ) : UltraReal α) = 1 := rfl
    rw [hone, one_mul]
  · rw [Subspace.toUltraFinset_singleton, hasWanderingProperty_coset_iff]
    intro hw
    exact hw 1 le_rfl (by simp)

end ErrataDef32

end Papers.arxiv_1603_03068
