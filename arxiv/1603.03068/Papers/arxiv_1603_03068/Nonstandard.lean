module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1603_03068.Defs
public import Papers.arxiv_1603_03068.NonstandardSubgroups

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonstandard Sum-Avoiding Numbers and Set Concepts

This module formalizes the nonstandard sum-avoiding number `φ(A)`, the nonstandard asymptotic and
combinatorial set predicates of Section 2, the separation example between large subsets and
commensurate subsets, and the wandering sequence and wandering set predicates from Terence Tao and
Van Vu, *Sum-avoiding sets in groups* (`arXiv:1603.03068`).

## Main declarations

* `Papers.arxiv_1603_03068.ultraFinsetSumAvoidingNumber`: nonstandard sum-avoiding number
  `φ(A) ∈ *ℕ` and its tuple-avoidance transfer characterization.
* `Papers.arxiv_1603_03068.IsSmall`, `Papers.arxiv_1603_03068.IsLarge`,
  `Papers.arxiv_1603_03068.HasComparableSize`, `Papers.arxiv_1603_03068.IsSomewhatSumClosed`,
  `Papers.arxiv_1603_03068.HasBoundedDoubling`, `Papers.arxiv_1603_03068.Avoids`,
  `Papers.arxiv_1603_03068.Occupies`, `Papers.arxiv_1603_03068.Commensurate`,
  `Papers.arxiv_1603_03068.Transverse`, `Papers.arxiv_1603_03068.IsWanderingSeq`,
  `Papers.arxiv_1603_03068.HasWanderingProperty`: nonstandard set concepts.
* `Papers.arxiv_1603_03068.exists_large_subset_avoids_and_occupies`: separation example showing a
  large subset need not be commensurate.

## Source correspondence

Section 2 of `taovu2016.tex` (`lines 323–385`):
* `\label{nonst}` (`lines 323–338`, `384`): `ultraFinsetSumAvoidingNumber`,
  `ultraFinsetSumAvoidingNumber_le_natCast_iff`, `IsSmall`, `IsLarge`, `HasComparableSize`,
  `IsSomewhatSumClosed`, `HasBoundedDoubling`, `hasBoundedDoubling_coset`, `iterSumset_coset`,
  `Avoids`, `Occupies`, `occupies_iff_exists_pos_mul_le`, `Commensurate`, `Transverse`,
  `commensurate_subgroups_iff`, `IsWanderingSeq`, `isWanderingSeq_coset`, `HasWanderingProperty`,
  `hasWanderingProperty_iff_isWanderingSeq`, `hasWanderingProperty_coset_iff`.
* Remark on large vs. commensurate subsets (`lines 347–349`):
  `exists_large_subset_avoids_and_occupies`.

-/

@[expose] public section

namespace Papers.arxiv_1603_03068

open Filter
open scoped Pointwise

universe u

private lemma ultraReal_const_one {α : Ultrafilter ℕ} : ((1 : ℝ) : UltraReal α) = 1 := rfl

private lemma ultraReal_const_mul {α : Ultrafilter ℕ} (a b : ℝ) :
    ((a * b : ℝ) : UltraReal α) = (a : UltraReal α) * (b : UltraReal α) := rfl

/-! ### Nonstandard Sum-Avoiding Number -/

section UltraSumAvoidingNumber

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

/-- Nonstandard sum-avoiding number `φ(A) ∈ *ℕ` of an internal finite subset `A`, defined by
lifting `finsetSumAvoidingNumber` coordinatewise along the ultrafilter `α`. -/
noncomputable def ultraFinsetSumAvoidingNumber (A : UltraFinset α G) : UltraNat α :=
  Quotient.lift
    (fun A_seq ↦ ((fun n ↦ finsetSumAvoidingNumber (A_seq n)) : UltraNat α))
    (fun _ _ (h : ∀ᶠ n in (α : Filter ℕ), _ = _) ↦
      Filter.Germ.coe_eq.2 <| h.mono fun _ hn ↦ by rw [hn])
    A

/-- Definitional unfolding of `ultraFinsetSumAvoidingNumber`. -/
theorem ultraFinsetSumAvoidingNumber_def (A : UltraFinset α G) :
    ultraFinsetSumAvoidingNumber A =
      Quotient.lift
        (fun A_seq ↦ ((fun n ↦ finsetSumAvoidingNumber (A_seq n)) : UltraNat α))
        (fun _ _ (h : ∀ᶠ n in (α : Filter ℕ), _ = _) ↦
          Filter.Germ.coe_eq.2 <| h.mono fun _ hn ↦ by rw [hn])
        A :=
  rfl

@[simp]
theorem ultraFinsetSumAvoidingNumber_mk (A : ∀ n, Finset (G n)) :
    ultraFinsetSumAvoidingNumber (UltraFinset.mk A : UltraFinset α G) =
      ((fun n ↦ finsetSumAvoidingNumber (A n)) : UltraNat α) :=
  rfl

@[simp]
theorem ultraFinsetSumAvoidingNumber_empty :
    ultraFinsetSumAvoidingNumber (∅ : UltraFinset α G) = 0 :=
  Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ finsetSumAvoidingNumber_empty

/-- For any internal finite set `A`, `ultraFinsetSumAvoidingNumber A ≤ A.card`. -/
theorem ultraFinsetSumAvoidingNumber_le_card (A : UltraFinset α G) :
    ultraFinsetSumAvoidingNumber A ≤ A.card :=
  UltraFinset.ind (fun A_seq ↦ Filter.Germ.coe_le.2 <|
    Filter.Eventually.of_forall fun n ↦ finsetSumAvoidingNumber_le_card (A_seq n)) A

/-- Every nonempty internal finite set `A` satisfies `1 ≤ ultraFinsetSumAvoidingNumber A`. -/
theorem one_le_ultraFinsetSumAvoidingNumber_of_ne_empty {A : UltraFinset α G} (hA : A ≠ ∅) :
    1 ≤ ultraFinsetSumAvoidingNumber A := by
  induction A using UltraFinset.ind with | _ A_seq => ?_
  rw [UltraFinset.ne_empty_mk_iff] at hA
  change ((fun _ ↦ 1 : ℕ → ℕ) : UltraNat α) ≤ ((fun n ↦ finsetSumAvoidingNumber (A_seq n)) : _)
  exact Filter.Germ.coe_le.2 <| hA.mono fun n hn ↦ one_le_finsetSumAvoidingNumber_of_nonempty hn

/-- `ultraFinsetSumAvoidingNumber A = 0` if and only if `A = ∅`. -/
theorem ultraFinsetSumAvoidingNumber_eq_zero_iff {A : UltraFinset α G} :
    ultraFinsetSumAvoidingNumber A = 0 ↔ A = ∅ := by
  constructor
  · intro h0
    by_contra hne
    have h1 := one_le_ultraFinsetSumAvoidingNumber_of_ne_empty hne
    rw [h0] at h1
    have hlt : (0 : UltraNat α) < 1 := Filter.Germ.coe_lt.2 <|
      Filter.Eventually.of_forall fun _ ↦ Nat.zero_lt_one
    exact (not_lt_of_ge h1) hlt
  · rintro rfl
    exact ultraFinsetSumAvoidingNumber_empty

/-- Subadditivity of `ultraFinsetSumAvoidingNumber` under union. -/
theorem ultraFinsetSumAvoidingNumber_union_le (A B : UltraFinset α G) :
    ultraFinsetSumAvoidingNumber (A ∪ B) ≤
      ultraFinsetSumAvoidingNumber A + ultraFinsetSumAvoidingNumber B := by
  induction A using UltraFinset.ind with | _ A_seq => ?_
  induction B using UltraFinset.ind with | _ B_seq => ?_
  rw [UltraFinset.mk_union, ultraFinsetSumAvoidingNumber_mk, ultraFinsetSumAvoidingNumber_mk,
    ultraFinsetSumAvoidingNumber_mk, ← Filter.Germ.coe_add, Filter.Germ.coe_le]
  exact Filter.Eventually.of_forall fun n ↦ by
    classical
    exact finsetSumAvoidingNumber_union_le (A_seq n) (B_seq n)

/-- Intersecting `A` with an internal finite subgroup `H` does not increase
`ultraFinsetSumAvoidingNumber`. -/
theorem ultraFinsetSumAvoidingNumber_le_of_inter_subgroup (A : UltraFinset α G)
    (H : UltraAddSubgroup α G) :
    ultraFinsetSumAvoidingNumber (A ∩ H.toUltraFinset) ≤ ultraFinsetSumAvoidingNumber A := by
  induction A using UltraFinset.ind with | _ A_seq => ?_
  induction H using UltraAddSubgroup.ind with | _ H_seq => ?_
  rw [UltraAddSubgroup.toUltraFinset_mk, UltraFinset.mk_inter, ultraFinsetSumAvoidingNumber_mk,
    ultraFinsetSumAvoidingNumber_mk, Filter.Germ.coe_le]
  exact Filter.Eventually.of_forall fun n ↦ by
    classical
    refine finsetSumAvoidingNumber_le_of_inter_addSubgroup (H_seq n).toAddSubgroup ?_
    ext x
    simp

/-- Coordinatewise `α`-almost-everywhere upper bound transfers to `ultraFinsetSumAvoidingNumber`. -/
theorem ultraFinsetSumAvoidingNumber_mk_le_of_eventually {A : ∀ n, Finset (G n)} {k : ℕ}
    (h : ∀ᶠ n in (α : Filter ℕ), finsetSumAvoidingNumber (A n) ≤ k) :
    ultraFinsetSumAvoidingNumber (UltraFinset.mk A) ≤ (k : UltraNat α) := by
  rw [ultraFinsetSumAvoidingNumber_mk, ← Filter.Germ.natCast_def k, Filter.Germ.coe_le]
  exact h

/-- Uniform coordinatewise upper bound `finsetSumAvoidingNumber (A n) ≤ k` transfers to
`ultraFinsetSumAvoidingNumber (UltraFinset.mk A) ≤ k`. -/
theorem ultraFinsetSumAvoidingNumber_mk_le_of_forall {A : ∀ n, Finset (G n)} {k : ℕ}
    (h : ∀ n, finsetSumAvoidingNumber (A n) ≤ k) :
    ultraFinsetSumAvoidingNumber (UltraFinset.mk A) ≤ (k : UltraNat α) :=
  ultraFinsetSumAvoidingNumber_mk_le_of_eventually (Filter.Eventually.of_forall h)

/-- Transfer characterization of `ultraFinsetSumAvoidingNumber A ≤ k`: every injective
`(k + 1)`-tuple of elements of `A` has two distinct indices whose sum lies in `A`. -/
theorem ultraFinsetSumAvoidingNumber_le_natCast_iff {A : UltraFinset α G} {k : ℕ} :
    ultraFinsetSumAvoidingNumber A ≤ (k : UltraNat α) ↔
      ∀ x : Fin (k + 1) → UltraAddGroup α G,
        (∀ i, x i ∈ A) → Function.Injective x →
        ∃ i j : Fin (k + 1), i ≠ j ∧ x i + x j ∈ A := by
  classical
  induction A using UltraFinset.ind with | _ A_seq => ?_
  rw [ultraFinsetSumAvoidingNumber_mk, ← Filter.Germ.natCast_def k, Filter.Germ.coe_le]
  constructor
  · intro hle x hx hinj
    have hmem : ∀ᶠ n in (α : Filter ℕ), ∀ i : Fin (k + 1), (x i).rep n ∈ A_seq n := by
      rw [Filter.eventually_all]
      intro i
      have hxi := hx i
      rwa [← UltraAddGroup.mk_rep (x i), UltraFinset.mem_mk_iff] at hxi
    have hne : ∀ᶠ n in (α : Filter ℕ),
        ∀ i j : Fin (k + 1), i ≠ j → (x i).rep n ≠ (x j).rep n := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (h hij)
      · have hxij : (UltraAddGroup.mk (x i).rep : UltraAddGroup α G) ≠
            UltraAddGroup.mk (x j).rep := by
          rw [UltraAddGroup.mk_rep, UltraAddGroup.mk_rep]
          exact fun h ↦ hij (hinj h)
        rw [ne_eq, UltraAddGroup.mk_eq_mk_iff, ← Ultrafilter.eventually_not] at hxij
        exact hxij.mono fun _ hn _ ↦ hn
    have hex : ∀ᶠ n in (α : Filter ℕ), ∃ p : Fin (k + 1) × Fin (k + 1),
        p.1 ≠ p.2 ∧ (x p.1).rep n + (x p.2).rep n ∈ A_seq n := by
      refine (hle.and (hmem.and hne)).mono fun n ⟨hlen, hmemn, hnen⟩ ↦ ?_
      let B : Finset (G n) := Finset.univ.image fun i : Fin (k + 1) ↦ (x i).rep n
      have hBsub : B ⊆ A_seq n := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact hmemn i
      have hinj_n : Function.Injective (fun i : Fin (k + 1) ↦ (x i).rep n) := by
        intro i j hij_eq
        by_contra hij
        exact hnen i j hij hij_eq
      have hBcard : B.card = k + 1 := by
        rw [Finset.card_image_of_injective _ hinj_n, Finset.card_fin]
      obtain ⟨b₁, hb₁, b₂, hb₂, hne_b, hsum⟩ :=
        (finsetSumAvoidingNumber_le_iff.mp hlen) B hBsub hBcard
      rcases Finset.mem_image.mp hb₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hb₂ with ⟨j, _, rfl⟩
      exact ⟨(i, j), fun h ↦ hne_b (congrArg (fun l ↦ (x l).rep n) h), hsum⟩
    rw [Ultrafilter.eventually_exists_iff] at hex
    rcases hex with ⟨⟨i, j⟩, hij⟩
    rw [Filter.eventually_and] at hij
    have hij_ne : i ≠ j := hij.1.exists.choose_spec
    refine ⟨i, j, hij_ne, ?_⟩
    rw [← UltraAddGroup.mk_rep (x i), ← UltraAddGroup.mk_rep (x j), UltraAddGroup.mk_add,
      UltraFinset.mem_mk_iff]
    exact hij.2
  · intro hall
    by_contra hnot
    rw [Filter.EventuallyLE, ← Ultrafilter.eventually_not] at hnot
    have hex : ∀ᶠ n in (α : Filter ℕ), ∃ B ⊆ A_seq n, B.card = k + 1 ∧
        ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ + b₂ ∉ A_seq n := by
      refine hnot.mono fun n hn ↦ ?_
      change ¬ finsetSumAvoidingNumber (A_seq n) ≤ k at hn
      rw [finsetSumAvoidingNumber_le_iff] at hn
      push Not at hn
      exact hn
    let f : Fin (k + 1) → ∀ n : ℕ, G n := fun i n ↦
      if he : ∃ B ⊆ A_seq n, B.card = k + 1 ∧
          ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ + b₂ ∉ A_seq n then
        ((Finset.equivFinOfCardEq he.choose_spec.2.1).symm i : G n)
      else 0
    have hx : ∀ i : Fin (k + 1), UltraAddGroup.mk (f i) ∈ UltraFinset.mk A_seq := fun i ↦ by
      rw [UltraFinset.mem_mk_iff]
      refine hex.mono fun n he ↦ ?_
      dsimp only [f]
      rw [dite_eq_left he]
      exact he.choose_spec.1 ((Finset.equivFinOfCardEq he.choose_spec.2.1).symm i).2
    have hinj : Function.Injective (fun i : Fin (k + 1) ↦
        (UltraAddGroup.mk (f i) : UltraAddGroup α G)) := by
      intro i j hij
      rw [UltraAddGroup.mk_eq_mk_iff] at hij
      rcases (hex.and hij).exists with ⟨n, he, heq⟩
      dsimp only [f] at heq
      rw [dite_eq_left he, dite_eq_left he] at heq
      exact (Finset.equivFinOfCardEq he.choose_spec.2.1).symm.injective (Subtype.ext heq)
    obtain ⟨i, j, hij_ne, hsum⟩ := hall (fun i ↦ UltraAddGroup.mk (f i)) hx hinj
    rw [UltraAddGroup.mk_add, UltraFinset.mem_mk_iff] at hsum
    rcases (hex.and hsum).exists with ⟨n, he, hmem⟩
    dsimp only [f] at hmem
    rw [dite_eq_left he, dite_eq_left he] at hmem
    let e := (Finset.equivFinOfCardEq he.choose_spec.2.1).symm
    have hval_ne : (e i : G n) ≠ (e j : G n) := fun hv ↦ hij_ne (e.injective (Subtype.ext hv))
    exact he.choose_spec.2.2 (e i) (e i).2 (e j) (e j).2 hval_ne hmem

end UltraSumAvoidingNumber

/-! ### Cardinality and Density Concepts -/

section CardinalityConcepts

variable {α : Ultrafilter ℕ} {G : ℕ → Type u}

private lemma inter_comm_ultraFinset (A B : UltraFinset α G) : A ∩ B = B ∩ A := by
  rw [← UltraFinset.inf_eq_inter, ← UltraFinset.inf_eq_inter, inf_comm]

private lemma union_inter_le_ultraFinset (A₁ A₂ B : UltraFinset α G) :
    (A₁ ∪ A₂) ∩ B ≤ (A₁ ∩ B) ∪ (A₂ ∩ B) :=
  UltraFinset.ind₃ (fun A₁ A₂ B ↦ Filter.Eventually.of_forall fun _ ↦ by
    classical
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
    exact hx.1.elim (fun h ↦ Or.inl ⟨h, hx.2⟩) (fun h ↦ Or.inr ⟨h, hx.2⟩)) A₁ A₂ B

/-- An internal finite subset `A` is *small* if its nonstandard cardinality `|A|` is a standard
natural number. -/
def IsSmall (A : UltraFinset α G) : Prop :=
  ∃ n : ℕ, A.card = (n : UltraNat α)

/-- Definitional unfolding of `IsSmall`. -/
theorem isSmall_def (A : UltraFinset α G) : IsSmall A = (∃ n : ℕ, A.card = (n : UltraNat α)) :=
  rfl

theorem isSmall_iff (A : UltraFinset α G) : IsSmall A ↔ ∃ n : ℕ, A.card = (n : UltraNat α) :=
  Iff.rfl

/-- `A` is small if and only if `|A| ∈ *ℝ` is bounded. -/
theorem isSmall_iff_isBounded_rcard (A : UltraFinset α G) :
    IsSmall A ↔ IsBounded A.rcard :=
  (isBounded_toUltraReal_iff_exists_nat A.card).symm

/-- `A` is small if and only if `|A| ≤ n` for some standard natural number `n`. -/
theorem isSmall_iff_exists_le (A : UltraFinset α G) :
    IsSmall A ↔ ∃ n : ℕ, A.card ≤ (n : UltraNat α) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.le⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, _, hm⟩ := UltraNat.exists_eq_const_of_le_const hn
    exact ⟨m, hm⟩

@[simp]
theorem isSmall_empty : IsSmall (∅ : UltraFinset α G) :=
  ⟨0, UltraFinset.card_empty⟩

@[simp]
theorem isSmall_singleton (x : UltraAddGroup α G) : IsSmall ({x} : UltraFinset α G) :=
  ⟨1, UltraFinset.card_singleton x⟩

/-- Any subset of a small set is small. -/
theorem IsSmall.mono {A B : UltraFinset α G} (hAB : A ≤ B) (hB : IsSmall B) : IsSmall A := by
  rw [isSmall_iff_exists_le] at hB ⊢
  rcases hB with ⟨n, hn⟩
  exact ⟨n, (UltraFinset.card_mono hAB).trans hn⟩

/-- The union of two small sets is small. -/
theorem IsSmall.union {A B : UltraFinset α G} (hA : IsSmall A) (hB : IsSmall B) :
    IsSmall (A ∪ B) := by
  rw [isSmall_iff_exists_le] at hA hB ⊢
  rcases hA with ⟨m, hm⟩
  rcases hB with ⟨n, hn⟩
  exact ⟨m + n, (UltraFinset.card_union_le A B).trans (by push_cast; exact add_le_add hm hn)⟩

/-- An internal finite subset `A` is *large* if it is not small. -/
def IsLarge (A : UltraFinset α G) : Prop :=
  ¬ IsSmall A

/-- Definitional unfolding of `IsLarge`. -/
theorem isLarge_def (A : UltraFinset α G) : IsLarge A = ¬ IsSmall A :=
  rfl

theorem isLarge_iff_not_isSmall (A : UltraFinset α G) : IsLarge A ↔ ¬ IsSmall A :=
  Iff.rfl

/-- `A` is large if and only if `|A| ∈ *ℝ` is unbounded. -/
theorem isLarge_iff_isUnbounded_rcard (A : UltraFinset α G) :
    IsLarge A ↔ IsUnbounded A.rcard := by
  rw [isLarge_iff_not_isSmall, isSmall_iff_isBounded_rcard]
  rfl

/-- `A` is large if and only if `|A|` strictly exceeds every standard natural number. -/
theorem isLarge_iff_forall_lt (A : UltraFinset α G) :
    IsLarge A ↔ ∀ m : ℕ, (m : UltraNat α) < A.card := by
  rw [isLarge_iff_isUnbounded_rcard, UltraFinset.rcard_def, isUnbounded_toUltraReal_iff_forall_lt]

/-- Every large set is nonempty. -/
theorem IsLarge.ne_empty {A : UltraFinset α G} (hA : IsLarge A) : A ≠ ∅ := by
  rintro rfl
  exact hA isSmall_empty

/-- Every large set has strictly positive nonstandard real cardinality. -/
theorem IsLarge.rcard_pos {A : UltraFinset α G} (hA : IsLarge A) : 0 < A.rcard :=
  UltraFinset.rcard_pos_iff_ne_empty.mpr hA.ne_empty

/-- Any superset of a large set is large. -/
theorem IsLarge.mono {A B : UltraFinset α G} (hAB : A ≤ B) (hA : IsLarge A) : IsLarge B :=
  fun hB ↦ hA (hB.mono hAB)

/-- If `A` is large and `|A| = O(|B|)`, then `B` is large. -/
theorem isLarge_of_isBigO {A B : UltraFinset α G} (hA : IsLarge A)
    (hAB : IsBigO A.rcard B.rcard) : IsLarge B := by
  rw [isLarge_iff_isUnbounded_rcard] at hA ⊢
  intro ⟨C₀, hC₀⟩
  rcases hAB with ⟨C₁, hC₁, hle⟩
  refine hA ⟨C₁ * max C₀ 0, ?_⟩
  have hBle : B.rcard ≤ ((max C₀ 0 : ℝ) : UltraReal α) := by
    calc B.rcard = |B.rcard| := (UltraFinset.abs_rcard B).symm
      _ ≤ (C₀ : UltraReal α) := hC₀
      _ ≤ ((max C₀ 0 : ℝ) : UltraReal α) := Filter.Germ.const_le (le_max_left C₀ 0)
  calc |A.rcard| ≤ (C₁ : UltraReal α) * B.rcard := hle
    _ ≤ (C₁ : UltraReal α) * ((max C₀ 0 : ℝ) : UltraReal α) :=
        mul_le_mul_of_nonneg_left hBle (Filter.Germ.const_le hC₁.le)
    _ = ((C₁ * max C₀ 0 : ℝ) : UltraReal α) := (ultraReal_const_mul C₁ (max C₀ 0)).symm

/-- Two internal finite subsets `A` and `B` have *comparable size* if `|A| = O(|B|)` and
`|B| = O(|A|)`. -/
def HasComparableSize (A B : UltraFinset α G) : Prop :=
  IsBigO A.rcard B.rcard ∧ IsBigO B.rcard A.rcard

/-- Definitional unfolding of `HasComparableSize`. -/
theorem hasComparableSize_def (A B : UltraFinset α G) :
    HasComparableSize A B = (IsBigO A.rcard B.rcard ∧ IsBigO B.rcard A.rcard) :=
  rfl

theorem hasComparableSize_iff (A B : UltraFinset α G) :
    HasComparableSize A B ↔ IsBigO A.rcard B.rcard ∧ IsBigO B.rcard A.rcard :=
  Iff.rfl

/-- `HasComparableSize` is reflexive. -/
theorem HasComparableSize.refl (A : UltraFinset α G) : HasComparableSize A A :=
  ⟨IsBigO.refl (UltraFinset.rcard_nonneg A), IsBigO.refl (UltraFinset.rcard_nonneg A)⟩

/-- `HasComparableSize` is symmetric. -/
theorem HasComparableSize.symm {A B : UltraFinset α G} (h : HasComparableSize A B) :
    HasComparableSize B A :=
  ⟨h.2, h.1⟩

/-- `HasComparableSize` is transitive. -/
theorem HasComparableSize.trans {A B C : UltraFinset α G} (hAB : HasComparableSize A B)
    (hBC : HasComparableSize B C) : HasComparableSize A C :=
  ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩

/-- Sets of comparable size are simultaneously large or small. -/
theorem HasComparableSize.isLarge_iff {A B : UltraFinset α G} (h : HasComparableSize A B) :
    IsLarge A ↔ IsLarge B :=
  ⟨fun hA ↦ isLarge_of_isBigO hA h.1, fun hB ↦ isLarge_of_isBigO hB h.2⟩

/-- `A` *avoids* `B` if `|A ∩ B| = o(|B|)`. -/
def Avoids (A B : UltraFinset α G) : Prop :=
  IsLittleO (A ∩ B).rcard B.rcard

/-- Definitional unfolding of `Avoids`. -/
theorem avoids_def (A B : UltraFinset α G) : Avoids A B = IsLittleO (A ∩ B).rcard B.rcard :=
  rfl

theorem avoids_iff (A B : UltraFinset α G) : Avoids A B ↔ IsLittleO (A ∩ B).rcard B.rcard :=
  Iff.rfl

@[simp]
theorem avoids_empty_left (B : UltraFinset α G) : Avoids ∅ B := by
  have hempty : (∅ : UltraFinset α G) ∩ B = ∅ := by
    rw [← UltraFinset.inf_eq_inter, ← UltraFinset.bot_eq_empty, bot_inf_eq]
  rw [avoids_iff, hempty, UltraFinset.rcard_empty]
  exact isLittleO_zero_left B.rcard (UltraFinset.rcard_nonneg B)

@[simp]
theorem avoids_empty_right (A : UltraFinset α G) : Avoids A ∅ := by
  have hempty : A ∩ (∅ : UltraFinset α G) = ∅ := by
    rw [← UltraFinset.inf_eq_inter, ← UltraFinset.bot_eq_empty, inf_bot_eq]
  rw [avoids_iff, hempty, UltraFinset.rcard_empty]
  exact isLittleO_zero_left 0 le_rfl

/-- Passing to a subset `A₁ ≤ A₂` preserves avoidance of `B`. -/
theorem Avoids.mono_left {A₁ A₂ B : UltraFinset α G} (h : A₁ ≤ A₂) (hA : Avoids A₂ B) :
    Avoids A₁ B := by
  rw [avoids_iff] at hA ⊢
  have hinter : A₁ ∩ B ≤ A₂ ∩ B := by
    rw [← UltraFinset.inf_eq_inter, ← UltraFinset.inf_eq_inter]
    exact inf_le_inf_right B h
  exact hA.mono (UltraFinset.rcard_nonneg _) (UltraFinset.rcard_mono hinter) le_rfl

/-- Passing to a subset `B₁ ≤ B₂` with `|B₂| = O(|B₁|)` preserves avoidance by `A`. -/
theorem Avoids.mono_right_of_isBigO {A B₁ B₂ : UltraFinset α G} (hsub : B₁ ≤ B₂)
    (hbig : IsBigO B₂.rcard B₁.rcard) (hA : Avoids A B₂) :
    Avoids A B₁ := by
  rw [avoids_iff] at hA ⊢
  have hinter : A ∩ B₁ ≤ A ∩ B₂ := by
    rw [← UltraFinset.inf_eq_inter, ← UltraFinset.inf_eq_inter]
    exact inf_le_inf_left A hsub
  exact (hA.mono (UltraFinset.rcard_nonneg _) (UltraFinset.rcard_mono hinter) le_rfl).trans_isBigO
    hbig

/-- If `A₁` and `A₂` both avoid `B`, then `A₁ ∪ A₂` avoids `B`. -/
theorem Avoids.union_left {A₁ A₂ B : UltraFinset α G} (h₁ : Avoids A₁ B) (h₂ : Avoids A₂ B) :
    Avoids (A₁ ∪ A₂) B := by
  rw [avoids_iff] at h₁ h₂ ⊢
  exact (h₁.add h₂).mono (UltraFinset.rcard_nonneg _)
    ((UltraFinset.rcard_mono (union_inter_le_ultraFinset A₁ A₂ B)).trans
      (UltraFinset.rcard_union_le _ _)) le_rfl

/-- Finite union preservation of `Avoids` in its first argument. -/
theorem avoids_finset_sup_left {ι : Type*} (s : Finset ι) {F : ι → UltraFinset α G}
    {B : UltraFinset α G} (h : ∀ i ∈ s, Avoids (F i) B) :
    Avoids (s.sup F) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, UltraFinset.sup_eq_union]
    exact (h a (Finset.mem_insert_self a s)).union_left
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- `A` *occupies* `B` if `A` does not avoid `B`. -/
def Occupies (A B : UltraFinset α G) : Prop :=
  ¬ Avoids A B

/-- Definitional unfolding of `Occupies`. -/
theorem occupies_def (A B : UltraFinset α G) : Occupies A B = ¬ Avoids A B :=
  rfl

theorem occupies_iff_not_avoids (A B : UltraFinset α G) : Occupies A B ↔ ¬ Avoids A B :=
  Iff.rfl

@[simp]
theorem not_occupies_empty_left (B : UltraFinset α G) : ¬ Occupies ∅ B := by
  rw [occupies_iff_not_avoids, not_not]
  exact avoids_empty_left B

@[simp]
theorem not_occupies_empty_right (A : UltraFinset α G) : ¬ Occupies A ∅ := by
  rw [occupies_iff_not_avoids, not_not]
  exact avoids_empty_right A

/-- Quantitative characterization of `Occupies`: `A` occupies `B` if and only if `B ≠ ∅` and
`|A ∩ B| ≥ c |B|` for some standard real `c > 0`. -/
theorem occupies_iff_exists_pos_mul_le (A B : UltraFinset α G) :
    Occupies A B ↔
      B ≠ ∅ ∧ ∃ c : ℝ, 0 < c ∧ (c : UltraReal α) * B.rcard ≤ (A ∩ B).rcard := by
  by_cases hB : B = ∅
  · subst hB
    simp
  · have hBpos : 0 < B.rcard := UltraFinset.rcard_pos_iff_ne_empty.mpr hB
    rw [occupies_iff_not_avoids, avoids_iff,
      not_isLittleO_iff_exists_pos_mul_le (UltraFinset.rcard_nonneg _) hBpos]
    exact ⟨fun h ↦ ⟨hB, h⟩, fun h ↦ h.2⟩

/-- Asymptotic `IsBigO` characterization of `Occupies`: `A` occupies `B` if and only if `B ≠ ∅`
and `|B| = O(|A ∩ B|)`. -/
theorem occupies_iff_isBigO (A B : UltraFinset α G) :
    Occupies A B ↔ B ≠ ∅ ∧ IsBigO B.rcard (A ∩ B).rcard := by
  rw [occupies_iff_exists_pos_mul_le]
  constructor
  · rintro ⟨hB, c, hc, hle⟩
    refine ⟨hB, 1 / c, one_div_pos.mpr hc, ?_⟩
    rw [UltraFinset.abs_rcard]
    have hcinv : (0 : UltraReal α) ≤ ((1 / c : ℝ) : UltraReal α) :=
      Filter.Germ.const_le (one_div_pos.mpr hc).le
    calc B.rcard
        = ((1 / c * c : ℝ) : UltraReal α) * B.rcard := by
          rw [one_div_mul_cancel hc.ne', ultraReal_const_one, one_mul]
      _ = ((1 / c : ℝ) : UltraReal α) * ((c : UltraReal α) * B.rcard) := by
          rw [ultraReal_const_mul, mul_assoc]
      _ ≤ ((1 / c : ℝ) : UltraReal α) * (A ∩ B).rcard :=
          mul_le_mul_of_nonneg_left hle hcinv
  · rintro ⟨hB, C, hC, hle⟩
    refine ⟨hB, 1 / C, one_div_pos.mpr hC, ?_⟩
    rw [UltraFinset.abs_rcard] at hle
    have hCinv : (0 : UltraReal α) ≤ ((1 / C : ℝ) : UltraReal α) :=
      Filter.Germ.const_le (one_div_pos.mpr hC).le
    calc ((1 / C : ℝ) : UltraReal α) * B.rcard
        ≤ ((1 / C : ℝ) : UltraReal α) * ((C : UltraReal α) * (A ∩ B).rcard) :=
          mul_le_mul_of_nonneg_left hle hCinv
      _ = ((1 / C * C : ℝ) : UltraReal α) * (A ∩ B).rcard := by
          rw [← mul_assoc, ← ultraReal_const_mul]
      _ = (A ∩ B).rcard := by
          rw [one_div_mul_cancel hC.ne', ultraReal_const_one, one_mul]

/-- If `A` occupies `B`, then `B` is nonempty. -/
theorem Occupies.ne_empty_right {A B : UltraFinset α G} (h : Occupies A B) : B ≠ ∅ :=
  ((occupies_iff_exists_pos_mul_le A B).mp h).1

/-- If `A` occupies `B`, then `A` is nonempty. -/
theorem Occupies.ne_empty_left {A B : UltraFinset α G} (h : Occupies A B) : A ≠ ∅ := by
  rintro rfl
  exact not_occupies_empty_left B h

/-- Enlarging `A` preserves occupation of `B`. -/
theorem Occupies.mono_left {A₁ A₂ B : UltraFinset α G} (h : A₁ ≤ A₂) (hA : Occupies A₁ B) :
    Occupies A₂ B := by
  rw [occupies_iff_not_avoids] at hA ⊢
  exact fun hav ↦ hA (hav.mono_left h)

/-- If `A` occupies `B`, then `A ∩ B` and `B` have comparable size. -/
theorem Occupies.hasComparableSize_inter {A B : UltraFinset α G} (h : Occupies A B) :
    HasComparableSize (A ∩ B) B := by
  have hinter : A ∩ B ≤ B := by rw [← UltraFinset.inf_eq_inter]; exact inf_le_right
  exact ⟨IsBigO.of_le (UltraFinset.rcard_nonneg _) (UltraFinset.rcard_mono hinter),
    ((occupies_iff_isBigO A B).mp h).2⟩

/-- If `B` is large and `A` occupies `B`, then `A ∩ B` is large. -/
theorem Occupies.isLarge_inter {A B : UltraFinset α G} (hB : IsLarge B) (h : Occupies A B) :
    IsLarge (A ∩ B) :=
  h.hasComparableSize_inter.isLarge_iff.mpr hB

/-- Two internal finite subsets `A` and `B` are *commensurate* if they occupy each other. -/
def Commensurate (A B : UltraFinset α G) : Prop :=
  Occupies A B ∧ Occupies B A

/-- Definitional unfolding of `Commensurate`. -/
theorem commensurate_def (A B : UltraFinset α G) :
    Commensurate A B = (Occupies A B ∧ Occupies B A) :=
  rfl

theorem commensurate_iff (A B : UltraFinset α G) :
    Commensurate A B ↔ Occupies A B ∧ Occupies B A :=
  Iff.rfl

/-- `Commensurate` is symmetric. -/
theorem Commensurate.symm {A B : UltraFinset α G} (h : Commensurate A B) : Commensurate B A :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for `Commensurate`. -/
theorem commensurate_comm (A B : UltraFinset α G) : Commensurate A B ↔ Commensurate B A :=
  ⟨Commensurate.symm, Commensurate.symm⟩

/-- Commensurate sets have comparable size. -/
theorem Commensurate.hasComparableSize {A B : UltraFinset α G} (h : Commensurate A B) :
    HasComparableSize A B := by
  have h1 : HasComparableSize (A ∩ B) B := h.1.hasComparableSize_inter
  have h2 : HasComparableSize (A ∩ B) A := by
    rw [inter_comm_ultraFinset]
    exact h.2.hasComparableSize_inter
  exact h2.symm.trans h1

/-- Commensurate sets are simultaneously large or small. -/
theorem Commensurate.isLarge_iff {A B : UltraFinset α G} (h : Commensurate A B) :
    IsLarge A ↔ IsLarge B :=
  h.hasComparableSize.isLarge_iff

/-- If `A` and `B` are commensurate, `IsLarge A ↔ IsLarge B`. -/
theorem isLarge_of_commensurate {A B : UltraFinset α G} (h : Commensurate A B) :
    IsLarge A ↔ IsLarge B :=
  h.isLarge_iff

/-- Any nonempty subset `A ≤ B` satisfying `|B| = O(|A|)` is commensurate with `B`. -/
theorem commensurate_of_le_of_isBigO {A B : UltraFinset α G} (hne : A ≠ ∅) (hle : A ≤ B)
    (hbig : IsBigO B.rcard A.rcard) : Commensurate A B := by
  have hinter : A ∩ B = A := by rw [← UltraFinset.inf_eq_inter]; exact inf_of_le_left hle
  have hBne : B ≠ ∅ := by
    rintro rfl
    exact hne (le_bot_iff.mp hle)
  refine ⟨(occupies_iff_isBigO A B).mpr ⟨hBne, hinter.symm ▸ hbig⟩,
    (occupies_iff_isBigO B A).mpr ⟨hne, ?_⟩⟩
  rw [inter_comm_ultraFinset, hinter]
  exact IsBigO.refl (UltraFinset.rcard_nonneg A)

/-- Two internal finite subsets `A` and `B` are *transverse* if they avoid each other. -/
def Transverse (A B : UltraFinset α G) : Prop :=
  Avoids A B ∧ Avoids B A

/-- Definitional unfolding of `Transverse`. -/
theorem transverse_def (A B : UltraFinset α G) : Transverse A B = (Avoids A B ∧ Avoids B A) :=
  rfl

theorem transverse_iff (A B : UltraFinset α G) : Transverse A B ↔ Avoids A B ∧ Avoids B A :=
  Iff.rfl

/-- `Transverse` is symmetric. -/
theorem Transverse.symm {A B : UltraFinset α G} (h : Transverse A B) : Transverse B A :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for `Transverse`. -/
theorem transverse_comm (A B : UltraFinset α G) : Transverse A B ↔ Transverse B A :=
  ⟨Transverse.symm, Transverse.symm⟩

/-- Passing to commensurate subsets preserves `Transverse`. -/
theorem Transverse.mono_of_le_of_commensurate {A₁ B₁ A₂ B₂ : UltraFinset α G}
    (hsub₁ : A₁ ≤ B₁) (hcomm₁ : Commensurate A₁ B₁)
    (hsub₂ : A₂ ≤ B₂) (hcomm₂ : Commensurate A₂ B₂)
    (htrans : Transverse B₁ B₂) : Transverse A₁ A₂ :=
  ⟨(htrans.1.mono_left hsub₁).mono_right_of_isBigO hsub₂ hcomm₂.hasComparableSize.2,
    (htrans.2.mono_left hsub₂).mono_right_of_isBigO hsub₁ hcomm₁.hasComparableSize.2⟩

end CardinalityConcepts

/-! ### Additive, Subgroup, and Wandering Concepts -/

section AdditiveConcepts

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

/-- Every translate `x +ᵥ A` has comparable size to `A`. -/
theorem hasComparableSize_vadd (x : UltraAddGroup α G) (A : UltraFinset α G) :
    HasComparableSize (x +ᵥ A) A := by
  rw [hasComparableSize_iff, UltraFinset.rcard_vadd]
  exact HasComparableSize.refl A

/-- Simultaneous translation preserves `Avoids`. -/
theorem Avoids.vadd (z : UltraAddGroup α G) {A B : UltraFinset α G} (h : Avoids A B) :
    Avoids (z +ᵥ A) (z +ᵥ B) := by
  rw [avoids_iff, ← UltraFinset.vadd_inter, UltraFinset.rcard_vadd, UltraFinset.rcard_vadd]
  exact (avoids_iff A B).mp h

/-- Simultaneous translation preserves `Occupies`. -/
theorem Occupies.vadd (z : UltraAddGroup α G) {A B : UltraFinset α G} (h : Occupies A B) :
    Occupies (z +ᵥ A) (z +ᵥ B) := by
  rw [occupies_iff_not_avoids] at h ⊢
  intro hav
  have hback := hav.vadd (-z)
  rw [UltraFinset.vadd_assoc, UltraFinset.vadd_assoc, neg_add_cancel, UltraFinset.zero_vadd,
    UltraFinset.zero_vadd] at hback
  exact h hback

/-- Simultaneous translation preserves `Transverse`. -/
theorem Transverse.vadd (z : UltraAddGroup α G) {A B : UltraFinset α G} (h : Transverse A B) :
    Transverse (z +ᵥ A) (z +ᵥ B) :=
  ⟨h.1.vadd z, h.2.vadd z⟩

/-- An internal finite subset `A` is *somewhat sum-closed* if `φ(A)` is a standard natural
number. -/
def IsSomewhatSumClosed (A : UltraFinset α G) : Prop :=
  ∃ k : ℕ, ultraFinsetSumAvoidingNumber A = (k : UltraNat α)

/-- Definitional unfolding of `IsSomewhatSumClosed`. -/
theorem isSomewhatSumClosed_def (A : UltraFinset α G) :
    IsSomewhatSumClosed A = (∃ k : ℕ, ultraFinsetSumAvoidingNumber A = (k : UltraNat α)) :=
  rfl

theorem isSomewhatSumClosed_iff (A : UltraFinset α G) :
    IsSomewhatSumClosed A ↔ ∃ k : ℕ, ultraFinsetSumAvoidingNumber A = (k : UltraNat α) :=
  Iff.rfl

/-- `A` is somewhat sum-closed if and only if `φ(A) ∈ *ℝ` is bounded. -/
theorem isSomewhatSumClosed_iff_isBounded (A : UltraFinset α G) :
    IsSomewhatSumClosed A ↔
      IsBounded (UltraNat.toUltraReal (ultraFinsetSumAvoidingNumber A)) :=
  (isBounded_toUltraReal_iff_exists_nat (ultraFinsetSumAvoidingNumber A)).symm

/-- `A` is somewhat sum-closed if and only if `φ(A) ≤ k` for some standard natural number `k`. -/
theorem isSomewhatSumClosed_iff_exists_le (A : UltraFinset α G) :
    IsSomewhatSumClosed A ↔ ∃ k : ℕ, ultraFinsetSumAvoidingNumber A ≤ (k : UltraNat α) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.le⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, _, hm⟩ := UltraNat.exists_eq_const_of_le_const hk
    exact ⟨m, hm⟩

@[simp]
theorem isSomewhatSumClosed_empty : IsSomewhatSumClosed (∅ : UltraFinset α G) :=
  ⟨0, ultraFinsetSumAvoidingNumber_empty⟩

/-- Union of two somewhat sum-closed sets is somewhat sum-closed. -/
theorem IsSomewhatSumClosed.union {A B : UltraFinset α G} (hA : IsSomewhatSumClosed A)
    (hB : IsSomewhatSumClosed B) : IsSomewhatSumClosed (A ∪ B) := by
  rw [isSomewhatSumClosed_iff_exists_le] at hA hB ⊢
  rcases hA with ⟨k₁, hk₁⟩
  rcases hB with ⟨k₂, hk₂⟩
  exact ⟨k₁ + k₂, (ultraFinsetSumAvoidingNumber_union_le A B).trans
    (by push_cast; exact add_le_add hk₁ hk₂)⟩

/-- Intersecting a somewhat sum-closed set with an internal finite subgroup preserves
`IsSomewhatSumClosed`. -/
theorem IsSomewhatSumClosed.inter_subgroup {A : UltraFinset α G} (hA : IsSomewhatSumClosed A)
    (H : UltraAddSubgroup α G) : IsSomewhatSumClosed (A ∩ H.toUltraFinset) := by
  rw [isSomewhatSumClosed_iff_exists_le] at hA ⊢
  rcases hA with ⟨k, hk⟩
  exact ⟨k, (ultraFinsetSumAvoidingNumber_le_of_inter_subgroup A H).trans hk⟩

/-- An internal finite subset `A` has *bounded doubling* if `|A + A| = O(|A|)`. -/
def HasBoundedDoubling (A : UltraFinset α G) : Prop :=
  IsBigO (A + A).rcard A.rcard

/-- Definitional unfolding of `HasBoundedDoubling`. -/
theorem hasBoundedDoubling_def (A : UltraFinset α G) :
    HasBoundedDoubling A = IsBigO (A + A).rcard A.rcard :=
  rfl

theorem hasBoundedDoubling_iff (A : UltraFinset α G) :
    HasBoundedDoubling A ↔ IsBigO (A + A).rcard A.rcard :=
  Iff.rfl

/-- Every coset `x + H` of an internal finite subgroup `H` has bounded doubling. -/
theorem hasBoundedDoubling_coset (x : UltraAddGroup α G) (H : UltraAddSubgroup α G) :
    HasBoundedDoubling (UltraAddSubgroup.coset x H) := by
  rw [hasBoundedDoubling_iff, UltraAddSubgroup.coset_add_coset, UltraAddSubgroup.rcard_coset,
    UltraAddSubgroup.rcard_coset]
  exact IsBigO.refl (UltraFinset.rcard_nonneg _)

/-- For `1 ≤ l`, the `l`-fold iterated sumset of a coset `x + H` is `(l • x) + H`. -/
theorem iterSumset_coset {l : ℕ} (hl : 1 ≤ l) (x : UltraAddGroup α G)
    (H : UltraAddSubgroup α G) :
    UltraFinset.iterSumset l (UltraAddSubgroup.coset x H) =
      UltraAddSubgroup.coset (l • x) H := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases l.eq_zero_or_pos with rfl | hlpos
    · simp
    · rw [UltraFinset.iterSumset_succ, ih hlpos, UltraAddSubgroup.coset_add_coset, succ_nsmul]

/-- Two internal finite subgroups `H₁` and `H₂` are commensurate if and only if `H₁ + H₂` has
comparable size to both `H₁` and `H₂`. -/
theorem commensurate_subgroups_iff (H₁ H₂ : UltraAddSubgroup α G) :
    Commensurate H₁.toUltraFinset H₂.toUltraFinset ↔
      HasComparableSize (H₁ + H₂).toUltraFinset H₁.toUltraFinset ∧
        HasComparableSize (H₁ + H₂).toUltraFinset H₂.toUltraFinset := by
  have hne₁ : H₁.toUltraFinset ≠ ∅ :=
    UltraFinset.ne_empty_iff_nonempty.mpr ⟨0, zero_mem H₁⟩
  have hne₂ : H₂.toUltraFinset ≠ ∅ :=
    UltraFinset.ne_empty_iff_nonempty.mpr ⟨0, zero_mem H₂⟩
  have hpos₁ : 0 < H₁.toUltraFinset.rcard := UltraFinset.rcard_pos_iff_ne_empty.mpr hne₁
  have hpos₂ : 0 < H₂.toUltraFinset.rcard := UltraFinset.rcard_pos_iff_ne_empty.mpr hne₂
  have hpos_inf : 0 < (H₁ ⊓ H₂).toUltraFinset.rcard :=
    UltraFinset.rcard_pos_iff_ne_empty.mpr <|
      UltraFinset.ne_empty_iff_nonempty.mpr ⟨0, zero_mem (H₁ ⊓ H₂)⟩
  have hpos_add : 0 < (H₁ + H₂).toUltraFinset.rcard :=
    UltraFinset.rcard_pos_iff_ne_empty.mpr <|
      UltraFinset.ne_empty_iff_nonempty.mpr ⟨0, zero_mem (H₁ + H₂)⟩
  have hprod := UltraAddSubgroup.rcard_add_mul_rcard_inf H₁ H₂
  have hocc_iff : ∀ (A B C D : UltraReal α), 0 < A → 0 < B → 0 < C → 0 < D →
      C * D = A * B → (IsBigO B D ↔ IsBigO C A) := by
    intro A B C D hA hB hC hD heq
    constructor
    · rintro ⟨K, hK, hle⟩
      refine ⟨K, hK, ?_⟩
      rw [abs_of_pos hB] at hle
      rw [abs_of_pos hC]
      have hmul : C * B ≤ ((K : UltraReal α) * A) * B := by
        calc C * B ≤ C * ((K : UltraReal α) * D) := mul_le_mul_of_nonneg_left hle hC.le
          _ = (K : UltraReal α) * (C * D) := by ring
          _ = (K : UltraReal α) * (A * B) := by rw [heq]
          _ = ((K : UltraReal α) * A) * B := by ring
      exact le_of_mul_le_mul_right hmul hB
    · rintro ⟨K, hK, hle⟩
      refine ⟨K, hK, ?_⟩
      rw [abs_of_pos hC] at hle
      rw [abs_of_pos hB]
      have hmul : C * B ≤ C * ((K : UltraReal α) * D) := by
        calc C * B = A * B * (C / A) := by field_simp [hA.ne']
          _ = C * D * (C / A) := by rw [← heq]
          _ = C * (C * D / A) := by ring
          _ ≤ C * (((K : UltraReal α) * A) * D / A) := by
              refine mul_le_mul_of_nonneg_left ?_ hC.le
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hD.le) hA.le
          _ = C * ((K : UltraReal α) * D) := by
              congr 1; field_simp [hA.ne']
      exact le_of_mul_le_mul_left hmul hC
  have h1 := hocc_iff H₁.toUltraFinset.rcard H₂.toUltraFinset.rcard
    (H₁ + H₂).toUltraFinset.rcard (H₁ ⊓ H₂).toUltraFinset.rcard hpos₁ hpos₂ hpos_add hpos_inf hprod
  have h2 := hocc_iff H₂.toUltraFinset.rcard H₁.toUltraFinset.rcard
    (H₁ + H₂).toUltraFinset.rcard (H₁ ⊓ H₂).toUltraFinset.rcard hpos₂ hpos₁ hpos_add hpos_inf
    (by rw [mul_comm H₂.toUltraFinset.rcard, hprod])
  rw [commensurate_iff, occupies_iff_isBigO, occupies_iff_isBigO,
    inter_comm_ultraFinset H₂.toUltraFinset, ← UltraAddSubgroup.toUltraFinset_inf,
    hasComparableSize_iff, hasComparableSize_iff]
  constructor
  · rintro ⟨⟨_, hb₁⟩, ⟨_, hb₂⟩⟩
    exact ⟨⟨h1.mp hb₁, IsBigO.of_le hpos₁.le
      (UltraFinset.rcard_mono (UltraAddSubgroup.le_add_left H₁ H₂))⟩,
      ⟨h2.mp hb₂, IsBigO.of_le hpos₂.le
      (UltraFinset.rcard_mono (UltraAddSubgroup.le_add_right H₁ H₂))⟩⟩
  · rintro ⟨⟨hc₁, _⟩, ⟨hc₂, _⟩⟩
    exact ⟨⟨hne₂, h1.mpr hc₁⟩, ⟨hne₁, h2.mpr hc₂⟩⟩

/-- A sequence `B : ℕ → UltraFinset α G` is a *wandering sequence* if for every `n, m : ℕ`,
`(B n + B m) ∩ (B n + B m') = ∅` for all sufficiently large `m'`. -/
def IsWanderingSeq (B : ℕ → UltraFinset α G) : Prop :=
  ∀ n m : ℕ, ∃ M₀ : ℕ, ∀ m' : ℕ, M₀ ≤ m' → (B n + B m) ∩ (B n + B m') = ∅

/-- Definitional unfolding of `IsWanderingSeq`. -/
theorem isWanderingSeq_def (B : ℕ → UltraFinset α G) :
    IsWanderingSeq B =
      (∀ n m : ℕ, ∃ M₀ : ℕ, ∀ m' : ℕ, M₀ ≤ m' → (B n + B m) ∩ (B n + B m') = ∅) :=
  rfl

theorem isWanderingSeq_iff (B : ℕ → UltraFinset α G) :
    IsWanderingSeq B ↔
      ∀ n m : ℕ, ∃ M₀ : ℕ, ∀ m' : ℕ, M₀ ≤ m' → (B n + B m) ∩ (B n + B m') = ∅ :=
  Iff.rfl

/-- Any sequence of pairwise disjoint cosets `x_n + H` of an internal finite subgroup `H` forms a
wandering sequence. -/
theorem isWanderingSeq_coset {x : ℕ → UltraAddGroup α G} (H : UltraAddSubgroup α G)
    (hdisj : Pairwise fun n m ↦
      UltraAddSubgroup.coset (x n) H ∩ UltraAddSubgroup.coset (x m) H = ∅) :
    IsWanderingSeq (fun n ↦ UltraAddSubgroup.coset (x n) H) := by
  intro n m
  refine ⟨m + 1, fun m' hm' ↦ ?_⟩
  have hne : m ≠ m' := by omega
  rw [UltraAddSubgroup.coset_add_coset, UltraAddSubgroup.coset_add_coset,
    ← UltraFinset.disjoint_iff_inter_eq_empty]
  refine UltraAddSubgroup.coset_disjoint_of_notMem fun hmem ↦ ?_
  have hdiff : x m - x m' ∈ H := by
    have heq : (x n + x m) - (x n + x m') = x m - x m' := by abel
    rwa [← heq]
  have hcoset_eq : UltraAddSubgroup.coset (x m) H = UltraAddSubgroup.coset (x m') H :=
    UltraAddSubgroup.coset_eq_coset_iff.mpr hdiff
  have hnonempty := UltraAddSubgroup.coset_ne_empty (x m) H
  have hinter_eq :
      UltraAddSubgroup.coset (x m) H ∩ UltraAddSubgroup.coset (x m') H = ∅ := hdisj hne
  rw [hcoset_eq, ← UltraFinset.inf_eq_inter, inf_idem] at hinter_eq
  exact hnonempty (hcoset_eq.trans hinter_eq)

/-- An internal finite subset `A` has the *wandering property* if for every `n ≥ 1`,
`iterSumset n A ∩ iterSumset n' A = ∅` for all sufficiently large `n'`. -/
def HasWanderingProperty (A : UltraFinset α G) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ M₀ : ℕ, ∀ n' : ℕ, M₀ ≤ n' →
    UltraFinset.iterSumset n A ∩ UltraFinset.iterSumset n' A = ∅

/-- Definitional unfolding of `HasWanderingProperty`. -/
theorem hasWanderingProperty_def (A : UltraFinset α G) :
    HasWanderingProperty A =
      (∀ n : ℕ, 1 ≤ n → ∃ M₀ : ℕ, ∀ n' : ℕ, M₀ ≤ n' →
        UltraFinset.iterSumset n A ∩ UltraFinset.iterSumset n' A = ∅) :=
  rfl

theorem hasWanderingProperty_iff (A : UltraFinset α G) :
    HasWanderingProperty A ↔
      ∀ n : ℕ, 1 ≤ n → ∃ M₀ : ℕ, ∀ n' : ℕ, M₀ ≤ n' →
        UltraFinset.iterSumset n A ∩ UltraFinset.iterSumset n' A = ∅ :=
  Iff.rfl

/-- `A` has the wandering property if and only if `(n + 1) • A` (`1A, 2A, 3A, …`) is a wandering
sequence. -/
theorem hasWanderingProperty_iff_isWanderingSeq (A : UltraFinset α G) :
    HasWanderingProperty A ↔ IsWanderingSeq (fun n ↦ UltraFinset.iterSumset (n + 1) A) := by
  constructor
  · intro hA n m
    obtain ⟨M₀, hM₀⟩ := hA ((n + 1) + (m + 1)) (by omega)
    refine ⟨M₀, fun m' hm' ↦ ?_⟩
    rw [← UltraFinset.iterSumset_add, ← UltraFinset.iterSumset_add]
    exact hM₀ ((n + 1) + (m' + 1)) (by omega)
  · intro hseq n hn
    rcases eq_or_lt_of_le hn with rfl | hgt
    · obtain ⟨M₀, hM₀⟩ := hseq 0 0
      refine ⟨M₀ + 1, fun n' hn' ↦ ?_⟩
      ext x
      simp only [UltraFinset.mem_inter, UltraFinset.iterSumset_one,
        UltraFinset.mem_empty_iff, iff_false, not_and]
      intro hxA hxn'
      have h1 : x + x ∈ UltraFinset.iterSumset 1 A + UltraFinset.iterSumset 1 A :=
        UltraFinset.mem_add.mpr ⟨x, hxA, x, hxA, rfl⟩
      have h2 : x + x ∈ UltraFinset.iterSumset 1 A + UltraFinset.iterSumset n' A :=
        UltraFinset.mem_add.mpr ⟨x, hxA, x, hxn', rfl⟩
      have heq : n' = (n' - 1) + 1 := by omega
      have hempty :
          (UltraFinset.iterSumset 1 A + UltraFinset.iterSumset 1 A) ∩
            (UltraFinset.iterSumset 1 A + UltraFinset.iterSumset ((n' - 1) + 1) A) = ∅ :=
        hM₀ (n' - 1) (by omega)
      rw [← heq] at hempty
      have hmem : x + x ∈ (UltraFinset.iterSumset 1 A + UltraFinset.iterSumset 1 A) ∩
          (UltraFinset.iterSumset 1 A + UltraFinset.iterSumset n' A) :=
        (UltraFinset.mem_inter (x + x) _ _).mpr ⟨h1, h2⟩
      rw [hempty] at hmem
      exact UltraFinset.mem_empty_iff (x + x) hmem
    · obtain ⟨M₀, hM₀⟩ := hseq 0 (n - 2)
      refine ⟨M₀ + 2, fun n' hn' ↦ ?_⟩
      have heq₁ : 1 + (n - 2 + 1) = n := by omega
      have heq₂ : 1 + (n' - 2 + 1) = n' := by omega
      have hm :
          (UltraFinset.iterSumset 1 A + UltraFinset.iterSumset (n - 2 + 1) A) ∩
            (UltraFinset.iterSumset 1 A + UltraFinset.iterSumset (n' - 2 + 1) A) = ∅ :=
        hM₀ (n' - 2) (by omega)
      rwa [← UltraFinset.iterSumset_add, ← UltraFinset.iterSumset_add, heq₁, heq₂] at hm

/-- If `B` has the wandering property, then `(2^n) B` is a wandering sequence. -/
theorem HasWanderingProperty.isWanderingSeq_two_pow {B : UltraFinset α G}
    (hB : HasWanderingProperty B) :
    IsWanderingSeq (fun n ↦ UltraFinset.iterSumset (2 ^ n) B) := by
  intro n m
  have hpos : 1 ≤ 2 ^ n + 2 ^ m := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  obtain ⟨M₀, hM₀⟩ := hB (2 ^ n + 2 ^ m) hpos
  refine ⟨M₀, fun m' hm' ↦ ?_⟩
  rw [← UltraFinset.iterSumset_add, ← UltraFinset.iterSumset_add]
  have hlt : m' < 2 ^ m' := Nat.lt_two_pow_self
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  exact hM₀ (2 ^ n + 2 ^ m') (by omega)

/-- A coset `x + H` of an internal finite subgroup `H` has the wandering property if and only if
`n • x ∉ H` for every standard natural number `n ≥ 1`. -/
theorem hasWanderingProperty_coset_iff (x : UltraAddGroup α G) (H : UltraAddSubgroup α G) :
    HasWanderingProperty (UltraAddSubgroup.coset x H) ↔ ∀ n : ℕ, 1 ≤ n → n • x ∉ H := by
  constructor
  · intro hW n hn hnx
    obtain ⟨M₀, hM₀⟩ := hW n hn
    let n' : ℕ := (M₀ + 1) * n
    have hn'pos : 1 ≤ n' := Nat.mul_pos (Nat.succ_pos M₀) hn
    have hn'ge : M₀ ≤ n' := by
      calc M₀ ≤ M₀ + 1 := Nat.le_succ M₀
        _ = (M₀ + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (M₀ + 1) * n := Nat.mul_le_mul_left _ hn
    have h0n : (0 : UltraAddGroup α G) ∈
        UltraFinset.iterSumset n (UltraAddSubgroup.coset x H) := by
      rw [iterSumset_coset hn, UltraAddSubgroup.mem_coset_iff, zero_sub]
      exact neg_mem hnx
    have h0n' : (0 : UltraAddGroup α G) ∈
        UltraFinset.iterSumset n' (UltraAddSubgroup.coset x H) := by
      rw [iterSumset_coset hn'pos, UltraAddSubgroup.mem_coset_iff, zero_sub]
      have hn'x : n' • x ∈ H := by
        dsimp only [n']
        rw [mul_nsmul']
        exact nsmul_mem hnx (M₀ + 1)
      exact neg_mem hn'x
    have hmem : (0 : UltraAddGroup α G) ∈
        UltraFinset.iterSumset n (UltraAddSubgroup.coset x H) ∩
          UltraFinset.iterSumset n' (UltraAddSubgroup.coset x H) :=
      (UltraFinset.mem_inter 0 _ _).mpr ⟨h0n, h0n'⟩
    rw [hM₀ n' hn'ge] at hmem
    exact UltraFinset.mem_empty_iff 0 hmem
  · intro htor n hn
    refine ⟨n + 1, fun n' hn' ↦ ?_⟩
    have hn'pos : 1 ≤ n' := by omega
    rw [iterSumset_coset hn, iterSumset_coset hn'pos, inter_comm_ultraFinset,
      ← UltraFinset.disjoint_iff_inter_eq_empty]
    refine UltraAddSubgroup.coset_disjoint_of_notMem fun hdiff ↦ ?_
    have heq : n' • x - n • x = (n' - n) • x := by
      have hadd : (n' - n) + n = n' := Nat.sub_add_cancel (by omega)
      calc n' • x - n • x = ((n' - n) + n) • x - n • x := by rw [hadd]
        _ = (n' - n) • x + n • x - n • x := by rw [add_nsmul]
        _ = (n' - n) • x := add_sub_cancel_right _ _
    rw [heq] at hdiff
    exact htor (n' - n) (by omega) hdiff

end AdditiveConcepts

/-! ### Separation Example on Large vs. Commensurate Subsets -/

section SeparationExample

/-- Separation example on `*ℤ` for any nonprincipal ultrafilter `α`: the unbounded interval
`{1, …, N}` is a large subset of `{1, …, N^2}` that avoids `{1, …, N^2}` (hence is not
commensurate with `{1, …, N^2}`), while occupying itself. -/
theorem exists_large_subset_avoids_and_occupies {α : Ultrafilter ℕ}
    (hα : (α : Filter ℕ) ≤ Filter.cofinite) :
    ∃ I₁ I₂ : UltraFinset α (fun _ ↦ ℤ),
      I₁ ≤ I₂ ∧ IsLarge I₁ ∧ Avoids I₁ I₂ ∧ ¬ Commensurate I₁ I₂ ∧ Occupies I₁ I₁ := by
  have hatTop : (α : Filter ℕ) ≤ Filter.atTop := le_atTop_of_le_cofinite hα
  let emb : ℕ ↪ ℤ := ⟨fun k ↦ (k + 1 : ℤ), fun a b h ↦ by dsimp only at h; omega⟩
  let S : ℕ → Finset ℤ := fun m ↦ (Finset.range m).map emb
  let I₁ : UltraFinset α (fun _ ↦ ℤ) := UltraFinset.mk fun n ↦ S (n + 1)
  let I₂ : UltraFinset α (fun _ ↦ ℤ) := UltraFinset.mk fun n ↦ S ((n + 1) ^ 2)
  have hle : I₁ ≤ I₂ := Filter.Eventually.of_forall fun n ↦
    Finset.map_subset_map.mpr (Finset.range_mono (Nat.le_self_pow two_ne_zero (n + 1)))
  have hcard₁ : I₁.card = ((fun n ↦ n + 1) : UltraNat α) :=
    Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ by simp [S]
  have hcard₂ : I₂.card = I₁.card * I₁.card := by
    rw [hcard₁]
    exact Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun n ↦ by simp [S, sq]
  have hlarge : IsLarge I₁ := by
    rw [isLarge_iff_forall_lt, hcard₁]
    intro m
    change ((fun _ ↦ m : ℕ → ℕ) : UltraNat α) < ((fun n ↦ n + 1) : UltraNat α)
    rw [Filter.Germ.coe_lt]
    exact hatTop ((Filter.eventually_gt_atTop m).mono fun n hn ↦ by omega)
  have havoids : Avoids I₁ I₂ := by
    have hinter : I₁ ∩ I₂ = I₁ := by rw [← UltraFinset.inf_eq_inter]; exact inf_of_le_left hle
    have hrcard₂ : I₂.rcard = I₁.rcard * I₁.rcard := by
      rw [UltraFinset.rcard_def, UltraFinset.rcard_def, hcard₂, UltraNat.toUltraReal_mul]
    rw [avoids_iff, hinter, hrcard₂]
    intro ε hε
    have hpos : 0 < I₁.rcard := hlarge.rcard_pos
    have hinv := isInfinitesimal_inv_of_isUnbounded
      ((isLarge_iff_isUnbounded_rcard I₁).mp hlarge) ε hε
    rw [abs_div, abs_one, abs_of_pos hpos, div_le_iff₀ hpos] at hinv
    rw [UltraFinset.abs_rcard]
    calc I₁.rcard = 1 * I₁.rcard := (one_mul _).symm
      _ ≤ ((ε : UltraReal α) * I₁.rcard) * I₁.rcard :=
          mul_le_mul_of_nonneg_right hinv hpos.le
      _ = (ε : UltraReal α) * (I₁.rcard * I₁.rcard) := mul_assoc _ _ _
  have hocc : Occupies I₁ I₁ := by
    rw [occupies_iff_exists_pos_mul_le]
    have hinter : I₁ ∩ I₁ = I₁ := by rw [← UltraFinset.inf_eq_inter, inf_idem]
    exact ⟨hlarge.ne_empty, 1, one_pos, by rw [hinter, ultraReal_const_one, one_mul]⟩
  exact ⟨I₁, I₂, hle, hlarge, havoids, fun hc ↦ (occupies_iff_not_avoids I₁ I₂).mp hc.1 havoids,
    hocc⟩

end SeparationExample

end Papers.arxiv_1603_03068
