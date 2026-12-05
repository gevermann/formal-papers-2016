module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1603_03068.NonstandardCosets

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonstandard Pigeonhole Principle and Avoidance of Wandering Sequences and Sets

This module formalizes the quantitative and qualitative nonstandard pigeonhole principles for
somewhat sum-closed sets, the avoidance lemma for wandering sequences, and the avoidance lemma
for wandering sets from Section 2 of Terence
Tao and Van Vu, *Sum-avoiding sets in groups* (`arXiv:1603.03068`).

## Main declarations

* `Papers.arxiv_1603_03068.exists_lt_pairCount_ge_two_div_sub_infinitesimal`,
  `Papers.arxiv_1603_03068.exists_lt_pos_mul_rcard_le_pairCount`,
  `Papers.arxiv_1603_03068.exists_pos_mul_sq_le_pairCount_of_isSomewhatSumClosed`: quantitative,
  qualitative, and diagonal nonstandard pigeonhole bounds.
* `Papers.arxiv_1603_03068.exists_avoids_of_isWanderingSeq`: avoidance of a wandering sequence by
  large subsets of a somewhat sum-closed set.
* `Papers.arxiv_1603_03068.avoids_of_hasWanderingProperty`,
  `Papers.arxiv_1603_03068.avoids_self_of_hasWanderingProperty`: avoidance of sets with the
  wandering property.

## Source correspondence

Section 2 of `taovu2016.tex` (`lines 353–494`):
* `\label{pigeon}` (`lines 353–360`): `exists_lt_pairCount_ge_two_div_sub_infinitesimal`,
  `exists_lt_pos_mul_rcard_le_pairCount`, `exists_pos_mul_sq_le_pairCount_of_isSomewhatSumClosed`.
* `\label{tc}` (`lines 435–466`): `exists_avoids_of_isWanderingSeq`.
* `\label{tf}` (`lines 470–493`): `avoids_of_hasWanderingProperty`,
  `avoids_self_of_hasWanderingProperty`.

## Formalization notes

In the proof of Lemma 2.7 (`lines 480–486`), passing directly from `a₁ + a₂ ∈ A ∩ 2B` to
`a₁ + a₂ ∈ A' ∩ 2B` implicitly uses `|(A \ A') ∩ 2B| = o(|A'|)` at `l = 2`, whereas Equation (11)
only holds for sufficiently large `l ≥ L₀`. The theorem statement requires no modification:
iterating `S_n := A ∩ 2^n B` first establishes `|A ∩ 2^n B| ≫ |A'|` for all `n`, after which
Equation (11) applies to `2^{L₀ + r} B` since `2^{L₀ + r} ≥ L₀`.
-/

public section

namespace Papers.arxiv_1603_03068

open Filter
open scoped Pointwise

universe u

private lemma ultraReal_const_one {α : Ultrafilter ℕ} : ((1 : ℝ) : UltraReal α) = 1 := rfl

private lemma ultraReal_const_add {α : Ultrafilter ℕ} (a b : ℝ) :
    ((a + b : ℝ) : UltraReal α) = (a : UltraReal α) + (b : UltraReal α) := rfl

private lemma ultraReal_const_mul {α : Ultrafilter ℕ} (a b : ℝ) :
    ((a * b : ℝ) : UltraReal α) = (a : UltraReal α) * (b : UltraReal α) := rfl

private lemma ultraReal_const_div {α : Ultrafilter ℕ} (a b : ℝ) :
    ((a / b : ℝ) : UltraReal α) = (a : UltraReal α) / (b : UltraReal α) := rfl

private lemma inter_comm_ultraFinset {α : Ultrafilter ℕ} {G : ℕ → Type u}
    (A B : UltraFinset α G) : A ∩ B = B ∩ A := by
  rw [← UltraFinset.inf_eq_inter, ← UltraFinset.inf_eq_inter, inf_comm]

private lemma one_le_of_sumAvoidingNumber_eq_natCast {α : Ultrafilter ℕ} {G : ℕ → Type u}
    [∀ n, AddCommGroup (G n)] {A : UltraFinset α G} (hAne : A ≠ ∅) {k : ℕ}
    (hk : ultraFinsetSumAvoidingNumber A = (k : UltraNat α)) : 1 ≤ k := by
  by_contra hk0
  have hk_zero : k = 0 := by omega
  subst hk_zero
  have h1 := one_le_ultraFinsetSumAvoidingNumber_of_ne_empty hAne
  rw [hk] at h1
  have hreal := UltraNat.toUltraReal_le_iff.mpr h1
  rw [UltraNat.toUltraReal_one, UltraNat.toUltraReal_natCast, Nat.cast_zero] at hreal
  have h01 : (0 : UltraReal α) < 1 := by
    rw [← ultraReal_const_one]
    exact Filter.Germ.const_lt zero_lt_one
  exact (not_lt_of_ge hreal) h01

/-! ### Nonstandard Pigeonhole Principle -/

section Pigeonhole

private lemma card_lt_pairs_mul_two (k : ℕ) :
    2 * (Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2)).card =
      k * (k + 1) := by
  let U : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ
  let S := U.filter fun p ↦ p.1 < p.2
  let S' := U.filter fun p ↦ p.2 < p.1
  let D := U.filter fun p ↦ p.1 = p.2
  have hswap : S'.card = S.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p _ q _ hpq ↦ ?_)
      (fun p hp ↦ ?_)
    · simp only [S, S', U, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.2 hpq.1
    · simp only [S, S', U, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(p.2, p.1), hp, rfl⟩
  have hdiag : D.card = k + 1 := by
    have hbij : D.card = (Finset.univ : Finset (Fin (k + 1))).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p hp q hq hpq ↦ ?_) (fun i _ ↦ ⟨(i, i), by simp [D, U], rfl⟩)
      simp only [D, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact Prod.ext hpq (hp.symm.trans (hpq.trans hq))
    exact hbij.trans (by simp)
  have hdisj₁ : Disjoint S S' := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj₂ : Disjoint (S ∪ S') D := by
    rw [Finset.disjoint_iff_ne]
    intro p hp q hq hpq
    subst hpq
    simp only [S, S', D, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    rcases hp with h | h <;> exact (ne_of_lt h) (hq ▸ rfl)
  have hcov : (S ∪ S') ∪ D = U := by
    ext p
    simp only [S, S', D, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have hUcard : U.card = (k + 1) * (k + 1) := by simp [U]
  have hsum : S.card + S'.card + D.card = (k + 1) * (k + 1) := by
    rw [← Finset.card_union_of_disjoint hdisj₁, ← Finset.card_union_of_disjoint hdisj₂, hcov,
      hUcard]
  have hpoly : (k + 1) * (k + 1) = k * (k + 1) + (k + 1) := by ring
  rw [hswap, hdiag, hpoly] at hsum
  change 2 * S.card = k * (k + 1)
  omega

private lemma prod_card_le_sum_pairs {H : Type u} [AddCommGroup H]
    {k : ℕ} {A : Finset H} (hA : finsetSumAvoidingNumber A ≤ k)
    (F : Fin (k + 1) → Finset H) (hFA : ∀ i, F i ⊆ A) :
    ∏ l : Fin (k + 1), (F l).card ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2),
        ((∏ l ∈ Finset.univ.erase p.1, (F l).card) +
          UltraFinset.finsetPairCount (F p.1) (F p.2) A *
            ∏ l ∈ (Finset.univ.erase p.1).erase p.2, (F l).card) := by
  classical
  have card_piFinset_double_update : ∀ {i j : Fin (k + 1)}, i ≠ j → ∀ a b : H,
      (Fintype.piFinset (Function.update (Function.update F i {a}) j {b})).card =
        ∏ l ∈ (Finset.univ.erase i).erase j, (F l).card := by
    intro i j hij a b
    rw [Fintype.card_piFinset]
    let g : Fin (k + 1) → ℕ :=
      fun l ↦ (Function.update (Function.update F i {a}) j {b} l).card
    change ∏ l ∈ Finset.univ, g l = _
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j)]
    have hj : g j = 1 := by simp [g]
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase j) g hi_mem]
    have hi : g i = 1 := by simp [g, hij]
    rw [hj, hi, one_mul, one_mul, Finset.erase_right_comm]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_erase] at hl
    simp [g, hl.1, hl.2.1]
  let P := Fintype.piFinset F
  let S := Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2)
  have hcov : P ⊆ S.biUnion (fun p ↦
      P.filter (fun t ↦ t p.1 = t p.2) ∪ P.filter (fun t ↦ t p.1 + t p.2 ∈ A)) := by
    intro t ht
    rw [Finset.mem_biUnion]
    by_cases hinj : Function.Injective t
    · let B : Finset H := Finset.univ.image t
      have hBsub : B ⊆ A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
        exact hFA l (Fintype.mem_piFinset.mp ht l)
      have hBcard : B.card = k + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      obtain ⟨b₁, hb₁, b₂, hb₂, hne, hsum⟩ :=
        (finsetSumAvoidingNumber_le_iff.mp hA) B hBsub hBcard
      rcases Finset.mem_image.mp hb₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hb₂ with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ hne (congrArg t h)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hsum⟩)
      · refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, by rwa [add_comm]⟩)
    · rw [Function.Injective] at hinj
      push Not at hinj
      rcases hinj with ⟨i, j, heq, hij⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, heq⟩)
      · refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, heq.symm⟩)
  rw [← Fintype.card_piFinset F]
  calc P.card
      ≤ (S.biUnion (fun p ↦ P.filter (fun t ↦ t p.1 = t p.2) ∪
          P.filter (fun t ↦ t p.1 + t p.2 ∈ A))).card := Finset.card_le_card hcov
    _ ≤ ∑ p ∈ S, ((P.filter (fun t ↦ t p.1 = t p.2)).card +
          (P.filter (fun t ↦ t p.1 + t p.2 ∈ A)).card) :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_union_le _ _)
    _ ≤ ∑ p ∈ S, ((∏ l ∈ Finset.univ.erase p.1, (F l).card) +
          UltraFinset.finsetPairCount (F p.1) (F p.2) A *
            ∏ l ∈ (Finset.univ.erase p.1).erase p.2, (F l).card) := by
        refine Finset.sum_le_sum fun p hp ↦ add_le_add ?_ ?_
        · have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
          have hsub₁ : P.filter (fun t ↦ t p.1 = t p.2) ⊆
              (F p.2).biUnion (fun b ↦
                Fintype.piFinset (Function.update (Function.update F p.1 {b}) p.2 {b})) := by
            intro t ht
            rw [Finset.mem_filter] at ht
            rw [Finset.mem_biUnion]
            refine ⟨t p.2, Fintype.mem_piFinset.mp ht.1 p.2, Fintype.mem_piFinset.mpr fun l ↦ ?_⟩
            by_cases hl₂ : l = p.2
            · subst hl₂; simp
            · by_cases hl₁ : l = p.1
              · subst hl₁; simp [hij, ht.2]
              · simp [hl₂, hl₁, Fintype.mem_piFinset.mp ht.1 l]
          calc (P.filter (fun t ↦ t p.1 = t p.2)).card
              ≤ ∑ b ∈ F p.2, (Fintype.piFinset
                  (Function.update (Function.update F p.1 {b}) p.2 {b})).card :=
                (Finset.card_le_card hsub₁).trans Finset.card_biUnion_le
            _ = (F p.2).card * ∏ l ∈ (Finset.univ.erase p.1).erase p.2, (F l).card := by
                have hconst : ∀ b ∈ F p.2, (Fintype.piFinset
                    (Function.update (Function.update F p.1 {b}) p.2 {b})).card =
                    ∏ l ∈ (Finset.univ.erase p.1).erase p.2, (F l).card :=
                  fun b _ ↦ card_piFinset_double_update hij b b
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
            _ = ∏ l ∈ Finset.univ.erase p.1, (F l).card :=
                Finset.mul_prod_erase (Finset.univ.erase p.1) (fun l ↦ (F l).card)
                  (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ p.2⟩)
        · have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
          have hsub₂ : P.filter (fun t ↦ t p.1 + t p.2 ∈ A) ⊆
              (F p.1).biUnion (fun a ↦ ((a +ᵥ F p.2) ∩ A).biUnion (fun z ↦
                Fintype.piFinset (Function.update (Function.update F p.1 {a}) p.2 {z - a}))) := by
            intro t ht
            rw [Finset.mem_filter] at ht
            rw [Finset.mem_biUnion]
            refine ⟨t p.1, Fintype.mem_piFinset.mp ht.1 p.1, ?_⟩
            rw [Finset.mem_biUnion]
            refine ⟨t p.1 + t p.2, Finset.mem_inter.mpr
              ⟨Finset.mem_vadd_finset.mpr ⟨t p.2, Fintype.mem_piFinset.mp ht.1 p.2,
                by simp [vadd_eq_add]⟩, ht.2⟩,
              Fintype.mem_piFinset.mpr fun l ↦ ?_⟩
            by_cases hl₂ : l = p.2
            · subst hl₂; simp
            · by_cases hl₁ : l = p.1
              · subst hl₁; simp [hij]
              · simp [hl₂, hl₁, Fintype.mem_piFinset.mp ht.1 l]
          calc (P.filter (fun t ↦ t p.1 + t p.2 ∈ A)).card
              ≤ ∑ a ∈ F p.1, ∑ z ∈ (a +ᵥ F p.2) ∩ A, (Fintype.piFinset
                  (Function.update (Function.update F p.1 {a}) p.2 {z - a})).card := by
                refine (Finset.card_le_card hsub₂).trans (Finset.card_biUnion_le.trans ?_)
                exact Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
            _ = ∑ a ∈ F p.1, ((a +ᵥ F p.2) ∩ A).card *
                  ∏ l ∈ (Finset.univ.erase p.1).erase p.2, (F l).card := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                have hconst : ∀ z ∈ (a +ᵥ F p.2) ∩ A, (Fintype.piFinset
                    (Function.update (Function.update F p.1 {a}) p.2 {z - a})).card =
                    ∏ l ∈ (Finset.univ.erase p.1).erase p.2, (F l).card :=
                  fun z _ ↦ card_piFinset_double_update hij a (z - a)
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
            _ = UltraFinset.finsetPairCount (F p.1) (F p.2) A *
                  ∏ l ∈ (Finset.univ.erase p.1).erase p.2, (F l).card := by
                rw [← Finset.sum_mul, ← UltraFinset.finsetPairCount_eq_sum]

private lemma germ_coe_prod {α : Ultrafilter ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ) :
    (((fun n ↦ ∏ i ∈ s, f i n) : ℕ → ℕ) : UltraNat α) =
      ∏ i ∈ s, ((f i : ℕ → ℕ) : UltraNat α) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    change (((f a * fun n ↦ ∏ i ∈ s, f i n) : ℕ → ℕ) : UltraNat α) = _
    rw [Filter.Germ.coe_mul, ih]

private lemma germ_coe_sum {α : Ultrafilter ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ) :
    (((fun n ↦ ∑ i ∈ s, f i n) : ℕ → ℕ) : UltraNat α) =
      ∑ i ∈ s, ((f i : ℕ → ℕ) : UltraNat α) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    change (((f a + fun n ↦ ∑ i ∈ s, f i n) : ℕ → ℕ) : UltraNat α) = _
    rw [Filter.Germ.coe_add, ih]

private lemma toUltraReal_prod {α : Ultrafilter ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → UltraNat α) :
    UltraNat.toUltraReal (∏ i ∈ s, f i) = ∏ i ∈ s, UltraNat.toUltraReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact UltraNat.toUltraReal_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, UltraNat.toUltraReal_mul, ih]

private lemma toUltraReal_sum {α : Ultrafilter ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → UltraNat α) :
    UltraNat.toUltraReal (∑ i ∈ s, f i) = ∑ i ∈ s, UltraNat.toUltraReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact UltraNat.toUltraReal_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, UltraNat.toUltraReal_add, ih]

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

private lemma one_le_sum_inv_add_pairCount_div {k : ℕ}
    {A : UltraFinset α G} (hA : ultraFinsetSumAvoidingNumber A ≤ (k : UltraNat α))
    {F : Fin (k + 1) → UltraFinset α G} (hFA : ∀ i, F i ≤ A)
    (hFpos : ∀ l : Fin (k + 1), 0 < (F l).rcard) :
    (1 : UltraReal α) ≤
      ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2),
        (1 / (F p.1).rcard +
          UltraNat.toUltraReal (UltraFinset.pairCount (F p.1) (F p.2) A) /
            ((F p.1).rcard * (F p.2).rcard)) := by
  let S := Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2)
  have hPpos : 0 < ∏ l : Fin (k + 1), (F l).rcard := Finset.prod_pos fun l _ ↦ hFpos l
  have hA_ev : ∀ᶠ n in (α : Filter ℕ), finsetSumAvoidingNumber (A.rep n) ≤ k := by
    have hA' := hA
    rw [← UltraFinset.mk_rep A, ultraFinsetSumAvoidingNumber_mk,
      ← Filter.Germ.natCast_def k, Filter.Germ.coe_le] at hA'
    exact hA'
  have hF_ev : ∀ᶠ n in (α : Filter ℕ), ∀ i : Fin (k + 1), (F i).rep n ⊆ A.rep n := by
    rw [Filter.eventually_all]
    intro i
    have hi := hFA i
    rwa [← UltraFinset.mk_rep (F i), ← UltraFinset.mk_rep A, UltraFinset.le_mk_iff] at hi
  have hnat_le : ∏ l : Fin (k + 1), (F l).card ≤
      ∑ p ∈ S, ((∏ l ∈ Finset.univ.erase p.1, (F l).card) +
        UltraFinset.pairCount (F p.1) (F p.2) A *
          ∏ l ∈ (Finset.univ.erase p.1).erase p.2, (F l).card) := by
    have hcard_eq : ∀ l : Fin (k + 1),
        (F l).card = ((fun n ↦ ((F l).rep n).card) : UltraNat α) := fun l ↦ by
      conv_lhs => rw [← UltraFinset.mk_rep (F l), UltraFinset.card_mk]
    have hpc_eq : ∀ i j : Fin (k + 1), UltraFinset.pairCount (F i) (F j) A =
        ((fun n ↦ UltraFinset.finsetPairCount ((F i).rep n) ((F j).rep n) (A.rep n)) :
          UltraNat α) :=
      fun i j ↦ by
        conv_lhs => rw [← UltraFinset.mk_rep (F i), ← UltraFinset.mk_rep (F j),
          ← UltraFinset.mk_rep A, UltraFinset.pairCount_mk]
    simp_rw [hcard_eq, hpc_eq, ← germ_coe_prod, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_add,
      ← germ_coe_sum]
    rw [Filter.Germ.coe_le]
    exact (hA_ev.and hF_ev).mono fun n ⟨hAn, hFn⟩ ↦
      prod_card_le_sum_pairs hAn (fun i ↦ (F i).rep n) hFn
  have hreal_le : ∏ l : Fin (k + 1), (F l).rcard ≤
      ∑ p ∈ S, ((∏ l ∈ Finset.univ.erase p.1, (F l).rcard) +
        UltraNat.toUltraReal (UltraFinset.pairCount (F p.1) (F p.2) A) *
          ∏ l ∈ (Finset.univ.erase p.1).erase p.2, (F l).rcard) := by
    have := UltraNat.toUltraReal_le_iff.mpr hnat_le
    simpa only [toUltraReal_prod, toUltraReal_sum, UltraNat.toUltraReal_add,
      UltraNat.toUltraReal_mul, UltraFinset.rcard_def] using this
  let P := ∏ l : Fin (k + 1), (F l).rcard
  have h1 : (1 : UltraReal α) ≤
      (∑ p ∈ S, ((∏ l ∈ Finset.univ.erase p.1, (F l).rcard) +
        UltraNat.toUltraReal (UltraFinset.pairCount (F p.1) (F p.2) A) *
          ∏ l ∈ (Finset.univ.erase p.1).erase p.2, (F l).rcard)) / P := by
    rw [le_div_iff₀ hPpos, one_mul]
    exact hreal_le
  refine h1.trans_eq ?_
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← div_eq_mul_inv]
  have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
  have hP₁ : P = (F p.1).rcard * ∏ l ∈ Finset.univ.erase p.1, (F l).rcard :=
    (Finset.mul_prod_erase Finset.univ (fun l ↦ (F l).rcard) (Finset.mem_univ p.1)).symm
  have hP₂ : ∏ l ∈ Finset.univ.erase p.1, (F l).rcard =
      (F p.2).rcard * ∏ l ∈ (Finset.univ.erase p.1).erase p.2, (F l).rcard :=
    (Finset.mul_prod_erase (Finset.univ.erase p.1) (fun l ↦ (F l).rcard)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ p.2⟩)).symm
  have hp1_ne : (F p.1).rcard ≠ 0 := (hFpos p.1).ne'
  have hp2_ne : (F p.2).rcard ≠ 0 := (hFpos p.2).ne'
  have hprod1_ne : (∏ l ∈ Finset.univ.erase p.1, (F l).rcard) ≠ 0 :=
    (Finset.prod_pos fun l _ ↦ hFpos l).ne'
  have hprod2_ne : (∏ l ∈ (Finset.univ.erase p.1).erase p.2, (F l).rcard) ≠ 0 :=
    (Finset.prod_pos fun l _ ↦ hFpos l).ne'
  rw [add_div]
  congr 1
  · rw [hP₁]
    field_simp [hp1_ne, hprod1_ne]
  · rw [hP₁, hP₂]
    field_simp [hp1_ne, hp2_ne, hprod2_ne]

/-- Quantitative nonstandard pigeonhole principle: if `φ(A) ≤ k` (`1 ≤ k`) and
`F : Fin (k + 1) → UltraFinset α G` satisfies `F i ≤ A` for all `i` with `F i` large for all
`i < k`, then some pair `i < j` has `pairCount (F i) (F j) A ≥ (2 / (k (k + 1)) - δ) |F i| |F j|`
for an infinitesimal `δ ∈ *ℝ`. -/
theorem exists_lt_pairCount_ge_two_div_sub_infinitesimal {k : ℕ} (hk : 1 ≤ k)
    {A : UltraFinset α G} (hA : ultraFinsetSumAvoidingNumber A ≤ (k : UltraNat α))
    {F : Fin (k + 1) → UltraFinset α G} (hFA : ∀ i, F i ≤ A)
    (hLarge : ∀ i : Fin (k + 1), i.1 < k → IsLarge (F i)) :
    ∃ i j : Fin (k + 1), i < j ∧ ∃ δ : UltraReal α, IsInfinitesimal δ ∧
      ((((2 : ℝ) / (k * (k + 1) : ℝ) : ℝ) : UltraReal α) - δ) *
        ((F i).rcard * (F j).rcard) ≤
        UltraNat.toUltraReal (UltraFinset.pairCount (F i) (F j) A) := by
  by_cases hlast : F (Fin.last k) = ∅
  · refine ⟨⟨0, by omega⟩, Fin.last k, Fin.mk_lt_of_lt_val hk, 0, isInfinitesimal_zero, ?_⟩
    rw [hlast, UltraFinset.rcard_empty, mul_zero, mul_zero]
    exact UltraNat.toUltraReal_nonneg _
  · have hFpos : ∀ l : Fin (k + 1), 0 < (F l).rcard := fun l ↦ by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ l.2) with hlt | heq
      · exact (hLarge l hlt).rcard_pos
      · have hl : l = Fin.last k := Fin.ext heq
        rw [hl]
        exact UltraFinset.rcard_pos_iff_ne_empty.mpr hlast
    let S := Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2)
    have hdiv_le := one_le_sum_inv_add_pairCount_div hA hFA hFpos
    change (1 : UltraReal α) ≤ ∑ p ∈ S, _ at hdiv_le
    rw [Finset.sum_add_distrib] at hdiv_le
    let η : UltraReal α := ∑ p ∈ S, 1 / (F p.1).rcard
    have hη : IsInfinitesimal η := by
      refine IsInfinitesimal.sum S fun p hp ↦ ?_
      have hp1_lt : p.1.1 < k :=
        lt_of_lt_of_le (Finset.mem_filter.mp hp).2 (Nat.le_of_lt_succ p.2.2)
      exact isInfinitesimal_inv_of_isUnbounded
        ((isLarge_iff_isUnbounded_rcard (F p.1)).mp (hLarge p.1 hp1_lt))
    have hS_ne : S.Nonempty :=
      ⟨(⟨0, by omega⟩, Fin.last k),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_of_lt_val hk⟩⟩
    have hScard_eq : ((S.card : ℝ) : UltraReal α) =
        (((k * (k + 1) : ℝ) / 2 : ℝ) : UltraReal α) := by
      congr 1
      have h2r : (2 : ℝ) * (S.card : ℝ) = (k : ℝ) * (k + 1 : ℝ) := by
        exact_mod_cast card_lt_pairs_mul_two k
      linarith
    have hScard_upos : (0 : UltraReal α) < ((S.card : ℝ) : UltraReal α) :=
      Filter.Germ.const_lt (Nat.cast_pos.mpr hS_ne.card_pos)
    have hex_p : ∃ p ∈ S, (1 - η) / ((S.card : ℝ) : UltraReal α) ≤
        UltraNat.toUltraReal (UltraFinset.pairCount (F p.1) (F p.2) A) /
          ((F p.1).rcard * (F p.2).rcard) := by
      by_contra hno
      push Not at hno
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hS_ne hno
      have hconst_sum : (∑ _p ∈ S, (1 - η) / ((S.card : ℝ) : UltraReal α)) = 1 - η := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hnat_eq : (S.card : UltraReal α) = ((S.card : ℝ) : UltraReal α) :=
          Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl
        rw [hnat_eq, mul_div_cancel₀ _ hScard_upos.ne']
      rw [hconst_sum] at hsum_lt
      exact (not_lt_of_ge (sub_le_iff_le_add'.mpr hdiv_le)) hsum_lt
    rcases hex_p with ⟨p, hpS, hp_le⟩
    let c₀ : ℝ := 2 / (k * (k + 1) : ℝ)
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
    let δ : UltraReal α := (c₀ : UltraReal α) * η
    have hδ : IsInfinitesimal δ := by
      intro ε hε
      have hη' := hη (ε / c₀) (div_pos hε hc₀_pos)
      rw [abs_mul, abs_of_pos (Filter.Germ.const_lt hc₀_pos)]
      calc (c₀ : UltraReal α) * |η|
          ≤ (c₀ : UltraReal α) * ((ε / c₀ : ℝ) : UltraReal α) :=
            mul_le_mul_of_nonneg_left hη' (Filter.Germ.const_le hc₀_pos.le)
        _ = (ε : UltraReal α) := by
            rw [← ultraReal_const_mul, mul_div_cancel₀ _ hc₀_pos.ne']
    refine ⟨p.1, p.2, (Finset.mem_filter.mp hpS).2, δ, hδ, ?_⟩
    have hratio_eq : (1 - η) / ((S.card : ℝ) : UltraReal α) = (c₀ : UltraReal α) - δ := by
      have hkinv : (1 : UltraReal α) / ((S.card : ℝ) : UltraReal α) = (c₀ : UltraReal α) := by
        rw [hScard_eq, ← ultraReal_const_one, ← ultraReal_const_div]
        congr 1
        dsimp only [c₀]
        have hkpos : (0 : ℝ) < (k : ℝ) * (k + 1 : ℝ) := by positivity
        field_simp [hkpos.ne']
      calc (1 - η) / ((S.card : ℝ) : UltraReal α)
          = (1 / ((S.card : ℝ) : UltraReal α)) * (1 - η) := by ring
        _ = (c₀ : UltraReal α) * (1 - η) := by rw [hkinv]
        _ = (c₀ : UltraReal α) - δ := by dsimp only [δ]; ring
    rw [hratio_eq] at hp_le
    rwa [le_div_iff₀ (mul_pos (hFpos p.1) (hFpos p.2))] at hp_le

/-- Qualitative nonstandard pigeonhole principle: under the hypotheses of the quantitative
pigeonhole bound, some pair `i < j` satisfies `pairCount (F i) (F j) A ≥ c |F i| |F j|` for a
standard real `c > 0`. -/
theorem exists_lt_pos_mul_rcard_le_pairCount {k : ℕ} (hk : 1 ≤ k)
    {A : UltraFinset α G} (hA : ultraFinsetSumAvoidingNumber A ≤ (k : UltraNat α))
    {F : Fin (k + 1) → UltraFinset α G} (hFA : ∀ i, F i ≤ A)
    (hLarge : ∀ i : Fin (k + 1), i.1 < k → IsLarge (F i)) :
    ∃ i j : Fin (k + 1), i < j ∧ ∃ c : ℝ, 0 < c ∧
      (c : UltraReal α) * ((F i).rcard * (F j).rcard) ≤
        UltraNat.toUltraReal (UltraFinset.pairCount (F i) (F j) A) := by
  obtain ⟨i, j, hij, δ, hδ, hle⟩ :=
    exists_lt_pairCount_ge_two_div_sub_infinitesimal hk hA hFA hLarge
  let c : ℝ := 1 / (k * (k + 1) : ℝ)
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨i, j, hij, c, hc, ?_⟩
  have hδle : δ ≤ (c : UltraReal α) := (le_abs_self δ).trans (hδ c hc)
  have hcle : (c : UltraReal α) ≤ (((2 : ℝ) / (k * (k + 1) : ℝ) : ℝ) : UltraReal α) - δ := by
    have htwo : (((2 : ℝ) / (k * (k + 1) : ℝ) : ℝ) : UltraReal α) =
        (c : UltraReal α) + (c : UltraReal α) := by
      rw [← ultraReal_const_add]
      congr 1
      dsimp only [c]
      ring
    rw [htwo, le_sub_iff_add_le]
    exact add_le_add le_rfl hδle
  exact (mul_le_mul_of_nonneg_right hcle
    (mul_nonneg (UltraFinset.rcard_nonneg _) (UltraFinset.rcard_nonneg _))).trans hle

/-- Diagonal nonstandard pigeonhole corollary: for any large subset `A' ≤ A` of a somewhat
sum-closed set `A`, `pairCount A' A' A ≥ c |A'|^2` for some standard real `c > 0`. -/
theorem exists_pos_mul_sq_le_pairCount_of_isSomewhatSumClosed {A A' : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) (hA'sub : A' ≤ A) (hA'large : IsLarge A') :
    ∃ c : ℝ, 0 < c ∧
      (c : UltraReal α) * (A'.rcard * A'.rcard) ≤
        UltraNat.toUltraReal (UltraFinset.pairCount A' A' A) := by
  rcases hA with ⟨k, hk_eq⟩
  have hAne : A ≠ ∅ := by
    rintro rfl
    exact hA'large.ne_empty (le_bot_iff.mp hA'sub)
  have hk1 : 1 ≤ k := one_le_of_sumAvoidingNumber_eq_natCast hAne hk_eq
  obtain ⟨_, _, _, c, hc, hle⟩ := exists_lt_pos_mul_rcard_le_pairCount hk1 hk_eq.le
    (fun _ ↦ hA'sub) (fun _ _ ↦ hA'large)
  exact ⟨c, hc, hle⟩

end Pigeonhole

/-! ### Avoiding a Wandering Sequence -/

section WanderingSequenceAvoidance

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

private lemma sum_rcard_le_of_pairwise_disjoint {R : ℕ} {X : UltraFinset α G}
    {E : Fin R → UltraFinset α G} (hsub : ∀ r, E r ≤ X)
    (hdisj : Pairwise fun r₁ r₂ ↦ E r₁ ∩ E r₂ = ∅) :
    (∑ r : Fin R, (E r).rcard) ≤ X.rcard := by
  classical
  have hdisj_s : ∀ (s : Finset (Fin R)) {a : Fin R}, a ∉ s →
      Disjoint (E a) (s.sup E) := by
    intro s a ha
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact disjoint_bot_right
    | insert b s _ ih =>
      rw [Finset.mem_insert, not_or] at ha
      rw [Finset.sup_insert, UltraFinset.sup_eq_union, UltraFinset.disjoint_iff_forall_notMem]
      intro x hxa hxu
      rw [UltraFinset.mem_union] at hxu
      rcases hxu with hxb | hxs
      · have hab : Disjoint (E a) (E b) :=
          (UltraFinset.disjoint_iff_inter_eq_empty _ _).mpr (hdisj ha.1)
        exact UltraFinset.disjoint_iff_forall_notMem.mp hab x hxa hxb
      · exact UltraFinset.disjoint_iff_forall_notMem.mp (ih ha.2) x hxa hxs
  have hsum_eq : ∀ s : Finset (Fin R), (∑ r ∈ s, (E r).rcard) = (s.sup E).rcard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert, UltraFinset.sup_eq_union,
        UltraFinset.rcard_union_of_disjoint (hdisj_s s ha), ih]
  rw [hsum_eq Finset.univ]
  exact UltraFinset.rcard_mono (Finset.sup_le fun r _ ↦ hsub r)

private lemma exists_rcard_inter_add_le_of_isWanderingSeq {B : ℕ → UltraFinset α G}
    (hB : IsWanderingSeq B) {A' : UltraFinset α G} {n : ℕ}
    (hocc : Occupies (B n) A') (hA'large : IsLarge A') {c₁ : ℝ} (hc₁_pos : 0 < c₁) :
    ∃ M₁ : ℕ, ∀ m : ℕ, M₁ ≤ m →
      (A' ∩ (B n + B m)).rcard ≤ (c₁ : UltraReal α) * (B n ∩ A').rcard := by
  let D := B n ∩ A'
  have hDcomp : HasComparableSize D A' := hocc.hasComparableSize_inter
  have hDlarge : IsLarge D := hocc.isLarge_inter hA'large
  by_contra hfail
  push Not at hfail
  rcases hDcomp.2 with ⟨C, hC, hCle⟩
  rw [UltraFinset.abs_rcard] at hCle
  obtain ⟨R, hR⟩ := exists_nat_gt (C / c₁)
  have hM_list : ∀ ms : List ℕ, ∃ M_all : ℕ, ∀ m ∈ ms, ∀ m' : ℕ, M_all ≤ m' →
      (B n + B m) ∩ (B n + B m') = ∅ := by
    intro ms
    induction ms with
    | nil => exact ⟨0, by simp⟩
    | cons a ms' ih_m =>
      obtain ⟨M_a, hM_a⟩ := hB n a
      obtain ⟨M_rest, hM_rest⟩ := ih_m
      refine ⟨max M_a M_rest, fun m hm m' hm' ↦ ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm'mem
      · exact hM_a m' ((le_max_left _ _).trans hm')
      · exact hM_rest m hm'mem m' ((le_max_right _ _).trans hm')
  have hbuild : ∀ t : ℕ, ∃ ms : List ℕ, ms.length = t ∧
      (∀ m ∈ ms, (c₁ : UltraReal α) * D.rcard ≤ (A' ∩ (B n + B m)).rcard) ∧
      ms.Pairwise (fun m₁ m₂ ↦ (B n + B m₁) ∩ (B n + B m₂) = ∅) := by
    intro t
    induction t with
    | zero => exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
    | succ t ih =>
      rcases ih with ⟨ms, hlen, hge, hpw⟩
      obtain ⟨M_all, hM_all⟩ := hM_list ms
      obtain ⟨m_new, hm_ge, hm_gt⟩ := hfail M_all
      refine ⟨m_new :: ms, by simp [hlen], ?_, ?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hm_gt.le
        · exact hge m hm'
      · refine List.pairwise_cons.mpr ⟨fun m hm ↦ ?_, hpw⟩
        rw [inter_comm_ultraFinset]
        exact hM_all m hm m_new hm_ge
  obtain ⟨ms, hlen, hge, hpw⟩ := hbuild R
  let E : Fin R → UltraFinset α G := fun r ↦ A' ∩ (B n + B (ms[r.1]'(by omega)))
  have hEsub : ∀ r : Fin R, E r ≤ A' := fun r ↦ by
    dsimp only [E]; rw [← UltraFinset.inf_eq_inter]; exact inf_le_left
  have hEdisj : Pairwise fun r₁ r₂ : Fin R ↦ E r₁ ∩ E r₂ = ∅ := by
    intro r₁ r₂ hrne
    have hBdisj : (B n + B (ms[r₁.1]'(by omega))) ∩ (B n + B (ms[r₂.1]'(by omega))) = ∅ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrne) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpw r₁.1 r₂.1 (by omega) (by omega) hlt
      · rw [inter_comm_ultraFinset]
        exact List.pairwise_iff_getElem.mp hpw r₂.1 r₁.1 (by omega) (by omega) hgt
    apply le_bot_iff.mp
    rw [UltraFinset.bot_eq_empty, ← hBdisj, UltraFinset.le_iff_subset]
    intro x hx
    rw [UltraFinset.mem_inter] at hx ⊢
    exact ⟨(UltraFinset.mem_inter x _ _).mp hx.1 |>.2,
      (UltraFinset.mem_inter x _ _).mp hx.2 |>.2⟩
  have hsum_upper : (∑ r : Fin R, (E r).rcard) ≤ (C : UltraReal α) * D.rcard :=
    (sum_rcard_le_of_pairwise_disjoint hEsub hEdisj).trans hCle
  have hsum_lower : ((R : ℝ) : UltraReal α) * ((c₁ : UltraReal α) * D.rcard) ≤
      ∑ r : Fin R, (E r).rcard := by
    have h1 : ∑ _r : Fin R, (c₁ : UltraReal α) * D.rcard ≤ ∑ r : Fin R, (E r).rcard :=
      Finset.sum_le_sum fun r _ ↦ hge (ms[r.1]'(by omega)) (List.getElem_mem _)
    refine le_trans ?_ h1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hRcast : (R : UltraReal α) = ((R : ℝ) : UltraReal α) :=
      Filter.Germ.coe_eq.2 <| Filter.Eventually.of_forall fun _ ↦ rfl
    rw [hRcast]
  have hstrict : (C : UltraReal α) * D.rcard <
      ((R : ℝ) : UltraReal α) * ((c₁ : UltraReal α) * D.rcard) := by
    rw [← mul_assoc, ← ultraReal_const_mul]
    refine mul_lt_mul_of_pos_right (Filter.Germ.const_lt ?_) hDlarge.rcard_pos
    rwa [div_lt_iff₀ hc₁_pos] at hR
  exact (not_lt_of_ge (hsum_lower.trans hsum_upper)) hstrict

/-- Avoiding a wandering sequence: if `A` is somewhat sum-closed, `B` is a wandering sequence, and
`A' : ℕ → UltraFinset α G` is a sequence of large subsets of `A` such that for each `n` and all
sufficiently large `m`, `|(z + A' n) ∩ (A \ A' n) ∩ (B n + B m)| = o(|A' n|)` for all `z`, then
there exists `n : ℕ` such that `B n` avoids `A' n`. -/
theorem exists_avoids_of_isWanderingSeq {A : UltraFinset α G} (hA : IsSomewhatSumClosed A)
    {B : ℕ → UltraFinset α G} (hB : IsWanderingSeq B) {A' : ℕ → UltraFinset α G}
    (hA'sub : ∀ n, A' n ≤ A) (hA'large : ∀ n, IsLarge (A' n))
    (htrick : ∀ n : ℕ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ z : UltraAddGroup α G,
      IsLittleO ((z +ᵥ A' n) ∩ (A \ A' n) ∩ (B n + B m)).rcard (A' n).rcard) :
    ∃ n : ℕ, Avoids (B n) (A' n) := by
  by_contra hno
  push Not at hno
  have hocc : ∀ n : ℕ, Occupies (B n) (A' n) := fun n ↦
    (occupies_iff_not_avoids _ _).mpr (hno n)
  rcases hA with ⟨k, hk_eq⟩
  have hAne : A ≠ ∅ := by
    rintro rfl
    exact (hA'large 0).ne_empty (le_bot_iff.mp (hA'sub 0))
  have hk1 : 1 ≤ k := one_le_of_sumAvoidingNumber_eq_natCast hAne hk_eq
  let D : ℕ → UltraFinset α G := fun n ↦ B n ∩ A' n
  have hDcomp : ∀ n, HasComparableSize (D n) (A' n) := fun n ↦ (hocc n).hasComparableSize_inter
  have hDlarge : ∀ n, IsLarge (D n) := fun n ↦ (hocc n).isLarge_inter (hA'large n)
  have hDsubA : ∀ n, D n ≤ A := fun n ↦ by
    have hsub : D n ≤ A' n := by
      dsimp only [D]; rw [← UltraFinset.inf_eq_inter]; exact inf_le_right
    exact hsub.trans (hA'sub n)
  let c₁ : ℝ := 1 / (k * (k + 1) : ℝ)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hcombined : ∀ n : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ z : UltraAddGroup α G,
      ((z +ᵥ A' n) ∩ A ∩ (B n + B m)).rcard ≤
        ((3 / (2 * (k * (k + 1) : ℝ)) : ℝ) : UltraReal α) * (D n).rcard := by
    intro n
    obtain ⟨M₀, hM₀⟩ := htrick n
    obtain ⟨M₁, hM₁⟩ :=
      exists_rcard_inter_add_le_of_isWanderingSeq hB (hocc n) (hA'large n) hc₁_pos
    refine ⟨max M₀ M₁, fun m hm z ↦ ?_⟩
    have hcov : (z +ᵥ A' n) ∩ A ∩ (B n + B m) ≤
        (A' n ∩ (B n + B m)) ∪ ((z +ᵥ A' n) ∩ (A \ A' n) ∩ (B n + B m)) := by
      rw [UltraFinset.le_iff_subset]
      intro x hx
      rw [UltraFinset.mem_inter, UltraFinset.mem_inter] at hx
      by_cases hxA' : x ∈ A' n
      · exact (UltraFinset.mem_union x _ _).mpr
          (Or.inl ((UltraFinset.mem_inter x _ _).mpr ⟨hxA', hx.2⟩))
      · refine (UltraFinset.mem_union x _ _).mpr (Or.inr ?_)
        rw [UltraFinset.mem_inter, UltraFinset.mem_inter, UltraFinset.mem_sdiff]
        exact ⟨⟨hx.1.1, hx.1.2, hxA'⟩, hx.2⟩
    have ho : IsLittleO ((z +ᵥ A' n) ∩ (A \ A' n) ∩ (B n + B m)).rcard (D n).rcard :=
      (hM₀ m ((le_max_left _ _).trans hm) z).trans_isBigO (hDcomp n).2
    let ε : ℝ := 1 / (2 * (k * (k + 1) : ℝ))
    have hε : 0 < ε := by dsimp only [ε]; positivity
    have hpart₂ := ho ε hε
    rw [UltraFinset.abs_rcard] at hpart₂
    have hpart₁ := hM₁ m ((le_max_right _ _).trans hm)
    calc ((z +ᵥ A' n) ∩ A ∩ (B n + B m)).rcard
        ≤ (A' n ∩ (B n + B m)).rcard + ((z +ᵥ A' n) ∩ (A \ A' n) ∩ (B n + B m)).rcard :=
          (UltraFinset.rcard_mono hcov).trans (UltraFinset.rcard_union_le _ _)
      _ ≤ (c₁ : UltraReal α) * (D n).rcard + (ε : UltraReal α) * (D n).rcard :=
          add_le_add hpart₁ hpart₂
      _ = ((3 / (2 * (k * (k + 1) : ℝ)) : ℝ) : UltraReal α) * (D n).rcard := by
          have hkpos : (0 : ℝ) < (k : ℝ) * (k + 1 : ℝ) := by positivity
          rw [← add_mul, ← ultraReal_const_add]
          congr 2; dsimp only [c₁, ε]; field_simp [hkpos.ne']; ring
  let Mfn : ℕ → ℕ := fun n ↦ (hcombined n).choose
  let seq : ℕ → ℕ := fun t ↦
    Nat.rec 0 (fun _ prev ↦ max (prev + 1) ((Finset.range (prev + 1)).sup Mfn)) t
  have hseq_succ : ∀ t,
      seq (t + 1) = max (seq t + 1) ((Finset.range (seq t + 1)).sup Mfn) := fun _ ↦ rfl
  have hseq_mono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun t ↦ by
      rw [hseq_succ]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hseq_M : ∀ i j : ℕ, i < j → Mfn (seq i) ≤ seq j := by
    intro i j hij
    have hj : j = (j - 1) + 1 := by omega
    rw [hj, hseq_succ]
    have hle : seq i ≤ seq (j - 1) := hseq_mono.monotone (by omega)
    exact (Finset.le_sup (f := Mfn) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  obtain ⟨i, j, hij, δ, hδ, hpigeon⟩ :=
    exists_lt_pairCount_ge_two_div_sub_infinitesimal hk1 hk_eq.le
      (F := fun i : Fin (k + 1) ↦ D (seq i.1))
      (fun i ↦ hDsubA (seq i.1)) (fun i _ ↦ hDlarge (seq i.1))
  let M_ij : UltraReal α :=
    ((3 / (2 * (k * (k + 1) : ℝ)) : ℝ) : UltraReal α) * (D (seq i.1)).rcard
  have hM_nonneg : 0 ≤ M_ij :=
    mul_nonneg (Filter.Germ.const_le (by positivity)) (UltraFinset.rcard_nonneg _)
  have hfiber : ∀ a₂ ∈ D (seq j.1), ((a₂ +ᵥ D (seq i.1)) ∩ A).rcard ≤ M_ij := by
    intro a₂ ha₂
    have ha₂B : a₂ ∈ B (seq j.1) := ((UltraFinset.mem_inter a₂ _ _).mp ha₂).1
    have hsub : (a₂ +ᵥ D (seq i.1)) ∩ A ≤
        (a₂ +ᵥ A' (seq i.1)) ∩ A ∩ (B (seq i.1) + B (seq j.1)) := by
      rw [UltraFinset.le_iff_subset]
      intro w hw
      rw [UltraFinset.mem_inter] at hw
      rcases UltraFinset.mem_vadd.mp hw.1 with ⟨a₁, ha₁, rfl⟩
      rw [UltraFinset.mem_inter] at ha₁
      rw [UltraFinset.mem_inter, UltraFinset.mem_inter]
      refine ⟨⟨UltraFinset.mem_vadd.mpr ⟨a₁, ha₁.2, rfl⟩, hw.2⟩, ?_⟩
      rw [add_comm a₂ a₁]
      exact UltraFinset.mem_add.mpr ⟨a₁, ha₁.1, a₂, ha₂B, rfl⟩
    exact (UltraFinset.rcard_mono hsub).trans
      ((hcombined (seq i.1)).choose_spec (seq j.1) (hseq_M i.1 j.1 hij) a₂)
  have hupper : UltraNat.toUltraReal
      (UltraFinset.pairCount (D (seq i.1)) (D (seq j.1)) A) ≤
      ((3 / (2 * (k * (k + 1) : ℝ)) : ℝ) : UltraReal α) *
        ((D (seq i.1)).rcard * (D (seq j.1)).rcard) := by
    rw [UltraFinset.pairCount_comm]
    calc UltraNat.toUltraReal (UltraFinset.pairCount (D (seq j.1)) (D (seq i.1)) A)
        ≤ (D (seq j.1)).rcard * M_ij :=
          UltraFinset.pairCount_rcard_le_of_left_fiber hM_nonneg hfiber
      _ = ((3 / (2 * (k * (k + 1) : ℝ)) : ℝ) : UltraReal α) *
            ((D (seq i.1)).rcard * (D (seq j.1)).rcard) := by
          dsimp only [M_ij]; ring
  let ε' : ℝ := 1 / (4 * (k * (k + 1) : ℝ))
  have hε' : 0 < ε' := by dsimp only [ε']; positivity
  have hδ_le : δ ≤ (ε' : UltraReal α) := (le_abs_self δ).trans (hδ ε' hε')
  have hprod_pos : 0 < (D (seq i.1)).rcard * (D (seq j.1)).rcard :=
    mul_pos (hDlarge (seq i.1)).rcard_pos (hDlarge (seq j.1)).rcard_pos
  have hcoeff_lt : ((3 / (2 * (k * (k + 1) : ℝ)) : ℝ) : UltraReal α) <
      ((((2 : ℝ) / (k * (k + 1) : ℝ) : ℝ) : UltraReal α) - δ) := by
    have hkpos : (0 : ℝ) < (k : ℝ) * (k + 1 : ℝ) := by positivity
    have hlt_const : ((3 / (2 * (k * (k + 1) : ℝ)) : ℝ) : UltraReal α) <
        ((7 / (4 * (k * (k + 1) : ℝ)) : ℝ) : UltraReal α) := by
      refine Filter.Germ.const_lt ?_
      have hdiff : (7 : ℝ) / (4 * (k * (k + 1) : ℝ)) - 3 / (2 * (k * (k + 1) : ℝ)) =
          1 / (4 * (k * (k + 1) : ℝ)) := by
        field_simp [hkpos.ne']; ring
      linarith [show (0 : ℝ) < 1 / (4 * (k * (k + 1) : ℝ)) by positivity]
    have hle_const : ((7 / (4 * (k * (k + 1) : ℝ)) : ℝ) : UltraReal α) ≤
        ((((2 : ℝ) / (k * (k + 1) : ℝ) : ℝ) : UltraReal α) - δ) := by
      have hsum_eq : (((2 : ℝ) / (k * (k + 1) : ℝ) : ℝ) : UltraReal α) =
          ((7 / (4 * (k * (k + 1) : ℝ)) : ℝ) : UltraReal α) + (ε' : UltraReal α) := by
        rw [← ultraReal_const_add]
        congr 1; dsimp only [ε']; field_simp [hkpos.ne']; ring
      rw [hsum_eq, le_sub_iff_add_le]
      exact add_le_add le_rfl hδ_le
    exact hlt_const.trans_le hle_const
  exact (not_lt_of_ge (hpigeon.trans hupper)) (mul_lt_mul_of_pos_right hcoeff_lt hprod_pos)

end WanderingSequenceAvoidance

/-! ### Avoiding Wandering Sets -/

section WanderingSetAvoidance

variable {α : Ultrafilter ℕ} {G : ℕ → Type u} [∀ n, AddCommGroup (G n)]

private lemma pairCount_le_pairCount_inter_add {S₁ S₂ B₁ B₂ A : UltraFinset α G}
    (h₁ : S₁ ≤ B₁) (h₂ : S₂ ≤ B₂) :
    UltraFinset.pairCount S₁ S₂ A ≤ UltraFinset.pairCount S₁ S₂ (A ∩ (B₁ + B₂)) := by
  induction S₁ using UltraFinset.ind with | _ S₁ => ?_
  induction S₂ using UltraFinset.ind with | _ S₂ => ?_
  induction B₁ using UltraFinset.ind with | _ B₁ => ?_
  induction B₂ using UltraFinset.ind with | _ B₂ => ?_
  induction A using UltraFinset.ind with | _ A => ?_
  rw [UltraFinset.mk_add, UltraFinset.mk_inter, UltraFinset.pairCount_mk,
    UltraFinset.pairCount_mk, Filter.Germ.coe_le]
  refine (h₁.and h₂).mono fun n ⟨h1n, h2n⟩ ↦ ?_
  classical
  dsimp only
  rw [UltraFinset.finsetPairCount_eq_sum, UltraFinset.finsetPairCount_eq_sum]
  refine Finset.sum_le_sum fun a₁ ha₁ ↦ Finset.card_le_card fun z hz ↦ ?_
  rw [Finset.mem_inter, Finset.mem_vadd_finset] at hz
  rcases hz with ⟨⟨a₂, ha₂, rfl⟩, hzA⟩
  rw [Finset.mem_inter, Finset.mem_vadd_finset]
  refine ⟨⟨a₂, ha₂, rfl⟩, ?_⟩
  convert Finset.mem_inter.mpr ⟨hzA,
    (by simpa [vadd_eq_add] using Finset.add_mem_add (h1n ha₁) (h2n ha₂))⟩

private lemma exists_pos_mul_le_iterSumset_two_pow {B A A' : UltraFinset α G}
    (hA : IsSomewhatSumClosed A) (hA'sub : A' ≤ A) (hA'large : IsLarge A')
    (hocc : Occupies B A') (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      (c : UltraReal α) * A'.rcard ≤ (A ∩ UltraFinset.iterSumset (2 ^ n) B).rcard := by
  let S : ℕ → UltraFinset α G := fun m ↦ A ∩ UltraFinset.iterSumset (2 ^ m) B
  induction n with
  | zero =>
    rcases (occupies_iff_exists_pos_mul_le B A').mp hocc with ⟨_, c, hc, hcle⟩
    refine ⟨c, hc, hcle.trans (UltraFinset.rcard_mono ?_)⟩
    rw [pow_zero, UltraFinset.iterSumset_one, inter_comm_ultraFinset B A']
    rw [← UltraFinset.inf_eq_inter, ← UltraFinset.inf_eq_inter]
    exact inf_le_inf_right B hA'sub
  | succ m ih =>
    rcases ih with ⟨c_m, hc_m, hle_m⟩
    have hSm_bigO : IsBigO A'.rcard (S m).rcard := by
      refine ⟨1 / c_m, one_div_pos.mpr hc_m, ?_⟩
      rw [UltraFinset.abs_rcard]
      have hcinv : (0 : UltraReal α) ≤ ((1 / c_m : ℝ) : UltraReal α) :=
        Filter.Germ.const_le (one_div_pos.mpr hc_m).le
      calc A'.rcard = ((1 / c_m * c_m : ℝ) : UltraReal α) * A'.rcard := by
            rw [one_div_mul_cancel hc_m.ne', ultraReal_const_one, one_mul]
        _ = ((1 / c_m : ℝ) : UltraReal α) * ((c_m : UltraReal α) * A'.rcard) := by
            rw [ultraReal_const_mul, mul_assoc]
        _ ≤ ((1 / c_m : ℝ) : UltraReal α) * (S m).rcard :=
            mul_le_mul_of_nonneg_left hle_m hcinv
    have hSm_large : IsLarge (S m) := isLarge_of_isBigO hA'large hSm_bigO
    have hSm_subA : S m ≤ A := by
      dsimp only [S]; rw [← UltraFinset.inf_eq_inter]; exact inf_le_left
    have hSm_subB : S m ≤ UltraFinset.iterSumset (2 ^ m) B := by
      dsimp only [S]; rw [← UltraFinset.inf_eq_inter]; exact inf_le_right
    obtain ⟨c₀, hc₀, hpc⟩ :=
      exists_pos_mul_sq_le_pairCount_of_isSomewhatSumClosed hA hSm_subA hSm_large
    have hsum_eq : UltraFinset.iterSumset (2 ^ m) B + UltraFinset.iterSumset (2 ^ m) B =
        UltraFinset.iterSumset (2 ^ (m + 1)) B := by
      rw [← UltraFinset.iterSumset_add, pow_succ, Nat.mul_two]
    have hpc_upper : UltraFinset.pairCount (S m) (S m) A ≤ (S (m + 1)).card * (S m).card := by
      calc UltraFinset.pairCount (S m) (S m) A
          ≤ UltraFinset.pairCount (S m) (S m)
              (A ∩ (UltraFinset.iterSumset (2 ^ m) B + UltraFinset.iterSumset (2 ^ m) B)) :=
            pairCount_le_pairCount_inter_add hSm_subB hSm_subB
        _ = UltraFinset.pairCount (S m) (S m) (S (m + 1)) := by
            dsimp only [S]; rw [hsum_eq]
        _ ≤ (S (m + 1)).card * (S m).card :=
            UltraFinset.pairCount_le_target_mul_left _ _ _
    have hrcard_upper : UltraNat.toUltraReal (UltraFinset.pairCount (S m) (S m) A) ≤
        (S (m + 1)).rcard * (S m).rcard := by
      rw [UltraFinset.rcard_def, UltraFinset.rcard_def, ← UltraNat.toUltraReal_mul,
        UltraNat.toUltraReal_le_iff]
      exact hpc_upper
    have hstep : (c₀ : UltraReal α) * (S m).rcard ≤ (S (m + 1)).rcard := by
      have hmul : ((c₀ : UltraReal α) * (S m).rcard) * (S m).rcard ≤
          (S (m + 1)).rcard * (S m).rcard :=
        (mul_assoc _ _ _).trans_le (hpc.trans hrcard_upper)
      exact le_of_mul_le_mul_right hmul hSm_large.rcard_pos
    refine ⟨c₀ * c_m, mul_pos hc₀ hc_m, ?_⟩
    calc ((c₀ * c_m : ℝ) : UltraReal α) * A'.rcard
        = (c₀ : UltraReal α) * ((c_m : UltraReal α) * A'.rcard) := by
          rw [ultraReal_const_mul, mul_assoc]
      _ ≤ (c₀ : UltraReal α) * (S m).rcard :=
          mul_le_mul_of_nonneg_left hle_m (Filter.Germ.const_le hc₀.le)
      _ ≤ (S (m + 1)).rcard := hstep

/-- Avoiding wandering sets: if `B` has the wandering property, `A` is somewhat sum-closed,
`A' ≤ A` is large, and `|(A \ A') ∩ l B| = o(|A'|)` for all sufficiently large `l`, then `B`
avoids `A'`. -/
theorem avoids_of_hasWanderingProperty {B A A' : UltraFinset α G}
    (hB : HasWanderingProperty B) (hA : IsSomewhatSumClosed A)
    (hA'sub : A' ≤ A) (hA'large : IsLarge A')
    (hsmal : ∃ L₀ : ℕ, ∀ l : ℕ, L₀ ≤ l →
      IsLittleO ((A \ A') ∩ UltraFinset.iterSumset l B).rcard A'.rcard) :
    Avoids B A' := by
  by_contra hnot
  have hocc : Occupies B A' := (occupies_iff_not_avoids B A').mpr hnot
  rcases hsmal with ⟨L₀, hL₀⟩
  let B' : ℕ → UltraFinset α G := fun r ↦ UltraFinset.iterSumset (2 ^ (L₀ + r)) B
  have hB'_wand : IsWanderingSeq B' := by
    intro r m
    obtain ⟨M₀, hM₀⟩ := hB.isWanderingSeq_two_pow (L₀ + r) (L₀ + m)
    exact ⟨M₀, fun m' hm' ↦ hM₀ (L₀ + m') (by omega)⟩
  have htrick' : ∀ r : ℕ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ z : UltraAddGroup α G,
      IsLittleO ((z +ᵥ A') ∩ (A \ A') ∩ (B' r + B' m)).rcard A'.rcard := by
    intro r
    refine ⟨0, fun m _ z ↦ ?_⟩
    have hsum_eq : B' r + B' m =
        UltraFinset.iterSumset (2 ^ (L₀ + r) + 2 ^ (L₀ + m)) B :=
      (UltraFinset.iterSumset_add _ _ _).symm
    have hL₀_le : L₀ ≤ 2 ^ (L₀ + r) + 2 ^ (L₀ + m) := by
      have h1 : L₀ + r < 2 ^ (L₀ + r) := Nat.lt_two_pow_self
      have h2 : 1 ≤ 2 ^ (L₀ + m) := Nat.one_le_two_pow
      omega
    have hsub : (z +ᵥ A') ∩ (A \ A') ∩ (B' r + B' m) ≤ (A \ A') ∩ (B' r + B' m) := by
      rw [UltraFinset.le_iff_subset]
      intro x hx
      rw [UltraFinset.mem_inter, UltraFinset.mem_inter] at hx
      exact (UltraFinset.mem_inter x _ _).mpr ⟨hx.1.2, hx.2⟩
    rw [hsum_eq] at hsub ⊢
    exact (hL₀ _ hL₀_le).mono (UltraFinset.rcard_nonneg _) (UltraFinset.rcard_mono hsub) le_rfl
  obtain ⟨r, hr_avoids⟩ :=
    exists_avoids_of_isWanderingSeq hA hB'_wand (fun _ ↦ hA'sub) (fun _ ↦ hA'large) htrick'
  obtain ⟨c, hc, hSle⟩ :=
    exists_pos_mul_le_iterSumset_two_pow hA hA'sub hA'large hocc (L₀ + r)
  have hL₀_le : L₀ ≤ 2 ^ (L₀ + r) := by
    have : L₀ + r < 2 ^ (L₀ + r) := Nat.lt_two_pow_self
    omega
  have hrem_o := hL₀ (2 ^ (L₀ + r)) hL₀_le (c / 4) (by positivity)
  rw [UltraFinset.abs_rcard] at hrem_o
  have hrem_av := (avoids_iff _ _).mp hr_avoids (c / 4) (by positivity)
  rw [UltraFinset.abs_rcard] at hrem_av
  have hScov : A ∩ B' r ≤ (B' r ∩ A') ∪ ((A \ A') ∩ B' r) := by
    rw [UltraFinset.le_iff_subset]
    intro x hx
    rw [UltraFinset.mem_inter] at hx
    by_cases hxA' : x ∈ A'
    · exact (UltraFinset.mem_union x _ _).mpr
        (Or.inl ((UltraFinset.mem_inter x _ _).mpr ⟨hx.2, hxA'⟩))
    · refine (UltraFinset.mem_union x _ _).mpr (Or.inr ?_)
      rw [UltraFinset.mem_inter, UltraFinset.mem_sdiff]
      exact ⟨⟨hx.1, hxA'⟩, hx.2⟩
  have hSupper : (A ∩ B' r).rcard ≤ ((c / 2 : ℝ) : UltraReal α) * A'.rcard := by
    calc (A ∩ B' r).rcard
        ≤ (B' r ∩ A').rcard + ((A \ A') ∩ B' r).rcard :=
          (UltraFinset.rcard_mono hScov).trans (UltraFinset.rcard_union_le _ _)
      _ ≤ ((c / 4 : ℝ) : UltraReal α) * A'.rcard + ((c / 4 : ℝ) : UltraReal α) * A'.rcard :=
          add_le_add hrem_av hrem_o
      _ = ((c / 2 : ℝ) : UltraReal α) * A'.rcard := by
          rw [← add_mul, ← ultraReal_const_add]
          congr 2; ring
  have hstrict : ((c / 2 : ℝ) : UltraReal α) * A'.rcard < (c : UltraReal α) * A'.rcard :=
    mul_lt_mul_of_pos_right (Filter.Germ.const_lt (half_lt_self hc)) hA'large.rcard_pos
  exact (not_lt_of_ge (hSle.trans hSupper)) hstrict

/-- Special case of wandering-set avoidance with `A' = A`: any set `B` with the wandering property
avoids every large somewhat sum-closed set `A`. -/
theorem avoids_self_of_hasWanderingProperty {B A : UltraFinset α G}
    (hB : HasWanderingProperty B) (hA : IsSomewhatSumClosed A) (hAlarge : IsLarge A) :
    Avoids B A := by
  refine avoids_of_hasWanderingProperty hB hA le_rfl hAlarge ⟨0, fun l _ ↦ ?_⟩
  have hempty : (A \ A) ∩ UltraFinset.iterSumset l B = ∅ := by ext x; simp
  rw [hempty, UltraFinset.rcard_empty]
  exact isLittleO_zero_left A.rcard (UltraFinset.rcard_nonneg A)

end WanderingSetAvoidance

end Papers.arxiv_1603_03068
