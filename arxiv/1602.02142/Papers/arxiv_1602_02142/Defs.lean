module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giorgis Petridis, "Products of Differences in Prime Order Finite Fields", arXiv:1602.02142v1
(2016-02-05), https://arxiv.org/abs/1602.02142v1. Original paper copyright (c) 2016 Giorgis
Petridis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Representation Counts, and Product-Difference Energies

This module provides the foundational affine-dilate predicate, representation counts, and
product-difference energy definitions and Cauchy–Schwarz bounds for Giorgis Petridis,
*Products of Differences in Prime Order Finite Fields* (`arXiv:1602.02142v1 (2016-02-05)`).

## Main declarations

* `Papers.arxiv_1602_02142.IsAffineDilate`: predicate expressing that `B` is a translate of a
  nonzero dilate of `A` (`∃ c lam : F, lam ≠ 0 ∧ B = c +ᵥ lam • A`), with `isAffineDilate_def`,
  `isAffineDilate_iff`, `IsAffineDilate.refl`, `IsAffineDilate.card_eq`, `isAffineDilate_self`,
  and `isAffineDilate_neg`.
* `Papers.arxiv_1602_02142.mulAddRepCount`, `Papers.arxiv_1602_02142.prodDiffRepCount`:
  representation counts for `a + b * c = x` and `(a - b) * (c - d) = x`, with `_def`, empty-set,
  positivity/support, and total-sum lemmas.
* `Papers.arxiv_1602_02142.prodDiffEnergy`, `Papers.arxiv_1602_02142.prodDiffNonzeroEnergy`,
  `Papers.arxiv_1602_02142.prodDiffZeroEnergy`: product-difference energies for
  `(a - b) * (c - d) = (a' - b') * (c' - d')`, splitting into zero and nonzero parts, exact
  representation-count second moments, upper bounds on the zero energy (`prodDiffZeroEnergy_self`,
  `prodDiffZeroEnergy_le_sub_sq_of_card_eq`, `prodDiffZeroEnergy_le_of_card_eq`), and
  Cauchy–Schwarz lower bounds (`sq_card_mul_le_card_prod_sub_mul_prodDiffEnergy`,
  `card_pow_eight_div_le_prodDiffEnergy`, `prodDiffNonzeroEnergy_ge`).

## Source correspondence

`Prod_Diff_Arxiv.tex` (`arXiv:1602.02142v1 (2016-02-05)`):
* Section 1 (lines 118–134): `IsAffineDilate`, `prodDiffEnergy`.
* Section 2 (lines 177–184): `mulAddRepCount`.
* Section 5 (Eq. (2), lines 335–354): `prodDiffRepCount`, `prodDiffNonzeroEnergy`,
  `prodDiffZeroEnergy`.
-/

@[expose] public section

namespace Papers.arxiv_1602_02142

open Finset
open scoped Pointwise BigOperators

/-! ### Private combinatorial helpers -/

private lemma card_filter_prod_eq_sum_card_sq {α β : Type*} [DecidableEq β]
    (S : Finset α) (U : Finset β) (f : α → β) (hf : ∀ x ∈ S, f x ∈ U) :
    #{p ∈ S ×ˢ S | f p.1 = f p.2} = ∑ y ∈ U, #{x ∈ S | f x = y} ^ 2 := by
  classical
  have hdisj : (U : Set β).PairwiseDisjoint fun y ↦ {x ∈ S | f x = y} ×ˢ {x ∈ S | f x = y} := by
    intro y₁ _ y₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, mem_product, mem_filter]
    rintro ⟨a, b⟩ ⟨⟨_, ha⟩, _⟩ ⟨⟨_, ha'⟩, _⟩
    exact hne (ha.symm.trans ha')
  have hbi : U.biUnion (fun y ↦ {x ∈ S | f x = y} ×ˢ {x ∈ S | f x = y}) =
      {p ∈ S ×ˢ S | f p.1 = f p.2} := by
    ext ⟨a, b⟩
    simp only [mem_biUnion, mem_product, mem_filter]
    exact ⟨fun ⟨_, _, ⟨ha, rfl⟩, ⟨hb, hfb⟩⟩ ↦ ⟨⟨ha, hb⟩, hfb.symm⟩,
      fun ⟨⟨ha, hb⟩, heq⟩ ↦ ⟨f a, hf a ha, ⟨ha, rfl⟩, ⟨hb, heq.symm⟩⟩⟩
  rw [← hbi, card_biUnion hdisj]
  exact sum_congr rfl fun y _ ↦ by rw [card_product, sq]

private lemma card_filter_eq_prod {α : Type*} [DecidableEq α] (X Y : Finset α) :
    #{p ∈ X ×ˢ Y | p.1 = p.2} = #(X ∩ Y) := by
  refine card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_inter] at hp ⊢
    exact ⟨hp.1.1, hp.2 ▸ hp.1.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [mem_filter] at hp₁ hp₂
    exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
  · intro a ha; simp only [mem_inter] at ha
    exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha.1, ha.2⟩, rfl⟩, rfl⟩

/-! ### Affine dilates -/

section AffineDilate

/-- `IsAffineDilate A B` holds when `B` is a translate of a nonzero dilate of `A`, i.e.,
`B = c +ᵥ lam • A` for some `c` and `lam ≠ 0`. -/
def IsAffineDilate {F : Type*} [Ring F] [DecidableEq F] (A B : Finset F) : Prop :=
  ∃ c lam : F, lam ≠ 0 ∧ B = c +ᵥ lam • A

/-- Definitional unfolding of `IsAffineDilate`. -/
theorem isAffineDilate_def {F : Type*} [Ring F] [DecidableEq F] (A B : Finset F) :
    IsAffineDilate A B = (∃ c lam : F, lam ≠ 0 ∧ B = c +ᵥ lam • A) := rfl

/-- Characterization of `IsAffineDilate`. -/
@[grind =]
theorem isAffineDilate_iff {F : Type*} [Ring F] [DecidableEq F] {A B : Finset F} :
    IsAffineDilate A B ↔ ∃ c lam : F, lam ≠ 0 ∧ B = c +ᵥ lam • A := Iff.rfl

/-- Reflexivity of `IsAffineDilate` in any nontrivial ring. -/
theorem IsAffineDilate.refl {F : Type*} [Ring F] [Nontrivial F] [DecidableEq F] (A : Finset F) :
    IsAffineDilate A A := ⟨0, 1, one_ne_zero, by simp⟩

/-- Every affine dilate of `A` over a field has the same cardinality as `A`. -/
theorem IsAffineDilate.card_eq {F : Type*} [Field F] [DecidableEq F] {A B : Finset F}
    (h : IsAffineDilate A B) : #B = #A := by
  rcases h with ⟨c, lam, hlam, rfl⟩
  rw [card_vadd_finset, smul_finset_def]
  exact card_image_of_injective A (mul_right_injective₀ hlam)

/-- Every finite subset of a field is an affine dilate of itself. -/
@[simp]
theorem isAffineDilate_self {F : Type*} [Field F] [DecidableEq F] (A : Finset F) :
    IsAffineDilate A A := IsAffineDilate.refl A

/-- In any field, `-A` is an affine dilate of `A` via `-A = (0 : F) +ᵥ (-1 : F) • A`. -/
@[simp]
theorem isAffineDilate_neg {F : Type*} [Field F] [DecidableEq F] (A : Finset F) :
    IsAffineDilate A (-A) := by
  refine ⟨0, -1, neg_ne_zero.mpr one_ne_zero, ?_⟩
  ext x; simp only [mem_neg, zero_vadd, mem_smul_finset, smul_eq_mul, neg_one_mul]

end AffineDilate

/-! ### Representation counts -/

section MulAddRepCount

variable {R : Type*} [Add R] [Mul R] [DecidableEq R]

/-- The number of representations of `x` as `a + b * c` with `(a, b, c) ∈ A × B × C`. -/
def mulAddRepCount (A B C : Finset R) (x : R) : ℕ :=
  #{t ∈ A ×ˢ B ×ˢ C | t.1 + t.2.1 * t.2.2 = x}

/-- Definitional unfolding of `mulAddRepCount`. -/
theorem mulAddRepCount_def (A B C : Finset R) (x : R) :
    mulAddRepCount A B C x = #{t ∈ A ×ˢ B ×ˢ C | t.1 + t.2.1 * t.2.2 = x} := rfl

/-- `mulAddRepCount` vanishes when the first set is empty. -/
@[simp, grind =] theorem mulAddRepCount_empty_left (B C : Finset R) (x : R) :
    mulAddRepCount (∅ : Finset R) B C x = 0 := by simp [mulAddRepCount_def]

/-- `mulAddRepCount` vanishes when the middle set is empty. -/
@[simp, grind =] theorem mulAddRepCount_empty_mid (A C : Finset R) (x : R) :
    mulAddRepCount A (∅ : Finset R) C x = 0 := by simp [mulAddRepCount_def]

/-- `mulAddRepCount` vanishes when the third set is empty. -/
@[simp, grind =] theorem mulAddRepCount_empty_right (A B : Finset R) (x : R) :
    mulAddRepCount A B (∅ : Finset R) x = 0 := by simp [mulAddRepCount_def]

/-- `x` has positive representation count in `A + B * C` iff `x ∈ A + B * C`. -/
theorem mulAddRepCount_pos_iff_mem (A B C : Finset R) (x : R) :
    0 < mulAddRepCount A B C x ↔ x ∈ A + B * C := by
  rw [mulAddRepCount_def, card_pos]
  constructor
  · rintro ⟨⟨a, b, c⟩, h⟩
    simp only [mem_filter, mem_product] at h
    exact mem_add.mpr ⟨a, h.1.1, b * c, mem_mul.mpr ⟨b, h.1.2.1, c, h.1.2.2, rfl⟩, h.2⟩
  · intro hx
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_add.mp hx
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_mul.mp hy
    exact ⟨(a, b, c), mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩, rfl⟩⟩

/-- Summing `mulAddRepCount A B C x` over `A + B * C` yields `#A * #B * #C`. -/
theorem sum_mulAddRepCount_eq_card_mul (A B C : Finset R) :
    ∑ x ∈ A + B * C, mulAddRepCount A B C x = #A * #B * #C := by
  simp_rw [mulAddRepCount_def]
  rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
  · rw [card_product, card_product, mul_assoc]
  · intro t ht
    rcases mem_product.mp ht with ⟨ha, hbc⟩
    rcases mem_product.mp hbc with ⟨hb, hc⟩
    exact mem_add.mpr ⟨t.1, ha, t.2.1 * t.2.2, mem_mul.mpr ⟨t.2.1, hb, t.2.2, hc, rfl⟩, rfl⟩

/-- Summing `mulAddRepCount A B C x` over all `x : R` yields `#A * #B * #C`. -/
theorem sum_mulAddRepCount_univ [Fintype R] (A B C : Finset R) :
    ∑ x : R, mulAddRepCount A B C x = #A * #B * #C := by
  rw [← sum_mulAddRepCount_eq_card_mul A B C]
  exact (Fintype.sum_subset fun x hne ↦
    (mulAddRepCount_pos_iff_mem A B C x).mp (Nat.pos_of_ne_zero hne)).symm

/-- With a singleton middle set `{ξ}`, `mulAddRepCount A {ξ} A x` counts pairs `(a, a') ∈ A × A`
with `a + ξ * a' = x`. -/
@[simp, grind =]
theorem mulAddRepCount_singleton_mid (A : Finset R) (ξ x : R) :
    mulAddRepCount A {ξ} A x = #{p ∈ A ×ˢ A | p.1 + ξ * p.2 = x} := by
  rw [mulAddRepCount_def]
  refine card_bij (fun t _ ↦ (t.1, t.2.2)) ?_ ?_ ?_
  · intro t ht; simp only [mem_filter, mem_product, mem_singleton] at ht ⊢
    exact ⟨⟨ht.1.1, ht.1.2.2⟩, ht.1.2.1 ▸ ht.2⟩
  · intro t₁ ht₁ t₂ ht₂ h
    simp only [mem_filter, mem_product, mem_singleton] at ht₁ ht₂
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (ht₁.1.2.1.trans ht₂.1.2.1.symm) h.2)
  · intro p hp; simp only [mem_filter, mem_product] at hp
    exact ⟨(p.1, ξ, p.2), mem_filter.mpr
      ⟨mem_product.mpr ⟨hp.1.1, mem_product.mpr ⟨mem_singleton_self ξ, hp.1.2⟩⟩, hp.2⟩, rfl⟩

end MulAddRepCount

section ProdDiffRepCount

variable {R : Type*} [Ring R] [DecidableEq R]

/-- The number of representations of `x` as `(a - b) * (c - d)` with
`(a, b, c, d) ∈ A × B × C × D`. -/
def prodDiffRepCount (A B C D : Finset R) (x : R) : ℕ :=
  #{q ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | (q.1.1 - q.1.2) * (q.2.1 - q.2.2) = x}

/-- Definitional unfolding of `prodDiffRepCount`. -/
theorem prodDiffRepCount_def (A B C D : Finset R) (x : R) :
    prodDiffRepCount A B C D x =
      #{q ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | (q.1.1 - q.1.2) * (q.2.1 - q.2.2) = x} := rfl

/-- `prodDiffRepCount` vanishes when the first set is empty. -/
@[simp, grind =] theorem prodDiffRepCount_empty_one (B C D : Finset R) (x : R) :
    prodDiffRepCount (∅ : Finset R) B C D x = 0 := by simp [prodDiffRepCount_def]

/-- `prodDiffRepCount` vanishes when the second set is empty. -/
@[simp, grind =] theorem prodDiffRepCount_empty_two (A C D : Finset R) (x : R) :
    prodDiffRepCount A (∅ : Finset R) C D x = 0 := by simp [prodDiffRepCount_def]

/-- `prodDiffRepCount` vanishes when the third set is empty. -/
@[simp, grind =] theorem prodDiffRepCount_empty_three (A B D : Finset R) (x : R) :
    prodDiffRepCount A B (∅ : Finset R) D x = 0 := by simp [prodDiffRepCount_def]

/-- `prodDiffRepCount` vanishes when the fourth set is empty. -/
@[simp, grind =] theorem prodDiffRepCount_empty_four (A B C : Finset R) (x : R) :
    prodDiffRepCount A B C (∅ : Finset R) x = 0 := by simp [prodDiffRepCount_def]

/-- `x` has positive representation count in `(A - B) * (C - D)` iff `x ∈ (A - B) * (C - D)`. -/
theorem prodDiffRepCount_pos_iff_mem (A B C D : Finset R) (x : R) :
    0 < prodDiffRepCount A B C D x ↔ x ∈ (A - B) * (C - D) := by
  rw [prodDiffRepCount_def, card_pos]
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, h⟩; simp only [mem_filter, mem_product] at h
    exact mem_mul.mpr ⟨a - b, mem_sub.mpr ⟨a, h.1.1.1, b, h.1.1.2, rfl⟩,
      c - d, mem_sub.mpr ⟨c, h.1.2.1, d, h.1.2.2, rfl⟩, h.2⟩
  · intro hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hu
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_sub.mp hv
    exact ⟨((a, b), (c, d)),
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha, hb⟩, mem_product.mpr ⟨hc, hd⟩⟩, rfl⟩⟩

/-- Summing `prodDiffRepCount A B C D x` over `(A - B) * (C - D)` yields `#A * #B * #C * #D`. -/
theorem sum_prodDiffRepCount_eq_card_mul (A B C D : Finset R) :
    ∑ x ∈ (A - B) * (C - D), prodDiffRepCount A B C D x = #A * #B * #C * #D := by
  simp_rw [prodDiffRepCount_def]
  rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
  · rw [card_product, card_product, card_product]; ring
  · intro q hq
    rcases mem_product.mp hq with ⟨hab, hcd⟩
    rcases mem_product.mp hab with ⟨ha, hb⟩; rcases mem_product.mp hcd with ⟨hc, hd⟩
    exact mem_mul.mpr ⟨q.1.1 - q.1.2, mem_sub.mpr ⟨q.1.1, ha, q.1.2, hb, rfl⟩,
      q.2.1 - q.2.2, mem_sub.mpr ⟨q.2.1, hc, q.2.2, hd, rfl⟩, rfl⟩

/-- Summing `prodDiffRepCount A B C D x` over all `x : R` yields `#A * #B * #C * #D`. -/
theorem sum_prodDiffRepCount_univ [Fintype R] (A B C D : Finset R) :
    ∑ x : R, prodDiffRepCount A B C D x = #A * #B * #C * #D := by
  rw [← sum_prodDiffRepCount_eq_card_mul A B C D]
  exact (Fintype.sum_subset fun x hne ↦
    (prodDiffRepCount_pos_iff_mem A B C D x).mp (Nat.pos_of_ne_zero hne)).symm

end ProdDiffRepCount

/-! ### Product-difference energies -/

section ProdDiffEnergy

variable {R : Type*} [Ring R] [DecidableEq R]

/-- The product-difference energy counting solutions to
`(a - b) * (c - d) = (a' - b') * (c' - d')` with `a, a' ∈ A`, `b, b' ∈ B`, `c, c' ∈ C`,
`d, d' ∈ D`. -/
def prodDiffEnergy (A B C D : Finset R) : ℕ :=
  #{q ∈ ((A ×ˢ B) ×ˢ (C ×ˢ D)) ×ˢ ((A ×ˢ B) ×ˢ (C ×ˢ D)) |
    (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) =
      (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2)}

/-- Definitional unfolding of `prodDiffEnergy`. -/
theorem prodDiffEnergy_def (A B C D : Finset R) :
    prodDiffEnergy A B C D =
      #{q ∈ ((A ×ˢ B) ×ˢ (C ×ˢ D)) ×ˢ ((A ×ˢ B) ×ˢ (C ×ˢ D)) |
        (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) =
          (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2)} := rfl

/-- `prodDiffEnergy` vanishes when the first set is empty. -/
@[simp, grind =] theorem prodDiffEnergy_empty_one (B C D : Finset R) :
    prodDiffEnergy (∅ : Finset R) B C D = 0 := by simp [prodDiffEnergy_def]

/-- `prodDiffEnergy` vanishes when the second set is empty. -/
@[simp, grind =] theorem prodDiffEnergy_empty_two (A C D : Finset R) :
    prodDiffEnergy A (∅ : Finset R) C D = 0 := by simp [prodDiffEnergy_def]

/-- `prodDiffEnergy` vanishes when the third set is empty. -/
@[simp, grind =] theorem prodDiffEnergy_empty_three (A B D : Finset R) :
    prodDiffEnergy A B (∅ : Finset R) D = 0 := by simp [prodDiffEnergy_def]

/-- `prodDiffEnergy` vanishes when the fourth set is empty. -/
@[simp, grind =] theorem prodDiffEnergy_empty_four (A B C : Finset R) :
    prodDiffEnergy A B C (∅ : Finset R) = 0 := by simp [prodDiffEnergy_def]

/-- The nonzero product-difference energy counting solutions to
`(a - b) * (c - d) = (a' - b') * (c' - d') ≠ 0`. -/
def prodDiffNonzeroEnergy (A B C D : Finset R) : ℕ :=
  #{q ∈ ((A ×ˢ B) ×ˢ (C ×ˢ D)) ×ˢ ((A ×ˢ B) ×ˢ (C ×ˢ D)) |
    (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) =
      (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2) ∧
    (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) ≠ 0}

/-- Definitional unfolding of `prodDiffNonzeroEnergy`. -/
theorem prodDiffNonzeroEnergy_def (A B C D : Finset R) :
    prodDiffNonzeroEnergy A B C D =
      #{q ∈ ((A ×ˢ B) ×ˢ (C ×ˢ D)) ×ˢ ((A ×ˢ B) ×ˢ (C ×ˢ D)) |
        (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) =
          (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2) ∧
        (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) ≠ 0} := rfl

/-- `prodDiffNonzeroEnergy` vanishes when the first set is empty. -/
@[simp, grind =] theorem prodDiffNonzeroEnergy_empty_one (B C D : Finset R) :
    prodDiffNonzeroEnergy (∅ : Finset R) B C D = 0 := by simp [prodDiffNonzeroEnergy_def]

/-- `prodDiffNonzeroEnergy` vanishes when the second set is empty. -/
@[simp, grind =] theorem prodDiffNonzeroEnergy_empty_two (A C D : Finset R) :
    prodDiffNonzeroEnergy A (∅ : Finset R) C D = 0 := by simp [prodDiffNonzeroEnergy_def]

/-- `prodDiffNonzeroEnergy` vanishes when the third set is empty. -/
@[simp, grind =] theorem prodDiffNonzeroEnergy_empty_three (A B D : Finset R) :
    prodDiffNonzeroEnergy A B (∅ : Finset R) D = 0 := by simp [prodDiffNonzeroEnergy_def]

/-- `prodDiffNonzeroEnergy` vanishes when the fourth set is empty. -/
@[simp, grind =] theorem prodDiffNonzeroEnergy_empty_four (A B C : Finset R) :
    prodDiffNonzeroEnergy A B C (∅ : Finset R) = 0 := by simp [prodDiffNonzeroEnergy_def]

/-- The zero product-difference energy counting solutions where both
`(a - b) * (c - d) = 0` and `(a' - b') * (c' - d') = 0`. -/
def prodDiffZeroEnergy (A B C D : Finset R) : ℕ :=
  #{q ∈ ((A ×ˢ B) ×ˢ (C ×ˢ D)) ×ˢ ((A ×ˢ B) ×ˢ (C ×ˢ D)) |
    (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) = 0 ∧
    (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2) = 0}

/-- Definitional unfolding of `prodDiffZeroEnergy`. -/
theorem prodDiffZeroEnergy_def (A B C D : Finset R) :
    prodDiffZeroEnergy A B C D =
      #{q ∈ ((A ×ˢ B) ×ˢ (C ×ˢ D)) ×ˢ ((A ×ˢ B) ×ˢ (C ×ˢ D)) |
        (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) = 0 ∧
        (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2) = 0} := rfl

/-- `prodDiffZeroEnergy` vanishes when the first set is empty. -/
@[simp, grind =] theorem prodDiffZeroEnergy_empty_one (B C D : Finset R) :
    prodDiffZeroEnergy (∅ : Finset R) B C D = 0 := by simp [prodDiffZeroEnergy_def]

/-- `prodDiffZeroEnergy` vanishes when the second set is empty. -/
@[simp, grind =] theorem prodDiffZeroEnergy_empty_two (A C D : Finset R) :
    prodDiffZeroEnergy A (∅ : Finset R) C D = 0 := by simp [prodDiffZeroEnergy_def]

/-- `prodDiffZeroEnergy` vanishes when the third set is empty. -/
@[simp, grind =] theorem prodDiffZeroEnergy_empty_three (A B D : Finset R) :
    prodDiffZeroEnergy A B (∅ : Finset R) D = 0 := by simp [prodDiffZeroEnergy_def]

/-- `prodDiffZeroEnergy` vanishes when the fourth set is empty. -/
@[simp, grind =] theorem prodDiffZeroEnergy_empty_four (A B C : Finset R) :
    prodDiffZeroEnergy A B C (∅ : Finset R) = 0 := by simp [prodDiffZeroEnergy_def]

/-- Splitting `prodDiffEnergy` into zero and nonzero solutions. -/
theorem prodDiffEnergy_eq_zero_add_nonzero (A B C D : Finset R) :
    prodDiffEnergy A B C D = prodDiffZeroEnergy A B C D + prodDiffNonzeroEnergy A B C D := by
  rw [prodDiffEnergy_def, prodDiffZeroEnergy_def, prodDiffNonzeroEnergy_def]
  let S := ((A ×ˢ B) ×ˢ (C ×ˢ D)) ×ˢ ((A ×ˢ B) ×ˢ (C ×ˢ D))
  let E := {q ∈ S | (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) =
    (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2)}
  have hsplit := card_filter_add_card_filter_not
    (s := E) (p := fun q ↦ (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) = 0)
  have hz : {q ∈ E | (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) = 0} =
      {q ∈ S | (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) = 0 ∧
        (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2) = 0} := by
    ext q; simp only [E, mem_filter]; grind
  have hnz : {q ∈ E | ¬((q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) = 0)} =
      {q ∈ S | (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) =
          (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2) ∧
        (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) ≠ 0} := by
    ext q; simp only [E, mem_filter, and_assoc]
  rw [← hz, ← hnz]
  exact hsplit.symm

/-- Second-moment representation of `prodDiffEnergy` over `(A - B) * (C - D)`. -/
theorem prodDiffEnergy_eq_sum_sq (A B C D : Finset R) :
    prodDiffEnergy A B C D = ∑ x ∈ (A - B) * (C - D), prodDiffRepCount A B C D x ^ 2 := by
  rw [prodDiffEnergy_def]
  simp_rw [prodDiffRepCount_def]
  refine card_filter_prod_eq_sum_card_sq ((A ×ˢ B) ×ˢ (C ×ˢ D)) ((A - B) * (C - D))
    (fun q ↦ (q.1.1 - q.1.2) * (q.2.1 - q.2.2)) fun q hq ↦ ?_
  rcases mem_product.mp hq with ⟨hab, hcd⟩
  rcases mem_product.mp hab with ⟨ha, hb⟩; rcases mem_product.mp hcd with ⟨hc, hd⟩
  exact mem_mul.mpr ⟨q.1.1 - q.1.2, mem_sub.mpr ⟨q.1.1, ha, q.1.2, hb, rfl⟩,
    q.2.1 - q.2.2, mem_sub.mpr ⟨q.2.1, hc, q.2.2, hd, rfl⟩, rfl⟩

/-- Second-moment representation of `prodDiffEnergy` over the entire finite ring `R`. -/
theorem prodDiffEnergy_eq_sum_sq_univ [Fintype R] (A B C D : Finset R) :
    prodDiffEnergy A B C D = ∑ x : R, prodDiffRepCount A B C D x ^ 2 := by
  rw [prodDiffEnergy_eq_sum_sq]
  exact Fintype.sum_subset fun x hne ↦
    (prodDiffRepCount_pos_iff_mem A B C D x).mp
      (Nat.pos_of_ne_zero fun hz ↦ hne (by rw [hz]; simp))

/-- Second-moment representation of `prodDiffNonzeroEnergy` over `((A - B) * (C - D)).erase 0`. -/
theorem prodDiffNonzeroEnergy_eq_sum_sq_erase_zero (A B C D : Finset R) :
    prodDiffNonzeroEnergy A B C D =
      ∑ x ∈ ((A - B) * (C - D)).erase 0, prodDiffRepCount A B C D x ^ 2 := by
  rw [prodDiffNonzeroEnergy_def]
  let S := ((A ×ˢ B) ×ˢ (C ×ˢ D)).filter fun q ↦ (q.1.1 - q.1.2) * (q.2.1 - q.2.2) ≠ 0
  have hS_eq : {q ∈ ((A ×ˢ B) ×ˢ (C ×ˢ D)) ×ˢ ((A ×ˢ B) ×ˢ (C ×ˢ D)) |
      (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) =
        (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2) ∧
      (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) ≠ 0} =
      {q ∈ S ×ˢ S | (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) =
        (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2)} := by
    ext q; simp only [S, mem_filter, mem_product]; grind
  rw [hS_eq, card_filter_prod_eq_sum_card_sq S (((A - B) * (C - D)).erase 0)
    (fun q ↦ (q.1.1 - q.1.2) * (q.2.1 - q.2.2)) ?_]
  · refine sum_congr rfl fun x hx ↦ ?_
    rw [prodDiffRepCount_def]
    congr 2; ext q; simp only [S, mem_filter, mem_product, mem_erase] at hx ⊢; grind
  · intro q hq; simp only [S, mem_filter, mem_product] at hq
    exact mem_erase.mpr ⟨hq.2, mem_mul.mpr ⟨q.1.1 - q.1.2,
      mem_sub.mpr ⟨q.1.1, hq.1.1.1, q.1.2, hq.1.1.2, rfl⟩,
      q.2.1 - q.2.2, mem_sub.mpr ⟨q.2.1, hq.1.2.1, q.2.2, hq.1.2.2, rfl⟩, rfl⟩⟩

/-- Exact formula for `prodDiffZeroEnergy` as the square of `prodDiffRepCount A B C D 0`. -/
theorem prodDiffZeroEnergy_eq_sq (A B C D : Finset R) :
    prodDiffZeroEnergy A B C D = prodDiffRepCount A B C D 0 ^ 2 := by
  rw [prodDiffZeroEnergy_def, prodDiffRepCount_def]
  have hprod : {q ∈ ((A ×ˢ B) ×ˢ (C ×ˢ D)) ×ˢ ((A ×ˢ B) ×ˢ (C ×ˢ D)) |
      (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) = 0 ∧
      (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2) = 0} =
      {q ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | (q.1.1 - q.1.2) * (q.2.1 - q.2.2) = 0} ×ˢ
      {q ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | (q.1.1 - q.1.2) * (q.2.1 - q.2.2) = 0} := by
    ext q; simp only [mem_filter, mem_product]; grind
  rw [hprod, card_product, sq]

/-- Cauchy–Schwarz lower bound for product-difference energy:
`(#A * #B * #C * #D) ^ 2 ≤ #((A - B) * (C - D)) * prodDiffEnergy A B C D`. -/
theorem sq_card_mul_le_card_prod_sub_mul_prodDiffEnergy (A B C D : Finset R) :
    (#A * #B * #C * #D) ^ 2 ≤ #((A - B) * (C - D)) * prodDiffEnergy A B C D := by
  rw [← sum_prodDiffRepCount_eq_card_mul A B C D, prodDiffEnergy_eq_sum_sq]
  exact sq_sum_le_card_mul_sum_sq

end ProdDiffEnergy

section ProdDiffZeroField

variable {F : Type*} [Field F] [DecidableEq F]

private lemma prodDiffRepCount_zero_add_inter (A B C D : Finset F) :
    prodDiffRepCount A B C D 0 + #(A ∩ B) * #(C ∩ D) =
      #(A ∩ B) * #C * #D + #A * #B * #(C ∩ D) := by
  rw [prodDiffRepCount_def]
  let S₁ := {p ∈ A ×ˢ B | p.1 = p.2} ×ˢ (C ×ˢ D)
  let S₂ := (A ×ˢ B) ×ˢ {p ∈ C ×ˢ D | p.1 = p.2}
  have hunion : {q ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | (q.1.1 - q.1.2) * (q.2.1 - q.2.2) = 0} = S₁ ∪ S₂ := by
    ext q; simp only [S₁, S₂, mem_filter, mem_union, mem_product, mul_eq_zero, sub_eq_zero]; tauto
  have hinter : S₁ ∩ S₂ = {p ∈ A ×ˢ B | p.1 = p.2} ×ˢ {p ∈ C ×ˢ D | p.1 = p.2} := by
    ext q; simp only [S₁, S₂, mem_inter, mem_product, mem_filter]; tauto
  have hS₁ : #S₁ = #(A ∩ B) * #C * #D := by
    rw [card_product, card_filter_eq_prod, card_product, mul_assoc]
  have hS₂ : #S₂ = #A * #B * #(C ∩ D) := by
    rw [card_product, card_filter_eq_prod, card_product]
  have hI : #(S₁ ∩ S₂) = #(A ∩ B) * #(C ∩ D) := by
    rw [hinter, card_product, card_filter_eq_prod, card_filter_eq_prod]
  have hcard := card_union_add_card_inter S₁ S₂
  rw [← hunion, hS₁, hS₂, hI] at hcard
  exact hcard

/-- Exact value of the zero-product count `prodDiffRepCount A A A A 0` over a field. -/
theorem prodDiffRepCount_zero_self (A : Finset F) :
    prodDiffRepCount A A A A 0 = 2 * #A ^ 3 - #A ^ 2 := by
  have h := prodDiffRepCount_zero_add_inter A A A A
  rw [inter_self] at h
  have h2 : prodDiffRepCount A A A A 0 + #A ^ 2 = 2 * #A ^ 3 := by
    calc prodDiffRepCount A A A A 0 + #A ^ 2 = prodDiffRepCount A A A A 0 + #A * #A := by rw [sq]
      _ = #A * #A * #A + #A * #A * #A := h
      _ = 2 * #A ^ 3 := by ring
  omega

/-- Exact value of `prodDiffZeroEnergy A A A A` over a field. -/
theorem prodDiffZeroEnergy_self (A : Finset F) :
    prodDiffZeroEnergy A A A A = (2 * #A ^ 3 - #A ^ 2) ^ 2 := by
  rw [prodDiffZeroEnergy_eq_sq, prodDiffRepCount_zero_self]

/-- Upper bound `prodDiffZeroEnergy A B C D ≤ (2 * #A ^ 3 - #A ^ 2) ^ 2` whenever
`#B = #A`, `#C = #A`, and `#D = #A`. -/
theorem prodDiffZeroEnergy_le_sub_sq_of_card_eq {A B C D : Finset F}
    (hB : #B = #A) (hC : #C = #A) (hD : #D = #A) :
    prodDiffZeroEnergy A B C D ≤ (2 * #A ^ 3 - #A ^ 2) ^ 2 := by
  rw [prodDiffZeroEnergy_eq_sq]
  refine Nat.pow_le_pow_left ?_ 2
  have h := prodDiffRepCount_zero_add_inter A B C D
  rw [hB, hC, hD] at h
  have hx : #(A ∩ B) ≤ #A := card_le_card inter_subset_left
  have hy : #(C ∩ D) ≤ #A := hC ▸ card_le_card inter_subset_left
  by_cases hn : #A = 0
  · rw [hn] at h ⊢; omega
  · have hn1 : 1 ≤ #A := Nat.pos_of_ne_zero hn
    have hle : prodDiffRepCount A B C D 0 + #A ^ 2 ≤ 2 * #A ^ 3 := by
      zify [hn1] at h hx hy ⊢
      have hquad : (0 : ℤ) ≤ (#A : ℤ) * ((#A : ℤ) - 1) := by nlinarith
      nlinarith [hquad, (show (0 : ℤ) ≤ (#A : ℤ) - #(A ∩ B) by linarith),
        (show (0 : ℤ) ≤ (#A : ℤ) - #(C ∩ D) by linarith)]
    omega

/-- Upper bound `prodDiffZeroEnergy A B C D ≤ 4 * #A ^ 6` whenever `#B = #A`, `#C = #A`, and
`#D = #A`. -/
theorem prodDiffZeroEnergy_le_of_card_eq {A B C D : Finset F}
    (hB : #B = #A) (hC : #C = #A) (hD : #D = #A) :
    prodDiffZeroEnergy A B C D ≤ 4 * #A ^ 6 := by
  have h1 := prodDiffZeroEnergy_le_sub_sq_of_card_eq hB hC hD
  have h2 : (2 * #A ^ 3 - #A ^ 2) ^ 2 ≤ (2 * #A ^ 3) ^ 2 :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) 2
  exact h1.trans (h2.trans_eq (by ring))

/-- Finite-field Cauchy–Schwarz lower bound `(#A : ℝ) ^ 8 / |F| ≤ prodDiffEnergy A B C D`
whenever `#B = #A`, `#C = #A`, and `#D = #A`. -/
theorem card_pow_eight_div_le_prodDiffEnergy [Fintype F] {A B C D : Finset F}
    (hB : #B = #A) (hC : #C = #A) (hD : #D = #A) :
    (#A : ℝ) ^ 8 / (Fintype.card F : ℝ) ≤ (prodDiffEnergy A B C D : ℝ) := by
  have hcs := sq_card_mul_le_card_prod_sub_mul_prodDiffEnergy A B C D
  rw [hB, hC, hD] at hcs
  have hnat : #A ^ 8 ≤ Fintype.card F * prodDiffEnergy A B C D := by
    calc #A ^ 8 = (#A * #A * #A * #A) ^ 2 := by ring
      _ ≤ #((A - B) * (C - D)) * prodDiffEnergy A B C D := hcs
      _ ≤ Fintype.card F * prodDiffEnergy A B C D := Nat.mul_le_mul_right _ (card_le_univ _)
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard_pos, mul_comm]
  exact_mod_cast hnat

/-- Cauchy–Schwarz lower bound on the nonzero product-difference energy of `A` over a finite
field `F` (`1 < Fintype.card F`). -/
theorem prodDiffNonzeroEnergy_ge [Fintype F] (hF : 1 < Fintype.card F) (A : Finset F) :
    (((#A : ℝ) ^ 4 - (2 * (#A : ℝ) ^ 3 - (#A : ℝ) ^ 2)) ^ 2) / ((Fintype.card F : ℝ) - 1) ≤
      (prodDiffNonzeroEnergy A A A A : ℝ) := by
  let U := ((A - A) * (A - A)).erase 0
  have hsum_all : ∑ x ∈ (A - A) * (A - A), prodDiffRepCount A A A A x =
      ∑ x ∈ U, prodDiffRepCount A A A A x + prodDiffRepCount A A A A 0 := by
    by_cases h0 : (0 : F) ∈ (A - A) * (A - A)
    · rw [← sum_erase_add _ _ h0]
    · have hz : prodDiffRepCount A A A A 0 = 0 := by
        by_contra hne
        exact h0 ((prodDiffRepCount_pos_iff_mem A A A A 0).mp (Nat.pos_of_ne_zero hne))
      rw [show U = (A - A) * (A - A) from erase_eq_of_notMem h0, hz, add_zero]
  have hsum_eq : ∑ x ∈ (A - A) * (A - A), prodDiffRepCount A A A A x = #A ^ 4 := by
    rw [sum_prodDiffRepCount_eq_card_mul]; ring
  have hsq_le : #A ^ 2 ≤ 2 * #A ^ 3 := by
    by_cases hA : #A = 0
    · simp [hA]
    · have : 1 ≤ #A := Nat.pos_of_ne_zero hA; nlinarith
  have hsum_nz_R : ((∑ x ∈ U, prodDiffRepCount A A A A x : ℕ) : ℝ) =
      (#A : ℝ) ^ 4 - (2 * (#A : ℝ) ^ 3 - (#A : ℝ) ^ 2) := by
    have h1 : ((∑ x ∈ U, prodDiffRepCount A A A A x : ℕ) : ℝ) +
        ((prodDiffRepCount A A A A 0 : ℕ) : ℝ) = ((#A ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast (hsum_all.symm.trans hsum_eq)
    rw [prodDiffRepCount_zero_self] at h1
    push_cast [hsq_le] at h1 ⊢; linarith
  have hcs : ((∑ x ∈ U, prodDiffRepCount A A A A x : ℕ) : ℝ) ^ 2 ≤
      (#U : ℝ) * (prodDiffNonzeroEnergy A A A A : ℝ) := by
    have hnat : (∑ x ∈ U, prodDiffRepCount A A A A x) ^ 2 ≤ #U * prodDiffNonzeroEnergy A A A A := by
      rw [prodDiffNonzeroEnergy_eq_sum_sq_erase_zero]; exact sq_sum_le_card_mul_sum_sq
    exact_mod_cast hnat
  have hU_le : (#U : ℝ) ≤ (Fintype.card F : ℝ) - 1 := by
    have h1 : #U ≤ Fintype.card F - 1 := by
      calc #U ≤ #((univ : Finset F).erase 0) :=
            card_le_card (erase_subset_erase 0 (subset_univ _))
        _ = Fintype.card F - 1 := by rw [card_erase_of_mem (mem_univ 0), card_univ]
    have hF1 : 1 ≤ Fintype.card F := le_of_lt hF
    exact_mod_cast h1
  have hden_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card F := by exact_mod_cast hF
    linarith
  rw [div_le_iff₀ hden_pos]
  calc ((#A : ℝ) ^ 4 - (2 * (#A : ℝ) ^ 3 - (#A : ℝ) ^ 2)) ^ 2
      = ((∑ x ∈ U, prodDiffRepCount A A A A x : ℕ) : ℝ) ^ 2 := by rw [hsum_nz_R]
    _ ≤ (#U : ℝ) * (prodDiffNonzeroEnergy A A A A : ℝ) := hcs
    _ ≤ ((Fintype.card F : ℝ) - 1) * (prodDiffNonzeroEnergy A A A A : ℝ) :=
        mul_le_mul_of_nonneg_right hU_le (Nat.cast_nonneg _)
    _ = (prodDiffNonzeroEnergy A A A A : ℝ) * ((Fintype.card F : ℝ) - 1) := mul_comm _ _

end ProdDiffZeroField

end Papers.arxiv_1602_02142
