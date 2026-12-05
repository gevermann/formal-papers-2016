module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giorgis Petridis, "Products of Differences in Prime Order Finite Fields", arXiv:1602.02142v1
(2016-02-05), https://arxiv.org/abs/1602.02142v1. Original paper copyright (c) 2016 Giorgis
Petridis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1602_02142.Defs
public import Papers.arxiv_1602_02142.DilateEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Additive Energy Sum Identities and Product-Difference Reductions

This module formalizes the Bourgain–Katz–Tao identity for sums of dilate additive energies,
the reduction of product-difference energy to sums of squares of dilate additive energies,
the centered-variance rearrangement, the trivial warm-up `p^(2/3)` threshold bound, and
concrete `ZMod 5` non-vacuity witnesses for Giorgis Petridis, *Products of Differences in
Prime Order Finite Fields* (`arXiv:1602.02142v1 (2016-02-05)`).

## Main declarations

* `Papers.arxiv_1602_02142.sum_dilateAddEnergy_ne_zero_add`,
  `Papers.arxiv_1602_02142.sum_dilateAddEnergy_ne_zero`,
  `Papers.arxiv_1602_02142.sum_dilateAddEnergy_ne_zero_real`,
  `Papers.arxiv_1602_02142.sum_dilateAddEnergy_sub_le`:
  Bourgain–Katz–Tao exact identity for the sum of `dilateAddEnergy A ξ` over nonzero
  `ξ : F` and the centered-energy sum upper bound over any subset `S` with `0 ∉ S`.
* `Papers.arxiv_1602_02142.prodDiffNonzeroEnergy_le_sum_sq_dilateAddEnergy`,
  `Papers.arxiv_1602_02142.prodDiffEnergy_le_sub_sq_add_sum_sq_dilateAddEnergy`,
  `Papers.arxiv_1602_02142.prodDiffEnergy_le_add_sum_sq_dilateAddEnergy`: upper bounds on
  nonzero and full product-difference energies for affine dilates `B, C, D` of `A` in terms of
  `∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ ^ 2`.
* `Papers.arxiv_1602_02142.sum_sq_dilateAddEnergy_le`: centered-variance upper bound on
  `∑ ξ ∈ univ.erase 0, (dilateAddEnergy A ξ : ℝ) ^ 2`.
* `Papers.arxiv_1602_02142.sum_sq_dilateAddEnergy_sub_le_trivial`,
  `Papers.arxiv_1602_02142.card_prod_sub_self_gt_half_of_two_thirds`: trivial second-moment
  bound on the centered dilate additive energies and the resulting `p ^ (2 / 3 : ℝ)` threshold
  growth bound `#((A - A) * (A - A)) > p / 2` over `ZMod p`.
* Concrete non-vacuity witnesses on `ZMod 5`:
  `Papers.arxiv_1602_02142.sum_dilateAddEnergy_zmod_five_witness`,
  `Papers.arxiv_1602_02142.prodDiffEnergy_affineDilate_zmod_five_witness`,
  `Papers.arxiv_1602_02142.sum_sq_dilateAddEnergy_zmod_five_witness`,
  `Papers.arxiv_1602_02142.card_prod_sub_self_zmod_five_witness`.

## Source correspondence

`Prod_Diff_Arxiv.tex` (`arXiv:1602.02142v1 (2016-02-05)`):
* Section 2, Lemma 3 (lines 202–221): `sum_dilateAddEnergy_ne_zero_add`,
  `sum_dilateAddEnergy_ne_zero`, `sum_dilateAddEnergy_ne_zero_real`,
  `sum_dilateAddEnergy_sub_le`.
* Section 3 (lines 250–287): `sum_sq_dilateAddEnergy_sub_le_trivial`,
  `card_prod_sub_self_gt_half_of_two_thirds`.
* Section 5, Lemma 6 (lines 340–384): `prodDiffNonzeroEnergy_le_sum_sq_dilateAddEnergy`,
  `prodDiffEnergy_le_sub_sq_add_sum_sq_dilateAddEnergy`,
  `prodDiffEnergy_le_add_sum_sq_dilateAddEnergy`.
* Section 5, Lemma 7 (lines 388–401): `sum_sq_dilateAddEnergy_le`.
-/

@[expose] public section

namespace Papers.arxiv_1602_02142

open Finset
open scoped Pointwise Combinatorics.Additive BigOperators

/-! ### Bourgain–Katz–Tao dilate additive energy sum identity -/

private lemma card_diag_prod {F : Type*} [DecidableEq F] (A : Finset F) :
    #{p ∈ A ×ˢ A | p.1 = p.2} = #A := by
  refine card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    exact hp.1.1
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [mem_filter] at hp₁ hp₂
    exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
  · intro a ha
    exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩

section BourgainKatzTao

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Bourgain–Katz–Tao identity (additive form) over any finite field `F`:
`∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ + 2 * #A ^ 3 = #A ^ 4 + Fintype.card F * #A ^ 2`. -/
theorem sum_dilateAddEnergy_ne_zero_add (A : Finset F) :
    ∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ + 2 * #A ^ 3 = #A ^ 4 + Fintype.card F * #A ^ 2 := by
  have hde : ∀ ξ ∈ univ.erase (0 : F),
      dilateAddEnergy A ξ = #A ^ 2 +
        #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
          q.2.1 ≠ q.2.2 ∧ (q.1.1 - q.1.2) / (q.2.1 - q.2.2) = ξ} :=
    fun ξ _ ↦ dilateAddEnergy_eq_card_sq_add_div A ξ
  rw [sum_congr rfl hde, sum_add_distrib, sum_const, smul_eq_mul,
    card_erase_of_mem (mem_univ (0 : F)), card_univ]
  let T : Finset (F × F) := {p ∈ A ×ˢ A | p.1 ≠ p.2}
  have hfilter : ∀ ξ ∈ univ.erase (0 : F),
      #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
          q.2.1 ≠ q.2.2 ∧ (q.1.1 - q.1.2) / (q.2.1 - q.2.2) = ξ} =
        #{q ∈ T ×ˢ T | (q.1.1 - q.1.2) / (q.2.1 - q.2.2) = ξ} := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := ne_of_mem_erase hξ
    congr 1
    ext q
    simp only [T, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨hq1, hq2⟩, h2, hdiv⟩
      have h1 : q.1.1 ≠ q.1.2 := by
        intro heq
        rw [heq, sub_self, zero_div] at hdiv
        exact hξ0 hdiv.symm
      exact ⟨⟨⟨hq1, h1⟩, ⟨hq2, h2⟩⟩, hdiv⟩
    · rintro ⟨⟨⟨hq1, _⟩, ⟨hq2, h2⟩⟩, hdiv⟩
      exact ⟨⟨hq1, hq2⟩, h2, hdiv⟩
  rw [sum_congr rfl hfilter, sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
  · rw [card_product, ← sq]
    have hsplit := card_filter_add_card_filter_not (s := A ×ˢ A) (p := fun p ↦ p.1 = p.2)
    have hdiag : #{p ∈ A ×ˢ A | p.1 = p.2} = #A := card_diag_prod A
    have hT : #{p ∈ A ×ˢ A | ¬p.1 = p.2} = #T := rfl
    have h2 : #(A ×ˢ A) = #A ^ 2 := by rw [card_product, sq]
    have hk : #T + #A = #A ^ 2 := by linarith
    have hpow : #T ^ 2 + 2 * #A ^ 3 = #A ^ 4 + #A ^ 2 := by
      have hsq : #T ^ 2 + 2 * #T * #A + #A ^ 2 = #A ^ 4 := by
        calc #T ^ 2 + 2 * #T * #A + #A ^ 2 = (#T + #A) ^ 2 := by ring
          _ = (#A ^ 2) ^ 2 := by rw [hk]
          _ = #A ^ 4 := by ring
      have hcube : 2 * #A ^ 3 = 2 * #T * #A + 2 * #A ^ 2 := by
        calc 2 * #A ^ 3 = 2 * #A ^ 2 * #A := by ring
          _ = 2 * (#T + #A) * #A := by rw [hk]
          _ = 2 * #T * #A + 2 * #A ^ 2 := by ring
      linarith
    have hF1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hcardF : (Fintype.card F - 1) * #A ^ 2 + #A ^ 2 = Fintype.card F * #A ^ 2 := by
      calc (Fintype.card F - 1) * #A ^ 2 + #A ^ 2
          = (Fintype.card F - 1 + 1) * #A ^ 2 := by ring
        _ = Fintype.card F * #A ^ 2 := by rw [Nat.sub_add_cancel hF1]
    linarith
  · intro q hq
    simp only [T, mem_product, mem_filter] at hq
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    exact div_ne_zero (sub_ne_zero.mpr hq.1.2) (sub_ne_zero.mpr hq.2.2)

/-- Bourgain–Katz–Tao identity in `ℕ` over any finite field `F`:
`∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ = #A ^ 4 + Fintype.card F * #A ^ 2 - 2 * #A ^ 3`. -/
theorem sum_dilateAddEnergy_ne_zero (A : Finset F) :
    ∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ = #A ^ 4 + Fintype.card F * #A ^ 2 - 2 * #A ^ 3 :=
  Nat.eq_sub_of_add_eq (sum_dilateAddEnergy_ne_zero_add A)

/-- Bourgain–Katz–Tao identity in `ℝ` over any finite field `F`. -/
theorem sum_dilateAddEnergy_ne_zero_real (A : Finset F) :
    ∑ ξ ∈ univ.erase 0, (dilateAddEnergy A ξ : ℝ) =
      (#A : ℝ) ^ 4 + (Fintype.card F : ℝ) * (#A : ℝ) ^ 2 - 2 * (#A : ℝ) ^ 3 := by
  have h : ((∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ + 2 * #A ^ 3 : ℕ) : ℝ) =
      ((#A ^ 4 + Fintype.card F * #A ^ 2 : ℕ) : ℝ) :=
    congrArg Nat.cast (sum_dilateAddEnergy_ne_zero_add A)
  push_cast at h
  linarith

/-- Sum bound on centered dilate additive energies over any subset `S` of nonzero elements
of a finite field `F`:
`∑ ξ ∈ S, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) ≤ |F| * #A ^ 2`. -/
theorem sum_dilateAddEnergy_sub_le (A : Finset F) {S : Finset F} (hS : (0 : F) ∉ S) :
    ∑ ξ ∈ S, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) ≤
      (Fintype.card F : ℝ) * (#A : ℝ) ^ 2 := by
  have hsub : S ⊆ univ.erase 0 := subset_erase.mpr ⟨subset_univ S, hS⟩
  have hnonneg : ∀ ξ ∈ univ.erase (0 : F),
      0 ≤ (dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ) := by
    intro ξ hξ
    exact sub_nonneg.mpr (card_pow_four_div_le_dilateAddEnergy A (ne_of_mem_erase hξ))
  have hle :
      ∑ ξ ∈ S, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) ≤
        ∑ ξ ∈ univ.erase (0 : F),
          ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg hsub fun ξ hξ _ ↦ hnonneg ξ hξ
  have hF1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcard_cast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Nat.cast_sub hF1, Nat.cast_one]
  have hrhs :
      ∑ ξ ∈ univ.erase (0 : F),
          ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) =
        (Fintype.card F : ℝ) * (#A : ℝ) ^ 2 - 2 * (#A : ℝ) ^ 3 +
          (#A : ℝ) ^ 4 / (Fintype.card F : ℝ) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ (0 : F)), card_univ,
      sum_dilateAddEnergy_ne_zero_real A, hcard_cast]
    have hF_ne : (Fintype.card F : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    field_simp
    ring
  have hF_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hA_le : (#A : ℝ) ≤ Fintype.card F := by exact_mod_cast card_le_univ A
  have hdiv_le : (#A : ℝ) ^ 4 / (Fintype.card F : ℝ) ≤ 2 * (#A : ℝ) ^ 3 := by
    rw [div_le_iff₀ hF_pos]
    calc (#A : ℝ) ^ 4 = (#A : ℝ) * (#A : ℝ) ^ 3 := by ring
      _ ≤ (Fintype.card F : ℝ) * (#A : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ = 1 * ((Fintype.card F : ℝ) * (#A : ℝ) ^ 3) := (one_mul _).symm
      _ ≤ 2 * ((Fintype.card F : ℝ) * (#A : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 * (#A : ℝ) ^ 3) * (Fintype.card F : ℝ) := by ring
  linarith [hle, hrhs, hdiv_le]

end BourgainKatzTao

/-! ### Reduction of product-difference energy to sums of squared dilate additive energies -/

section AddEn

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def ratioCount (X Y : Finset F) (ξ : F) : ℕ :=
  #{p ∈ (X ×ˢ Y) ×ˢ (X ×ˢ Y) | p.2.1 ≠ p.2.2 ∧ (p.1.1 - p.1.2) / (p.2.1 - p.2.2) = ξ}

private lemma prodDiffNonzeroEnergy_eq_sum_ratioCount (A B C D : Finset F) :
    prodDiffNonzeroEnergy A B C D = ∑ ξ ∈ univ.erase 0, ratioCount A B ξ * ratioCount C D ξ := by
  rw [prodDiffNonzeroEnergy_def]
  let Nz := {q ∈ ((A ×ˢ B) ×ˢ (C ×ˢ D)) ×ˢ ((A ×ˢ B) ×ˢ (C ×ˢ D)) |
    (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) =
      (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2) ∧
    (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) ≠ 0}
  change #Nz = ∑ ξ ∈ univ.erase 0, ratioCount A B ξ * ratioCount C D ξ
  have hfib : #Nz = ∑ ξ ∈ univ.erase (0 : F),
      #{q ∈ Nz | (q.1.1.1 - q.1.1.2) / (q.2.1.1 - q.2.1.2) = ξ} := by
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    intro q hq
    simp only [Nz, mem_filter] at hq
    have hmul_ne : (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2) ≠ 0 := hq.2.1 ▸ hq.2.2
    have ha_ne : q.1.1.1 - q.1.1.2 ≠ 0 := left_ne_zero_of_mul hq.2.2
    have ha'_ne : q.2.1.1 - q.2.1.2 ≠ 0 := left_ne_zero_of_mul hmul_ne
    exact mem_erase.mpr ⟨div_ne_zero ha_ne ha'_ne, mem_univ _⟩
  rw [hfib]
  refine sum_congr rfl fun ξ hξ ↦ ?_
  have hξ0 : ξ ≠ 0 := ne_of_mem_erase hξ
  rw [ratioCount, ratioCount, ← card_product]
  refine card_bij (fun q _ ↦ ((q.1.1, q.2.1), (q.2.2, q.1.2))) ?_ ?_ ?_
  · intro q hq
    simp only [Nz, mem_filter] at hq
    rcases hq with ⟨⟨hqmem, heq, hnz⟩, hdiv⟩
    rcases mem_product.mp hqmem with ⟨hq1, hq2⟩
    rcases mem_product.mp hq1 with ⟨hab, hcd⟩
    rcases mem_product.mp hq2 with ⟨ha'b', hc'd'⟩
    have hmul_ne : (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2) ≠ 0 := heq ▸ hnz
    have ha'_sub : q.2.1.1 - q.2.1.2 ≠ 0 := left_ne_zero_of_mul hmul_ne
    have hc_sub : q.1.2.1 - q.1.2.2 ≠ 0 := right_ne_zero_of_mul hnz
    have hdiv2 : (q.2.2.1 - q.2.2.2) / (q.1.2.1 - q.1.2.2) = ξ := by
      rw [← hdiv, div_eq_div_iff hc_sub ha'_sub]
      linear_combination -heq
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hab, ha'b'⟩, sub_ne_zero.mp ha'_sub, hdiv⟩,
       mem_filter.mpr ⟨mem_product.mpr ⟨hc'd', hcd⟩, sub_ne_zero.mp hc_sub, hdiv2⟩⟩
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1.1 h.2.2) (Prod.ext h.1.2 h.2.1)
  · intro r hr
    rcases mem_product.mp hr with ⟨hr1, hr2⟩
    rcases mem_filter.mp hr1 with ⟨hr1mem, ha'_ne, hdiv1⟩
    rcases mem_filter.mp hr2 with ⟨hr2mem, hc_ne, hdiv2⟩
    rcases mem_product.mp hr1mem with ⟨hab, ha'b'⟩
    rcases mem_product.mp hr2mem with ⟨hc'd', hcd⟩
    have ha'_sub : r.1.2.1 - r.1.2.2 ≠ 0 := sub_ne_zero.mpr ha'_ne
    have hc_sub : r.2.2.1 - r.2.2.2 ≠ 0 := sub_ne_zero.mpr hc_ne
    have h1 : r.1.1.1 - r.1.1.2 = ξ * (r.1.2.1 - r.1.2.2) := (div_eq_iff ha'_sub).mp hdiv1
    have h2 : r.2.1.1 - r.2.1.2 = ξ * (r.2.2.1 - r.2.2.2) := (div_eq_iff hc_sub).mp hdiv2
    have ha_sub : r.1.1.1 - r.1.1.2 ≠ 0 := by rw [h1]; exact mul_ne_zero hξ0 ha'_sub
    have heq : (r.1.1.1 - r.1.1.2) * (r.2.2.1 - r.2.2.2) =
        (r.1.2.1 - r.1.2.2) * (r.2.1.1 - r.2.1.2) := by
      rw [h1, h2]; ring
    refine ⟨((r.1.1, r.2.2), (r.1.2, r.2.1)), ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨hab, hcd⟩, mem_product.mpr ⟨ha'b', hc'd'⟩⟩,
        heq, mul_ne_zero ha_sub hc_sub⟩, hdiv1⟩

/-- Nonzero product-difference energy upper bound for affine dilates `B, C, D` of `A` over any
finite field `F`:
`prodDiffNonzeroEnergy A B C D ≤ ∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ ^ 2`. -/
theorem prodDiffNonzeroEnergy_le_sum_sq_dilateAddEnergy {A B C D : Finset F}
    (hB : IsAffineDilate A B) (hC : IsAffineDilate A C) (hD : IsAffineDilate A D) :
    prodDiffNonzeroEnergy A B C D ≤ ∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ ^ 2 := by
  have hratio : ∀ {X Y : Finset F}, IsAffineDilate A X → IsAffineDilate A Y →
      ∀ {ξ : F}, ξ ≠ 0 → ratioCount X Y ξ ≤ dilateAddEnergy A ξ := by
    intro X Y hX hY ξ hξ
    let S : Finset ((F × F) × (F × F)) :=
      {p ∈ (X ×ˢ Y) ×ˢ (X ×ˢ Y) | p.1.1 - ξ * p.2.1 = p.1.2 - ξ * p.2.2}
    have hle_S : ratioCount X Y ξ ≤ #S := by
      rw [ratioCount]
      refine card_le_card fun p hp ↦ ?_
      simp only [mem_filter] at hp
      refine mem_filter.mpr ⟨hp.1, ?_⟩
      have hmul : p.1.1 - p.1.2 = ξ * (p.2.1 - p.2.2) :=
        (div_eq_iff (sub_ne_zero.mpr hp.2.1)).mp hp.2.2
      linear_combination hmul
    have hfib : #S = ∑ t : F,
        #{u ∈ X ×ˢ X | u.1 - ξ * u.2 = t} * #{v ∈ Y ×ˢ Y | v.1 - ξ * v.2 = t} := by
      have h1 : #S = ∑ t : F, #{p ∈ S | p.1.1 - ξ * p.2.1 = t} := by
        rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
        intro _ _; exact mem_univ _
      rw [h1]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [← card_product]
      refine card_bij (fun p _ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ?_ ?_ ?_
      · intro p hp
        simp only [S, mem_filter, mem_product] at hp
        exact mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1.1.1, hp.1.1.2.1⟩, hp.2⟩,
           mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1.1.2, hp.1.1.2.2⟩, hp.1.2.symm.trans hp.2⟩⟩
      · intro p₁ _ p₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2 h.2.2)
      · intro r hr
        simp only [mem_product, mem_filter] at hr
        refine ⟨((r.1.1, r.2.1), (r.1.2, r.2.2)), ?_, rfl⟩
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_product.mpr ⟨hr.1.1.1, hr.2.1.1⟩,
              mem_product.mpr ⟨hr.1.1.2, hr.2.1.2⟩⟩,
            hr.1.2.trans hr.2.2.symm⟩, hr.1.2⟩
    let f : F → ℕ := fun t ↦ #{u ∈ X ×ˢ X | u.1 - ξ * u.2 = t}
    let g : F → ℕ := fun t ↦ #{v ∈ Y ×ˢ Y | v.1 - ξ * v.2 = t}
    have hcs_sum : (∑ t : F, f t * g t) ^ 2 ≤ (∑ t : F, f t ^ 2) * ∑ t : F, g t ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq univ f g
    have hX_sum : ∑ t : F, f t ^ 2 = dilateAddEnergy A ξ := by
      rw [← dilateAddEnergy_eq_sum_sq_sub X hξ, dilateAddEnergy_affineDilate hX ξ]
    have hY_sum : ∑ t : F, g t ^ 2 = dilateAddEnergy A ξ := by
      rw [← dilateAddEnergy_eq_sum_sq_sub Y hξ, dilateAddEnergy_affineDilate hY ξ]
    rw [← hfib, hX_sum, hY_sum, ← sq] at hcs_sum
    exact hle_S.trans (le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) hcs_sum)
  rw [prodDiffNonzeroEnergy_eq_sum_ratioCount A B C D]
  refine sum_le_sum fun ξ hξ ↦ ?_
  have hξ0 : ξ ≠ 0 := ne_of_mem_erase hξ
  rw [sq]
  exact Nat.mul_le_mul (hratio (isAffineDilate_self A) hB hξ0) (hratio hC hD hξ0)

/-- Full product-difference energy upper bound for affine dilates `B, C, D` of `A` over any
finite field `F`, retaining the sharp zero-product term `(2 * #A ^ 3 - #A ^ 2) ^ 2`. -/
theorem prodDiffEnergy_le_sub_sq_add_sum_sq_dilateAddEnergy {A B C D : Finset F}
    (hB : IsAffineDilate A B) (hC : IsAffineDilate A C) (hD : IsAffineDilate A D) :
    prodDiffEnergy A B C D ≤
      (2 * #A ^ 3 - #A ^ 2) ^ 2 + ∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ ^ 2 := by
  rw [prodDiffEnergy_eq_zero_add_nonzero]
  exact Nat.add_le_add
    (prodDiffZeroEnergy_le_sub_sq_of_card_eq hB.card_eq hC.card_eq hD.card_eq)
    (prodDiffNonzeroEnergy_le_sum_sq_dilateAddEnergy hB hC hD)

/-- Full product-difference energy upper bound for affine dilates `B, C, D` of `A` over any
finite field `F`:
`prodDiffEnergy A B C D ≤ 4 * #A ^ 6 + ∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ ^ 2`. -/
theorem prodDiffEnergy_le_add_sum_sq_dilateAddEnergy {A B C D : Finset F}
    (hB : IsAffineDilate A B) (hC : IsAffineDilate A C) (hD : IsAffineDilate A D) :
    prodDiffEnergy A B C D ≤ 4 * #A ^ 6 + ∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ ^ 2 := by
  rw [prodDiffEnergy_eq_zero_add_nonzero]
  exact Nat.add_le_add
    (prodDiffZeroEnergy_le_of_card_eq hB.card_eq hC.card_eq hD.card_eq)
    (prodDiffNonzeroEnergy_le_sum_sq_dilateAddEnergy hB hC hD)

end AddEn

/-! ### Centered second-moment rearrangement -/

section Exi2

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Centered-variance upper bound for the sum of squared dilate additive energies over any
finite field `F`. -/
theorem sum_sq_dilateAddEnergy_le (A : Finset F) :
    ∑ ξ ∈ univ.erase 0, (dilateAddEnergy A ξ : ℝ) ^ 2 ≤
      (#A : ℝ) ^ 8 / (Fintype.card F : ℝ) + 2 * (#A : ℝ) ^ 6 +
        ∑ ξ ∈ univ.erase 0,
          ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) ^ 2 := by
  have hexpand : ∀ ξ : F,
      ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) ^ 2 =
        (dilateAddEnergy A ξ : ℝ) ^ 2 -
          2 * ((#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) * (dilateAddEnergy A ξ : ℝ) +
          ((#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) ^ 2 := fun ξ ↦ by ring
  simp_rw [hexpand, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    card_erase_of_mem (mem_univ (0 : F)), card_univ, sum_dilateAddEnergy_ne_zero_real A]
  have hF1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcard_cast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Nat.cast_sub hF1, Nat.cast_one]
  rw [hcard_cast]
  have hF_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hF_ne : (Fintype.card F : ℝ) ≠ 0 := hF_pos.ne'
  have hA_le : (#A : ℝ) ≤ Fintype.card F := by exact_mod_cast card_le_univ A
  have hdiff_nonneg :
      0 ≤ (#A : ℝ) ^ 7 / (Fintype.card F : ℝ) ^ 2 * (4 * (Fintype.card F : ℝ) - (#A : ℝ)) := by
    have h1 : 0 ≤ (#A : ℝ) ^ 7 / (Fintype.card F : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ 4 * (Fintype.card F : ℝ) - (#A : ℝ) := by linarith
    exact mul_nonneg h1 h2
  have hid :
      (#A : ℝ) ^ 7 / (Fintype.card F : ℝ) ^ 2 * (4 * (Fintype.card F : ℝ) - (#A : ℝ)) =
        (#A : ℝ) ^ 8 / (Fintype.card F : ℝ) + 2 * (#A : ℝ) ^ 6 -
          2 * ((#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) *
            ((#A : ℝ) ^ 4 + (Fintype.card F : ℝ) * (#A : ℝ) ^ 2 - 2 * (#A : ℝ) ^ 3) +
          ((Fintype.card F : ℝ) - 1) * ((#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) ^ 2 := by
    field_simp
    ring
  linarith

end Exi2

/-! ### Sketch warm-up: trivial centered second-moment bound and `p^(2/3)` threshold -/

section Sketch

/-- Trivial second-moment upper bound on the centered dilate additive energies over any finite
field `F`:
`∑ ξ ∈ univ.erase 0, ((dilateAddEnergy A ξ : ℝ) - #A ^ 4 / |F|) ^ 2 ≤ |F| * #A ^ 5`. -/
theorem sum_sq_dilateAddEnergy_sub_le_trivial {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) :
    ∑ ξ ∈ univ.erase 0,
        ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) ^ 2 ≤
      (Fintype.card F : ℝ) * (#A : ℝ) ^ 5 := by
  have hterm : ∀ ξ ∈ univ.erase (0 : F),
      ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) ^ 2 ≤
        (#A : ℝ) ^ 3 *
          ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := ne_of_mem_erase hξ
    have hlow : 0 ≤ (dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ) :=
      sub_nonneg.mpr (card_pow_four_div_le_dilateAddEnergy A hξ0)
    have hup : (dilateAddEnergy A ξ : ℝ) ≤ (#A : ℝ) ^ 3 := by
      exact_mod_cast dilateAddEnergy_le_card_cube A hξ0
    have hle_cube :
        (dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ) ≤ (#A : ℝ) ^ 3 := by
      have hdiv : 0 ≤ (#A : ℝ) ^ 4 / (Fintype.card F : ℝ) := by positivity
      linarith
    calc ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) ^ 2
        = ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) *
            ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) := by ring
      _ ≤ (#A : ℝ) ^ 3 *
            ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) :=
          mul_le_mul_of_nonneg_right hle_cube hlow
  calc ∑ ξ ∈ univ.erase (0 : F),
          ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) ^ 2
      ≤ ∑ ξ ∈ univ.erase (0 : F),
          (#A : ℝ) ^ 3 *
            ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) :=
        sum_le_sum hterm
    _ = (#A : ℝ) ^ 3 *
          ∑ ξ ∈ univ.erase (0 : F),
            ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card F : ℝ)) := by
        rw [← mul_sum]
    _ ≤ (#A : ℝ) ^ 3 * ((Fintype.card F : ℝ) * (#A : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_dilateAddEnergy_sub_le A (notMem_erase 0 univ))
          (by positivity)
    _ = (Fintype.card F : ℝ) * (#A : ℝ) ^ 5 := by ring

/-- Warm-up growth bound over prime fields `ZMod p`: there exists `C > 0` such that whenever
`C * p ^ (2 / 3 : ℝ) < #A`, the product of difference sets `(A - A) * (A - A)` has more than
`p / 2` elements. -/
theorem card_prod_sub_self_gt_half_of_two_thirds :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
      C * (p : ℝ) ^ (2 / 3 : ℝ) < (#A : ℝ) → (p : ℝ) / 2 < (#((A - A) * (A - A)) : ℝ) := by
  refine ⟨3, by norm_num, fun p hp A hA ↦ ?_⟩
  have hp_pos_nat : 0 < p := hp.out.pos
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos_nat
  have ha_pos : (0 : ℝ) < #A := by
    have : 0 < (3 : ℝ) * (p : ℝ) ^ (2 / 3 : ℝ) := by positivity
    exact this.trans hA
  have ha_le_p : (#A : ℝ) ≤ p := by
    have h1 : #A ≤ Fintype.card (ZMod p) := card_le_univ A
    rw [ZMod.card p] at h1
    exact_mod_cast h1
  have hcube_pow : ((p : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (p : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hcube : 27 * (p : ℝ) ^ 2 < (#A : ℝ) ^ 3 := by
    have hpow := pow_lt_pow_left₀ hA (by positivity) (by decide : 3 ≠ 0)
    calc 27 * (p : ℝ) ^ 2 = (3 * (p : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
          rw [mul_pow, hcube_pow]; norm_num
      _ < (#A : ℝ) ^ 3 := hpow
  have hsq : 27 * (p : ℝ) < (#A : ℝ) ^ 2 := by
    have h1 : 27 * (p : ℝ) ^ 2 < (p : ℝ) * (#A : ℝ) ^ 2 := by
      calc 27 * (p : ℝ) ^ 2 < (#A : ℝ) ^ 3 := hcube
        _ = (#A : ℝ) * (#A : ℝ) ^ 2 := by ring
        _ ≤ (p : ℝ) * (#A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right ha_le_p (by positivity)
    nlinarith
  have h_energy_bound : (prodDiffEnergy A A A A : ℝ) ≤
      (#A : ℝ) ^ 8 / (p : ℝ) + 6 * (#A : ℝ) ^ 6 + (p : ℝ) * (#A : ℝ) ^ 5 := by
    have h1 : (prodDiffEnergy A A A A : ℝ) ≤
        4 * (#A : ℝ) ^ 6 + ∑ ξ ∈ univ.erase (0 : ZMod p), (dilateAddEnergy A ξ : ℝ) ^ 2 := by
      exact_mod_cast prodDiffEnergy_le_add_sum_sq_dilateAddEnergy
        (isAffineDilate_self A) (isAffineDilate_self A) (isAffineDilate_self A)
    have h2 := sum_sq_dilateAddEnergy_le A
    have h3 := sum_sq_dilateAddEnergy_sub_le_trivial A
    rw [ZMod.card p] at h2 h3
    linarith
  have hterm1 : (p : ℝ) * (#A : ℝ) ^ 5 < (1 / 27 : ℝ) * ((#A : ℝ) ^ 8 / (p : ℝ)) := by
    have hmul : (p : ℝ) * (#A : ℝ) ^ 5 * (27 * (p : ℝ)) < (#A : ℝ) ^ 8 := by
      have : 0 < (#A : ℝ) ^ 5 := by positivity
      calc (p : ℝ) * (#A : ℝ) ^ 5 * (27 * (p : ℝ))
          = (27 * (p : ℝ) ^ 2) * (#A : ℝ) ^ 5 := by ring
        _ < (#A : ℝ) ^ 3 * (#A : ℝ) ^ 5 := mul_lt_mul_of_pos_right hcube this
        _ = (#A : ℝ) ^ 8 := by ring
    calc (p : ℝ) * (#A : ℝ) ^ 5 < (#A : ℝ) ^ 8 / (27 * (p : ℝ)) :=
          (lt_div_iff₀ (by positivity)).mpr hmul
      _ = (1 / 27 : ℝ) * ((#A : ℝ) ^ 8 / (p : ℝ)) := by ring
  have hterm2 : 6 * (#A : ℝ) ^ 6 < (2 / 9 : ℝ) * ((#A : ℝ) ^ 8 / (p : ℝ)) := by
    have hmul : 6 * (#A : ℝ) ^ 6 * (27 * (p : ℝ)) < 6 * (#A : ℝ) ^ 8 := by
      have : 0 < (#A : ℝ) ^ 6 := by positivity
      calc 6 * (#A : ℝ) ^ 6 * (27 * (p : ℝ))
          = 6 * ((27 * (p : ℝ)) * (#A : ℝ) ^ 6) := by ring
        _ < 6 * ((#A : ℝ) ^ 2 * (#A : ℝ) ^ 6) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hsq this) (by norm_num)
        _ = 6 * (#A : ℝ) ^ 8 := by ring
    calc 6 * (#A : ℝ) ^ 6 < (6 * (#A : ℝ) ^ 8) / (27 * (p : ℝ)) :=
          (lt_div_iff₀ (by positivity)).mpr hmul
      _ = (2 / 9 : ℝ) * ((#A : ℝ) ^ 8 / (p : ℝ)) := by ring
  have h_strict : (prodDiffEnergy A A A A : ℝ) < 2 * ((#A : ℝ) ^ 8 / (p : ℝ)) := by
    have ha8_pos : 0 < (#A : ℝ) ^ 8 / (p : ℝ) := by positivity
    linarith
  have hcs : (#A : ℝ) ^ 8 ≤ (#((A - A) * (A - A)) : ℝ) * (prodDiffEnergy A A A A : ℝ) := by
    have hnat : #A ^ 8 ≤ #((A - A) * (A - A)) * prodDiffEnergy A A A A := by
      calc #A ^ 8 = (#A * #A * #A * #A) ^ 2 := by ring
        _ ≤ #((A - A) * (A - A)) * prodDiffEnergy A A A A :=
            sq_card_mul_le_card_prod_sub_mul_prodDiffEnergy A A A A
    exact_mod_cast hnat
  by_contra hnot
  have hle : (#((A - A) * (A - A)) : ℝ) ≤ (p : ℝ) / 2 := le_of_not_gt hnot
  have hprod_nonneg : (0 : ℝ) ≤ (prodDiffEnergy A A A A : ℝ) := Nat.cast_nonneg _
  have hp2_pos : (0 : ℝ) < (p : ℝ) / 2 := by linarith
  have hcontra : (#A : ℝ) ^ 8 < (#A : ℝ) ^ 8 := by
    calc (#A : ℝ) ^ 8 ≤ (#((A - A) * (A - A)) : ℝ) * (prodDiffEnergy A A A A : ℝ) := hcs
      _ ≤ ((p : ℝ) / 2) * (prodDiffEnergy A A A A : ℝ) :=
          mul_le_mul_of_nonneg_right hle hprod_nonneg
      _ < ((p : ℝ) / 2) * (2 * ((#A : ℝ) ^ 8 / (p : ℝ))) :=
          mul_lt_mul_of_pos_left h_strict hp2_pos
      _ = (#A : ℝ) ^ 8 := by field_simp
  exact lt_irrefl _ hcontra

end Sketch

/-! ### Concrete non-vacuity witnesses on `ZMod 5` -/

section Witnesses

private lemma zmod5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_three_ne_zero : (3 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_four_ne_zero : (4 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_zero_notMem_123 : (0 : ZMod 5) ∉ ({1, 2, 3} : Finset (ZMod 5)) := by decide
private lemma zmod5_card_012 : #({0, 1, 2} : Finset (ZMod 5)) = 3 := by decide
private lemma zmod5_three_notMem_012 : (3 : ZMod 5) ∉ ({0, 1, 2} : Finset (ZMod 5)) := by decide
private lemma zmod5_two_mul_one_add : (1 : ZMod 5) + 2 * 1 = 3 := by decide
private lemma zmod5_three_mul_two_add : (2 : ZMod 5) + 3 * 2 = 3 := by decide
private lemma zmod5_prod_nz : ((0 : ZMod 5) - 1) * (2 - 3) ≠ 0 := by decide

/-- Non-vacuity witness on `ZMod 5`: for `A = {0, 1, 2}` and `S = {1, 2, 3}`, `(0 : ZMod 5) ∉ S`,
the nonzero dilate additive energy sum equals `72`, and the centered energy bound holds. -/
theorem sum_dilateAddEnergy_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    let S : Finset (ZMod 5) := {1, 2, 3}
    (0 : ZMod 5) ∉ S ∧
      ∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ = 72 ∧
      ∑ ξ ∈ S, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card (ZMod 5) : ℝ)) ≤
        (Fintype.card (ZMod 5) : ℝ) * (#A : ℝ) ^ 2 := by
  intro A S
  have hS0 : (0 : ZMod 5) ∉ S := zmod5_zero_notMem_123
  have hAcard : #A = 3 := zmod5_card_012
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsum : ∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ = 72 := by
    rw [sum_dilateAddEnergy_ne_zero A, hAcard, ZMod.card 5]
    norm_num
  exact ⟨hS0, hsum, sum_dilateAddEnergy_sub_le A hS0⟩

private lemma prodDiffNonzeroEnergy_pos_of_mem {R : Type*} [Ring R] [DecidableEq R]
    {A B C D : Finset R} {a : R} (ha : a ∈ A) {b : R} (hb : b ∈ B)
    {c : R} (hc : c ∈ C) {d : R} (hd : d ∈ D) (hne : (a - b) * (c - d) ≠ 0) :
    0 < prodDiffNonzeroEnergy A B C D := by
  rw [prodDiffNonzeroEnergy_def, card_pos]
  refine ⟨(((a, b), (c, d)), ((a, b), (c, d))), mem_filter.mpr ⟨?_, rfl, hne⟩⟩
  simp only [mem_product]
  exact ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩⟩

/-- Non-vacuity witness on `ZMod 5`: `A = {0, 1, 2}` and non-trivial affine dilates
`B = 1 + 2 • A`, `C = 2 + 3 • A`, `D = 3 + 4 • A` are pairwise distinct from `A`, satisfy
`0 < prodDiffNonzeroEnergy A B C D`, and satisfy the energy upper bounds. -/
theorem prodDiffEnergy_affineDilate_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    let B : Finset (ZMod 5) := (1 : ZMod 5) +ᵥ (2 : ZMod 5) • A
    let C : Finset (ZMod 5) := (2 : ZMod 5) +ᵥ (3 : ZMod 5) • A
    let D : Finset (ZMod 5) := (3 : ZMod 5) +ᵥ (4 : ZMod 5) • A
    IsAffineDilate A B ∧ IsAffineDilate A C ∧ IsAffineDilate A D ∧
      B ≠ A ∧ C ≠ A ∧ D ≠ A ∧
      0 < prodDiffNonzeroEnergy A B C D ∧
      prodDiffNonzeroEnergy A B C D ≤ ∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ ^ 2 ∧
      prodDiffEnergy A B C D ≤
        (2 * #A ^ 3 - #A ^ 2) ^ 2 + ∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ ^ 2 ∧
      prodDiffEnergy A B C D ≤ 4 * #A ^ 6 + ∑ ξ ∈ univ.erase 0, dilateAddEnergy A ξ ^ 2 := by
  intro A B C D
  have hB : IsAffineDilate A B := ⟨1, 2, zmod5_two_ne_zero, rfl⟩
  have hC : IsAffineDilate A C := ⟨2, 3, zmod5_three_ne_zero, rfl⟩
  have hD : IsAffineDilate A D := ⟨3, 4, zmod5_four_ne_zero, rfl⟩
  have h0A : (0 : ZMod 5) ∈ A := by simp [A]
  have h1A : (1 : ZMod 5) ∈ A := by simp [A]
  have h2A : (2 : ZMod 5) ∈ A := by simp [A]
  have h3nA : (3 : ZMod 5) ∉ A := zmod5_three_notMem_012
  have h3B : (3 : ZMod 5) ∈ B := by
    refine mem_vadd_finset.mpr ⟨(2 : ZMod 5) * 1, mem_smul_finset.mpr ⟨1, h1A, rfl⟩, ?_⟩
    simpa [vadd_eq_add, smul_eq_mul] using zmod5_two_mul_one_add
  have h3C : (3 : ZMod 5) ∈ C := by
    refine mem_vadd_finset.mpr ⟨(3 : ZMod 5) * 2, mem_smul_finset.mpr ⟨2, h2A, rfl⟩, ?_⟩
    simpa [vadd_eq_add, smul_eq_mul] using zmod5_three_mul_two_add
  have h3D : (3 : ZMod 5) ∈ D :=
    mem_vadd_finset.mpr ⟨0, mem_smul_finset.mpr ⟨0, h0A, by simp⟩, by simp⟩
  have hBA : B ≠ A := fun h ↦ h3nA (h ▸ h3B)
  have hCA : C ≠ A := fun h ↦ h3nA (h ▸ h3C)
  have hDA : D ≠ A := fun h ↦ h3nA (h ▸ h3D)
  have hpos : 0 < prodDiffNonzeroEnergy A B C D := by
    have hb : (1 : ZMod 5) ∈ B :=
      mem_vadd_finset.mpr ⟨0, mem_smul_finset.mpr ⟨0, h0A, by simp⟩, by simp⟩
    have hc : (2 : ZMod 5) ∈ C :=
      mem_vadd_finset.mpr ⟨0, mem_smul_finset.mpr ⟨0, h0A, by simp⟩, by simp⟩
    exact prodDiffNonzeroEnergy_pos_of_mem h0A hb hc h3D zmod5_prod_nz
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨hB, hC, hD, hBA, hCA, hDA, hpos,
    prodDiffNonzeroEnergy_le_sum_sq_dilateAddEnergy hB hC hD,
    prodDiffEnergy_le_sub_sq_add_sum_sq_dilateAddEnergy hB hC hD,
    prodDiffEnergy_le_add_sum_sq_dilateAddEnergy hB hC hD⟩

/-- Non-vacuity witness on `ZMod 5`: centered-variance and trivial second-moment bounds on
`A = {0, 1, 2}`. -/
theorem sum_sq_dilateAddEnergy_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    ∑ ξ ∈ univ.erase 0, (dilateAddEnergy A ξ : ℝ) ^ 2 ≤
        (#A : ℝ) ^ 8 / (Fintype.card (ZMod 5) : ℝ) + 2 * (#A : ℝ) ^ 6 +
          ∑ ξ ∈ univ.erase 0,
            ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card (ZMod 5) : ℝ)) ^ 2 ∧
      ∑ ξ ∈ univ.erase 0,
          ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (Fintype.card (ZMod 5) : ℝ)) ^ 2 ≤
        (Fintype.card (ZMod 5) : ℝ) * (#A : ℝ) ^ 5 := by
  intro A
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨sum_sq_dilateAddEnergy_le A, sum_sq_dilateAddEnergy_sub_le_trivial A⟩

/-- Non-vacuity witness on `ZMod 5`: `#((A - A) * (A - A)) > 5 / 2` for `A = {0, 1, 2}`. -/
theorem card_prod_sub_self_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    (5 : ℝ) / 2 < (#((A - A) * (A - A)) : ℝ) := by
  intro A
  have h0A : (0 : ZMod 5) ∈ A := by simp [A]
  have h1A : (1 : ZMod 5) ∈ A := by simp [A]
  have h2A : (2 : ZMod 5) ∈ A := by simp [A]
  have hsub : A - A = univ := by
    ext x
    simp only [mem_univ, iff_true, mem_sub]
    fin_cases x
    · exact ⟨0, h0A, 0, h0A, rfl⟩
    · exact ⟨1, h1A, 0, h0A, rfl⟩
    · exact ⟨2, h2A, 0, h0A, rfl⟩
    · exact ⟨0, h0A, 2, h2A, rfl⟩
    · exact ⟨0, h0A, 1, h1A, rfl⟩
  have hmul : (A - A) * (A - A) = univ := by
    rw [hsub]
    ext x
    simp only [mem_univ, iff_true, mem_mul, true_and]
    exact ⟨1, x, one_mul x⟩
  rw [hmul, card_univ, ZMod.card 5]
  norm_num

end Witnesses

end Papers.arxiv_1602_02142
