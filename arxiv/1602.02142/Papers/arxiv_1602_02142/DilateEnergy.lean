module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giorgis Petridis, "Products of Differences in Prime Order Finite Fields", arXiv:1602.02142v1
(2016-02-05), https://arxiv.org/abs/1602.02142v1. Original paper copyright (c) 2016 Giorgis
Petridis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1602_02142.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.Tactic.Linarith

/-!
# Dilate Additive Energies, Shifted Multiplicative Energies, and Witnesses

This module defines dilate additive energy `E_+(A, ξ A)` and shifted multiplicative energy
`E_×(A, A + ξ)`, establishes all four equivalent formulations of `E_+(A, ξ A)`, proves affine
dilate invariance and Cauchy–Schwarz bounds, and provides concrete `ZMod 5` non-vacuity
witnesses for Giorgis Petridis, *Products of Differences in Prime Order Finite Fields*
(`arXiv:1602.02142v1 (2016-02-05)`).

## Main declarations

* `Papers.arxiv_1602_02142.dilateAddEnergy`: dilate additive energy `E_+(A, ξ A)` counting
  `a₁ - a₂ = ξ * (a₃ - a₄)`, equivalence of all four characterizations
  (`dilateAddEnergy_eq_addEnergy`, `dilateAddEnergy_eq_sum_sq_add`,
  `dilateAddEnergy_eq_sum_sq_sub`, `dilateAddEnergy_eq_card_sq_add_div`), affine dilate invariance
  (`dilateAddEnergy_affineDilate`), and Cauchy–Schwarz bounds
  (`sq_sum_mulAddRepCount_le_card_support_mul_dilateAddEnergy`,
  `card_pow_four_div_le_dilateAddEnergy`).
* `Papers.arxiv_1602_02142.shiftMulEnergy`, `Papers.arxiv_1602_02142.mulEnergySelf`:
  shifted multiplicative energy `E_×(A, A + ξ)` and self multiplicative energy `E_×(A) = Eₘ[A, A]`.
* Concrete non-vacuity witnesses on `ZMod 5`: `isAffineDilate_zmod_five_witness`,
  `dilateAddEnergy_zmod_five_witness`, `prodDiffEnergy_zmod_five_witness`,
  `shiftMulEnergy_zmod_five_witness`.

## Source correspondence

`Prod_Diff_Arxiv.tex` (`arXiv:1602.02142v1 (2016-02-05)`):
* Section 2 (Eq. (1), lines 186–199): `dilateAddEnergy`, `dilateAddEnergy_eq_addEnergy`,
  `dilateAddEnergy_eq_sum_sq_add`, `dilateAddEnergy_eq_sum_sq_sub`,
  `dilateAddEnergy_eq_card_sq_add_div`,
  `sq_sum_mulAddRepCount_le_card_support_mul_dilateAddEnergy`,
  `card_pow_four_div_le_dilateAddEnergy`.
* Section 4 (lines 315–318): `shiftMulEnergy`, `mulEnergySelf`, `mulEnergySelf_eq_mulEnergy`,
  `card_sq_le_mulEnergySelf`.
* Section 5 (line 373): `dilateAddEnergy_affineDilate`.
-/

@[expose] public section

namespace Papers.arxiv_1602_02142

open Finset
open scoped Pointwise Combinatorics.Additive BigOperators

/-! ### Private combinatorial helper -/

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

/-! ### Dilate additive energy -/

section DilateAddEnergy

variable {R : Type*} [Ring R] [DecidableEq R]

/-- The dilate additive energy `E_+(A, ξ A)` counting quadruples
`((a₁, a₂), (a₃, a₄)) ∈ (A × A) × (A × A)` satisfying `a₁ - a₂ = ξ * (a₃ - a₄)`. -/
def dilateAddEnergy (A : Finset R) (ξ : R) : ℕ :=
  #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | q.1.1 - q.1.2 = ξ * (q.2.1 - q.2.2)}

/-- Definitional unfolding of `dilateAddEnergy`. -/
theorem dilateAddEnergy_def (A : Finset R) (ξ : R) :
    dilateAddEnergy A ξ =
      #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | q.1.1 - q.1.2 = ξ * (q.2.1 - q.2.2)} := rfl

/-- `dilateAddEnergy` vanishes on the empty set. -/
@[simp, grind =] theorem dilateAddEnergy_empty (ξ : R) :
    dilateAddEnergy (∅ : Finset R) ξ = 0 := by simp [dilateAddEnergy_def]

/-- `dilateAddEnergy` equals `1` on any singleton. -/
@[simp, grind =] theorem dilateAddEnergy_singleton (a ξ : R) :
    dilateAddEnergy {a} ξ = 1 := by simp [dilateAddEnergy_def, filter_singleton]

/-- Trivial diagonal lower bound `#A ^ 2 ≤ dilateAddEnergy A ξ`. -/
theorem card_sq_le_dilateAddEnergy (A : Finset R) (ξ : R) :
    #A ^ 2 ≤ dilateAddEnergy A ξ := by
  rw [dilateAddEnergy_def, sq, ← card_product]
  refine card_le_card_of_injOn (fun p ↦ ((p.1, p.1), (p.2, p.2))) ?_ ?_
  · intro p hp; simp only [mem_coe, mem_product, mem_filter] at hp ⊢
    exact ⟨⟨⟨hp.1, hp.1⟩, ⟨hp.2, hp.2⟩⟩, by simp⟩
  · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 h.2.1

end DilateAddEnergy

section DilateAddEnergyField

variable {F : Type*} [Field F] [DecidableEq F]

private lemma card_filter_smul_right (A : Finset F) {ξ : F} (hξ : ξ ≠ 0) (g : F → F → F) (x : F) :
    #{p ∈ A ×ˢ (ξ • A) | g p.1 p.2 = x} = #{p ∈ A ×ˢ A | g p.1 (ξ * p.2) = x} := by
  symm
  refine card_bij (fun p _ ↦ (p.1, ξ * p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_smul_finset, smul_eq_mul] at hp ⊢
    exact ⟨⟨hp.1.1, ⟨p.2, hp.1.2, rfl⟩⟩, hp.2⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (mul_left_cancel₀ hξ h.2)
  · intro r hr
    simp only [mem_filter, mem_product, mem_smul_finset, smul_eq_mul] at hr
    rcases hr with ⟨⟨hr1, ⟨a, ha, ha_eq⟩⟩, heq⟩
    exact ⟨(r.1, a), mem_filter.mpr ⟨mem_product.mpr ⟨hr1, ha⟩, by rwa [ha_eq]⟩,
      Prod.ext rfl ha_eq⟩

/-- Upper bound `dilateAddEnergy A ξ ≤ #A ^ 3` for nonzero `ξ`. -/
theorem dilateAddEnergy_le_card_cube (A : Finset F) {ξ : F} (hξ : ξ ≠ 0) :
    dilateAddEnergy A ξ ≤ #A ^ 3 := by
  rw [dilateAddEnergy_def]
  have hcard : #((A ×ˢ A) ×ˢ A) = #A ^ 3 := by rw [card_product, card_product]; ring
  rw [← hcard]
  refine card_le_card_of_injOn (fun q ↦ ((q.1.1, q.1.2), q.2.1)) ?_ ?_
  · intro q hq; simp only [mem_coe, mem_filter, mem_product] at hq ⊢; exact ⟨hq.1.1, hq.1.2.1⟩
  · intro q₁ hq₁ q₂ hq₂ h
    simp only [mem_coe, mem_filter] at hq₁ hq₂; simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨h11, h12⟩, h21⟩
    have hdiff : ξ * (q₁.2.1 - q₁.2.2) = ξ * (q₂.2.1 - q₂.2.2) := by
      rw [← hq₁.2, ← hq₂.2, h11, h12]
    have hsub := mul_left_cancel₀ hξ hdiff
    rw [h21] at hsub
    exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 (sub_right_inj.mp hsub))

/-- Equivalence between `dilateAddEnergy A ξ` and Mathlib's additive energy `E[A, ξ • A]` for
nonzero `ξ`. -/
theorem dilateAddEnergy_eq_addEnergy (A : Finset F) {ξ : F} (hξ : ξ ≠ 0) :
    dilateAddEnergy A ξ = E[A, ξ • A] := by
  rw [dilateAddEnergy_def, addEnergy]
  refine card_bij (fun q _ ↦ ((q.1.1, q.1.2), (ξ * q.2.2, ξ * q.2.1))) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_product, mem_smul_finset, smul_eq_mul] at hq ⊢
    refine ⟨⟨hq.1.1, ⟨⟨q.2.2, hq.1.2.2, rfl⟩, ⟨q.2.1, hq.1.2.1, rfl⟩⟩⟩, ?_⟩
    have hq2 := hq.2; rw [mul_sub, sub_eq_sub_iff_add_eq_add, add_comm (ξ * q.2.1)] at hq2
    exact hq2
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1.1 h.1.2)
      (Prod.ext (mul_left_cancel₀ hξ h.2.2) (mul_left_cancel₀ hξ h.2.1))
  · intro r hr
    simp only [mem_filter, mem_product, mem_smul_finset, smul_eq_mul] at hr
    rcases hr with ⟨⟨hr1, ⟨b₁, hb₁, hb₁eq⟩, ⟨b₂, hb₂, hb₂eq⟩⟩, heq⟩
    refine ⟨((r.1.1, r.1.2), (b₂, b₁)), mem_filter.mpr ?_, ?_⟩
    · refine ⟨mem_product.mpr ⟨mem_product.mpr hr1, mem_product.mpr ⟨hb₂, hb₁⟩⟩, ?_⟩
      rw [mul_sub, sub_eq_sub_iff_add_eq_add, add_comm (ξ * b₂), hb₁eq, hb₂eq]; exact heq
    · simp [hb₁eq, hb₂eq]

/-- Second-moment representation of `dilateAddEnergy A ξ` via `mulAddRepCount A {ξ} A x`. -/
theorem dilateAddEnergy_eq_sum_sq_add [Fintype F] (A : Finset F) {ξ : F} (hξ : ξ ≠ 0) :
    dilateAddEnergy A ξ = ∑ x : F, mulAddRepCount A {ξ} A x ^ 2 := by
  rw [dilateAddEnergy_eq_addEnergy A hξ, addEnergy_eq_sum_sq]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mulAddRepCount_singleton_mid, card_filter_smul_right A hξ (· + ·) x]

/-- Second-moment representation of `dilateAddEnergy A ξ` via difference representation counts
`a - ξ * a' = x`. -/
theorem dilateAddEnergy_eq_sum_sq_sub [Fintype F] (A : Finset F) {ξ : F} (hξ : ξ ≠ 0) :
    dilateAddEnergy A ξ = ∑ x : F, #{p ∈ A ×ˢ A | p.1 - ξ * p.2 = x} ^ 2 := by
  rw [dilateAddEnergy_eq_addEnergy A hξ]
  have hbij : E[A, ξ • A] =
      #{q ∈ (A ×ˢ (ξ • A)) ×ˢ (A ×ˢ (ξ • A)) | q.1.1 - q.1.2 = q.2.1 - q.2.2} := by
    rw [addEnergy]
    refine card_bij (fun q _ ↦ ((q.1.1, q.2.2), (q.1.2, q.2.1))) ?_ ?_ ?_
    · intro q hq; simp only [mem_filter, mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.1.2, hq.1.2.1⟩⟩, sub_eq_sub_iff_add_eq_add.mpr hq.2⟩
    · intro q₁ _ q₂ _ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.2.2 h.1.2)
    · intro r hr; simp only [mem_filter, mem_product] at hr
      exact ⟨((r.1.1, r.2.1), (r.2.2, r.1.2)), mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_product.mpr ⟨hr.1.1.1, hr.1.2.1⟩,
          mem_product.mpr ⟨hr.1.2.2, hr.1.1.2⟩⟩, sub_eq_sub_iff_add_eq_add.mp hr.2⟩, rfl⟩
  rw [hbij, card_filter_prod_eq_sum_card_sq (A ×ˢ (ξ • A)) univ (fun p ↦ p.1 - p.2)
    fun _ _ ↦ mem_univ _]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [card_filter_smul_right A hξ (· - ·) x]

/-- Ratio characterization of `dilateAddEnergy A ξ`:
`dilateAddEnergy A ξ = #A ^ 2 + #{q | q.2.1 ≠ q.2.2 ∧ (q.1.1 - q.1.2) / (q.2.1 - q.2.2) = ξ}`. -/
theorem dilateAddEnergy_eq_card_sq_add_div (A : Finset F) (ξ : F) :
    dilateAddEnergy A ξ = #A ^ 2 +
      #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
        q.2.1 ≠ q.2.2 ∧ (q.1.1 - q.1.2) / (q.2.1 - q.2.2) = ξ} := by
  rw [dilateAddEnergy_def]
  let E := {q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | q.1.1 - q.1.2 = ξ * (q.2.1 - q.2.2)}
  have hsplit := card_filter_add_card_filter_not (s := E) (p := fun q ↦ q.2.1 = q.2.2)
  have hdiag_eq : {q ∈ E | q.2.1 = q.2.2} =
      {p ∈ A ×ˢ A | p.1 = p.2} ×ˢ {p ∈ A ×ˢ A | p.1 = p.2} := by
    ext q; simp only [E, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨hqmem, hqeq⟩, h2⟩
      rw [h2, sub_self, mul_zero, sub_eq_zero] at hqeq
      exact ⟨⟨hqmem.1, hqeq⟩, ⟨hqmem.2, h2⟩⟩
    · rintro ⟨⟨h1, heq1⟩, ⟨h2, heq2⟩⟩
      exact ⟨⟨⟨h1, h2⟩, by simp [heq1, heq2]⟩, heq2⟩
  have hdiag : #{q ∈ E | q.2.1 = q.2.2} = #A ^ 2 := by
    rw [hdiag_eq, card_product, card_filter_eq_prod, inter_self, sq]
  have hnd : {q ∈ E | ¬q.2.1 = q.2.2} =
      {q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
        q.2.1 ≠ q.2.2 ∧ (q.1.1 - q.1.2) / (q.2.1 - q.2.2) = ξ} := by
    ext q; simp only [E, mem_filter, ne_eq]
    exact ⟨fun ⟨⟨hqmem, hqeq⟩, hne⟩ ↦ ⟨hqmem, hne, (div_eq_iff (sub_ne_zero.mpr hne)).mpr hqeq⟩,
      fun ⟨hqmem, hne, hdiv⟩ ↦ ⟨⟨hqmem, (div_eq_iff (sub_ne_zero.mpr hne)).mp hdiv⟩, hne⟩⟩
  rw [← hsplit, hdiag, hnd]

/-- Invariance of `dilateAddEnergy` under affine dilations `IsAffineDilate A B`. -/
theorem dilateAddEnergy_affineDilate {A B : Finset F} (hAB : IsAffineDilate A B) (ξ : F) :
    dilateAddEnergy B ξ = dilateAddEnergy A ξ := by
  rcases hAB with ⟨c, lam, hlam, rfl⟩
  rw [dilateAddEnergy_def, dilateAddEnergy_def]
  symm
  refine card_bij (fun q _ ↦ ((c + lam * q.1.1, c + lam * q.1.2),
      (c + lam * q.2.1, c + lam * q.2.2))) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_product, mem_vadd_finset, mem_smul_finset,
      vadd_eq_add, smul_eq_mul] at hq ⊢
    refine ⟨⟨⟨⟨_, ⟨_, hq.1.1.1, rfl⟩, rfl⟩, ⟨_, ⟨_, hq.1.1.2, rfl⟩, rfl⟩⟩,
      ⟨_, ⟨_, hq.1.2.1, rfl⟩, rfl⟩, ⟨_, ⟨_, hq.1.2.2, rfl⟩, rfl⟩⟩, ?_⟩
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub,
      mul_left_comm ξ lam, hq.2]
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    have inj : Function.Injective (fun x : F ↦ c + lam * x) :=
      (add_right_injective c).comp (mul_right_injective₀ hlam)
    exact Prod.ext (Prod.ext (inj h.1.1) (inj h.1.2)) (Prod.ext (inj h.2.1) (inj h.2.2))
  · intro r hr
    simp only [mem_filter, mem_product, mem_vadd_finset, mem_smul_finset,
      vadd_eq_add, smul_eq_mul] at hr
    rcases hr with ⟨⟨⟨⟨_, ⟨a₁, ha₁, rfl⟩, h11⟩, ⟨_, ⟨a₂, ha₂, rfl⟩, h12⟩⟩,
      ⟨_, ⟨a₃, ha₃, rfl⟩, h21⟩, ⟨_, ⟨a₄, ha₄, rfl⟩, h22⟩⟩, heq⟩
    refine ⟨((a₁, a₂), (a₃, a₄)), mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha₁, ha₂⟩,
      mem_product.mpr ⟨ha₃, ha₄⟩⟩, ?_⟩, Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)⟩
    rw [← h11, ← h12, ← h21, ← h22] at heq
    apply mul_left_cancel₀ hlam
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub,
      mul_left_comm ξ lam] at heq
    rw [mul_sub, mul_sub] at heq ⊢
    exact heq

/-- Cauchy–Schwarz inequality for `dilateAddEnergy`:
`(#A ^ 2) ^ 2 ≤ #(A + ξ • A) * dilateAddEnergy A ξ`. -/
theorem sq_sum_mulAddRepCount_le_card_support_mul_dilateAddEnergy (A : Finset F)
    {ξ : F} (hξ : ξ ≠ 0) :
    (#A ^ 2) ^ 2 ≤ #(A + ξ • A) * dilateAddEnergy A ξ := by
  rw [dilateAddEnergy_eq_addEnergy A hξ]
  have hcard : #(ξ • A) = #A := by
    rw [smul_finset_def]; exact card_image_of_injective A (mul_right_injective₀ hξ)
  have hcs := le_card_add_mul_addEnergy A (ξ • A)
  rw [hcard] at hcs
  calc (#A ^ 2) ^ 2 = #A ^ 2 * #A ^ 2 := by ring
    _ ≤ #(A + ξ • A) * E[A, ξ • A] := hcs

/-- Finite-field Cauchy–Schwarz lower bound `(#A : ℝ) ^ 4 / |F| ≤ dilateAddEnergy A ξ`. -/
theorem card_pow_four_div_le_dilateAddEnergy [Fintype F] (A : Finset F) {ξ : F} (hξ : ξ ≠ 0) :
    (#A : ℝ) ^ 4 / (Fintype.card F : ℝ) ≤ (dilateAddEnergy A ξ : ℝ) := by
  have hcs := sq_sum_mulAddRepCount_le_card_support_mul_dilateAddEnergy A hξ
  have hnat : #A ^ 4 ≤ Fintype.card F * dilateAddEnergy A ξ := by
    calc #A ^ 4 = (#A ^ 2) ^ 2 := by ring
      _ ≤ #(A + ξ • A) * dilateAddEnergy A ξ := hcs
      _ ≤ Fintype.card F * dilateAddEnergy A ξ := Nat.mul_le_mul_right _ (card_le_univ _)
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard_pos, mul_comm]
  exact_mod_cast hnat

end DilateAddEnergyField

/-! ### Multiplicative shifted energy -/

section ShiftMulEnergy

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- The shifted multiplicative energy `E_×(A, A + ξ)` counting quadruples
`((a₁, a₂), (a₃, a₄)) ∈ (A × A) × (A × A)` satisfying `a₁ * (a₂ + ξ) = a₃ * (a₄ + ξ)`. -/
def shiftMulEnergy (A : Finset R) (ξ : R) : ℕ :=
  #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | q.1.1 * (q.1.2 + ξ) = q.2.1 * (q.2.2 + ξ)}

/-- The self multiplicative energy `E_×(A) = E_×(A, A)`. -/
def mulEnergySelf (A : Finset R) : ℕ := shiftMulEnergy A 0

/-- Definitional unfolding of `shiftMulEnergy`. -/
theorem shiftMulEnergy_def (A : Finset R) (ξ : R) :
    shiftMulEnergy A ξ =
      #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | q.1.1 * (q.1.2 + ξ) = q.2.1 * (q.2.2 + ξ)} := rfl

/-- Definitional unfolding of `mulEnergySelf`. -/
theorem mulEnergySelf_def (A : Finset R) :
    mulEnergySelf A = shiftMulEnergy A 0 := rfl

/-- `shiftMulEnergy` vanishes on the empty set. -/
@[simp, grind =] theorem shiftMulEnergy_empty (ξ : R) :
    shiftMulEnergy (∅ : Finset R) ξ = 0 := by simp [shiftMulEnergy_def]

/-- `shiftMulEnergy` equals `1` on any singleton. -/
@[simp, grind =] theorem shiftMulEnergy_singleton (a ξ : R) :
    shiftMulEnergy {a} ξ = 1 := by simp [shiftMulEnergy_def, filter_singleton]

/-- `mulEnergySelf` vanishes on the empty set. -/
@[simp, grind =] theorem mulEnergySelf_empty :
    mulEnergySelf (∅ : Finset R) = 0 := by simp [mulEnergySelf_def]

/-- `mulEnergySelf` equals `1` on any singleton. -/
@[simp, grind =] theorem mulEnergySelf_singleton (a : R) :
    mulEnergySelf {a} = 1 := by simp [mulEnergySelf_def]

/-- Second-moment representation of `shiftMulEnergy A ξ` over a finite commutative ring. -/
theorem shiftMulEnergy_eq_sum_sq [Fintype R] (A : Finset R) (ξ : R) :
    shiftMulEnergy A ξ = ∑ x : R, #{p ∈ A ×ˢ A | p.1 * (p.2 + ξ) = x} ^ 2 := by
  rw [shiftMulEnergy_def]
  exact card_filter_prod_eq_sum_card_sq (A ×ˢ A) univ (fun p ↦ p.1 * (p.2 + ξ))
    fun _ _ ↦ mem_univ _

/-- Equivalence between `mulEnergySelf A` and Mathlib's `Eₘ[A, A]`. -/
theorem mulEnergySelf_eq_mulEnergy (A : Finset R) :
    mulEnergySelf A = Eₘ[A, A] := by
  rw [mulEnergySelf_def, shiftMulEnergy_def, mulEnergy_eq_card_filter]
  simp only [add_zero]

/-- Diagonal lower bound `#A ^ 2 ≤ mulEnergySelf A`. -/
theorem card_sq_le_mulEnergySelf (A : Finset R) :
    #A ^ 2 ≤ mulEnergySelf A := by
  rw [mulEnergySelf_eq_mulEnergy]; exact le_mulEnergy_self

end ShiftMulEnergy

/-! ### Concrete non-vacuity witnesses on `ZMod 5` -/

section Witnesses

/-- Non-vacuity witness on `ZMod 5`: `(1 : ZMod 5) +ᵥ (2 : ZMod 5) • {0, 1, 2}` is an affine
dilate of `{0, 1, 2}`. -/
theorem isAffineDilate_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    let B : Finset (ZMod 5) := (1 : ZMod 5) +ᵥ (2 : ZMod 5) • A
    IsAffineDilate A B :=
  ⟨1, 2, by decide, rfl⟩

/-- Non-vacuity witness on `ZMod 5`: `dilateAddEnergy {0, 1, 2} 2 > 0`. -/
theorem dilateAddEnergy_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    0 < dilateAddEnergy A 2 := by
  dsimp only
  have h0 : (0 : ZMod 5) ∈ ({0, 1, 2} : Finset (ZMod 5)) := by decide
  exact (pow_pos (card_pos.mpr ⟨0, h0⟩) 2).trans_le (card_sq_le_dilateAddEnergy _ _)

/-- Non-vacuity witness on `ZMod 5`: `prodDiffEnergy A B A B > 0` for
`A = {0, 1, 2}` and `B = (1 : ZMod 5) +ᵥ (2 : ZMod 5) • A`. -/
theorem prodDiffEnergy_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    let B : Finset (ZMod 5) := (1 : ZMod 5) +ᵥ (2 : ZMod 5) • A
    0 < prodDiffEnergy A B A B := by
  dsimp only
  have h0 : (0 : ZMod 5) ∈ ({0, 1, 2} : Finset (ZMod 5)) := by simp
  have h1 : (1 : ZMod 5) ∈ (1 : ZMod 5) +ᵥ (2 : ZMod 5) • ({0, 1, 2} : Finset (ZMod 5)) :=
    mem_vadd_finset.mpr ⟨0, mem_smul_finset.mpr ⟨0, h0, by simp⟩, by simp⟩
  have hA : 0 < #({0, 1, 2} : Finset (ZMod 5)) := card_pos.mpr ⟨0, h0⟩
  have hB : 0 < #((1 : ZMod 5) +ᵥ (2 : ZMod 5) • ({0, 1, 2} : Finset (ZMod 5))) :=
    card_pos.mpr ⟨1, h1⟩
  have hpos : 0 < (#({0, 1, 2} : Finset (ZMod 5)) *
      #((1 : ZMod 5) +ᵥ (2 : ZMod 5) • ({0, 1, 2} : Finset (ZMod 5))) *
      #({0, 1, 2} : Finset (ZMod 5)) *
      #((1 : ZMod 5) +ᵥ (2 : ZMod 5) • ({0, 1, 2} : Finset (ZMod 5)))) ^ 2 := by
    positivity
  exact Nat.pos_of_mul_pos_left
    (hpos.trans_le (sq_card_mul_le_card_prod_sub_mul_prodDiffEnergy _ _ _ _))

/-- Non-vacuity witness on `ZMod 5`: `shiftMulEnergy {0, 1, 2} 1 > 0`. -/
theorem shiftMulEnergy_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    0 < shiftMulEnergy A 1 := by
  dsimp only
  let A : Finset (ZMod 5) := {0, 1, 2}
  rw [shiftMulEnergy_def, card_pos]
  refine ⟨(((0, 0), (0, 0))), mem_filter.mpr ⟨?_, rfl⟩⟩
  have h0 : (0 : ZMod 5) ∈ A := by simp [A]
  exact mem_product.mpr ⟨mem_product.mpr ⟨h0, h0⟩, mem_product.mpr ⟨h0, h0⟩⟩

end Witnesses

end Papers.arxiv_1602_02142
