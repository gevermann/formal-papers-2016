module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Card
public import Papers.arxiv_1603_03068.Defs

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Classification at $\phi(A) = 1$ and Erdős's Zero-Sum Question at $k = 2$

This module formalizes Proposition 1.1, the $k = 1$, $C(1) = 3$ subgroup-covering
case of Theorem 1.2, and Erdős's zero-sum Question 1.2 together with its
affirmative resolution at $k = 2$, from Terence Tao and Van Vu, *Sum-avoiding sets in groups*
(`arXiv:1603.03068`).

## Main declarations

* `Papers.arxiv_1603_03068.finsetSumAvoidingNumber_eq_one_iff`: characterization of finite sets
  with $\phi(A) = 1$ (Proposition 1.1).
* `Papers.arxiv_1603_03068.exists_covering_subgroups_of_finsetSumAvoidingNumber_le_one`:
  the $k = 1$, $C(1) = 3$ covering theorem.
* `Papers.arxiv_1603_03068.ErdosZeroSumQuestion`: Erdős's zero-sum question.
* `Papers.arxiv_1603_03068.erdosZeroSumQuestion_two`: affirmative resolution for $k = 2$.

## Source correspondence

Section 1 of `taovu2016.tex` (`lines 176–241`):
* `\label{easy}` (`lines 176–200`, `line 223`):
  `finsetSumAvoidingNumber_eq_one_iff`,
  `exists_covering_subgroups_of_finsetSumAvoidingNumber_le_one`.
* `\label{quest}` (`lines 237–240`): `ErdosZeroSumQuestion`, `erdosZeroSumQuestion_two`.

## Formalization notes

Proposition 1.1 (`\label{easy}`, second bullet) states `$A = H \setminus \{0\}$ where $H \le G$
is a $2$-torsion subgroup` without explicitly excluding $H = \{0\}$; if $H = \{0\}$ then
$A = \emptyset$ and $\phi(A) = 0 \neq 1$. We require `H ≠ ⊥` in the second disjunct.
-/

@[expose] public section

namespace Papers.arxiv_1603_03068

section ClassificationOne

variable {G : Type*} [AddCommGroup G]

private theorem exists_ne_zero_of_ne_bot {H : AddSubgroup G} (hHne : H ≠ ⊥) :
    ∃ x ∈ H, x ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hHne
  ext x
  exact ⟨fun hx ↦ by simp [hall x hx], fun hx ↦ by simp [AddSubgroup.mem_bot.mp hx]⟩

private theorem eq_addSubgroup_of_add_mem_of_nonempty {A : Finset G} (hAne : A.Nonempty)
    (hadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) :
    ∃ H : AddSubgroup G, (A : Set G) = (H : Set G) := by
  classical
  have himg : ∀ x ∈ A, A.image (fun y ↦ y + x) = A := fun x hx ↦
    Finset.eq_of_subset_of_card_le
      (fun _ hz ↦ let ⟨y, hy, hyz⟩ := Finset.mem_image.mp hz; hyz ▸ hadd y hy x hx)
      (by rw [Finset.card_image_of_injective _ (add_left_injective x)])
  have hzero : (0 : G) ∈ A := by
    obtain ⟨x, hx⟩ := hAne
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp ((himg x hx).symm ▸ hx)
    have hz0 : z = 0 := by simpa using hzx
    rwa [← hz0]
  have hneg : ∀ x ∈ A, -x ∈ A := fun x hx ↦ by
    obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp ((himg x hx).symm ▸ hzero)
    rwa [← eq_neg_of_add_eq_zero_left hwx]
  refine ⟨⟨⟨⟨A, fun {x y} hx hy ↦ hadd x hx y hy⟩, hzero⟩, fun {x} hx ↦ hneg x hx⟩, rfl⟩

private theorem mem_zmultiples_of_two_nsmul_ne_zero {A : Finset G}
    (hsum : ∀ b₁ ∈ A, ∀ b₂ ∈ A, b₁ ≠ b₂ → b₁ + b₂ ∈ A)
    (h2aa : ∀ a ∈ A, a ≠ 0 → a + a ∉ A)
    {b : G} (hb : b ∈ A) (hb2 : b + b ≠ 0) :
    ∀ a ∈ A, a ∈ AddSubgroup.zmultiples b := by
  intro a ha
  by_contra hnot
  have hstep : ∀ n : ℕ, a + (n : ℤ) • b ∈ A := fun n ↦ by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      have hne : a + (n : ℤ) • b ≠ b := fun heq ↦ hnot <| by
        rw [show a = (1 - (n : ℤ)) • b by rw [sub_smul, one_smul]; exact eq_sub_of_add_eq heq]
        exact AddSubgroup.zsmul_mem_zmultiples b (1 - (n : ℤ))
      simpa [Nat.cast_add, add_smul, add_assoc] using hsum _ ih _ hb hne
  have hnot_inj : ¬ Function.Injective (fun n : ℕ ↦ (⟨a + (n : ℤ) • b, hstep n⟩ : A)) := by
    intro hinj
    have := Infinite.of_injective _ hinj
    exact False.elim (not_finite {x : G // x ∈ A})
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨n₁, n₂, heq, hne⟩ := hnot_inj
  wlog hlt : n₁ < n₂ generalizing n₁ n₂
  · exact this n₂ n₁ heq.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  have hdiff : ((n₂ - n₁ : ℕ) : ℤ) • b = 0 := by
    have h1 : (n₁ : ℤ) • b = (n₂ : ℤ) • b := add_left_cancel (congrArg Subtype.val heq)
    simpa [Nat.cast_sub hlt.le, sub_smul] using sub_eq_zero.mpr h1.symm
  have hm_ge2 : 2 ≤ n₂ - n₁ := by
    by_contra hm_lt
    rw [show n₂ - n₁ = 1 by omega, Nat.cast_one, one_smul] at hdiff
    exact hb2 (by simp [hdiff])
  have hab_neg : a - b ∈ A := by
    have hcast : ((n₂ - n₁ - 1 : ℕ) : ℤ) • b = -b := by
      have h1 : ((n₂ - n₁ - 1 : ℕ) : ℤ) + 1 = ((n₂ - n₁ : ℕ) : ℤ) := by omega
      calc
        ((n₂ - n₁ - 1 : ℕ) : ℤ) • b
            = (((n₂ - n₁ : ℕ) : ℤ) - 1) • b := by rw [← h1, add_sub_cancel_right]
        _ = ((n₂ - n₁ : ℕ) : ℤ) • b - (1 : ℤ) • b := sub_smul _ _ _
        _ = -b := by rw [hdiff, one_smul, zero_sub]
    simpa [hcast, sub_eq_add_neg] using hstep (n₂ - n₁ - 1)
  have hne_pm : a + b ≠ a - b := fun heqpm ↦ hb2 <| by
    have h2b : b = -b := add_left_cancel (a := a) (by simpa [sub_eq_add_neg] using heqpm)
    nth_rw 2 [h2b]; exact add_neg_cancel b
  have ha2 : a + a ∈ A := by
    have hsum_pm := hsum _ (by simpa using hstep 1) _ hab_neg hne_pm
    rwa [show (a + b) + (a - b) = a + a by abel] at hsum_pm
  exact h2aa a ha (fun h0 ↦ hnot (h0 ▸ zero_mem _)) ha2

private theorem subset_triple_of_subset_zmultiples {A : Finset G}
    (hsum : ∀ b₁ ∈ A, ∀ b₂ ∈ A, b₁ ≠ b₂ → b₁ + b₂ ∈ A)
    (h2aa : ∀ a ∈ A, a ≠ 0 → a + a ∉ A)
    {b : G} (hb : b ∈ A) (hb2 : b + b ≠ 0)
    (hgen : ∀ a ∈ A, a ∈ AddSubgroup.zmultiples b) :
    (A : Set G) ⊆ ({b, 0, -b} : Set G) := by
  have hb0 : b ≠ 0 := fun h0 ↦ hb2 (by simp [h0])
  intro a ha
  obtain ⟨k, hk⟩ := hgen a ha
  by_cases hfin : IsOfFinAddOrder b
  · have hm_pos : 0 < addOrderOf b := addOrderOf_pos_iff.mpr hfin
    set m := addOrderOf b
    have hmb_nat : m • b = 0 := addOrderOf_nsmul_eq_zero b
    have hmb : (m : ℤ) • b = 0 := by simpa [natCast_zsmul] using hmb_nat
    have hm_ge3 : 3 ≤ m := by
      by_contra hlt
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with hm | hm | hm
      · omega
      · exact hb0 (by simpa [hm] using hmb_nat)
      · exact hb2 (by simpa [hm, two_nsmul] using hmb_nat)
    set r := (k.emod (m : ℤ)).toNat
    have hr_lt : r < m := by
      have h0 : 0 ≤ k.emod (m : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hm_pos.ne')
      have hlt : k.emod (m : ℤ) < m := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hm_pos)
      omega
    have hr_eq : (r : ℤ) • b = a := by
      have hr_int : (r : ℤ) = k.emod (m : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hm_pos.ne'))
      rw [← hk, hr_int]
      have hq : ((m : ℤ) * (k / (m : ℤ))) • b = 0 := by
        rw [mul_comm (m : ℤ) (k / (m : ℤ)), mul_smul, hmb, smul_zero]
      calc
        (k.emod (m : ℤ)) • b
            = (k.emod (m : ℤ) + (m : ℤ) * (k / (m : ℤ))) • b := by rw [add_smul, hq, add_zero]
        _ = k • b := congrArg (· • b) (Int.emod_add_mul_ediv k (m : ℤ))
    have hnegb_eq : ((m - 1 : ℕ) : ℤ) • b = -b := by
      have h1 : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
      calc
        ((m - 1 : ℕ) : ℤ) • b = ((m : ℤ) - 1) • b := by rw [← h1, add_sub_cancel_right]
        _ = (m : ℤ) • b - (1 : ℤ) • b := sub_smul _ _ _
        _ = -b := by rw [hmb, one_smul, zero_sub]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = m - 1 ∨ (2 ≤ r ∧ r ≤ m - 2)) with
      hr0 | hr1 | hrm1 | hrange
    · rw [← hr_eq, hr0]; simp
    · rw [← hr_eq, hr1]; simp
    · rw [← hr_eq, hrm1, hnegb_eq]; simp
    · have hstep : ∀ t : ℕ, r + t ≤ m - 1 → ((r + t : ℕ) : ℤ) • b ∈ A := fun t ht ↦ by
        induction t with
        | zero => simpa [hr_eq] using ha
        | succ t ih =>
          have hne_b : ((r + t : ℕ) : ℤ) • b ≠ b := by
            intro heq
            have h1 : (r + t) • b = 1 • b := by simpa only [natCast_zsmul, one_nsmul] using heq
            rw [show r + t = (r + t - 1) + 1 by omega, add_nsmul, one_nsmul] at h1
            have hdvd : m ∣ (r + t - 1) :=
              addOrderOf_dvd_of_nsmul_eq_zero (add_right_cancel (b := b) (by simpa using h1))
            exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
          simpa [Nat.cast_add, add_smul, add_assoc] using hsum _ (ih (by omega)) _ hb hne_b
      have hm2 : ((m - 2 : ℕ) : ℤ) • b ∈ A := by
        simpa [Nat.add_sub_of_le hrange.2] using hstep (m - 2 - r) (by omega)
      have hm1 : ((m - 1 : ℕ) : ℤ) • b ∈ A := by
        simpa [Nat.add_sub_of_le (by omega : r ≤ m - 1)] using hstep (m - 1 - r) (by omega)
      have hneg2b_eq : ((m - 2 : ℕ) : ℤ) • b = (-b) + (-b) := by
        have h2 : ((m - 2 : ℕ) : ℤ) + 2 = (m : ℤ) := by omega
        calc
          ((m - 2 : ℕ) : ℤ) • b = ((m : ℤ) - 2) • b := by rw [← h2, add_sub_cancel_right]
          _ = (m : ℤ) • b - (2 : ℤ) • b := sub_smul _ _ _
          _ = (-b) + (-b) := by rw [hmb, two_smul, zero_sub, neg_add]
      rw [hnegb_eq] at hm1; rw [hneg2b_eq] at hm2
      exact False.elim (h2aa (-b) hm1 (neg_ne_zero.mpr hb0) hm2)
  · have hinf_ord : ∀ n : ℤ, n ≠ 0 → n • b ≠ 0 := fun n hn0 hnb ↦ hfin <| by
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      refine ⟨n.natAbs, Int.natAbs_pos.mpr hn0, ?_⟩
      rcases Int.natAbs_eq n with hn | hn
      · rw [← natCast_zsmul, ← hn, hnb]
      · rw [← natCast_zsmul, show (n.natAbs : ℤ) = -n by omega, neg_smul, hnb, neg_zero]
    rcases le_or_gt k (-2) with hk_le | hk_gt
    · have hstep : ∀ n : ℕ, k + (n : ℤ) ≤ -1 → (k + (n : ℤ)) • b ∈ A := fun n hn ↦ by
        induction n with
        | zero => simpa [hk] using ha
        | succ n ih =>
          have hne_b : (k + (n : ℤ)) • b ≠ b := fun heq ↦ hinf_ord (k + (n : ℤ) - 1) (by omega)
            (by rw [sub_smul, one_smul, heq, sub_self])
          simpa [Nat.cast_add, add_smul, add_assoc] using hsum _ (ih (by omega)) _ hb hne_b
      have hneg2 := hstep (-2 - k).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
      have hneg1 := hstep (-1 - k).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at hneg2 hneg1
      exact False.elim (h2aa (-b) (by simpa using hneg1) (neg_ne_zero.mpr hb0)
        (by simpa [two_smul, neg_add] using hneg2))
    · rcases le_or_gt 2 k with hk_ge | hk_lt
      · have hstep : ∀ n : ℕ, (k + (n : ℤ)) • b ∈ A := fun n ↦ by
          induction n with
          | zero => simpa [hk] using ha
          | succ n ih =>
            have hne_b : (k + (n : ℤ)) • b ≠ b := fun heq ↦ hinf_ord (k + (n : ℤ) - 1) (by omega)
              (by rw [sub_smul, one_smul, heq, sub_self])
            simpa [Nat.cast_add, add_smul, add_assoc] using hsum _ ih _ hb hne_b
        have hinj : Function.Injective (fun n : ℕ ↦ (⟨(k + (n : ℤ)) • b, hstep n⟩ : A)) := by
          intro n₁ n₂ heq
          have hdiff0 : ((n₁ : ℤ) - (n₂ : ℤ)) • b = 0 := by
            have h1 := sub_eq_zero.mpr (congrArg Subtype.val heq)
            rwa [← sub_smul, show k + (n₁ : ℤ) - (k + (n₂ : ℤ)) = (n₁ : ℤ) - (n₂ : ℤ) by ring]
              at h1
          by_contra hne
          exact hinf_ord ((n₁ : ℤ) - (n₂ : ℤ)) (by omega) hdiff0
        have := Infinite.of_injective _ hinj
        exact False.elim (not_finite {x : G // x ∈ A})
      · rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl <;>
          [rw [← hk]; rw [← hk]; rw [← hk]] <;> simp

/-- Proposition 1.1: Characterization of finite sets `A` in an additive
commutative group with `finsetSumAvoidingNumber A = 1`. -/
theorem finsetSumAvoidingNumber_eq_one_iff (A : Finset G) :
    finsetSumAvoidingNumber A = 1 ↔
      (∃ H : AddSubgroup G, (A : Set G) = (H : Set G)) ∨
      (∃ H : AddSubgroup G, H ≠ ⊥ ∧ (∀ x ∈ H, 2 • x = 0) ∧ (A : Set G) = (H : Set G) \ {0}) ∨
      (∃ b : G, (A : Set G) = {b}) ∨
      (∃ b : G, (A : Set G) = {b, 0}) ∨
      (∃ b : G, (A : Set G) = {b, 0, -b}) := by
  classical
  constructor
  · intro hphi
    have hAne : A.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hphi
    have hsum : ∀ b₁ ∈ A, ∀ b₂ ∈ A, b₁ ≠ b₂ → b₁ + b₂ ∈ A := by
      have hle : finsetSumAvoidingNumber A ≤ 1 := by omega
      rw [finsetSumAvoidingNumber_le_iff] at hle
      intro b₁ hb₁ b₂ hb₂ hne
      have hsub : ({b₁, b₂} : Finset G) ⊆ A := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      obtain ⟨x, hx, y, hy, hxy, hmem⟩ := hle {b₁, b₂} hsub (Finset.card_pair hne)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · exact hmem
      · rwa [add_comm] at hmem
      · exact False.elim (hxy rfl)
    by_cases h2 : ∃ a ∈ A, a ≠ 0 ∧ a + a ∈ A
    · obtain ⟨a, ha, ha0, ha2⟩ := h2
      have hplus_a : ∀ x ∈ A, x + a ∈ A := fun x hx ↦
        if hxa : x = a then by simpa [hxa] using ha2 else hsum x hx a ha hxa
      have himg : A.image (fun x ↦ x + a) = A :=
        Finset.eq_of_subset_of_card_le
          (fun _ hy ↦ let ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy; hxy ▸ hplus_a x hx)
          (by rw [Finset.card_image_of_injective _ (add_left_injective a)])
      have hminus_a : ∀ y ∈ A, y - a ∈ A := fun y hy ↦ by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
        rwa [← eq_sub_of_add_eq hxy]
      have hadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A := fun x hx y hy ↦ by
        by_cases hxy : x = y
        · subst hxy
          have hmem2 := hminus_a _ (hsum x hx (x + a) (hplus_a x hx)
            (fun h ↦ ha0 (by simpa using h.symm)))
          rwa [show x + (x + a) - a = x + x by abel] at hmem2
        · exact hsum x hx y hy hxy
      exact Or.inl (eq_addSubgroup_of_add_mem_of_nonempty hAne hadd)
    · push Not at h2
      by_cases hb : ∃ b ∈ A, b + b ≠ 0
      · obtain ⟨b, hb, hb2⟩ := hb
        have hsub := subset_triple_of_subset_zmultiples hsum h2 hb hb2
          (mem_zmultiples_of_two_nsmul_ne_zero hsum h2 hb hb2)
        have hbneg : b ≠ -b := fun h ↦ hb2 (by nth_rw 2 [h]; exact add_neg_cancel b)
        by_cases h0 : (0 : G) ∈ A
        · by_cases hneg : -b ∈ A
          · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨b, ?_⟩)))
            ext x; refine ⟨fun hx ↦ hsub hx, fun hx ↦ ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨b, ?_⟩)))
            ext x; constructor
            · intro hx
              rcases hsub hx with rfl | rfl | rfl
              · simp
              · simp
              · exact False.elim (hneg hx)
            · intro hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl <;> assumption
        · have hneg_not : -b ∉ A := fun hneg ↦ h0 (by simpa using hsum b hb (-b) hneg hbneg)
          refine Or.inr (Or.inr (Or.inl ⟨b, ?_⟩))
          ext x; constructor
          · intro hx
            rcases hsub hx with rfl | rfl | rfl
            · simp
            · exact False.elim (h0 hx)
            · exact False.elim (hneg_not hx)
          · intro hx; simp only [Set.mem_singleton_iff] at hx; rwa [hx]
      · push Not at hb
        by_cases h0 : (0 : G) ∈ A
        · refine Or.inl ⟨⊥, ?_⟩
          ext x; constructor
          · intro hx; by_contra hx0
            exact h2 x hx hx0 (by simpa [hb x hx] using h0)
          · intro hx; have hx0 : x = 0 := by simpa using hx
            rwa [hx0]
        · refine Or.inr (Or.inl ?_)
          let S : Set G := (A : Set G) ∪ {0}
          have haddS : ∀ {x y : G}, x ∈ S → y ∈ S → x + y ∈ S := by
            intro x y hx hy
            rcases hx with hxA | rfl
            · rcases hy with hyA | rfl
              · exact if hxy : x = y then by subst hxy; simp [S, hb x hxA]
                else Or.inl (hsum x hxA y hyA hxy)
              · simp [S, hxA]
            · simpa using hy
          have hnegS : ∀ {x : G}, x ∈ S → -x ∈ S := by
            intro x hx
            rcases hx with hxA | rfl
            · rw [(eq_neg_of_add_eq_zero_left (hb x hxA)).symm]; exact Or.inl hxA
            · simp [S]
          let H : AddSubgroup G := ⟨⟨⟨S, haddS⟩, Or.inr rfl⟩, hnegS⟩
          refine ⟨H, ?_, ?_, ?_⟩
          · obtain ⟨a, ha⟩ := hAne
            intro hbot
            have haH : a ∈ H := Or.inl ha
            rw [hbot] at haH
            exact h0 (by simpa [AddSubgroup.mem_bot.mp haH] using ha)
          · intro x hx
            rcases hx with hxA | hx0
            · simpa [two_nsmul] using hb x hxA
            · simp [show x = 0 by simpa using hx0]
          · ext x
            simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
            change x ∈ (A : Set G) ↔ (x ∈ (A : Set G) ∨ x = 0) ∧ x ≠ 0
            constructor
            · intro hx; exact ⟨Or.inl hx, fun hxe ↦ h0 (hxe ▸ hx)⟩
            · rintro ⟨hx | rfl, hne⟩ <;> [exact hx; exact False.elim (hne rfl)]
  · rintro (⟨H, hAH⟩ | ⟨H, hHne, hH2, hAH⟩ | ⟨b, hAb⟩ | ⟨b, hAb0⟩ | ⟨b, hAb0nb⟩)
    · have hAne : A.Nonempty := ⟨0, by rw [← Finset.mem_coe, hAH]; exact H.zero_mem⟩
      refine le_antisymm ?_ (one_le_finsetSumAvoidingNumber_of_nonempty hAne)
      rw [finsetSumAvoidingNumber_le_iff]
      intro B hBA _
      obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      refine ⟨b₁, hb₁, b₂, hb₂, hne, ?_⟩
      have hsumH : b₁ + b₂ ∈ (H : Set G) :=
        H.add_mem (by rw [← SetLike.mem_coe, ← hAH]; exact hBA hb₁)
          (by rw [← SetLike.mem_coe, ← hAH]; exact hBA hb₂)
      rwa [← hAH] at hsumH
    · obtain ⟨x, hxH, hx0⟩ := exists_ne_zero_of_ne_bot hHne
      have hAne : A.Nonempty := ⟨x, by rw [← Finset.mem_coe, hAH]; exact ⟨hxH, hx0⟩⟩
      refine le_antisymm ?_ (one_le_finsetSumAvoidingNumber_of_nonempty hAne)
      rw [finsetSumAvoidingNumber_le_iff]
      intro B hBA _
      obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      refine ⟨b₁, hb₁, b₂, hb₂, hne, ?_⟩
      have hb₁A : b₁ ∈ (A : Set G) := hBA hb₁
      have hb₂A : b₂ ∈ (A : Set G) := hBA hb₂
      rw [hAH] at hb₁A hb₂A
      have hsum0 : b₁ + b₂ ≠ 0 := fun h0 ↦ hne <| by
        rw [eq_neg_of_add_eq_zero_right h0,
          (eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using hH2 b₁ hb₁A.1)).symm]
      have hmem : b₁ + b₂ ∈ (A : Set G) := by rw [hAH]; exact ⟨H.add_mem hb₁A.1 hb₂A.1, hsum0⟩
      exact hmem
    · have hAeq : A = {b} := Finset.coe_injective (by simpa using hAb)
      rw [hAeq, finsetSumAvoidingNumber_singleton]
    · refine le_antisymm ?_ (one_le_finsetSumAvoidingNumber_of_nonempty
        ⟨0, by rw [← Finset.mem_coe, hAb0]; simp⟩)
      rw [finsetSumAvoidingNumber_le_iff]
      intro B hBA _
      obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      have hb₁' : b₁ ∈ ({b, 0} : Set G) := hAb0 ▸ hBA hb₁
      have hb₂' : b₂ ∈ ({b, 0} : Set G) := hAb0 ▸ hBA hb₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb₁' hb₂'
      refine ⟨b₁, hb₁, b₂, hb₂, hne, ?_⟩
      rw [← Finset.mem_coe, hAb0]
      rcases hb₁' with rfl | rfl <;> rcases hb₂' with rfl | rfl <;> simp_all
    · refine le_antisymm ?_ (one_le_finsetSumAvoidingNumber_of_nonempty
        ⟨0, by rw [← Finset.mem_coe, hAb0nb]; simp⟩)
      rw [finsetSumAvoidingNumber_le_iff]
      intro B hBA _
      obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      have hb₁' : b₁ ∈ ({b, 0, -b} : Set G) := hAb0nb ▸ hBA hb₁
      have hb₂' : b₂ ∈ ({b, 0, -b} : Set G) := hAb0nb ▸ hBA hb₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb₁' hb₂'
      refine ⟨b₁, hb₁, b₂, hb₂, hne, ?_⟩
      rw [← Finset.mem_coe, hAb0nb]
      rcases hb₁' with rfl | rfl | rfl <;> rcases hb₂' with rfl | rfl | rfl <;> simp_all

/-- Counterexample witnessing why `H ≠ ⊥` is required in the second disjunct of Proposition 1.1:
taking `H = ⊥` yields `A = H \ {0} = ∅`, for which `φ(∅) = 0 ≠ 1`. -/
theorem bot_sdiff_singleton_zero_finsetSumAvoidingNumber :
    ((⊥ : AddSubgroup G) : Set G) \ {0} = (∅ : Set G) ∧
      finsetSumAvoidingNumber (∅ : Finset G) ≠ 1 := by
  refine ⟨?_, by simp⟩
  ext x
  simp

/-- The `k = 1`, `C(1) = 3` case of the subgroup-covering theorem (from Proposition 1.1). -/
theorem exists_covering_subgroups_of_finsetSumAvoidingNumber_le_one {A : Finset G}
    (hA : finsetSumAvoidingNumber A ≤ 1) :
    ∃ m ≤ 1, ∃ H : Fin m → AddSubgroup G,
      (∀ i, (H i : Set G).Finite) ∧
      ((A : Set G) \ ⋃ i, (H i : Set G)).ncard ≤ 3 ∧
      (∀ i, (H i : Set G).ncard ≤ 3 * ((A : Set G) ∩ (H i : Set G)).ncard) ∧
      (m = 1 → (A : Set G) ⊆ ⋃ i, (H i : Set G)) := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with h0 | h1
  · have hAe : A = ∅ := by
      by_contra hne
      have := one_le_finsetSumAvoidingNumber_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)
      omega
    refine ⟨0, Nat.zero_le 1, Fin.elim0, fun i ↦ i.elim0, ?_, fun i ↦ i.elim0, fun h ↦ by omega⟩
    subst hAe
    simp
  · rw [finsetSumAvoidingNumber_eq_one_iff] at h1
    rcases h1 with ⟨H₀, hAH⟩ | ⟨H₀, hHne, _, hAH⟩ | ⟨b, hAb⟩ | ⟨b, hAb0⟩ | ⟨b, hAb0nb⟩
    · refine ⟨1, le_rfl, fun _ ↦ H₀, fun _ ↦ hAH ▸ A.finite_toSet, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · simp [Set.iUnion_const, hAH]
      · rw [← hAH, Set.inter_self]; omega
      · simp [Set.iUnion_const, hAH]
    · have hH0_eq : (H₀ : Set G) = (A : Set G) ∪ {0} := by
        rw [hAH]; ext x
        simp only [Set.mem_union, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
        exact ⟨fun hx ↦ if hx0 : x = 0 then Or.inr hx0 else Or.inl ⟨hx, hx0⟩,
          fun h ↦ h.elim And.left fun h0 ↦ h0 ▸ H₀.zero_mem⟩
      have hH0_fin : (H₀ : Set G).Finite := hH0_eq ▸ A.finite_toSet.union (Set.finite_singleton 0)
      have hA_sub : (A : Set G) ⊆ (H₀ : Set G) := hAH ▸ Set.sdiff_subset
      obtain ⟨x, hxH, hx0⟩ := exists_ne_zero_of_ne_bot hHne
      have hA_card : 1 ≤ A.card :=
        Finset.Nonempty.card_pos ⟨x, by rw [← Finset.mem_coe, hAH]; exact ⟨hxH, hx0⟩⟩
      have hH0_ncard : (H₀ : Set G).ncard ≤ A.card + 1 := by
        simpa [hH0_eq] using Set.ncard_union_le (A : Set G) ({0} : Set G)
      refine ⟨1, le_rfl, fun _ ↦ H₀, fun _ ↦ hH0_fin, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · simp [Set.iUnion_const, Set.sdiff_eq_empty.mpr hA_sub]
      · rw [Set.inter_eq_left.mpr hA_sub, Set.ncard_coe_finset]
        exact le_trans hH0_ncard (by omega)
      · simpa [Set.iUnion_const] using hA_sub
    · refine ⟨0, Nat.zero_le 1, Fin.elim0, fun i ↦ i.elim0, ?_, fun i ↦ i.elim0, fun h ↦ by omega⟩
      simpa using show (A : Set G).ncard ≤ 3 by rw [hAb]; simp
    · refine ⟨0, Nat.zero_le 1, Fin.elim0, fun i ↦ i.elim0, ?_, fun i ↦ i.elim0, fun h ↦ by omega⟩
      simpa using show (A : Set G).ncard ≤ 3 by
        rw [hAb0]; exact (Set.ncard_insert_le b {0}).trans (by simp)
    · refine ⟨0, Nat.zero_le 1, Fin.elim0, fun i ↦ i.elim0, ?_, fun i ↦ i.elim0, fun h ↦ by omega⟩
      simpa using show (A : Set G).ncard ≤ 3 by
        rw [hAb0nb]; exact (Set.ncard_insert_le b {0, -b}).trans
          (Nat.succ_le_succ ((Set.ncard_insert_le 0 {-b}).trans (by simp)))

end ClassificationOne

/-! ### Erdős's zero-sum question and `k = 2` -/

universe u

/-- Erdős's Question 1.2: for a given `k : ℕ`, does every sufficiently large
finite subset `A` of a finite additive commutative group `G` with `finsetSumAvoidingNumber A < k`
contain two elements `a₁, a₂ ∈ A` with `a₁ + a₂ = 0`? -/
def ErdosZeroSumQuestion (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ (G : Type u) [AddCommGroup G] [Fintype G] (A : Finset G),
    finsetSumAvoidingNumber A < k → N ≤ A.card → ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ + a₂ = 0

/-- Definitional unfolding of `ErdosZeroSumQuestion`. -/
theorem erdosZeroSumQuestion_def (k : ℕ) :
    ErdosZeroSumQuestion.{u} k =
      (∃ N : ℕ, ∀ (G : Type u) [AddCommGroup G] [Fintype G] (A : Finset G),
        finsetSumAvoidingNumber A < k → N ≤ A.card → ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ + a₂ = 0) :=
  rfl

/-- Logical characterization of `ErdosZeroSumQuestion`. -/
@[simp, grind =]
theorem erdosZeroSumQuestion_iff {k : ℕ} :
    ErdosZeroSumQuestion.{u} k ↔
      ∃ N : ℕ, ∀ (G : Type u) [AddCommGroup G] [Fintype G] (A : Finset G),
        finsetSumAvoidingNumber A < k → N ≤ A.card → ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ + a₂ = 0 :=
  Iff.rfl

/-- Affirmative answer to Erdős's zero-sum question at `k = 2` (with threshold `N = 4`). -/
theorem erdosZeroSumQuestion_two : ErdosZeroSumQuestion.{u} 2 := by
  classical
  refine ⟨4, fun G _ _ A hlt hcard ↦ ?_⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have h1 : 1 ≤ finsetSumAvoidingNumber A := one_le_finsetSumAvoidingNumber_of_nonempty hAne
  have heq1 : finsetSumAvoidingNumber A = 1 := by omega
  rw [finsetSumAvoidingNumber_eq_one_iff] at heq1
  rcases heq1 with ⟨H, hAH⟩ | ⟨H, hHne, hH2, hAH⟩ | ⟨b, hAb⟩ | ⟨b, hAb0⟩ | ⟨b, hAb0nb⟩
  · have h0 : (0 : G) ∈ A := by rw [← Finset.mem_coe, hAH]; exact H.zero_mem
    exact ⟨0, h0, 0, h0, add_zero 0⟩
  · obtain ⟨x, hxH, hx0⟩ := exists_ne_zero_of_ne_bot hHne
    have hxA : x ∈ A := by rw [← Finset.mem_coe, hAH]; exact ⟨hxH, hx0⟩
    exact ⟨x, hxA, x, hxA, by simpa [two_nsmul] using hH2 x hxH⟩
  · have hset : A = {b} := Finset.coe_injective (by simpa using hAb)
    rw [hset] at hcard; simp at hcard
  · have hset : A = {b, 0} := Finset.coe_injective (by simpa using hAb0)
    have hle : ({b, 0} : Finset G).card ≤ 2 := (Finset.card_insert_le b {0}).trans (by simp)
    rw [hset] at hcard; omega
  · have hset : A = {b, 0, -b} := Finset.coe_injective (by simpa using hAb0nb)
    have hle : ({b, 0, -b} : Finset G).card ≤ 3 := (Finset.card_insert_le b {0, -b}).trans
      (Nat.succ_le_succ ((Finset.card_insert_le 0 {-b}).trans (by simp)))
    rw [hset] at hcard; omega

end Papers.arxiv_1603_03068
