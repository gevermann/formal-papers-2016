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
public import Papers.arxiv_1602_02142.ProdDiff
public import Mathlib.NumberTheory.MulChar.Basic

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multiplicative Character Fourth Moments and Intended-Domain Witnesses

This module proves the multiplicative character fourth-moment orthogonality identity and
asymptotic formula over prime fields `ZMod p`, together with joint intended-domain non-vacuity
witnesses for Giorgis Petridis, *Products of Differences in Prime Order Finite Fields*
(`arXiv:1602.02142v1 (2016-02-05)`):

1. **Multiplicative character fourth-moment identity and asymptotic**: proves
   `(1 / (p - 1)) * ∑ᶠ χ : MulChar (ZMod p) ℂ, ‖∑ a ∈ A, ∑ a' ∈ A, χ (a - a')‖ ^ 4 =`
   `prodDiffNonzeroEnergy A A A A`, and deduces the `#A ^ 8 / (p - 1) + O(p^(2/3) * #A^(16/3))`
   asymptotic in both the `p^(3/7)` and `p^(2/5)` regimes.
2. **Intended-domain non-vacuity witnesses**: proves that for arbitrary thresholds `C₀ > 0` and
   `c₀ > 0`, there exist a prime `p`, a proper nonempty subset `A ⊂ univ : Finset (ZMod p)` with
   `#A ≤ p / 2`, and distinct non-trivial affine dilates `B, C, D` simultaneously satisfying the
   main-theorem hypotheses, together with a concrete `ZMod 5` multiplicative character fourth-moment
   positivity witness.

## Main declarations

* `Papers.arxiv_1602_02142.mulChar_fourth_moment_eq_prodDiffNonzeroEnergy`,
  `Papers.arxiv_1602_02142.mulChar_fourth_moment_sub_le_of_three_sevenths`,
  `Papers.arxiv_1602_02142.mulChar_fourth_moment_sub_le_of_two_fifths`: exact
  multiplicative-character fourth-moment identity and asymptotic.
* `Papers.arxiv_1602_02142.exists_prime_proper_affineDilates_five_eighths`,
  `Papers.arxiv_1602_02142.prodDiffEnergy_asymptotic_witness`,
  `Papers.arxiv_1602_02142.mulChar_fourth_moment_zmod_five_witness`: intended-domain joint
  non-vacuity and concrete `ZMod 5` witnesses.

## Source correspondence

`Prod_Diff_Arxiv.tex` (`arXiv:1602.02142v1 (2016-02-05)`):
* Section 1, multiplicative character identity and asymptotic (lines 157–160):
  `mulChar_fourth_moment_eq_prodDiffNonzeroEnergy`,
  `mulChar_fourth_moment_sub_le_of_three_sevenths`,
  `mulChar_fourth_moment_sub_le_of_two_fifths`.
-/

@[expose] public section

namespace Papers.arxiv_1602_02142

open Finset
open scoped Pointwise BigOperators

/-! ### Private real-exponent helpers -/

private lemma rpow_mono_mul_factor {x : ℝ} (hx : 1 ≤ x) {α β : ℝ} (hαβ : α ≤ β) :
    x ^ α ≤ x ^ β :=
  Real.rpow_le_rpow_of_exponent_le hx hαβ

private lemma card_pow_six_le_error_main {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (#A : ℝ) ^ 6 ≤ (p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ) := by
  by_cases ha0 : #A = 0
  · simp [ha0]
  · have ha_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
    have ha_le_p : (#A : ℝ) ≤ (p : ℝ) := by
      have h1 : #A ≤ Fintype.card (ZMod p) := card_le_univ A
      rw [ZMod.card p] at h1
      exact_mod_cast h1
    have ha23_le : (#A : ℝ) ^ (2 / 3 : ℝ) ≤ (p : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow ha_pos.le ha_le_p (by norm_num)
    have hsplit : (#A : ℝ) ^ 6 = (#A : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ) := by
      rw [← Real.rpow_add ha_pos, ← Real.rpow_natCast (#A : ℝ) 6]
      norm_num
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right ha23_le (by positivity)

private lemma two_fifths_le_three_sevenths {c₀ : ℝ} {p : ℕ} [hp : Fact p.Prime]
    {A : Finset (ZMod p)} (hA : c₀ * (p : ℝ) ^ (3 / 7 : ℝ) ≤ (#A : ℝ)) (hc₀ : 0 ≤ c₀) :
    c₀ * (p : ℝ) ^ (2 / 5 : ℝ) ≤ (#A : ℝ) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hrpow : (p : ℝ) ^ (2 / 5 : ℝ) ≤ (p : ℝ) ^ (3 / 7 : ℝ) :=
    rpow_mono_mul_factor hp1 (by norm_num)
  exact (mul_le_mul_of_nonneg_left hrpow hc₀).trans hA

/-! ### Multiplicative character fourth-moment identity and asymptotic -/

section MultiplicativeCharacters

open Complex

private lemma exists_mulChar_ne_one_of_ne_one {p : ℕ} [Fact p.Prime]
    {u : (ZMod p)ˣ} (hu : u ≠ 1) :
    ∃ χ : MulChar (ZMod p) ℂ, χ (u : ZMod p) ≠ 1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hord_pos : 0 < Fintype.card (ZMod p)ˣ := Fintype.card_pos
  have hζ : IsPrimitiveRoot (Complex.exp (2 * ↑Real.pi * I / (Fintype.card (ZMod p)ˣ : ℂ)))
      (Fintype.card (ZMod p)ˣ) :=
    Complex.isPrimitiveRoot_exp (Fintype.card (ZMod p)ˣ) hord_pos.ne'
  let ζu : ℂˣ := (hζ.isUnit hord_pos.ne').unit
  have hζu_mem : ζu ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) ℂ := by
    rw [_root_.mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      IsUnit.unit_spec]
    exact hζ.pow_eq_one
  have hg_zpow : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := by
    intro x
    have hx := hg x
    rw [Submonoid.mem_powers_iff] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨(k : ℤ), by simpa using hk⟩
  refine ⟨MulChar.ofRootOfUnity hζu_mem hg_zpow, ?_⟩
  have hgu := hg u
  rw [Submonoid.mem_powers_iff] at hgu
  obtain ⟨k, hk⟩ := hgu
  have hspec : (MulChar.ofRootOfUnity hζu_mem hg_zpow : MulChar (ZMod p) ℂ) (g : ZMod p) = ζu := by
    rw [MulChar.ofRootOfUnity_spec]
  rw [← hk, Units.val_pow_eq_pow_val, map_pow, hspec, IsUnit.unit_spec]
  intro hpow1
  have hdvd : Fintype.card (ZMod p)ˣ ∣ k := (hζ.pow_eq_one_iff_dvd k).mp hpow1
  have hpow_g : g ^ k = 1 := by
    obtain ⟨m, rfl⟩ := hdvd
    rw [pow_mul, pow_card_eq_one, one_pow]
  exact hu (hk.symm.trans hpow_g)

private lemma sum_mulChar_apply_eq {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ∑ᶠ χ : MulChar (ZMod p) ℂ, χ x = if x = 1 then ((p : ℂ) - 1) else 0 := by
  classical
  have instFin : Finite (MulChar (ZMod p) ℂ) :=
    .of_equiv _ MulChar.equivToUnitHom.symm
  have instFT : Fintype (MulChar (ZMod p) ℂ) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  split_ifs with hx1
  · subst hx1
    have hcon : ∑ χ : MulChar (ZMod p) ℂ, χ (1 : ZMod p) =
        (Nat.card (MulChar (ZMod p) ℂ) : ℂ) := by
      simp [MulChar.map_one, Nat.card_eq_fintype_card]
    have hord_pos : 0 < Fintype.card (ZMod p)ˣ := Fintype.card_pos
    have instNZ : NeZero (Fintype.card (ZMod p)ˣ) := ⟨hord_pos.ne'⟩
    have hcard_roots : Nat.card (rootsOfUnity (Fintype.card (ZMod p)ˣ) ℂ) =
        Fintype.card (ZMod p)ˣ := Complex.card_rootsOfUnity _
    have hcard_mul : Nat.card (MulChar (ZMod p) ℂ) = Fintype.card (ZMod p)ˣ :=
      (Nat.card_congr (MulChar.equiv_rootsOfUnity (ZMod p) ℂ).toEquiv).trans hcard_roots
    rw [hcon, hcard_mul, Fintype.card_units, ZMod.card p, Nat.cast_sub (Nat.Prime.pos Fact.out),
      Nat.cast_one]
  · by_cases hx0 : x = 0
    · subst hx0; simp [MulChar.map_zero]
    · have hxu : IsUnit x := isUnit_iff_ne_zero.mpr hx0
      have hu1 : hxu.unit ≠ 1 := fun h ↦ hx1 (by rw [← hxu.unit_spec, h, Units.val_one])
      obtain ⟨ψ, hψ⟩ := exists_mulChar_ne_one_of_ne_one hu1
      have hpsi_apply : ψ x ≠ 1 := by simpa [hxu.unit_spec] using hψ
      have hne : ψ x - 1 ≠ 0 := sub_ne_zero.mpr hpsi_apply
      have hmul : ψ x * ∑ χ : MulChar (ZMod p) ℂ, χ x = ∑ χ : MulChar (ZMod p) ℂ, χ x := by
        rw [Finset.mul_sum]
        refine Finset.sum_equiv (Equiv.mulLeft ψ) (by simp) fun χ _ ↦ ?_
        simp [MulChar.mul_apply]
      have hzero : (ψ x - 1) * ∑ χ : MulChar (ZMod p) ℂ, χ x = 0 := by
        rw [sub_mul, one_mul, hmul, sub_self]
      exact (mul_eq_zero.mp hzero).resolve_left hne

private lemma sum_mulChar_mul_star_eq {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    ∑ᶠ χ : MulChar (ZMod p) ℂ, χ x * star (χ y) =
      if x = y ∧ x ≠ 0 then ((p : ℂ) - 1) else 0 := by
  classical
  have hterm : ∀ χ : MulChar (ZMod p) ℂ, χ x * star (χ y) = χ (x * y⁻¹) := by
    intro χ
    rw [MulChar.star_apply', MulChar.inv_apply', map_mul]
  simp_rw [hterm, sum_mulChar_apply_eq]
  by_cases hne : x = y ∧ x ≠ 0
  · have hm1 : x * y⁻¹ = 1 := by rw [← hne.1, mul_inv_cancel₀ hne.2]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hne).elim), ite_eq_left_iff.mpr (fun h ↦ (h hm1).elim)]
  · have hnm1 : x * y⁻¹ ≠ 1 := by
      intro hmul1
      have hx0 : x ≠ 0 := fun hx ↦ by
        rw [hx, zero_mul] at hmul1
        exact zero_ne_one hmul1
      exact hne ⟨eq_of_mul_inv_eq_one hmul1, hx0⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), ite_eq_right_iff.mpr (fun h ↦ (hnm1 h).elim)]

/-- Exact multiplicative character orthogonality identity over any prime field `ZMod p`:
`(1 / (p - 1)) * ∑ᶠ χ : MulChar (ZMod p) ℂ, ‖∑ a ∈ A, ∑ a' ∈ A, χ (a - a')‖ ^ 4 =`
`(prodDiffNonzeroEnergy A A A A : ℝ)`. -/
theorem mulChar_fourth_moment_eq_prodDiffNonzeroEnergy {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) :
    (1 / ((p : ℝ) - 1)) *
        ∑ᶠ χ : MulChar (ZMod p) ℂ,
          ‖∑ a ∈ A, ∑ a' ∈ A, χ (a - a')‖ ^ 4 =
      (prodDiffNonzeroEnergy A A A A : ℝ) := by
  classical
  have instFin : Finite (MulChar (ZMod p) ℂ) :=
    .of_equiv _ MulChar.equivToUnitHom.symm
  have instFT : Fintype (MulChar (ZMod p) ℂ) := Fintype.ofFinite _
  have hp_ge2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp_ge2
    linarith
  have hnorm_pow4 : ∀ χ : MulChar (ZMod p) ℂ,
      ((‖∑ a ∈ A, ∑ a' ∈ A, χ (a - a')‖ ^ 4 : ℝ) : ℂ) =
        ∑ q ∈ ((A ×ˢ A) ×ˢ (A ×ˢ A)) ×ˢ ((A ×ˢ A) ×ˢ (A ×ˢ A)),
          χ ((q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2)) *
            star (χ ((q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2))) := by
    intro χ
    let S : ℂ := ∑ r ∈ A ×ˢ A, χ (r.1 - r.2)
    have hS1 : (∑ a ∈ A, ∑ a' ∈ A, χ (a - a')) = S := by
      dsimp only [S]
      rw [Finset.sum_product]
    rw [hS1]
    have hns : (‖S‖ ^ 2 : ℝ) = Complex.normSq S := by
      rw [Complex.normSq_eq_norm_sq]
    have h4 : ((‖S‖ ^ 4 : ℝ) : ℂ) = (S * star S) ^ 2 := by
      have h_mul_conj : (S * starRingEnd ℂ S : ℂ) = (Complex.normSq S : ℂ) := by
        simp [Complex.mul_conj]
      rw [show (‖S‖ ^ 4 : ℝ) = (‖S‖ ^ 2) ^ 2 by ring, hns]
      push_cast
      rw [← h_mul_conj]
      rfl
    rw [h4, mul_pow]
    have hS_sq : S ^ 2 = ∑ u ∈ (A ×ˢ A) ×ˢ (A ×ˢ A), χ ((u.1.1 - u.1.2) * (u.2.1 - u.2.2)) := by
      dsimp only [S]
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← map_mul]
    have hS_star : star S = ∑ r ∈ A ×ˢ A, star (χ (r.1 - r.2)) := by
      dsimp only [S]
      rw [star_sum]
    have hS_star_sq : (star S) ^ 2 =
        ∑ v ∈ (A ×ˢ A) ×ˢ (A ×ˢ A), star (χ ((v.1.1 - v.1.2) * (v.2.1 - v.2.2))) := by
      rw [hS_star, sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← star_mul, ← map_mul, mul_comm]
    rw [hS_sq, hS_star_sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hC :
      ((∑ᶠ χ : MulChar (ZMod p) ℂ, ‖∑ a ∈ A, ∑ a' ∈ A, χ (a - a')‖ ^ 4 : ℝ) : ℂ) =
        ((p : ℂ) - 1) * (prodDiffNonzeroEnergy A A A A : ℂ) := by
    rw [finsum_eq_sum_of_fintype, Complex.ofReal_sum]
    simp_rw [hnorm_pow4]
    rw [Finset.sum_comm]
    have hinner : ∀ q : ((ZMod p × ZMod p) × (ZMod p × ZMod p)) ×
        ((ZMod p × ZMod p) × (ZMod p × ZMod p)),
        ∑ χ : MulChar (ZMod p) ℂ,
          χ ((q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2)) *
            star (χ ((q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2))) =
        if (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) =
            (q.2.1.1 - q.2.1.2) * (q.2.2.1 - q.2.2.2) ∧
          (q.1.1.1 - q.1.1.2) * (q.1.2.1 - q.1.2.2) ≠ 0
        then ((p : ℂ) - 1) else 0 := by
      intro q
      rw [← finsum_eq_sum_of_fintype]
      exact sum_mulChar_mul_star_eq _ _
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← prodDiffNonzeroEnergy_def]
    ring
  have hR : ∑ᶠ χ : MulChar (ZMod p) ℂ, ‖∑ a ∈ A, ∑ a' ∈ A, χ (a - a')‖ ^ 4 =
      ((p : ℝ) - 1) * (prodDiffNonzeroEnergy A A A A : ℝ) := by
    apply Complex.ofReal_injective
    simpa using hC
  rw [hR]
  field_simp

/-- Sharp `p ^ (2 / 5)` version of the multiplicative character fourth-moment asymptotic: for
every `c₀ > 0`, there exists `C > 0` such that whenever `c₀ * p ^ (2 / 5) ≤ #A`,
`|(1 / (p - 1)) * ∑ᶠ χ : MulChar (ZMod p) ℂ, ‖∑ a, a' ∈ A, χ (a - a')‖ ^ 4 - #A ^ 8 / (p - 1)|`
`≤ C * (p ^ (2 / 3) * #A ^ (16 / 3))`. -/
theorem mulChar_fourth_moment_sub_le_of_two_fifths {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        c₀ * (p : ℝ) ^ (2 / 5 : ℝ) ≤ (#A : ℝ) →
        |(1 / ((p : ℝ) - 1)) *
            ∑ᶠ χ : MulChar (ZMod p) ℂ, ‖∑ a ∈ A, ∑ a' ∈ A, χ (a - a')‖ ^ 4 -
            (#A : ℝ) ^ 8 / ((p : ℝ) - 1)| ≤
          C * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, h25⟩ := prodDiffEnergy_sub_card_pow_eight_div_le_of_two_fifths hc₀
  refine ⟨C₁ + 6, by positivity, fun p hp A hA ↦ ?_⟩
  rw [mulChar_fourth_moment_eq_prodDiffNonzeroEnergy A]
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have ha_le_p : (#A : ℝ) ≤ (p : ℝ) := by
    have h1 : #A ≤ Fintype.card (ZMod p) := card_le_univ A
    rw [ZMod.card p] at h1
    exact_mod_cast h1
  have hsplit : (prodDiffEnergy A A A A : ℝ) =
      (prodDiffZeroEnergy A A A A : ℝ) + (prodDiffNonzeroEnergy A A A A : ℝ) := by
    exact_mod_cast prodDiffEnergy_eq_zero_add_nonzero A A A A
  have hzero_le : (prodDiffZeroEnergy A A A A : ℝ) ≤ 4 * (#A : ℝ) ^ 6 := by
    exact_mod_cast prodDiffZeroEnergy_le_of_card_eq rfl rfl rfl
  have hfrac_nonneg : 0 ≤ (#A : ℝ) ^ 8 / ((p : ℝ) - 1) - (#A : ℝ) ^ 8 / (p : ℝ) := by
    have heq : (#A : ℝ) ^ 8 / ((p : ℝ) - 1) - (#A : ℝ) ^ 8 / (p : ℝ) =
        (#A : ℝ) ^ 8 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp
      ring
    rw [heq]
    positivity
  have hfrac_le : (#A : ℝ) ^ 8 / ((p : ℝ) - 1) - (#A : ℝ) ^ 8 / (p : ℝ) ≤ 2 * (#A : ℝ) ^ 6 := by
    have heq : (#A : ℝ) ^ 8 / ((p : ℝ) - 1) - (#A : ℝ) ^ 8 / (p : ℝ) =
        (#A : ℝ) ^ 8 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp
      ring
    rw [heq, div_le_iff₀ (by positivity)]
    have hmul_p : (p : ℝ) * (p : ℝ) ≤ (p : ℝ) * (2 * ((p : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hp_pos.le
    calc (#A : ℝ) ^ 8 = ((#A : ℝ) * (#A : ℝ)) * (#A : ℝ) ^ 6 := by ring
      _ ≤ ((p : ℝ) * (p : ℝ)) * (#A : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul ha_le_p ha_le_p (Nat.cast_nonneg _) hp_pos.le) (by positivity)
      _ ≤ ((p : ℝ) * (2 * ((p : ℝ) - 1))) * (#A : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right hmul_p (by positivity)
      _ = 2 * (#A : ℝ) ^ 6 * ((p : ℝ) * ((p : ℝ) - 1)) := by ring
  have htri : |(prodDiffNonzeroEnergy A A A A : ℝ) - (#A : ℝ) ^ 8 / ((p : ℝ) - 1)| ≤
      |(prodDiffEnergy A A A A : ℝ) - (#A : ℝ) ^ 8 / (p : ℝ)| +
        ((prodDiffZeroEnergy A A A A : ℝ) +
          ((#A : ℝ) ^ 8 / ((p : ℝ) - 1) - (#A : ℝ) ^ 8 / (p : ℝ))) := by
    have hid : (prodDiffNonzeroEnergy A A A A : ℝ) - (#A : ℝ) ^ 8 / ((p : ℝ) - 1) =
        ((prodDiffEnergy A A A A : ℝ) - (#A : ℝ) ^ 8 / (p : ℝ)) -
          ((prodDiffZeroEnergy A A A A : ℝ) +
            ((#A : ℝ) ^ 8 / ((p : ℝ) - 1) - (#A : ℝ) ^ 8 / (p : ℝ))) := by linarith
    rw [hid]
    have habs := abs_sub ((prodDiffEnergy A A A A : ℝ) - (#A : ℝ) ^ 8 / (p : ℝ))
      ((prodDiffZeroEnergy A A A A : ℝ) +
        ((#A : ℝ) ^ 8 / ((p : ℝ) - 1) - (#A : ℝ) ^ 8 / (p : ℝ)))
    have hpos_diff : 0 ≤ (prodDiffZeroEnergy A A A A : ℝ) +
        ((#A : ℝ) ^ 8 / ((p : ℝ) - 1) - (#A : ℝ) ^ 8 / (p : ℝ)) :=
      add_nonneg (Nat.cast_nonneg _) hfrac_nonneg
    rwa [abs_of_nonneg hpos_diff] at habs
  have h25_self := h25 p A A A A
    (isAffineDilate_self A) (isAffineDilate_self A) (isAffineDilate_self A) hA
  have h6 := card_pow_six_le_error_main A
  calc |(prodDiffNonzeroEnergy A A A A : ℝ) - (#A : ℝ) ^ 8 / ((p : ℝ) - 1)|
      ≤ |(prodDiffEnergy A A A A : ℝ) - (#A : ℝ) ^ 8 / (p : ℝ)| +
          ((prodDiffZeroEnergy A A A A : ℝ) +
            ((#A : ℝ) ^ 8 / ((p : ℝ) - 1) - (#A : ℝ) ^ 8 / (p : ℝ))) := htri
    _ ≤ C₁ * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) +
          (4 * (#A : ℝ) ^ 6 + 2 * (#A : ℝ) ^ 6) :=
        add_le_add h25_self (add_le_add hzero_le hfrac_le)
    _ ≤ C₁ * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) +
          6 * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) := by
        linarith [show 4 * (#A : ℝ) ^ 6 + 2 * (#A : ℝ) ^ 6 = 6 * (#A : ℝ) ^ 6 by ring]
    _ = (C₁ + 6) * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) := by ring

/-- Multiplicative character fourth-moment asymptotic: for every `c₀ > 0`, there exists `C > 0`
such that for any prime `p` and `A : Finset (ZMod p)` with `c₀ * p ^ (3 / 7) ≤ #A`,
`|(1 / (p - 1)) * ∑ᶠ χ : MulChar (ZMod p) ℂ, ‖∑ a, a' ∈ A, χ (a - a')‖ ^ 4 - #A ^ 8 / (p - 1)|`
`≤ C * (p ^ (2 / 3) * #A ^ (16 / 3))`. -/
theorem mulChar_fourth_moment_sub_le_of_three_sevenths {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        c₀ * (p : ℝ) ^ (3 / 7 : ℝ) ≤ (#A : ℝ) →
        |(1 / ((p : ℝ) - 1)) *
            ∑ᶠ χ : MulChar (ZMod p) ℂ, ‖∑ a ∈ A, ∑ a' ∈ A, χ (a - a')‖ ^ 4 -
            (#A : ℝ) ^ 8 / ((p : ℝ) - 1)| ≤
          C * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) := by
  obtain ⟨C, hC_pos, h25⟩ := mulChar_fourth_moment_sub_le_of_two_fifths hc₀
  exact ⟨C, hC_pos, fun p _ A hA ↦ h25 p A (two_fifths_le_three_sevenths hA hc₀.le)⟩

end MultiplicativeCharacters

/-! ### Intended-domain joint non-vacuity and concrete witnesses -/

section Witnesses

private lemma zmod5_card_012 : #({0, 1, 2} : Finset (ZMod 5)) = 3 := by decide

/-- Intended-domain joint non-vacuity for `card_prodDiff_gt_half_of_five_eighths` and arbitrary
thresholds `C₀ > 0`: there exist a prime `p`, a proper nonempty subset `A : Finset (ZMod p)`
with `0 < #A` and `#A ≤ p / 2`, and distinct non-trivial affine dilates `B, C, D` of `A`
satisfying `C₀ * p ^ (5 / 8) < #A`, `C₀ * p ^ (3 / 7) ≤ #A`, `B ≠ A`, `C ≠ A`, `D ≠ A`,
`B ≠ C`, `C ≠ D`, and `B ≠ D`. -/
theorem exists_prime_proper_affineDilates_five_eighths (C₀ : ℝ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (A B C' D : Finset (ZMod p)),
      A.Nonempty ∧ #A ≤ p / 2 ∧
      IsAffineDilate A B ∧ IsAffineDilate A C' ∧ IsAffineDilate A D ∧
      B ≠ A ∧ C' ≠ A ∧ D ≠ A ∧ B ≠ C' ∧ C' ≠ D ∧ B ≠ D ∧
      C₀ * (p : ℝ) ^ (5 / 8 : ℝ) < (#A : ℝ) ∧
      C₀ * (p : ℝ) ^ (3 / 7 : ℝ) ≤ (#A : ℝ) := by
  let Cpos : ℝ := max C₀ 1
  have hCpos : 0 < Cpos := by positivity
  let N : ℕ := max 20 (Nat.ceil ((5 * Cpos) ^ (8 / 3 : ℝ)) + 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes N
  let hp : Fact p.Prime := ⟨hp_prime⟩
  have hp20 : 20 ≤ p := (le_max_left _ _).trans hp_ge
  have hp_real : (5 * Cpos) ^ (8 / 3 : ℝ) < (p : ℝ) := by
    have hceil : Nat.ceil ((5 * Cpos) ^ (8 / 3 : ℝ)) < p :=
      Nat.lt_of_succ_le ((le_max_right _ _).trans hp_ge)
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hceil)
  let m : ℕ := p / 4
  have hm_ge5 : 5 ≤ m := by omega
  have hm_add3_lt : m + 3 < p := by omega
  have hm_pos : 0 < m := by omega
  let A : Finset (ZMod p) := (Finset.range m).image (Nat.cast : ℕ → ZMod p)
  have hA_card : #A = m := by
    rw [card_image_of_injOn, card_range]
    intro x hx y hy hxy
    simp only [mem_coe, mem_range] at hx hy
    have hv := congrArg ZMod.val hxy
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hx.trans (by omega)), Nat.mod_eq_of_lt (hy.trans (by omega))] at hv
    exact hv
  have hAne : A.Nonempty := card_pos.mp (by rw [hA_card]; exact hm_pos)
  have hA_half : #A ≤ p / 2 := by rw [hA_card]; omega
  let B : Finset (ZMod p) := (1 : ZMod p) +ᵥ (1 : ZMod p) • A
  let C' : Finset (ZMod p) := (2 : ZMod p) +ᵥ (1 : ZMod p) • A
  let D : Finset (ZMod p) := (3 : ZMod p) +ᵥ (1 : ZMod p) • A
  have h1ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hB : IsAffineDilate A B := ⟨1, 1, h1ne0, rfl⟩
  have hC : IsAffineDilate A C' := ⟨2, 1, h1ne0, rfl⟩
  have hD : IsAffineDilate A D := ⟨3, 1, h1ne0, rfl⟩
  have hnat_mem_A_iff : ∀ k : ℕ, k < p → (((k : ℕ) : ZMod p) ∈ A ↔ k < m) := by
    intro k hkp
    simp only [A, mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, hj_eq⟩
      have hv := congrArg ZMod.val hj_eq
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (hj.trans (by omega)), Nat.mod_eq_of_lt hkp] at hv
      exact hv ▸ hj
    · intro hkm
      exact ⟨k, hkm, rfl⟩
  have hk_add_shift_mem : ∀ (s k : ℕ), s ≤ 3 → k < m →
      (((s + k : ℕ) : ZMod p) ∈ (s : ZMod p) +ᵥ (1 : ZMod p) • A) := by
    intro s k _ hkm
    refine mem_vadd_finset.mpr ⟨((k : ℕ) : ZMod p),
      mem_smul_finset.mpr ⟨((k : ℕ) : ZMod p), (hnat_mem_A_iff k (by omega)).mpr hkm,
        by simp⟩, ?_⟩
    simp only [vadd_eq_add, Nat.cast_add]
  have h_shift_notMem : ∀ (s j : ℕ), s ≤ 3 → j < s →
      (((j : ℕ) : ZMod p) ∉ (s : ZMod p) +ᵥ (1 : ZMod p) • A) := by
    intro s j hs hjs hmem
    rcases mem_vadd_finset.mp hmem with ⟨y, hy, hy_eq⟩
    rcases mem_smul_finset.mp hy with ⟨a, haA, ha_eq⟩
    rcases (mem_image.mp haA) with ⟨k, hkm, hk_eq⟩
    have hkm_lt : k < m := mem_range.mp hkm
    have hmod : (((s + k : ℕ) : ZMod p)) = (j : ZMod p) := by
      rw [← hy_eq, vadd_eq_add, ← ha_eq, smul_eq_mul, one_mul, ← hk_eq, Nat.cast_add]
    have hv := congrArg ZMod.val hmod
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hm_mem_B : ((m : ℕ) : ZMod p) ∈ B := by
    have h := hk_add_shift_mem 1 (m - 1) (by omega) (by omega)
    rw [show 1 + (m - 1) = m by omega] at h
    simpa [B] using h
  have hm_notA : ((m : ℕ) : ZMod p) ∉ A := by
    rw [hnat_mem_A_iff m (by omega)]
    omega
  have hm1_mem_C : (((m + 1 : ℕ) : ZMod p)) ∈ C' := by
    have h := hk_add_shift_mem 2 (m - 1) (by omega) (by omega)
    rw [show 2 + (m - 1) = m + 1 by omega] at h
    simpa [C'] using h
  have hm1_notA : (((m + 1 : ℕ) : ZMod p)) ∉ A := by
    rw [hnat_mem_A_iff (m + 1) (by omega)]
    omega
  have hm2_mem_D : (((m + 2 : ℕ) : ZMod p)) ∈ D := by
    have h := hk_add_shift_mem 3 (m - 1) (by omega) (by omega)
    rw [show 3 + (m - 1) = m + 2 by omega] at h
    simpa [D] using h
  have hm2_notA : (((m + 2 : ℕ) : ZMod p)) ∉ A := by
    rw [hnat_mem_A_iff (m + 2) (by omega)]
    omega
  have h1_mem_B : (1 : ZMod p) ∈ B := by
    have h := hk_add_shift_mem 1 0 (by omega) hm_pos
    simpa [B] using h
  have h2_mem_C : (2 : ZMod p) ∈ C' := by
    have h := hk_add_shift_mem 2 0 (by omega) hm_pos
    simpa [C'] using h
  have hBA : B ≠ A := fun h ↦ hm_notA (h ▸ hm_mem_B)
  have hCA : C' ≠ A := fun h ↦ hm1_notA (h ▸ hm1_mem_C)
  have hDA : D ≠ A := fun h ↦ hm2_notA (h ▸ hm2_mem_D)
  have hBC : B ≠ C' := fun h ↦ by
    have hnot : (1 : ZMod p) ∉ C' := by
      simpa [C'] using h_shift_notMem 2 1 (by omega) (by omega)
    exact hnot (h ▸ h1_mem_B)
  have hCD : C' ≠ D := fun h ↦ by
    have hnot : (2 : ZMod p) ∉ D := by
      simpa [D] using h_shift_notMem 3 2 (by omega) (by omega)
    exact hnot (h ▸ h2_mem_C)
  have hBD : B ≠ D := fun h ↦ by
    have hnot : (1 : ZMod p) ∉ D := by
      simpa [D] using h_shift_notMem 3 1 (by omega) (by omega)
    exact hnot (h ▸ h1_mem_B)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have h5_lt : 5 * Cpos * (p : ℝ) ^ (5 / 8 : ℝ) < (p : ℝ) := by
    have hpow := Real.rpow_lt_rpow (by positivity) hp_real (by norm_num : (0 : ℝ) < 3 / 8)
    have hl : ((5 * Cpos) ^ (8 / 3 : ℝ)) ^ (3 / 8 : ℝ) = 5 * Cpos := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [hl] at hpow
    calc 5 * Cpos * (p : ℝ) ^ (5 / 8 : ℝ)
        < (p : ℝ) ^ (3 / 8 : ℝ) * (p : ℝ) ^ (5 / 8 : ℝ) :=
          mul_lt_mul_of_pos_right hpow (by positivity)
      _ = (p : ℝ) := by rw [← Real.rpow_add hp_pos, ← Real.rpow_one (p : ℝ)]; norm_num
  have hA_gt_Cpos : Cpos * (p : ℝ) ^ (5 / 8 : ℝ) < (#A : ℝ) := by
    have hp_div5 : (p : ℝ) / 5 ≤ (#A : ℝ) := by
      have hnat : p ≤ 5 * m := by omega
      have hreal : (p : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast hnat
      rw [hA_card]
      linarith
    have hlt1 : Cpos * (p : ℝ) ^ (5 / 8 : ℝ) < (p : ℝ) / 5 := by linarith
    exact hlt1.trans_le hp_div5
  have hA_gt : C₀ * (p : ℝ) ^ (5 / 8 : ℝ) < (#A : ℝ) := by
    have hle : C₀ * (p : ℝ) ^ (5 / 8 : ℝ) ≤ Cpos * (p : ℝ) ^ (5 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact hle.trans_lt hA_gt_Cpos
  have hA_37 : C₀ * (p : ℝ) ^ (3 / 7 : ℝ) ≤ (#A : ℝ) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
    have h37_58 : (p : ℝ) ^ (3 / 7 : ℝ) ≤ (p : ℝ) ^ (5 / 8 : ℝ) :=
      rpow_mono_mul_factor hp1 (by norm_num)
    calc C₀ * (p : ℝ) ^ (3 / 7 : ℝ)
        ≤ Cpos * (p : ℝ) ^ (3 / 7 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ Cpos * (p : ℝ) ^ (5 / 8 : ℝ) := mul_le_mul_of_nonneg_left h37_58 hCpos.le
      _ ≤ (#A : ℝ) := hA_gt_Cpos.le
  refine ⟨p, hp, A, B, C', D, ?_⟩
  exact ⟨hAne, hA_half, hB, hC, hD, hBA, hCA, hDA, hBC, hCD, hBD, hA_gt, hA_37⟩

/-- Intended-domain witness uniting `prodDiffEnergy_sub_card_pow_eight_div_le_of_three_sevenths`
and `card_prodDiff_gt_half_of_five_eighths` on a prime `p`, a proper subset `A ⊂ univ` with
`0 < #A ≤ p / 2`, and distinct non-trivial affine dilates `B, C, D` of `A`. -/
theorem prodDiffEnergy_asymptotic_witness {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (C_asymp C_prod : ℝ) (p : ℕ) (_ : Fact p.Prime) (A B C' D : Finset (ZMod p)),
      0 < C_asymp ∧ 0 < C_prod ∧ A.Nonempty ∧ #A ≤ p / 2 ∧
      B ≠ A ∧ C' ≠ A ∧ D ≠ A ∧
      |(prodDiffEnergy A B C' D : ℝ) - (#A : ℝ) ^ 8 / (p : ℝ)| ≤
        C_asymp * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) ∧
      (prodDiffEnergy A B C' D : ℝ) < 2 * ((#A : ℝ) ^ 8 / (p : ℝ)) ∧
      (p : ℝ) / 2 < (#((A - B) * (C' - D)) : ℝ) := by
  obtain ⟨C_asymp, hCa_pos, hasymp⟩ :=
    prodDiffEnergy_sub_card_pow_eight_div_le_of_three_sevenths hc₀
  obtain ⟨C_prod, hCp_pos, hprod⟩ := card_prodDiff_gt_half_of_five_eighths
  obtain ⟨p, hp, A, B, C', D, hAne, hA_half, hB, hC, hD, hBA, hCA, hDA, _, _, _, hgt, _⟩ :=
    exists_prime_proper_affineDilates_five_eighths (max c₀ C_prod)
  have hgt_Cp : C_prod * (p : ℝ) ^ (5 / 8 : ℝ) < (#A : ℝ) := by
    have hle : C_prod * (p : ℝ) ^ (5 / 8 : ℝ) ≤ max c₀ C_prod * (p : ℝ) ^ (5 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact hle.trans_lt hgt
  have hge_c0 : c₀ * (p : ℝ) ^ (3 / 7 : ℝ) ≤ (#A : ℝ) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
    have h37_58 : (p : ℝ) ^ (3 / 7 : ℝ) ≤ (p : ℝ) ^ (5 / 8 : ℝ) :=
      rpow_mono_mul_factor hp1 (by norm_num)
    calc c₀ * (p : ℝ) ^ (3 / 7 : ℝ)
        ≤ max c₀ C_prod * (p : ℝ) ^ (3 / 7 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max c₀ C_prod * (p : ℝ) ^ (5 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left h37_58 (by positivity)
      _ ≤ (#A : ℝ) := hgt.le
  obtain ⟨hE_lt, hCard_gt⟩ := hprod p A B C' D hB hC hD hgt_Cp
  exact ⟨C_asymp, C_prod, p, hp, A, B, C', D, hCa_pos, hCp_pos, hAne, hA_half, hBA, hCA, hDA,
    hasymp p A B C' D hB hC hD hge_c0, hE_lt, hCard_gt⟩

/-- Concrete non-vacuity witness on `ZMod 5` for `mulChar_fourth_moment_eq_prodDiffNonzeroEnergy`:
for `A = {0, 1, 2}`, the normalized fourth moment of multiplicative-character sums over `A - A`
is strictly positive (`1 / ((5 : ℝ) - 1) * ∑ᶠ χ, ‖∑ a, a' ∈ A, χ (a - a')‖ ^ 4 > 0`). -/
theorem mulChar_fourth_moment_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    0 < (1 / ((5 : ℝ) - 1)) *
      ∑ᶠ χ : MulChar (ZMod 5) ℂ, ‖∑ a ∈ A, ∑ a' ∈ A, χ (a - a')‖ ^ 4 := by
  dsimp only
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
    mulChar_fourth_moment_eq_prodDiffNonzeroEnergy]
  have hge := prodDiffNonzeroEnergy_ge (F := ZMod 5) (by rw [ZMod.card]; norm_num)
    ({0, 1, 2} : Finset (ZMod 5))
  rw [zmod5_card_012, ZMod.card] at hge
  have hpos : (0 : ℝ) <
      ((((3 : ℕ) : ℝ) ^ 4 - (2 * ((3 : ℕ) : ℝ) ^ 3 - ((3 : ℕ) : ℝ) ^ 2)) ^ 2) /
        (((5 : ℕ) : ℝ) - 1) := by
    norm_num
  exact hpos.trans_le hge

end Witnesses

end Papers.arxiv_1602_02142
