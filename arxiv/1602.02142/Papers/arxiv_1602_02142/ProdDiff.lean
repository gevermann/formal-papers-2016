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
public import Papers.arxiv_1602_02142.EnergySums
public import Papers.arxiv_1602_02142.SumSquares

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Products of Differences in Prime Order Finite Fields (Main Theorems)

This module proves the main product-difference energy asymptotics and product-set size bounds of
Giorgis Petridis, *Products of Differences in Prime Order Finite Fields*
(`arXiv:1602.02142v1 (2016-02-05)`):

1. **Unconditional energy bounds and asymptotic formula**: combining
   `card_pow_eight_div_le_prodDiffEnergy`, `prodDiffEnergy_le_add_sum_sq_dilateAddEnergy`,
   `sum_sq_dilateAddEnergy_le`, and `sum_sq_dilateAddEnergy_sub_le` gives an explicit unconditional
   bound on `(prodDiffEnergy A B C D : ℝ) - (#A : ℝ) ^ 8 / (p : ℝ)`, yielding the
   `O(p^(2/3) * #A^(16/3))` asymptotic both in the paper's `|A| ≥ c₀ * p^(3/7)` regime and down
   to the sharp `p^(2/5)` threshold.
2. **Product-difference set size above `p / 2`**: when `|A| ≥ c₀ * p^(5/8)`,
   `prodDiffEnergy A B C D = O(|A|^8 / p)`, and for `#A > C * p^(5/8)` Cauchy–Schwarz yields
   `prodDiffEnergy A B C D < 2 * #A^8 / p` and `#((A - B) * (C - D)) > p / 2`, specializing to
   all four `(A ± A) * (A ± A)` product sets and the abstract's `≥ p / 2` conclusion.

## Main declarations

* `Papers.arxiv_1602_02142.prodDiffEnergy_sub_card_pow_eight_div_bounds`: two-sided
  unconditional bounds on `prodDiffEnergy A B C D - #A ^ 8 / p`.
* `Papers.arxiv_1602_02142.prodDiffEnergy_sub_card_pow_eight_div_le_of_three_sevenths`,
  `Papers.arxiv_1602_02142.prodDiffEnergy_sub_card_pow_eight_div_le_of_two_fifths`:
  product-difference energy asymptotic for arbitrary affine dilates `B, C, D` of `A`.
* `Papers.arxiv_1602_02142.prodDiffEnergy_le_of_five_eighths`:
  `prodDiffEnergy A B C D ≤ C * (#A ^ 8 / p)` for `c₀ * p ^ (5 / 8) ≤ #A`.
* `Papers.arxiv_1602_02142.card_prodDiff_gt_half_of_five_eighths`: strict energy bound
  `< 2 * #A ^ 8 / p` and `#((A - B) * (C - D)) > p / 2` for `C * p ^ (5 / 8) < #A` and
  arbitrary affine dilates.
* `Papers.arxiv_1602_02142.card_prod_sub_sub_gt_half`,
  `Papers.arxiv_1602_02142.card_prod_sub_add_gt_half`,
  `Papers.arxiv_1602_02142.card_prod_add_sub_gt_half`,
  `Papers.arxiv_1602_02142.card_prod_add_add_gt_half`: all four `(A ± A) * (A ± A)` size lower
  bounds `> p / 2`.
* `Papers.arxiv_1602_02142.card_prod_pm_ge_half_abstract`: packaged abstract theorem giving
  `≥ p / 2` across all four `(A ± A) * (A ± A)` sign combinations.

## Source correspondence

`Prod_Diff_Arxiv.tex` (`arXiv:1602.02142v1 (2016-02-05)`):
* Abstract (lines 92–98): `card_prod_pm_ge_half_abstract`.
* Section 1, Theorem 1 (lines 118–129) and Section 7 (lines 471–492):
  `prodDiffEnergy_sub_card_pow_eight_div_bounds`,
  `prodDiffEnergy_sub_card_pow_eight_div_le_of_three_sevenths`,
  `prodDiffEnergy_sub_card_pow_eight_div_le_of_two_fifths`,
  `prodDiffEnergy_le_of_five_eighths`, `card_prodDiff_gt_half_of_five_eighths`,
  `card_prod_sub_sub_gt_half`, `card_prod_sub_add_gt_half`, `card_prod_add_sub_gt_half`,
  `card_prod_add_add_gt_half`.
-/

@[expose] public section

namespace Papers.arxiv_1602_02142

open Finset
open scoped Pointwise BigOperators

/-! ### Private real-exponent and domination helpers -/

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

private lemma prime_mul_card_rpow_nine_half_le_of_two_fifths {c₀ : ℝ} (hc₀ : 0 < c₀)
    {p : ℕ} [hp : Fact p.Prime] {A : Finset (ZMod p)}
    (hA : c₀ * (p : ℝ) ^ (2 / 5 : ℝ) ≤ (#A : ℝ)) :
    (p : ℝ) * (#A : ℝ) ^ (9 / 2 : ℝ) ≤
      c₀ ^ (-5 / 6 : ℝ) * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) := by
  let a : ℝ := (#A : ℝ)
  let pr : ℝ := (p : ℝ)
  have hp_pos : 0 < pr := Nat.cast_pos.mpr hp.out.pos
  have ha_pos : 0 < a := (by positivity : 0 < c₀ * pr ^ (2 / 5 : ℝ)).trans_le hA
  have hpow56 : (c₀ * pr ^ (2 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤ a ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hA (by norm_num)
  have hlhs_eq : (c₀ * pr ^ (2 / 5 : ℝ)) ^ (5 / 6 : ℝ) = c₀ ^ (5 / 6 : ℝ) * pr ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow hc₀.le (by positivity), ← Real.rpow_mul hp_pos.le]
    norm_num
  have hpr13_le : pr ^ (1 / 3 : ℝ) ≤ c₀ ^ (-5 / 6 : ℝ) * a ^ (5 / 6 : ℝ) := by
    rw [hlhs_eq] at hpow56
    have hmul := mul_le_mul_of_nonneg_left hpow56 (Real.rpow_nonneg hc₀.le (-5 / 6 : ℝ))
    have hc_prod : c₀ ^ (-5 / 6 : ℝ) * c₀ ^ (5 / 6 : ℝ) = 1 := by
      rw [← Real.rpow_add hc₀]
      norm_num
    calc pr ^ (1 / 3 : ℝ)
        = (c₀ ^ (-5 / 6 : ℝ) * c₀ ^ (5 / 6 : ℝ)) * pr ^ (1 / 3 : ℝ) := by rw [hc_prod, one_mul]
      _ = c₀ ^ (-5 / 6 : ℝ) * (c₀ ^ (5 / 6 : ℝ) * pr ^ (1 / 3 : ℝ)) := by ring
      _ ≤ c₀ ^ (-5 / 6 : ℝ) * a ^ (5 / 6 : ℝ) := hmul
  have hpa_eq : pr = pr ^ (2 / 3 : ℝ) * pr ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hp_pos, ← Real.rpow_one pr]
    norm_num
  have ha_eq : a ^ (5 / 6 : ℝ) * a ^ (9 / 2 : ℝ) = a ^ (16 / 3 : ℝ) := by
    rw [← Real.rpow_add ha_pos]
    norm_num
  have hstep : pr ^ (1 / 3 : ℝ) * a ^ (9 / 2 : ℝ) ≤
      (c₀ ^ (-5 / 6 : ℝ) * a ^ (5 / 6 : ℝ)) * a ^ (9 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right hpr13_le (Real.rpow_nonneg ha_pos.le _)
  calc pr * a ^ (9 / 2 : ℝ)
      = (pr ^ (2 / 3 : ℝ) * pr ^ (1 / 3 : ℝ)) * a ^ (9 / 2 : ℝ) := by rw [← hpa_eq]
    _ = pr ^ (2 / 3 : ℝ) * (pr ^ (1 / 3 : ℝ) * a ^ (9 / 2 : ℝ)) := by ring
    _ ≤ pr ^ (2 / 3 : ℝ) * ((c₀ ^ (-5 / 6 : ℝ) * a ^ (5 / 6 : ℝ)) * a ^ (9 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hp_pos.le _)
    _ = c₀ ^ (-5 / 6 : ℝ) * (pr ^ (2 / 3 : ℝ) * (a ^ (5 / 6 : ℝ) * a ^ (9 / 2 : ℝ))) := by ring
    _ = c₀ ^ (-5 / 6 : ℝ) * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) := by rw [ha_eq]

private lemma two_fifths_le_three_sevenths {c₀ : ℝ} {p : ℕ} [hp : Fact p.Prime]
    {A : Finset (ZMod p)} (hA : c₀ * (p : ℝ) ^ (3 / 7 : ℝ) ≤ (#A : ℝ)) (hc₀ : 0 ≤ c₀) :
    c₀ * (p : ℝ) ^ (2 / 5 : ℝ) ≤ (#A : ℝ) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hrpow : (p : ℝ) ^ (2 / 5 : ℝ) ≤ (p : ℝ) ^ (3 / 7 : ℝ) :=
    rpow_mono_mul_factor hp1 (by norm_num)
  exact (mul_le_mul_of_nonneg_left hrpow hc₀).trans hA

/-! ### Unconditional energy bounds and product-difference Part 1 asymptotic -/

section UnconditionalEnergy

/-- Combined two-sided unconditional bounds on `prodDiffEnergy A B C D` for any prime `p`,
subset `A : Finset (ZMod p)`, and affine dilates `B, C, D` of `A`:
there exists an absolute constant `C > 0` such that
`(#A : ℝ) ^ 8 / p ≤ prodDiffEnergy A B C D ≤ #A ^ 8 / p + 6 * #A ^ 6 +`
`C * (p ^ (2 / 3) * #A ^ (16 / 3) + p * #A ^ (9 / 2))`. -/
theorem prodDiffEnergy_sub_card_pow_eight_div_bounds :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A B C' D : Finset (ZMod p)),
        IsAffineDilate A B → IsAffineDilate A C' → IsAffineDilate A D →
        (#A : ℝ) ^ 8 / (p : ℝ) ≤ (prodDiffEnergy A B C' D : ℝ) ∧
          (prodDiffEnergy A B C' D : ℝ) ≤
            (#A : ℝ) ^ 8 / (p : ℝ) + 6 * (#A : ℝ) ^ 6 +
              C * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ) +
                (p : ℝ) * (#A : ℝ) ^ (9 / 2 : ℝ)) := by
  obtain ⟨Css, hCss_pos, hSumSq⟩ := sum_sq_dilateAddEnergy_sub_le
  refine ⟨Css, hCss_pos, fun p _ A B C' D hB hC hD ↦ ?_⟩
  have hlow : (#A : ℝ) ^ 8 / (p : ℝ) ≤ (prodDiffEnergy A B C' D : ℝ) := by
    have h := card_pow_eight_div_le_prodDiffEnergy hB.card_eq hC.card_eq hD.card_eq
    rwa [ZMod.card p] at h
  have h1 : (prodDiffEnergy A B C' D : ℝ) ≤
      4 * (#A : ℝ) ^ 6 + ∑ ξ ∈ univ.erase (0 : ZMod p), (dilateAddEnergy A ξ : ℝ) ^ 2 := by
    exact_mod_cast prodDiffEnergy_le_add_sum_sq_dilateAddEnergy hB hC hD
  have h2 := sum_sq_dilateAddEnergy_le A
  have h3 := hSumSq p A
  rw [ZMod.card p] at h2
  exact ⟨hlow, by linarith⟩

/-- Sharp `p ^ (2 / 5)` product-difference energy asymptotic: for every `c₀ > 0`, there exists
`C > 0` depending only on `c₀` such that whenever `c₀ * p ^ (2 / 5) ≤ #A` and `B, C, D` are
affine dilates of `A`,
`|(prodDiffEnergy A B C D : ℝ) - (#A : ℝ) ^ 8 / p| ≤ C * (p ^ (2 / 3) * #A ^ (16 / 3))`. -/
theorem prodDiffEnergy_sub_card_pow_eight_div_le_of_two_fifths {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A B C' D : Finset (ZMod p)),
        IsAffineDilate A B → IsAffineDilate A C' → IsAffineDilate A D →
        c₀ * (p : ℝ) ^ (2 / 5 : ℝ) ≤ (#A : ℝ) →
        |(prodDiffEnergy A B C' D : ℝ) - (#A : ℝ) ^ 8 / (p : ℝ)| ≤
          C * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) := by
  obtain ⟨Css, hCss_pos, hBnd⟩ := prodDiffEnergy_sub_card_pow_eight_div_bounds
  refine ⟨6 + Css * (1 + c₀ ^ (-5 / 6 : ℝ)), by positivity, fun p _ A B C' D hB hC hD hA ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hBnd p A B C' D hB hC hD
  have h6 := card_pow_six_le_error_main A
  have h92 := prime_mul_card_rpow_nine_half_le_of_two_fifths hc₀ hA
  have hdiff_nn : 0 ≤ (prodDiffEnergy A B C' D : ℝ) - (#A : ℝ) ^ 8 / (p : ℝ) := sub_nonneg.mpr hlow
  rw [abs_of_nonneg hdiff_nn]
  calc (prodDiffEnergy A B C' D : ℝ) - (#A : ℝ) ^ 8 / (p : ℝ)
      ≤ 6 * (#A : ℝ) ^ 6 +
          Css * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ) +
            (p : ℝ) * (#A : ℝ) ^ (9 / 2 : ℝ)) := by linarith
    _ ≤ 6 * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) +
          Css * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ) +
            c₀ ^ (-5 / 6 : ℝ) * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ))) := by
        gcongr
    _ = (6 + Css * (1 + c₀ ^ (-5 / 6 : ℝ))) *
          ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) := by ring

/-- Product-difference energy asymptotic in the `|A| ≥ c₀ * p ^ (3 / 7)` regime: for every
`c₀ > 0`, there exists `C > 0` such that for any prime `p`, subset `A : Finset (ZMod p)` with
`c₀ * p ^ (3 / 7) ≤ #A`, and affine dilates `B, C, D` of `A`,
`|(prodDiffEnergy A B C D : ℝ) - (#A : ℝ) ^ 8 / p| ≤ C * (p ^ (2 / 3) * #A ^ (16 / 3))`. -/
theorem prodDiffEnergy_sub_card_pow_eight_div_le_of_three_sevenths {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A B C' D : Finset (ZMod p)),
        IsAffineDilate A B → IsAffineDilate A C' → IsAffineDilate A D →
        c₀ * (p : ℝ) ^ (3 / 7 : ℝ) ≤ (#A : ℝ) →
        |(prodDiffEnergy A B C' D : ℝ) - (#A : ℝ) ^ 8 / (p : ℝ)| ≤
          C * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) := by
  obtain ⟨C, hC_pos, h25⟩ := prodDiffEnergy_sub_card_pow_eight_div_le_of_two_fifths hc₀
  exact ⟨C, hC_pos, fun p _ A B C' D hB hC hD hA ↦
    h25 p A B C' D hB hC hD (two_fifths_le_three_sevenths hA hc₀.le)⟩

end UnconditionalEnergy

/-! ### Product-difference set cardinality bounds above `p / 2` -/

section ProductDifferenceMain

private lemma energy_error_terms_lt_of_five_eighths {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    {p : ℕ} [hp : Fact p.Prime] {A : Finset (ZMod p)} (hA : C₀ * (p : ℝ) ^ (5 / 8 : ℝ) < (#A : ℝ))
    {M : ℝ} (hM_pos : 0 < M)
    (hC12 : 18 ≤ C₀ ^ 2)
    (hC53 : 3 * M ≤ C₀ ^ (8 / 3 : ℝ))
    (hC2 : 3 * M ≤ C₀ ^ (7 / 2 : ℝ)) :
    6 * (#A : ℝ) ^ 6 +
        M * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ) +
          (p : ℝ) * (#A : ℝ) ^ (9 / 2 : ℝ)) <
      (#A : ℝ) ^ 8 / (p : ℝ) := by
  let a : ℝ := (#A : ℝ)
  let pr : ℝ := (p : ℝ)
  have hp_pos : 0 < pr := Nat.cast_pos.mpr hp.out.pos
  have ha_pos : 0 < a := (by positivity : 0 < C₀ * pr ^ (5 / 8 : ℝ)).trans hA
  have hp1 : 1 ≤ pr := by change (1 : ℝ) ≤ (p : ℝ); exact_mod_cast hp.out.one_lt.le
  have h58_ge_12 : pr ^ (1 / 2 : ℝ) ≤ pr ^ (5 / 8 : ℝ) := rpow_mono_mul_factor hp1 (by norm_num)
  have hsq : C₀ ^ 2 * pr < a ^ 2 := by
    have h1 : C₀ * pr ^ (1 / 2 : ℝ) < a :=
      (mul_le_mul_of_nonneg_left h58_ge_12 hC₀_pos.le).trans_lt hA
    have hpow := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    have hpr_sq : (pr ^ (1 / 2 : ℝ)) ^ 2 = pr := by
      rw [← Real.rpow_natCast (pr ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hp_pos.le]
      norm_num
    calc C₀ ^ 2 * pr = (C₀ * pr ^ (1 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hpr_sq]
      _ < a ^ 2 := hpow
  have hterm1 : 6 * a ^ 6 < (1 / 3 : ℝ) * (a ^ 8 / pr) := by
    have hmul : 18 * pr * a ^ 6 < a ^ 8 := by
      calc 18 * pr * a ^ 6 ≤ (C₀ ^ 2 * pr) * a ^ 6 := by
            have : 0 ≤ pr * a ^ 6 := by positivity
            nlinarith
        _ < a ^ 2 * a ^ 6 := mul_lt_mul_of_pos_right hsq (by positivity)
        _ = a ^ 8 := by ring
    calc 6 * a ^ 6 = (18 * pr * a ^ 6) / (3 * pr) := by field_simp; norm_num
      _ < a ^ 8 / (3 * pr) := div_lt_div_of_pos_right hmul (by positivity)
      _ = (1 / 3 : ℝ) * (a ^ 8 / pr) := by ring
  have hrpow_83 : (C₀ * pr ^ (5 / 8 : ℝ)) ^ (8 / 3 : ℝ) < a ^ (8 / 3 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) hA (by norm_num)
  have hp_53 : C₀ ^ (8 / 3 : ℝ) * pr ^ (5 / 3 : ℝ) < a ^ (8 / 3 : ℝ) := by
    have heq : (C₀ * pr ^ (5 / 8 : ℝ)) ^ (8 / 3 : ℝ) = C₀ ^ (8 / 3 : ℝ) * pr ^ (5 / 3 : ℝ) := by
      rw [Real.mul_rpow hC₀_pos.le (by positivity), ← Real.rpow_mul hp_pos.le]
      norm_num
    rwa [heq] at hrpow_83
  have ha_53_163 : a ^ (8 / 3 : ℝ) * a ^ (16 / 3 : ℝ) = a ^ 8 := by
    rw [← Real.rpow_add ha_pos, ← Real.rpow_natCast a 8]
    norm_num
  have hp_53_23 : pr ^ (2 / 3 : ℝ) * pr = pr ^ (5 / 3 : ℝ) := by
    nth_rw 2 [← Real.rpow_one pr]
    rw [← Real.rpow_add hp_pos]
    norm_num
  have hterm2 : M * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) < (1 / 3 : ℝ) * (a ^ 8 / pr) := by
    have hmul : 3 * M * (pr ^ (5 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) < a ^ 8 := by
      calc 3 * M * (pr ^ (5 / 3 : ℝ) * a ^ (16 / 3 : ℝ))
          ≤ C₀ ^ (8 / 3 : ℝ) * (pr ^ (5 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) := by
            have : 0 ≤ pr ^ (5 / 3 : ℝ) * a ^ (16 / 3 : ℝ) := by positivity
            gcongr
        _ = (C₀ ^ (8 / 3 : ℝ) * pr ^ (5 / 3 : ℝ)) * a ^ (16 / 3 : ℝ) := by ring
        _ < a ^ (8 / 3 : ℝ) * a ^ (16 / 3 : ℝ) := mul_lt_mul_of_pos_right hp_53 (by positivity)
        _ = a ^ 8 := ha_53_163
    calc M * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ))
        = (3 * M * ((pr ^ (2 / 3 : ℝ) * pr) * a ^ (16 / 3 : ℝ))) / (3 * pr) := by field_simp
      _ = (3 * M * (pr ^ (5 / 3 : ℝ) * a ^ (16 / 3 : ℝ))) / (3 * pr) := by rw [hp_53_23]
      _ < a ^ 8 / (3 * pr) := div_lt_div_of_pos_right hmul (by positivity)
      _ = (1 / 3 : ℝ) * (a ^ 8 / pr) := by ring
  have hrpow_72 : (C₀ * pr ^ (5 / 8 : ℝ)) ^ (7 / 2 : ℝ) < a ^ (7 / 2 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) hA (by norm_num)
  have hp_3516 : C₀ ^ (7 / 2 : ℝ) * pr ^ (35 / 16 : ℝ) < a ^ (7 / 2 : ℝ) := by
    have heq : (C₀ * pr ^ (5 / 8 : ℝ)) ^ (7 / 2 : ℝ) = C₀ ^ (7 / 2 : ℝ) * pr ^ (35 / 16 : ℝ) := by
      rw [Real.mul_rpow hC₀_pos.le (by positivity), ← Real.rpow_mul hp_pos.le]
      norm_num
    rwa [heq] at hrpow_72
  have hp_2_le_3516 : pr ^ 2 ≤ pr ^ (35 / 16 : ℝ) := by
    rw [← Real.rpow_natCast pr 2]
    exact rpow_mono_mul_factor hp1 (by norm_num)
  have hp_2_strict : 3 * M * pr ^ 2 < a ^ (7 / 2 : ℝ) := by
    calc 3 * M * pr ^ 2 ≤ C₀ ^ (7 / 2 : ℝ) * pr ^ (35 / 16 : ℝ) :=
          mul_le_mul hC2 hp_2_le_3516 (by positivity) (by positivity)
      _ < a ^ (7 / 2 : ℝ) := hp_3516
  have ha_72_92 : a ^ (7 / 2 : ℝ) * a ^ (9 / 2 : ℝ) = a ^ 8 := by
    rw [← Real.rpow_add ha_pos, ← Real.rpow_natCast a 8]
    norm_num
  have hterm3 : M * (pr * a ^ (9 / 2 : ℝ)) < (1 / 3 : ℝ) * (a ^ 8 / pr) := by
    have hmul : 3 * M * (pr ^ 2 * a ^ (9 / 2 : ℝ)) < a ^ 8 := by
      calc 3 * M * (pr ^ 2 * a ^ (9 / 2 : ℝ))
          = (3 * M * pr ^ 2) * a ^ (9 / 2 : ℝ) := by ring
        _ < a ^ (7 / 2 : ℝ) * a ^ (9 / 2 : ℝ) := mul_lt_mul_of_pos_right hp_2_strict (by positivity)
        _ = a ^ 8 := ha_72_92
    calc M * (pr * a ^ (9 / 2 : ℝ))
        = (3 * M * (pr ^ 2 * a ^ (9 / 2 : ℝ))) / (3 * pr) := by field_simp
      _ < a ^ 8 / (3 * pr) := div_lt_div_of_pos_right hmul (by positivity)
      _ = (1 / 3 : ℝ) * (a ^ 8 / pr) := by ring
  linarith

/-- Energy upper bound `prodDiffEnergy A B C D ≤ C * (#A ^ 8 / p)` in the `|A| ≥ c₀ * p ^ (5 / 8)`
range. -/
theorem prodDiffEnergy_le_of_five_eighths {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A B C' D : Finset (ZMod p)),
        IsAffineDilate A B → IsAffineDilate A C' → IsAffineDilate A D →
        c₀ * (p : ℝ) ^ (5 / 8 : ℝ) ≤ (#A : ℝ) →
        (prodDiffEnergy A B C' D : ℝ) ≤ C * ((#A : ℝ) ^ 8 / (p : ℝ)) := by
  obtain ⟨Css, hCss_pos, hBnd⟩ := prodDiffEnergy_sub_card_pow_eight_div_bounds
  let C₁ : ℝ := 1 + 6 * c₀ ^ (-2 : ℝ) + Css * (c₀ ^ (-8 / 3 : ℝ) + c₀ ^ (-7 / 2 : ℝ))
  refine ⟨C₁, by positivity, fun p hp A B C' D hB hC hD hA ↦ ?_⟩
  let a : ℝ := (#A : ℝ)
  let pr : ℝ := (p : ℝ)
  have hp_pos : 0 < pr := Nat.cast_pos.mpr hp.out.pos
  have ha_pos : 0 < a := (by positivity : 0 < c₀ * pr ^ (5 / 8 : ℝ)).trans_le hA
  have hp1 : 1 ≤ pr := by change (1 : ℝ) ≤ (p : ℝ); exact_mod_cast hp.out.one_lt.le
  obtain ⟨_, hup⟩ := hBnd p A B C' D hB hC hD
  have hsq : pr ≤ c₀ ^ (-2 : ℝ) * a ^ 2 := by
    have h1 : c₀ * pr ^ (1 / 2 : ℝ) ≤ a :=
      (mul_le_mul_of_nonneg_left (rpow_mono_mul_factor hp1 (by norm_num)) hc₀.le).trans hA
    have hpow := pow_le_pow_left₀ (by positivity) h1 2
    have hpr_sq : (pr ^ (1 / 2 : ℝ)) ^ 2 = pr := by
      rw [← Real.rpow_natCast (pr ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hp_pos.le]
      norm_num
    rw [mul_pow, hpr_sq] at hpow
    have hinv : c₀ ^ (-2 : ℝ) * c₀ ^ 2 = 1 := by
      rw [← Real.rpow_natCast c₀ 2, ← Real.rpow_add hc₀]
      norm_num
    calc pr = (c₀ ^ (-2 : ℝ) * c₀ ^ 2) * pr := by rw [hinv, one_mul]
      _ = c₀ ^ (-2 : ℝ) * (c₀ ^ 2 * pr) := by ring
      _ ≤ c₀ ^ (-2 : ℝ) * a ^ 2 := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hterm1 : 6 * a ^ 6 ≤ 6 * c₀ ^ (-2 : ℝ) * (a ^ 8 / pr) := by
    rw [← mul_div_assoc, le_div_iff₀ hp_pos]
    calc 6 * a ^ 6 * pr = 6 * pr * a ^ 6 := by ring
      _ ≤ 6 * (c₀ ^ (-2 : ℝ) * a ^ 2) * a ^ 6 := by gcongr
      _ = 6 * c₀ ^ (-2 : ℝ) * a ^ 8 := by ring
  have hpr53_le : pr ^ (5 / 3 : ℝ) ≤ c₀ ^ (-8 / 3 : ℝ) * a ^ (8 / 3 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hA (by norm_num : (0 : ℝ) ≤ 8 / 3)
    have hl : (c₀ * pr ^ (5 / 8 : ℝ)) ^ (8 / 3 : ℝ) = c₀ ^ (8 / 3 : ℝ) * pr ^ (5 / 3 : ℝ) := by
      rw [Real.mul_rpow hc₀.le (by positivity), ← Real.rpow_mul hp_pos.le]
      norm_num
    rw [hl] at hpow
    have hinv : c₀ ^ (-8 / 3 : ℝ) * c₀ ^ (8 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc₀]
      norm_num
    calc pr ^ (5 / 3 : ℝ) = (c₀ ^ (-8 / 3 : ℝ) * c₀ ^ (8 / 3 : ℝ)) * pr ^ (5 / 3 : ℝ) := by
          rw [hinv, one_mul]
      _ = c₀ ^ (-8 / 3 : ℝ) * (c₀ ^ (8 / 3 : ℝ) * pr ^ (5 / 3 : ℝ)) := by ring
      _ ≤ c₀ ^ (-8 / 3 : ℝ) * a ^ (8 / 3 : ℝ) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hterm2 : pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) ≤ c₀ ^ (-8 / 3 : ℝ) * (a ^ 8 / pr) := by
    have hp_53_23 : pr ^ (2 / 3 : ℝ) * pr = pr ^ (5 / 3 : ℝ) := by
      nth_rw 2 [← Real.rpow_one pr]
      rw [← Real.rpow_add hp_pos]
      norm_num
    have ha_83_163 : a ^ (8 / 3 : ℝ) * a ^ (16 / 3 : ℝ) = a ^ 8 := by
      rw [← Real.rpow_add ha_pos, ← Real.rpow_natCast a 8]
      norm_num
    rw [← mul_div_assoc, le_div_iff₀ hp_pos]
    calc (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) * pr
        = (pr ^ (2 / 3 : ℝ) * pr) * a ^ (16 / 3 : ℝ) := by ring
      _ = pr ^ (5 / 3 : ℝ) * a ^ (16 / 3 : ℝ) := by rw [hp_53_23]
      _ ≤ (c₀ ^ (-8 / 3 : ℝ) * a ^ (8 / 3 : ℝ)) * a ^ (16 / 3 : ℝ) := by gcongr
      _ = c₀ ^ (-8 / 3 : ℝ) * (a ^ (8 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) := by ring
      _ = c₀ ^ (-8 / 3 : ℝ) * a ^ 8 := by rw [ha_83_163]
  have hpr2_le : pr ^ 2 ≤ c₀ ^ (-7 / 2 : ℝ) * a ^ (7 / 2 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hA (by norm_num : (0 : ℝ) ≤ 7 / 2)
    have hl : (c₀ * pr ^ (5 / 8 : ℝ)) ^ (7 / 2 : ℝ) = c₀ ^ (7 / 2 : ℝ) * pr ^ (35 / 16 : ℝ) := by
      rw [Real.mul_rpow hc₀.le (by positivity), ← Real.rpow_mul hp_pos.le]
      norm_num
    rw [hl] at hpow
    have hinv : c₀ ^ (-7 / 2 : ℝ) * c₀ ^ (7 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hc₀]
      norm_num
    have hp2_3516 : pr ^ 2 ≤ pr ^ (35 / 16 : ℝ) := by
      rw [← Real.rpow_natCast pr 2]
      exact rpow_mono_mul_factor hp1 (by norm_num)
    calc pr ^ 2 ≤ pr ^ (35 / 16 : ℝ) := hp2_3516
      _ = (c₀ ^ (-7 / 2 : ℝ) * c₀ ^ (7 / 2 : ℝ)) * pr ^ (35 / 16 : ℝ) := by rw [hinv, one_mul]
      _ = c₀ ^ (-7 / 2 : ℝ) * (c₀ ^ (7 / 2 : ℝ) * pr ^ (35 / 16 : ℝ)) := by ring
      _ ≤ c₀ ^ (-7 / 2 : ℝ) * a ^ (7 / 2 : ℝ) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hterm3 : pr * a ^ (9 / 2 : ℝ) ≤ c₀ ^ (-7 / 2 : ℝ) * (a ^ 8 / pr) := by
    have ha_72_92 : a ^ (7 / 2 : ℝ) * a ^ (9 / 2 : ℝ) = a ^ 8 := by
      rw [← Real.rpow_add ha_pos, ← Real.rpow_natCast a 8]
      norm_num
    rw [← mul_div_assoc, le_div_iff₀ hp_pos]
    calc (pr * a ^ (9 / 2 : ℝ)) * pr = pr ^ 2 * a ^ (9 / 2 : ℝ) := by ring
      _ ≤ (c₀ ^ (-7 / 2 : ℝ) * a ^ (7 / 2 : ℝ)) * a ^ (9 / 2 : ℝ) := by gcongr
      _ = c₀ ^ (-7 / 2 : ℝ) * (a ^ (7 / 2 : ℝ) * a ^ (9 / 2 : ℝ)) := by ring
      _ = c₀ ^ (-7 / 2 : ℝ) * a ^ 8 := by rw [ha_72_92]
  calc (prodDiffEnergy A B C' D : ℝ)
      ≤ a ^ 8 / pr + 6 * a ^ 6 + Css * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) +
          pr * a ^ (9 / 2 : ℝ)) := hup
    _ ≤ a ^ 8 / pr + 6 * c₀ ^ (-2 : ℝ) * (a ^ 8 / pr) +
          Css * (c₀ ^ (-8 / 3 : ℝ) * (a ^ 8 / pr) + c₀ ^ (-7 / 2 : ℝ) * (a ^ 8 / pr)) := by
        gcongr
    _ = C₁ * (a ^ 8 / pr) := by dsimp only [C₁]; ring

/-- Main growth bound for product-difference sets: there exists an absolute constant `C > 0`
such that for every prime `p`, finite subset `A : Finset (ZMod p)`, and affine dilates
`B, C, D` of `A` satisfying `C * p ^ (5 / 8) < #A`, the product-difference energy is strictly
bounded by `2 * #A ^ 8 / p` and `#((A - B) * (C - D)) > p / 2`. -/
theorem card_prodDiff_gt_half_of_five_eighths :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A B C' D : Finset (ZMod p)),
        IsAffineDilate A B → IsAffineDilate A C' → IsAffineDilate A D →
        C * (p : ℝ) ^ (5 / 8 : ℝ) < (#A : ℝ) →
        (prodDiffEnergy A B C' D : ℝ) < 2 * ((#A : ℝ) ^ 8 / (p : ℝ)) ∧
          (p : ℝ) / 2 < (#((A - B) * (C' - D)) : ℝ) := by
  obtain ⟨Css, hCss_pos, hBnd⟩ := prodDiffEnergy_sub_card_pow_eight_div_bounds
  let C₀ : ℝ := max 5 (max (3 * Css) (1 + 3 * Css))
  have hC₀_ge5 : 5 ≤ C₀ := le_max_left _ _
  have hC₀_ge3M : 3 * Css ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₀_ge1 : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 5).trans hC₀_ge5
  have hC₀_pos : 0 < C₀ := by positivity
  have hC18 : 18 ≤ C₀ ^ 2 := by nlinarith [hC₀_ge5]
  have hC53 : 3 * Css ≤ C₀ ^ (8 / 3 : ℝ) := by
    have hpow1 : C₀ ^ (1 : ℝ) ≤ C₀ ^ (8 / 3 : ℝ) := rpow_mono_mul_factor hC₀_ge1 (by norm_num)
    rw [Real.rpow_one] at hpow1
    exact hC₀_ge3M.trans hpow1
  have hC2 : 3 * Css ≤ C₀ ^ (7 / 2 : ℝ) := by
    have hpow1 : C₀ ^ (1 : ℝ) ≤ C₀ ^ (7 / 2 : ℝ) := rpow_mono_mul_factor hC₀_ge1 (by norm_num)
    rw [Real.rpow_one] at hpow1
    exact hC₀_ge3M.trans hpow1
  refine ⟨C₀, hC₀_pos, fun p hp A B C' D hB hC hD hA ↦ ?_⟩
  obtain ⟨_, hup⟩ := hBnd p A B C' D hB hC hD
  have herr := energy_error_terms_lt_of_five_eighths hC₀_pos hA hCss_pos hC18 hC53 hC2
  have h_strict : (prodDiffEnergy A B C' D : ℝ) < 2 * ((#A : ℝ) ^ 8 / (p : ℝ)) := by
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have ha_pos : (0 : ℝ) < (#A : ℝ) := (by positivity : 0 < C₀ * (p : ℝ) ^ (5 / 8 : ℝ)).trans hA
  have hcs : (#A : ℝ) ^ 8 ≤ (#((A - B) * (C' - D)) : ℝ) * (prodDiffEnergy A B C' D : ℝ) := by
    have hnat : #A ^ 8 ≤ #((A - B) * (C' - D)) * prodDiffEnergy A B C' D := by
      have h0 := sq_card_mul_le_card_prod_sub_mul_prodDiffEnergy A B C' D
      rw [hB.card_eq, hC.card_eq, hD.card_eq] at h0
      calc #A ^ 8 = (#A * #A * #A * #A) ^ 2 := by ring
        _ ≤ #((A - B) * (C' - D)) * prodDiffEnergy A B C' D := h0
    exact_mod_cast hnat
  refine ⟨h_strict, ?_⟩
  by_contra hnot
  have hle : (#((A - B) * (C' - D)) : ℝ) ≤ (p : ℝ) / 2 := le_of_not_gt hnot
  have hp2_pos : (0 : ℝ) < (p : ℝ) / 2 := by positivity
  have hprod_nn : (0 : ℝ) ≤ (prodDiffEnergy A B C' D : ℝ) := Nat.cast_nonneg _
  have hcontra : (#A : ℝ) ^ 8 < (#A : ℝ) ^ 8 := by
    calc (#A : ℝ) ^ 8 ≤ (#((A - B) * (C' - D)) : ℝ) * (prodDiffEnergy A B C' D : ℝ) := hcs
      _ ≤ ((p : ℝ) / 2) * (prodDiffEnergy A B C' D : ℝ) :=
          mul_le_mul_of_nonneg_right hle hprod_nn
      _ < ((p : ℝ) / 2) * (2 * ((#A : ℝ) ^ 8 / (p : ℝ))) := mul_lt_mul_of_pos_left h_strict hp2_pos
      _ = (#A : ℝ) ^ 8 := by field_simp
  exact lt_irrefl _ hcontra

/-- Specializes `card_prodDiff_gt_half_of_five_eighths` to `(A - A) * (A - A)`. -/
theorem card_prod_sub_sub_gt_half :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        C * (p : ℝ) ^ (5 / 8 : ℝ) < (#A : ℝ) → (p : ℝ) / 2 < (#((A - A) * (A - A)) : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := card_prodDiff_gt_half_of_five_eighths
  exact ⟨C, hC, fun p _ A hA ↦
    (hmain p A A A A (isAffineDilate_self A) (isAffineDilate_self A) (isAffineDilate_self A) hA).2⟩

/-- Specializes `card_prodDiff_gt_half_of_five_eighths` to `(A - A) * (A + A)`. -/
theorem card_prod_sub_add_gt_half :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        C * (p : ℝ) ^ (5 / 8 : ℝ) < (#A : ℝ) → (p : ℝ) / 2 < (#((A - A) * (A + A)) : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := card_prodDiff_gt_half_of_five_eighths
  refine ⟨C, hC, fun p _ A hA ↦ ?_⟩
  have h := (hmain p A A A (-A)
    (isAffineDilate_self A) (isAffineDilate_self A) (isAffineDilate_neg A) hA).2
  rwa [sub_neg_eq_add A A] at h

/-- Specializes `card_prodDiff_gt_half_of_five_eighths` to `(A + A) * (A - A)`. -/
theorem card_prod_add_sub_gt_half :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        C * (p : ℝ) ^ (5 / 8 : ℝ) < (#A : ℝ) → (p : ℝ) / 2 < (#((A + A) * (A - A)) : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := card_prodDiff_gt_half_of_five_eighths
  refine ⟨C, hC, fun p _ A hA ↦ ?_⟩
  have h := (hmain p A (-A) A A
    (isAffineDilate_neg A) (isAffineDilate_self A) (isAffineDilate_self A) hA).2
  rwa [sub_neg_eq_add A A] at h

/-- Specializes `card_prodDiff_gt_half_of_five_eighths` to `(A + A) * (A + A)`. -/
theorem card_prod_add_add_gt_half :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        C * (p : ℝ) ^ (5 / 8 : ℝ) < (#A : ℝ) → (p : ℝ) / 2 < (#((A + A) * (A + A)) : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := card_prodDiff_gt_half_of_five_eighths
  refine ⟨C, hC, fun p _ A hA ↦ ?_⟩
  have h := (hmain p A (-A) A (-A)
    (isAffineDilate_neg A) (isAffineDilate_self A) (isAffineDilate_neg A) hA).2
  rwa [sub_neg_eq_add A A] at h

/-- Abstract theorem: there exists an absolute constant `C > 0` such that for every prime `p`
and every `A : Finset (ZMod p)` satisfying `C * p ^ (5 / 8) < #A`, each of the four sets
`(A - A) * (A - A)`, `(A - A) * (A + A)`, `(A + A) * (A - A)`, and `(A + A) * (A + A)` has at
least `p / 2` elements. -/
theorem card_prod_pm_ge_half_abstract :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        C * (p : ℝ) ^ (5 / 8 : ℝ) < (#A : ℝ) →
        (p : ℝ) / 2 ≤ (#((A - A) * (A - A)) : ℝ) ∧
          (p : ℝ) / 2 ≤ (#((A - A) * (A + A)) : ℝ) ∧
          (p : ℝ) / 2 ≤ (#((A + A) * (A - A)) : ℝ) ∧
          (p : ℝ) / 2 ≤ (#((A + A) * (A + A)) : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := card_prodDiff_gt_half_of_five_eighths
  refine ⟨C, hC, fun p _ A hA ↦ ?_⟩
  have h1 := (hmain p A A A A
    (isAffineDilate_self A) (isAffineDilate_self A) (isAffineDilate_self A) hA).2.le
  have h2 := (hmain p A A A (-A)
    (isAffineDilate_self A) (isAffineDilate_self A) (isAffineDilate_neg A) hA).2.le
  have h3 := (hmain p A (-A) A A
    (isAffineDilate_neg A) (isAffineDilate_self A) (isAffineDilate_self A) hA).2.le
  have h4 := (hmain p A (-A) A (-A)
    (isAffineDilate_neg A) (isAffineDilate_self A) (isAffineDilate_neg A) hA).2.le
  rw [sub_neg_eq_add A A] at h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end ProductDifferenceMain

end Papers.arxiv_1602_02142
