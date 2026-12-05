module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chance Sanford, "Infinite Series Involving
   Fibonacci Numbers Via Ap\'ery-Like Formulae", arXiv:1603.03765v1,
   https://arxiv.org/abs/1603.03765. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1603_03765.Preliminaries

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Series Identities (Theorems 1–5)

This module formalizes Theorems 1–5 and their accompanying remarks from Section 3 of Chance
Sanford's *Infinite Series Involving Fibonacci Numbers Via Apéry-Like Formulae*
(`arXiv:1603.03765v1`), together with explicit counterexamples refuting the literal printed form of
Theorem 5.

## Main declarations

* `hasSum_inv_fib_two_pow_add_three`, `tsum_inv_fib_two_pow_add_three`, `hasSum_inv_fib_two_pow`,
  `tsum_inv_fib_two_pow`: Millin's series `∑' n, 1 / F_{2^n}`.
* `hasSum_lucas_rpow_sub_one_div_fib_rpow`, `tsum_lucas_rpow_sub_one_div_fib_rpow`,
  `hasSum_lucas_two_pow_succ_sub_one_div_fib`, `tsum_lucas_two_pow_succ_sub_one_div_fib`,
  `hasSum_lucas_two_pow_succ_div_fib`, `tsum_lucas_two_pow_succ_div_fib`: positive-real power
  telescoping series and `m = a = 1` specializations.
* `hasSum_odd_pow_fib_telescope`, `tsum_odd_pow_fib_telescope`,
  `hasSum_lucas_two_mul_three_pow_sub_two_div_fib`, `tsum_lucas_two_mul_three_pow_sub_two_div_fib`,
  `hasSum_lucas_sq_three_pow_div_fib`, `tsum_lucas_sq_three_pow_div_fib`,
  `summable_inv_fib_three_pow`, `summable_lucas_two_mul_three_pow_div_fib`,
  `hasSum_inv_fib_three_pow`, `tsum_inv_fib_three_pow`, `hasSum_odd_pow_fib_telescope_of_odd`,
  `tsum_odd_pow_fib_telescope_of_odd`, `summable_inv_fib_four_mul_add_three_pow`,
  `summable_odd_alt_lucas_div_fib_four_mul_add_three_pow`, `hasSum_inv_fib_four_mul_add_three_pow`,
  `tsum_inv_fib_four_mul_add_three_pow`, `hasSum_inv_fib_seven_pow`, `tsum_inv_fib_seven_pow`:
  odd-power Fibonacci telescoping identities and reciprocal series for `F_{3^n}`,
  `F_{(4m+3)^n}`, and `F_{7^n}`.
* `hasSum_odd_pow_lucas_telescope`, `tsum_odd_pow_lucas_telescope`,
  `hasSum_lucas_two_mul_three_pow_div_lucas`, `tsum_lucas_two_mul_three_pow_div_lucas`: odd-power
  Lucas telescoping series and `m = 1` case.
* `odd_alt_lucas_two_pow_sum`, `hasSum_fib_two_pow_mul_odd_telescope`,
  `tsum_fib_two_pow_mul_odd_telescope`, `hasSum_fib_two_pow_add_three_sub_two_fib_add_two`,
  `tsum_fib_two_pow_add_three_sub_two_fib_add_two`: binary-scaled odd-multiple telescoping series.
* `not_thm5_as_written_j_eq_n`, `not_thm5_as_written_j_eq_n_add_one`: refutations at `m = 1` of
  the literal printed formula of Theorem 5 under `j = n` and `j = n + 1`.

## Source correspondence

* Section 3 (`main.tex`, Results):
  * Theorem 1 (Eqs. (11), (13)–(14)) — `hasSum_inv_fib_two_pow_add_three`,
    `tsum_inv_fib_two_pow_add_three`, `hasSum_inv_fib_two_pow`, `tsum_inv_fib_two_pow`.
  * Theorem 2 (Eq. (15)) and Remark 2 (Eq. (16)) — `hasSum_lucas_rpow_sub_one_div_fib_rpow`,
    `tsum_lucas_rpow_sub_one_div_fib_rpow`, `hasSum_lucas_two_pow_succ_sub_one_div_fib`,
    `tsum_lucas_two_pow_succ_sub_one_div_fib`, `hasSum_lucas_two_pow_succ_div_fib`,
    `tsum_lucas_two_pow_succ_div_fib`.
  * Theorem 3 (Eq. (17)) and Remark 3 (Eqs. (18)–(21)) — `hasSum_odd_pow_fib_telescope`,
    `tsum_odd_pow_fib_telescope`, `hasSum_lucas_two_mul_three_pow_sub_two_div_fib`,
    `tsum_lucas_two_mul_three_pow_sub_two_div_fib`, `hasSum_lucas_sq_three_pow_div_fib`,
    `tsum_lucas_sq_three_pow_div_fib`, `summable_inv_fib_three_pow`,
    `summable_lucas_two_mul_three_pow_div_fib`, `hasSum_inv_fib_three_pow`,
    `tsum_inv_fib_three_pow`, `hasSum_odd_pow_fib_telescope_of_odd`,
    `tsum_odd_pow_fib_telescope_of_odd`, `summable_inv_fib_four_mul_add_three_pow`,
    `summable_odd_alt_lucas_div_fib_four_mul_add_three_pow`,
    `hasSum_inv_fib_four_mul_add_three_pow`, `tsum_inv_fib_four_mul_add_three_pow`,
    `hasSum_inv_fib_seven_pow`, `tsum_inv_fib_seven_pow`.
  * Theorem 4 (Eq. (22)) and Remark 4 (Eq. (23)) —
    `hasSum_odd_pow_lucas_telescope`, `tsum_odd_pow_lucas_telescope`,
    `hasSum_lucas_two_mul_three_pow_div_lucas`, `tsum_lucas_two_mul_three_pow_div_lucas`.
  * Theorem 5 (Eqs. (24)–(25), repaired) and Remark 5 (Eq. (26)) —
    `odd_alt_lucas_two_pow_sum`, `hasSum_fib_two_pow_mul_odd_telescope`,
    `tsum_fib_two_pow_mul_odd_telescope`, `hasSum_fib_two_pow_add_three_sub_two_fib_add_two`,
    `tsum_fib_two_pow_add_three_sub_two_fib_add_two`.

## Formalization Notes

* Theorem 5, Eq. (24) (`main.tex`, line 476): the printed formula omits `- 1` inside the bracketed
  Lucas sum and writes `L_{(m-k) 2^{j+1}}` with an unbound index `j` (whereas the proof at line
  522 arrives at `- 1` and `L_{2(m-k) 2^{n+1}}`). Under both `j = n` and `j = n + 1`, the printed
  identity fails at `m = 1`. The repaired theorem is proved in
  `hasSum_fib_two_pow_mul_odd_telescope`, and both readings are refuted in
  `not_thm5_as_written_j_eq_n` and `not_thm5_as_written_j_eq_n_add_one`. See `README.md`
  (`## Formalization Notes`) for full details.
-/

public section

namespace Papers.arxiv_1603_03765

/-! ### Shared growth helpers -/

private lemma tendsto_pow_atTop_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    Filter.Tendsto (fun n : ℕ ↦ p ^ n) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono
    (fun n ↦ Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp n)) Filter.tendsto_id

private lemma lucas_three_eq : Nat.lucas 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 by decide, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]

private lemma lucas_four_eq : Nat.lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 by decide, Nat.lucas_add_two, Nat.lucas_two, lucas_three_eq]

/-! ### Theorem 1: Millin's series -/

private lemma sum_range_two_pow_succ (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), 2 ^ (j + 1) = 2 ^ (n + 2) - 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : 2 ≤ 2 ^ (n + 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n + 2)
    rw [show 2 ^ (n + 1 + 1) = 2 ^ (n + 2) by ring,
      show 2 ^ (n + 1 + 2) = 2 ^ (n + 2) + 2 ^ (n + 2) by ring]
    omega

/-- Tail of Millin's series starting at `2 ^ 3`:
`HasSum (fun n ↦ 1 / F_{2^(n+3)}) (1 / (φ ^ 2 + φ ^ 6))`. -/
theorem hasSum_inv_fib_two_pow_add_three :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib (2 ^ (n + 3)) : ℝ))
      (1 / (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 6)) := by
  let f : ℕ → ℝ := fun j ↦ 1 + Real.goldenRatio ^ (2 ^ (j + 2))
  let B : ℕ → ℝ := fun n ↦ 1 / ∏ j ∈ Finset.range (n + 1), f j
  have hf_gt_two : ∀ j : ℕ, 2 < f j := fun j ↦ by
    have hpow : 1 < Real.goldenRatio ^ (2 ^ (j + 2)) :=
      one_lt_pow₀ Real.one_lt_goldenRatio (by positivity)
    dsimp [f]; linarith
  have hf_pos : ∀ j : ℕ, 0 < f j := fun j ↦ lt_trans (by norm_num) (hf_gt_two j)
  have hP_pos : ∀ n : ℕ, 0 < ∏ j ∈ Finset.range (n + 1), f j := fun n ↦
    Finset.prod_pos fun j _ ↦ hf_pos j
  have hP_succ :
      ∀ n : ℕ, ∏ j ∈ Finset.range (n + 2), f j = (∏ j ∈ Finset.range (n + 1), f j) * f (n + 1) :=
    fun n ↦ Finset.prod_range_succ f (n + 1)
  have hanti : ∀ n : ℕ, B (n + 1) ≤ B n := fun n ↦ by
    dsimp [B]; refine one_div_le_one_div_of_le (hP_pos n) ?_
    rw [hP_succ n]
    exact le_mul_of_one_le_right (hP_pos n).le (le_of_lt (lt_trans one_lt_two (hf_gt_two (n + 1))))
  have hB_le : ∀ n : ℕ, B n ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    have hprod_ge : ∀ k : ℕ, (2 : ℝ) ^ k ≤ ∏ j ∈ Finset.range k, f j := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, pow_succ]
        exact mul_le_mul ih (hf_gt_two k).le (by positivity) (by positivity)
    simpa [B, one_div_pow] using
      one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 ^ (n + 1)) (hprod_ge (n + 1))
  have htend : Filter.Tendsto B Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1))
      (fun n ↦ one_div_nonneg.mpr (hP_pos n).le) hB_le
  have hdiff :
      ∀ n : ℕ, B n - B (n + 1) = Real.goldenRatio ^ 2 / (Nat.fib (2 ^ (n + 3)) : ℝ) := fun n ↦ by
    have hfactor :
        ∀ j : ℕ,
          f j = (Nat.lucas (2 ^ (j + 1)) : ℝ) * Real.goldenRatio ^ (2 ^ (j + 1)) := fun j ↦ by
      have heven : Even (2 ^ (j + 1)) := even_two.pow_of_ne_zero (Nat.succ_ne_zero j)
      dsimp [f]
      rw [show 2 ^ (j + 2) = 2 * 2 ^ (j + 1) by ring, one_add_goldenRatio_two_mul_pow_even heven]
    have hprod_lucas :
        ∏ j ∈ Finset.range (n + 2), (Nat.lucas (2 ^ (j + 1)) : ℝ) =
          (Nat.fib (2 ^ (n + 3)) : ℝ) := by
      have hfib := fib_two_pow_mul 2 (n + 2)
      rw [Nat.fib_two, one_mul, show 2 ^ (n + 2) * 2 = 2 ^ (n + 3) by ring] at hfib
      exact_mod_cast (show ∏ j ∈ Finset.range (n + 2), Nat.lucas (2 ^ (j + 1)) =
          Nat.fib (2 ^ (n + 3)) by
        rw [hfib]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [show 2 ^ j * 2 = 2 ^ (j + 1) by ring])
    have hprod_eq :
        ∏ j ∈ Finset.range (n + 2), f j =
          (Nat.fib (2 ^ (n + 3)) : ℝ) * Real.goldenRatio ^ (2 ^ (n + 3) - 2) := by
      rw [Finset.prod_congr rfl fun j _ ↦ hfactor j, Finset.prod_mul_distrib, hprod_lucas,
        Finset.prod_pow_eq_pow_sum, sum_range_two_pow_succ (n + 1)]
    have hpow_ge : 2 ≤ 2 ^ (n + 3) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n + 3)
    have hphi_split :
        Real.goldenRatio ^ (2 ^ (n + 3)) =
          Real.goldenRatio ^ 2 * Real.goldenRatio ^ (2 ^ (n + 3) - 2) := by
      rw [← pow_add, Nat.add_sub_cancel' hpow_ge]
    have hPn : (∏ j ∈ Finset.range (n + 1), f j) ≠ 0 := (hP_pos n).ne'
    have hfn : f (n + 1) ≠ 0 := (hf_pos (n + 1)).ne'
    have hfib_ne : (Nat.fib (2 ^ (n + 3)) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.fib_pos.mpr (by positivity)).ne'
    have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
    have hphi_ne : Real.goldenRatio ^ (2 ^ (n + 3) - 2) ≠ 0 := by positivity
    calc B n - B (n + 1)
        = (f (n + 1) - 1) / (∏ j ∈ Finset.range (n + 2), f j) := by
          dsimp [B]; rw [hP_succ n]; field_simp
      _ = Real.goldenRatio ^ (2 ^ (n + 3)) /
            ((Nat.fib (2 ^ (n + 3)) : ℝ) * Real.goldenRatio ^ (2 ^ (n + 3) - 2)) := by
          rw [hprod_eq]; dsimp [f]; ring
      _ = Real.goldenRatio ^ 2 / (Nat.fib (2 ^ (n + 3)) : ℝ) := by
          rw [hphi_split]; field_simp [hfib_ne, hphi_ne]
  have htel := hasSum_sub_succ_of_antitone hanti htend
  simp_rw [hdiff] at htel
  have hB0 : B 0 = 1 / (1 + Real.goldenRatio ^ 4) := by simp [B, f]
  rw [hB0, sub_zero] at htel
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hphi2_ne : Real.goldenRatio ^ 2 ≠ 0 := by positivity
  convert htel.mul_left ((Real.goldenRatio ^ 2)⁻¹) using 1
  · ext n; field_simp [hphi2_ne]
  · field_simp [hphi2_ne]

/-- Tail evaluation of Millin's series starting at `2 ^ 3`:
`∑' n, 1 / F_{2^(n+3)} = 1 / (φ ^ 2 + φ ^ 6)`. -/
theorem tsum_inv_fib_two_pow_add_three :
    ∑' n : ℕ, (1 : ℝ) / (Nat.fib (2 ^ (n + 3)) : ℝ) =
      1 / (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 6) :=
  hasSum_inv_fib_two_pow_add_three.tsum_eq

/-- **Millin's series** (`HasSum` form): `HasSum (fun n ↦ 1 / F_{2^n}) ((7 - √5) / 2)`. -/
theorem hasSum_inv_fib_two_pow :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib (2 ^ n) : ℝ)) ((7 - Real.sqrt 5) / 2) := by
  have hphi2 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hphi4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
    calc Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 := by ring
      _ = (Real.goldenRatio + 1) ^ 2 := by rw [hphi2]
      _ = Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1 := by ring
      _ = 3 * Real.goldenRatio + 2 := by rw [hphi2]; ring
  have hphi6 : Real.goldenRatio ^ 6 = 8 * Real.goldenRatio + 5 := by
    calc Real.goldenRatio ^ 6 = Real.goldenRatio ^ 4 * Real.goldenRatio ^ 2 := by ring
      _ = (3 * Real.goldenRatio + 2) * (Real.goldenRatio + 1) := by rw [hphi4, hphi2]
      _ = 3 * Real.goldenRatio ^ 2 + 5 * Real.goldenRatio + 2 := by ring
      _ = 8 * Real.goldenRatio + 5 := by rw [hphi2]; ring
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hden_pos : 0 < Real.goldenRatio ^ 2 + Real.goldenRatio ^ 6 := by positivity
  have hprod :
      (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 6) * (5 - 3 * Real.goldenRatio) = 3 := by
    calc (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 6) * (5 - 3 * Real.goldenRatio)
        = (9 * Real.goldenRatio + 6) * (5 - 3 * Real.goldenRatio) := by rw [hphi2, hphi6]; ring
      _ = 27 * Real.goldenRatio - 27 * Real.goldenRatio ^ 2 + 30 := by ring
      _ = 3 := by rw [hphi2]; ring
  have hinv_eq :
      1 / (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 6) = (5 - 3 * Real.goldenRatio) / 3 := by
    rw [div_eq_div_iff hden_pos.ne' (by norm_num)]; linarith
  have hsum_eq :
      1 / (Real.goldenRatio ^ 2 + Real.goldenRatio ^ 6) +
          ∑ i ∈ Finset.range 3, (1 : ℝ) / (Nat.fib (2 ^ i) : ℝ) =
        (7 - Real.sqrt 5) / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      (by decide : Nat.fib (2 ^ 0) = 1), (by decide : Nat.fib (2 ^ 1) = 1),
      (by decide : Nat.fib (2 ^ 2) = 3), hinv_eq, Real.goldenRatio]
    norm_num; ring
  rw [← hsum_eq]
  exact (hasSum_nat_add_iff 3).mp hasSum_inv_fib_two_pow_add_three

/-- **Millin's series**: `∑' n, 1 / F_{2^n} = (7 - √5) / 2`. -/
theorem tsum_inv_fib_two_pow :
    ∑' n : ℕ, (1 : ℝ) / (Nat.fib (2 ^ n) : ℝ) = (7 - Real.sqrt 5) / 2 :=
  hasSum_inv_fib_two_pow.tsum_eq

/-! ### Theorem 2: Binary power series with positive real exponent -/

/-- General binary-index telescoping series with positive real exponent `a > 0` (`HasSum` form). -/
theorem hasSum_lucas_rpow_sub_one_div_fib_rpow {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    HasSum
      (fun n : ℕ ↦
        ((Nat.lucas (2 ^ (n + 1) * m) : ℝ) ^ a - 1) /
          (Nat.fib (2 ^ (n + 2) * m) : ℝ) ^ a)
      (1 / ((Nat.fib m : ℝ) ^ a * (Nat.lucas m : ℝ) ^ a)) := by
  let B : ℕ → ℝ := fun n ↦ 1 / (Nat.fib (2 ^ (n + 1) * m) : ℝ) ^ a
  have hfib_pos : ∀ n : ℕ, 0 < (Nat.fib (2 ^ (n + 1) * m) : ℝ) := fun n ↦ by
    exact_mod_cast Nat.fib_pos.mpr (Nat.mul_pos (by positivity) hm)
  have hanti : ∀ n : ℕ, B (n + 1) ≤ B n := fun n ↦ by
    dsimp [B]
    refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos (hfib_pos n) a) ?_
    refine Real.rpow_le_rpow (hfib_pos n).le ?_ ha.le
    exact_mod_cast
      Nat.fib_mono (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) (by omega)))
  have htend_idx : Filter.Tendsto (fun n : ℕ ↦ 2 ^ (n + 1) * m) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n ↦ ?_) Filter.tendsto_id
    exact ((Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))).trans (Nat.le_mul_of_pos_right _ hm)
  have htend : Filter.Tendsto B Filter.atTop (nhds 0) := by
    simp only [B, one_div]
    exact (tendsto_inv_fib_rpow_atTop_zero ha).comp htend_idx
  have hdiff :
      ∀ n : ℕ,
        B n - B (n + 1) =
          ((Nat.lucas (2 ^ (n + 1) * m) : ℝ) ^ a - 1) /
            (Nat.fib (2 ^ (n + 2) * m) : ℝ) ^ a := fun n ↦ by
    have hdouble :
        Nat.fib (2 ^ (n + 2) * m) =
          Nat.fib (2 ^ (n + 1) * m) * Nat.lucas (2 ^ (n + 1) * m) := by
      rw [show 2 ^ (n + 2) * m = 2 * (2 ^ (n + 1) * m) by ring, Nat.fib_two_mul_eq_fib_mul_lucas]
    have hrpow :
        (Nat.fib (2 ^ (n + 2) * m) : ℝ) ^ a =
          (Nat.fib (2 ^ (n + 1) * m) : ℝ) ^ a * (Nat.lucas (2 ^ (n + 1) * m) : ℝ) ^ a := by
      rw [hdouble, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hfn_pos : 0 < (Nat.fib (2 ^ (n + 1) * m) : ℝ) ^ a :=
      Real.rpow_pos_of_pos (hfib_pos n) a
    have hln_pos : 0 < (Nat.lucas (2 ^ (n + 1) * m) : ℝ) ^ a :=
      Real.rpow_pos_of_pos (by exact_mod_cast Nat.lucas_pos _) a
    dsimp [B]; rw [hrpow]; field_simp [hfn_pos.ne', hln_pos.ne']
  have hB0 : B 0 = 1 / ((Nat.fib m : ℝ) ^ a * (Nat.lucas m : ℝ) ^ a) := by
    dsimp [B]
    rw [Nat.fib_two_mul_eq_fib_mul_lucas m, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have htel := hasSum_sub_succ_of_antitone hanti htend
  simp_rw [hdiff] at htel
  rwa [hB0, sub_zero] at htel

/-- General binary-index telescoping series with positive real exponent `a > 0`. -/
theorem tsum_lucas_rpow_sub_one_div_fib_rpow {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    ∑' n : ℕ,
        ((Nat.lucas (2 ^ (n + 1) * m) : ℝ) ^ a - 1) /
          (Nat.fib (2 ^ (n + 2) * m) : ℝ) ^ a =
      1 / ((Nat.fib m : ℝ) ^ a * (Nat.lucas m : ℝ) ^ a) :=
  (hasSum_lucas_rpow_sub_one_div_fib_rpow hm ha).tsum_eq

/-- Unit-exponent `m = 1` specialization (`HasSum` form):
`HasSum (fun n ↦ (L_{2^(n+1)} - 1) / F_{2^(n+2)}) 1`. -/
theorem hasSum_lucas_two_pow_succ_sub_one_div_fib :
    HasSum (fun n : ℕ ↦ ((Nat.lucas (2 ^ (n + 1)) : ℝ) - 1) / (Nat.fib (2 ^ (n + 2)) : ℝ)) 1 := by
  simpa using hasSum_lucas_rpow_sub_one_div_fib_rpow (m := 1) le_rfl one_pos

/-- Unit-exponent `m = 1` specialization:
`∑' n, (L_{2^(n+1)} - 1) / F_{2^(n+2)} = 1`. -/
theorem tsum_lucas_two_pow_succ_sub_one_div_fib :
    ∑' n : ℕ, ((Nat.lucas (2 ^ (n + 1)) : ℝ) - 1) / (Nat.fib (2 ^ (n + 2)) : ℝ) = 1 :=
  hasSum_lucas_two_pow_succ_sub_one_div_fib.tsum_eq

/-- Evaluation of `L_{2^(n+1)} / F_{2^(n+2)}` via Millin's series (`HasSum` form). -/
theorem hasSum_lucas_two_pow_succ_div_fib :
    HasSum (fun n : ℕ ↦ (Nat.lucas (2 ^ (n + 1)) : ℝ) / (Nat.fib (2 ^ (n + 2)) : ℝ))
      ((5 - Real.sqrt 5) / 2) := by
  have hinv2 := hasSum_inv_fib_two_pow
  have hf1 : Nat.fib (2 ^ 0) = 1 := by decide
  have hf2 : Nat.fib (2 ^ 1) = 1 := by decide
  have heq :
      (3 - Real.sqrt 5) / 2 + ∑ i ∈ Finset.range 2, (1 : ℝ) / (Nat.fib (2 ^ i) : ℝ) =
        (7 - Real.sqrt 5) / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hf1, hf2]
    norm_num; ring
  rw [← heq] at hinv2
  have htail :
      HasSum (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib (2 ^ (n + 2)) : ℝ)) ((3 - Real.sqrt 5) / 2) :=
    (hasSum_nat_add_iff 2).mpr hinv2
  have hadd := hasSum_lucas_two_pow_succ_sub_one_div_fib.add htail
  have hterm :
      (fun n : ℕ ↦
        ((Nat.lucas (2 ^ (n + 1)) : ℝ) - 1) / (Nat.fib (2 ^ (n + 2)) : ℝ) +
          (1 : ℝ) / (Nat.fib (2 ^ (n + 2)) : ℝ)) =
        fun n : ℕ ↦ (Nat.lucas (2 ^ (n + 1)) : ℝ) / (Nat.fib (2 ^ (n + 2)) : ℝ) := by
    ext n; ring
  have hrhs : (1 : ℝ) + (3 - Real.sqrt 5) / 2 = (5 - Real.sqrt 5) / 2 := by ring
  rwa [hterm, hrhs] at hadd

/-- Evaluation of `L_{2^(n+1)} / F_{2^(n+2)}` via Millin's series. -/
theorem tsum_lucas_two_pow_succ_div_fib :
    ∑' n : ℕ, (Nat.lucas (2 ^ (n + 1)) : ℝ) / (Nat.fib (2 ^ (n + 2)) : ℝ) =
      (5 - Real.sqrt 5) / 2 :=
  hasSum_lucas_two_pow_succ_div_fib.tsum_eq

/-! ### Theorem 3: Odd-power Fibonacci telescoping series -/

/-- Odd-power Fibonacci telescoping identity (`HasSum` form) for `1 ≤ m`. -/
theorem hasSum_odd_pow_fib_telescope {m : ℕ} (hm : 1 ≤ m) :
    HasSum
      (fun n : ℕ ↦
        ((-1 : ℝ) ^ m - 1 +
            ∑ k ∈ Finset.range m,
              (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * (2 * m + 1) ^ n) : ℝ)) /
          (Nat.fib ((2 * m + 1) ^ (n + 1)) : ℝ))
      1 := by
  let B : ℕ → ℝ := fun n ↦ 1 / (Nat.fib ((2 * m + 1) ^ n) : ℝ)
  have hfib_pos : ∀ n : ℕ, 0 < (Nat.fib ((2 * m + 1) ^ n) : ℝ) := fun n ↦ by
    exact_mod_cast Nat.fib_pos.mpr (Nat.one_le_pow _ _ (by omega))
  have hanti : ∀ n : ℕ, B (n + 1) ≤ B n := fun n ↦ by
    dsimp [B]
    refine one_div_le_one_div_of_le (hfib_pos n) ?_
    exact_mod_cast Nat.fib_mono (Nat.pow_le_pow_right (by omega) (by omega))
  have htend : Filter.Tendsto B Filter.atTop (nhds 0) := by
    simp only [B, one_div]
    exact tendsto_inv_fib_atTop_zero.comp (tendsto_pow_atTop_of_two_le (p := 2 * m + 1) (by omega))
  have hdiff :
      ∀ n : ℕ,
        B n - B (n + 1) =
          ((-1 : ℝ) ^ m - 1 +
              ∑ k ∈ Finset.range m,
                (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * (2 * m + 1) ^ n) : ℝ)) /
            (Nat.fib ((2 * m + 1) ^ (n + 1)) : ℝ) := fun n ↦ by
    have hodd : Odd ((2 * m + 1) ^ n) := Odd.pow ⟨m, rfl⟩
    have hmul_int := fib_two_mul_add_one_mul ((2 * m + 1) ^ n) m
    have hpow_neg : ∀ j : ℕ, (-1 : ℤ) ^ (j * (2 * m + 1) ^ n) = (-1 : ℤ) ^ j := fun j ↦ by
      rw [mul_comm, pow_mul, hodd.neg_one_pow]
    simp only [hpow_neg] at hmul_int
    rw [← pow_succ'] at hmul_int
    have hmul_real :
        (Nat.fib ((2 * m + 1) ^ (n + 1)) : ℝ) =
          (Nat.fib ((2 * m + 1) ^ n) : ℝ) *
            ((-1 : ℝ) ^ m +
              ∑ k ∈ Finset.range m,
                (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * (2 * m + 1) ^ n) : ℝ)) := by
      exact_mod_cast hmul_int
    have hfn_ne : (Nat.fib ((2 * m + 1) ^ n) : ℝ) ≠ 0 := (hfib_pos n).ne'
    have hfn1_ne : (Nat.fib ((2 * m + 1) ^ (n + 1)) : ℝ) ≠ 0 := (hfib_pos (n + 1)).ne'
    dsimp [B]
    rw [div_sub_div _ _ hfn_ne hfn1_ne, one_mul, mul_one,
      div_eq_div_iff (mul_ne_zero hfn_ne hfn1_ne) hfn1_ne, hmul_real]
    ring
  have hB0 : B 0 = 1 := by simp [B]
  have htel := hasSum_sub_succ_of_antitone hanti htend
  simp_rw [hdiff] at htel
  rwa [hB0, sub_zero] at htel

/-- Odd-power Fibonacci telescoping identity for `1 ≤ m`. -/
theorem tsum_odd_pow_fib_telescope {m : ℕ} (hm : 1 ≤ m) :
    ∑' n : ℕ,
        ((-1 : ℝ) ^ m - 1 +
            ∑ k ∈ Finset.range m,
              (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * (2 * m + 1) ^ n) : ℝ)) /
          (Nat.fib ((2 * m + 1) ^ (n + 1)) : ℝ) =
      1 :=
  (hasSum_odd_pow_fib_telescope hm).tsum_eq

/-- Base-`3` specialization of the odd-power Fibonacci telescoping series (`HasSum` form):
`HasSum (fun n ↦ (L_{2 * 3^n} - 2) / F_{3^(n+1)}) 1`. -/
theorem hasSum_lucas_two_mul_three_pow_sub_two_div_fib :
    HasSum (fun n : ℕ ↦ ((Nat.lucas (2 * 3 ^ n) : ℝ) - 2) / (Nat.fib (3 ^ (n + 1)) : ℝ)) 1 := by
  refine (hasSum_odd_pow_fib_telescope (m := 1) le_rfl).congr_fun fun n ↦ ?_
  simp only [Finset.sum_range_one, pow_zero, one_mul, pow_one, tsub_zero]
  norm_num [add_comm, sub_eq_add_neg]

/-- Base-`3` specialization of the odd-power Fibonacci telescoping series:
`∑' n, (L_{2 * 3^n} - 2) / F_{3^(n+1)} = 1`. -/
theorem tsum_lucas_two_mul_three_pow_sub_two_div_fib :
    ∑' n : ℕ, ((Nat.lucas (2 * 3 ^ n) : ℝ) - 2) / (Nat.fib (3 ^ (n + 1)) : ℝ) = 1 :=
  hasSum_lucas_two_mul_three_pow_sub_two_div_fib.tsum_eq

/-- Squared Lucas base-`3` series (`HasSum` form):
`HasSum (fun n ↦ L_{3^n} ^ 2 / F_{3^(n+1)}) 1`. -/
theorem hasSum_lucas_sq_three_pow_div_fib :
    HasSum (fun n : ℕ ↦ (Nat.lucas (3 ^ n) : ℝ) ^ 2 / (Nat.fib (3 ^ (n + 1)) : ℝ)) 1 := by
  refine hasSum_lucas_two_mul_three_pow_sub_two_div_fib.congr_fun fun n ↦ ?_
  have hodd : Odd (3 ^ n) := Odd.pow (by decide)
  have h2_int : (Nat.lucas (2 * 3 ^ n) : ℤ) = (Nat.lucas (3 ^ n) : ℤ) ^ 2 + 2 := by
    rw [Nat.lucas_two_mul_intCast, hodd.neg_one_pow]; ring
  have h2 : (Nat.lucas (2 * 3 ^ n) : ℝ) - 2 = (Nat.lucas (3 ^ n) : ℝ) ^ 2 := by
    have h2' : (Nat.lucas (2 * 3 ^ n) : ℝ) = (Nat.lucas (3 ^ n) : ℝ) ^ 2 + 2 := by
      exact_mod_cast h2_int
    linarith
  rw [h2]

/-- Squared Lucas base-`3` series:
`∑' n, L_{3^n} ^ 2 / F_{3^(n+1)} = 1`. -/
theorem tsum_lucas_sq_three_pow_div_fib :
    ∑' n : ℕ, (Nat.lucas (3 ^ n) : ℝ) ^ 2 / (Nat.fib (3 ^ (n + 1)) : ℝ) = 1 :=
  hasSum_lucas_sq_three_pow_div_fib.tsum_eq

/-- Odd-`m` specialization of the odd-power Fibonacci telescoping series (`HasSum` form). -/
theorem hasSum_odd_pow_fib_telescope_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    HasSum
      (fun n : ℕ ↦
        ((∑ k ∈ Finset.range m,
            (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * (2 * m + 1) ^ n) : ℝ)) - 2) /
          (Nat.fib ((2 * m + 1) ^ (n + 1)) : ℝ))
      1 := by
  refine (hasSum_odd_pow_fib_telescope hm).congr_fun fun n ↦ ?_
  rw [hodd.neg_one_pow]; ring

/-- Odd-`m` specialization of the odd-power Fibonacci telescoping series. -/
theorem tsum_odd_pow_fib_telescope_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    ∑' n : ℕ,
        ((∑ k ∈ Finset.range m,
            (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * (2 * m + 1) ^ n) : ℝ)) - 2) /
          (Nat.fib ((2 * m + 1) ^ (n + 1)) : ℝ) =
      1 :=
  (hasSum_odd_pow_fib_telescope_of_odd hm hodd).tsum_eq

private lemma summable_inv_fib_pow_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib (p ^ n) : ℝ)) := by
  have hle : ∀ n : ℕ, 2 * n + 1 ≤ p ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; nlinarith
  have hbound : ∀ n : ℕ, (1 : ℝ) / (Nat.fib (p ^ n) : ℝ) ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    have h2r : (2 : ℝ) ^ n ≤ (Nat.fib (p ^ n) : ℝ) := by
      exact_mod_cast (pow_two_le_fib n).trans (Nat.fib_mono (hle n))
    simpa [one_div_pow] using one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 ^ n) h2r
  exact Summable.of_nonneg_of_le (fun n ↦ by positivity) hbound summable_geometric_two

private lemma hasSum_four_mul_add_three_sub_two (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        ((∑ k ∈ Finset.range (2 * m + 1),
            (-1 : ℝ) ^ k * (Nat.lucas (2 * (2 * m + 1 - k) * (4 * m + 3) ^ n) : ℝ)) - 2) /
          (Nat.fib ((4 * m + 3) ^ (n + 1)) : ℝ))
      1 := by
  have h := hasSum_odd_pow_fib_telescope_of_odd (m := 2 * m + 1) (by omega) ⟨m, rfl⟩
  have hid : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by ring
  simpa only [hid] using h

/-- Summability of `∑' n, 1 / F_{(4m+3)^n}`. -/
theorem summable_inv_fib_four_mul_add_three_pow (m : ℕ) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib ((4 * m + 3) ^ n) : ℝ)) :=
  summable_inv_fib_pow_of_three_le (by omega)

/-- Summability of the alternating Lucas series dividing `F_{(4m+3)^(n+1)}`. -/
theorem summable_odd_alt_lucas_div_fib_four_mul_add_three_pow (m : ℕ) :
    Summable
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (2 * m + 1),
            (-1 : ℝ) ^ k * (Nat.lucas (2 * (2 * m + 1 - k) * (4 * m + 3) ^ n) : ℝ)) /
          (Nat.fib ((4 * m + 3) ^ (n + 1)) : ℝ)) := by
  have hinv_succ :
      Summable (fun n : ℕ ↦ (2 : ℝ) * ((1 : ℝ) / (Nat.fib ((4 * m + 3) ^ (n + 1)) : ℝ))) :=
    ((summable_nat_add_iff 1).mpr (summable_inv_fib_four_mul_add_three_pow m)).mul_left 2
  refine ((hasSum_four_mul_add_three_sub_two m).summable.add hinv_succ).congr fun n ↦ ?_
  ring

/-- Series representation for `∑' n, 1 / F_{(4m+3)^n}` (`HasSum` form). -/
theorem hasSum_inv_fib_four_mul_add_three_pow (m : ℕ) :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib ((4 * m + 3) ^ n) : ℝ))
      (1 / 2 *
          (∑' n : ℕ,
            (∑ k ∈ Finset.range (2 * m + 1),
                (-1 : ℝ) ^ k * (Nat.lucas (2 * (2 * m + 1 - k) * (4 * m + 3) ^ n) : ℝ)) /
              (Nat.fib ((4 * m + 3) ^ (n + 1)) : ℝ)) +
        1 / 2) := by
  have htel_tsum := (hasSum_four_mul_add_three_sub_two m).tsum_eq
  have hinv_all := summable_inv_fib_four_mul_add_three_pow m
  have hinv_succ := (summable_nat_add_iff 1).mpr hinv_all
  have hnum := summable_odd_alt_lucas_div_fib_four_mul_add_three_pow m
  have hsplit :
      (∑' n : ℕ,
          ((∑ k ∈ Finset.range (2 * m + 1),
              (-1 : ℝ) ^ k * (Nat.lucas (2 * (2 * m + 1 - k) * (4 * m + 3) ^ n) : ℝ)) - 2) /
            (Nat.fib ((4 * m + 3) ^ (n + 1)) : ℝ)) =
        (∑' n : ℕ,
            (∑ k ∈ Finset.range (2 * m + 1),
                (-1 : ℝ) ^ k * (Nat.lucas (2 * (2 * m + 1 - k) * (4 * m + 3) ^ n) : ℝ)) /
              (Nat.fib ((4 * m + 3) ^ (n + 1)) : ℝ)) -
          2 * ∑' n : ℕ, (1 : ℝ) / (Nat.fib ((4 * m + 3) ^ (n + 1)) : ℝ) := by
    rw [← tsum_mul_left, ← hnum.tsum_sub (hinv_succ.mul_left 2)]
    exact tsum_congr fun n ↦ by ring
  have htsum_all :
      ∑' n : ℕ, (1 : ℝ) / (Nat.fib ((4 * m + 3) ^ n) : ℝ) =
        1 + ∑' n : ℕ, (1 : ℝ) / (Nat.fib ((4 * m + 3) ^ (n + 1)) : ℝ) := by
    rw [hinv_all.tsum_eq_zero_add]; simp
  convert hinv_all.hasSum; linarith

/-- Series representation for `∑' n, 1 / F_{(4m+3)^n}`. -/
theorem tsum_inv_fib_four_mul_add_three_pow (m : ℕ) :
    ∑' n : ℕ, (1 : ℝ) / (Nat.fib ((4 * m + 3) ^ n) : ℝ) =
      1 / 2 *
          (∑' n : ℕ,
            (∑ k ∈ Finset.range (2 * m + 1),
                (-1 : ℝ) ^ k * (Nat.lucas (2 * (2 * m + 1 - k) * (4 * m + 3) ^ n) : ℝ)) /
              (Nat.fib ((4 * m + 3) ^ (n + 1)) : ℝ)) +
        1 / 2 :=
  (hasSum_inv_fib_four_mul_add_three_pow m).tsum_eq

/-- Summability of `∑' n, 1 / F_{3^n}`. -/
theorem summable_inv_fib_three_pow :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib (3 ^ n) : ℝ)) := by
  simpa using summable_inv_fib_four_mul_add_three_pow 0

/-- Summability of `∑' n, L_{2 * 3^n} / F_{3^(n+1)}`. -/
theorem summable_lucas_two_mul_three_pow_div_fib :
    Summable (fun n : ℕ ↦ (Nat.lucas (2 * 3 ^ n) : ℝ) / (Nat.fib (3 ^ (n + 1)) : ℝ)) := by
  simpa using summable_odd_alt_lucas_div_fib_four_mul_add_three_pow 0

/-- Series representation for `∑' n, 1 / F_{3^n}` (`HasSum` form). -/
theorem hasSum_inv_fib_three_pow :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib (3 ^ n) : ℝ))
      (1 / 2 * (∑' n : ℕ, (Nat.lucas (2 * 3 ^ n) : ℝ) / (Nat.fib (3 ^ (n + 1)) : ℝ)) + 1 / 2) := by
  simpa using hasSum_inv_fib_four_mul_add_three_pow 0

/-- Series representation for `∑' n, 1 / F_{3^n}`. -/
theorem tsum_inv_fib_three_pow :
    ∑' n : ℕ, (1 : ℝ) / (Nat.fib (3 ^ n) : ℝ) =
      1 / 2 * (∑' n : ℕ, (Nat.lucas (2 * 3 ^ n) : ℝ) / (Nat.fib (3 ^ (n + 1)) : ℝ)) + 1 / 2 :=
  hasSum_inv_fib_three_pow.tsum_eq

/-- Base-`7` series representation for `∑' n, 1 / F_{7^n}` (`HasSum` form). -/
theorem hasSum_inv_fib_seven_pow :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib (7 ^ n) : ℝ))
      (1 / 2 *
          (∑' n : ℕ,
            ((Nat.lucas (6 * 7 ^ n) : ℝ) - (Nat.lucas (4 * 7 ^ n) : ℝ) +
                (Nat.lucas (2 * 7 ^ n) : ℝ)) /
              (Nat.fib (7 ^ (n + 1)) : ℝ)) +
        1 / 2) := by
  have hsum :
      (∑' n : ℕ,
          (∑ k ∈ Finset.range 3,
              (-1 : ℝ) ^ k * (Nat.lucas (2 * (3 - k) * 7 ^ n) : ℝ)) /
            (Nat.fib (7 ^ (n + 1)) : ℝ)) =
        ∑' n : ℕ,
          ((Nat.lucas (6 * 7 ^ n) : ℝ) - (Nat.lucas (4 * 7 ^ n) : ℝ) +
              (Nat.lucas (2 * 7 ^ n) : ℝ)) /
            (Nat.fib (7 ^ (n + 1)) : ℝ) := by
    refine tsum_congr fun n ↦ ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [mul_assoc]; ring
  simpa only [show 4 * 1 + 3 = 7 by decide, show 2 * 1 + 1 = 3 by decide, hsum] using
    hasSum_inv_fib_four_mul_add_three_pow 1

/-- Base-`7` series representation for `∑' n, 1 / F_{7^n}`. -/
theorem tsum_inv_fib_seven_pow :
    ∑' n : ℕ, (1 : ℝ) / (Nat.fib (7 ^ n) : ℝ) =
      1 / 2 *
          (∑' n : ℕ,
            ((Nat.lucas (6 * 7 ^ n) : ℝ) - (Nat.lucas (4 * 7 ^ n) : ℝ) +
                (Nat.lucas (2 * 7 ^ n) : ℝ)) /
              (Nat.fib (7 ^ (n + 1)) : ℝ)) +
        1 / 2 :=
  hasSum_inv_fib_seven_pow.tsum_eq

/-! ### Theorem 4: Odd-power Lucas telescoping series -/

/-- Odd-power Lucas telescoping identity (`HasSum` form) for `1 ≤ m`. -/
theorem hasSum_odd_pow_lucas_telescope {m : ℕ} (hm : 1 ≤ m) :
    HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range m, (Nat.lucas (2 * (m - k) * (2 * m + 1) ^ n) : ℝ)) /
          (Nat.lucas ((2 * m + 1) ^ (n + 1)) : ℝ))
      1 := by
  let B : ℕ → ℝ := fun n ↦ 1 / (Nat.lucas ((2 * m + 1) ^ n) : ℝ)
  have hluc_pos : ∀ n : ℕ, 0 < (Nat.lucas ((2 * m + 1) ^ n) : ℝ) := fun n ↦ by
    exact_mod_cast Nat.lucas_pos _
  have hanti : ∀ n : ℕ, B (n + 1) ≤ B n := fun n ↦ by
    dsimp [B]; refine one_div_le_one_div_of_le (hluc_pos n) ?_
    exact_mod_cast Nat.lucas_strictMonoOn.monotoneOn
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega))
  have htend : Filter.Tendsto B Filter.atTop (nhds 0) := by
    simp only [B, one_div]
    exact tendsto_inv_lucas_atTop_zero.comp
      (tendsto_pow_atTop_of_two_le (p := 2 * m + 1) (by omega))
  have hdiff :
      ∀ n : ℕ,
        B n - B (n + 1) =
          (∑ k ∈ Finset.range m, (Nat.lucas (2 * (m - k) * (2 * m + 1) ^ n) : ℝ)) /
            (Nat.lucas ((2 * m + 1) ^ (n + 1)) : ℝ) := fun n ↦ by
    have heven : Even ((2 * m + 1) ^ n + 1) := (Odd.pow ⟨m, rfl⟩).add_one
    have hmul_int := lucas_two_mul_add_one_mul ((2 * m + 1) ^ n) m
    have hpow_one : ∀ j : ℕ, (-1 : ℤ) ^ (j * ((2 * m + 1) ^ n + 1)) = 1 := fun j ↦ by
      rw [mul_comm, pow_mul, heven.neg_one_pow, one_pow]
    simp only [hpow_one, one_mul] at hmul_int
    rw [← pow_succ'] at hmul_int
    have hmul_real :
        (Nat.lucas ((2 * m + 1) ^ (n + 1)) : ℝ) =
          (Nat.lucas ((2 * m + 1) ^ n) : ℝ) *
            (1 + ∑ k ∈ Finset.range m, (Nat.lucas (2 * (m - k) * (2 * m + 1) ^ n) : ℝ)) := by
      exact_mod_cast hmul_int
    have hln_ne : (Nat.lucas ((2 * m + 1) ^ n) : ℝ) ≠ 0 := (hluc_pos n).ne'
    have hln1_ne : (Nat.lucas ((2 * m + 1) ^ (n + 1)) : ℝ) ≠ 0 := (hluc_pos (n + 1)).ne'
    dsimp [B]
    rw [div_sub_div _ _ hln_ne hln1_ne, one_mul, mul_one,
      div_eq_div_iff (mul_ne_zero hln_ne hln1_ne) hln1_ne, hmul_real]
    ring
  have hB0 : B 0 = 1 := by simp [B]
  have htel := hasSum_sub_succ_of_antitone hanti htend
  simp_rw [hdiff] at htel
  rwa [hB0, sub_zero] at htel

/-- Odd-power Lucas telescoping identity for `1 ≤ m`. -/
theorem tsum_odd_pow_lucas_telescope {m : ℕ} (hm : 1 ≤ m) :
    ∑' n : ℕ,
        (∑ k ∈ Finset.range m, (Nat.lucas (2 * (m - k) * (2 * m + 1) ^ n) : ℝ)) /
          (Nat.lucas ((2 * m + 1) ^ (n + 1)) : ℝ) =
      1 :=
  (hasSum_odd_pow_lucas_telescope hm).tsum_eq

/-- Base-`3` specialization of the odd-power Lucas telescoping series (`HasSum` form):
`HasSum (fun n ↦ L_{2 * 3^n} / L_{3^(n+1)}) 1`. -/
theorem hasSum_lucas_two_mul_three_pow_div_lucas :
    HasSum (fun n : ℕ ↦ (Nat.lucas (2 * 3 ^ n) : ℝ) / (Nat.lucas (3 ^ (n + 1)) : ℝ)) 1 := by
  simpa using hasSum_odd_pow_lucas_telescope (m := 1) le_rfl

/-- Base-`3` specialization of the odd-power Lucas telescoping series:
`∑' n, L_{2 * 3^n} / L_{3^(n+1)} = 1`. -/
theorem tsum_lucas_two_mul_three_pow_div_lucas :
    ∑' n : ℕ, (Nat.lucas (2 * 3 ^ n) : ℝ) / (Nat.lucas (3 ^ (n + 1)) : ℝ) = 1 :=
  hasSum_lucas_two_mul_three_pow_div_lucas.tsum_eq

/-! ### Theorem 5: Binary-scaled odd-multiple series and formalization notes -/

/-- Alternating Lucas sum evaluated at `2 ^ (n + 1)`-multiples: equals `F_{2m+1}` when `n = 0`
and `L_{(2m+1) 2^n} / L_{2^n}` when `0 < n`. -/
theorem odd_alt_lucas_two_pow_sum (m n : ℕ) :
    (-1 : ℝ) ^ m +
        ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.lucas ((m - k) * 2 ^ (n + 1)) : ℝ) =
      if n = 0 then (Nat.fib (2 * m + 1) : ℝ)
      else (Nat.lucas ((2 * m + 1) * 2 ^ n) : ℝ) / (Nat.lucas (2 ^ n) : ℝ) := by
  cases n with
  | zero =>
    simp only [ite_true]
    have hmul_int := fib_two_mul_add_one_mul 1 m
    simp only [mul_one, Nat.fib_one, Nat.cast_one, one_mul] at hmul_int
    have hmul_real :
        (Nat.fib (2 * m + 1) : ℝ) =
          (-1 : ℝ) ^ m +
            ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k)) : ℝ) := by
      exact_mod_cast hmul_int
    rw [hmul_real]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [show (m - k) * 2 ^ (0 + 1) = 2 * (m - k) by ring]
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false]
    have hodd : Odd (2 ^ (n + 1) + 1) := (even_two.pow_of_ne_zero (Nat.succ_ne_zero n)).add_one
    have hmul_int := lucas_two_mul_add_one_mul (2 ^ (n + 1)) m
    have hpow_neg : ∀ j : ℕ, (-1 : ℤ) ^ (j * (2 ^ (n + 1) + 1)) = (-1 : ℤ) ^ j := fun j ↦ by
      rw [mul_comm, pow_mul, hodd.neg_one_pow]
    simp only [hpow_neg] at hmul_int
    have hcast :
        (Nat.lucas ((2 * m + 1) * 2 ^ (n + 1)) : ℝ) =
          (Nat.lucas (2 ^ (n + 1)) : ℝ) *
            ((-1 : ℝ) ^ m +
              ∑ k ∈ Finset.range m,
                (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * 2 ^ (n + 1)) : ℝ)) := by
      exact_mod_cast hmul_int
    have hsum :
        ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * 2 ^ (n + 1)) : ℝ) =
          ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.lucas ((m - k) * 2 ^ (n + 2)) : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show 2 * (m - k) * 2 ^ (n + 1) = (m - k) * 2 ^ (n + 1 + 1) by ring]
    have hden_ne : (Nat.lucas (2 ^ (n + 1)) : ℝ) ≠ 0 := by exact_mod_cast (Nat.lucas_pos _).ne'
    exact (eq_div_iff hden_ne).mpr (by rw [hcast, ← hsum]; ring)

private lemma odd_alt_lucas_two_pow_succ_sub_one (m n : ℕ) :
    (-1 : ℝ) ^ m - 1 +
        ∑ k ∈ Finset.range m,
          (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * 2 ^ (n + 1)) : ℝ) =
      (Nat.lucas ((2 * m + 1) * 2 ^ (n + 1)) : ℝ) / (Nat.lucas (2 ^ (n + 1)) : ℝ) - 1 := by
  have h := odd_alt_lucas_two_pow_sum m (n + 1)
  simp only [Nat.succ_ne_zero, ite_false] at h
  have hsum :
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * 2 ^ (n + 1)) : ℝ) =
        ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.lucas ((m - k) * 2 ^ (n + 2)) : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [show 2 * (m - k) * 2 ^ (n + 1) = (m - k) * 2 ^ (n + 1 + 1) by ring]
  linarith

/-- Binary-scaled odd-multiple Fibonacci telescoping series (`HasSum` form) for `1 ≤ m`:
`HasSum (fun n ↦ F_{2^(n+2)} * ((-1)^m - 1 + ∑_{k < m} (-1)^k L_{2(m-k) 2^(n+1)})`
`/ F_{(2m+1) 2^(n+2)}) (1 / (F_{2m+1} L_{2m+1}))`. -/
theorem hasSum_fib_two_pow_mul_odd_telescope {m : ℕ} (hm : 1 ≤ m) :
    HasSum
      (fun n : ℕ ↦
        (Nat.fib (2 ^ (n + 2)) : ℝ) *
            ((-1 : ℝ) ^ m - 1 +
              ∑ k ∈ Finset.range m,
                (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * 2 ^ (n + 1)) : ℝ)) /
          (Nat.fib ((2 * m + 1) * 2 ^ (n + 2)) : ℝ))
      (1 / ((Nat.fib (2 * m + 1) : ℝ) * (Nat.lucas (2 * m + 1) : ℝ))) := by
  let B : ℕ → ℝ := fun n ↦ (Nat.fib (2 ^ (n + 1)) : ℝ) / (Nat.fib ((2 * m + 1) * 2 ^ (n + 1)) : ℝ)
  have hfib_den_pos : ∀ n : ℕ, 0 < (Nat.fib ((2 * m + 1) * 2 ^ (n + 1)) : ℝ) := fun n ↦ by
    exact_mod_cast Nat.fib_pos.mpr (Nat.mul_pos (by omega) (by positivity))
  have hfib_num_pos : ∀ n : ℕ, 0 < (Nat.fib (2 ^ (n + 1)) : ℝ) := fun n ↦ by
    exact_mod_cast Nat.fib_pos.mpr (by positivity)
  have hdiff :
      ∀ n : ℕ,
        B n - B (n + 1) =
          (Nat.fib (2 ^ (n + 2)) : ℝ) *
              ((-1 : ℝ) ^ m - 1 +
                ∑ k ∈ Finset.range m,
                  (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * 2 ^ (n + 1)) : ℝ)) /
            (Nat.fib ((2 * m + 1) * 2 ^ (n + 2)) : ℝ) := fun n ↦ by
    have hfn :
        (Nat.fib (2 ^ (n + 2)) : ℝ) =
          (Nat.fib (2 ^ (n + 1)) : ℝ) * (Nat.lucas (2 ^ (n + 1)) : ℝ) := by
      exact_mod_cast (by
        rw [show 2 ^ (n + 2) = 2 * 2 ^ (n + 1) by ring, Nat.fib_two_mul_eq_fib_mul_lucas])
    have hfd :
        (Nat.fib ((2 * m + 1) * 2 ^ (n + 2)) : ℝ) =
          (Nat.fib ((2 * m + 1) * 2 ^ (n + 1)) : ℝ) *
            (Nat.lucas ((2 * m + 1) * 2 ^ (n + 1)) : ℝ) := by
      exact_mod_cast (by
        rw [show (2 * m + 1) * 2 ^ (n + 2) = 2 * ((2 * m + 1) * 2 ^ (n + 1)) by ring,
          Nat.fib_two_mul_eq_fib_mul_lucas])
    have hln_ne : (Nat.lucas (2 ^ (n + 1)) : ℝ) ≠ 0 := by exact_mod_cast (Nat.lucas_pos _).ne'
    have hln_m_ne : (Nat.lucas ((2 * m + 1) * 2 ^ (n + 1)) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.lucas_pos _).ne'
    have hf1_ne : (Nat.fib ((2 * m + 1) * 2 ^ (n + 1)) : ℝ) ≠ 0 := (hfib_den_pos n).ne'
    dsimp [B]; rw [odd_alt_lucas_two_pow_succ_sub_one, hfn, hfd]
    field_simp [hln_ne, hln_m_ne, hf1_ne]
  have hanti : ∀ n : ℕ, B (n + 1) ≤ B n := fun n ↦ by
    have hdiff_nonneg : 0 ≤ B n - B (n + 1) := by
      rw [hdiff n, odd_alt_lucas_two_pow_succ_sub_one]
      have hlt : 2 ^ (n + 1) < (2 * m + 1) * 2 ^ (n + 1) := by
        nlinarith [Nat.one_le_pow (n + 1) 2 (by decide)]
      have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
      have hluc_le :
          (Nat.lucas (2 ^ (n + 1)) : ℝ) ≤ (Nat.lucas ((2 * m + 1) * 2 ^ (n + 1)) : ℝ) := by
        exact_mod_cast (Nat.lucas_strictMonoOn h1 (le_trans h1 hlt.le) hlt).le
      have hluc_pos : 0 < (Nat.lucas (2 ^ (n + 1)) : ℝ) := by exact_mod_cast Nat.lucas_pos _
      exact div_nonneg (mul_nonneg (hfib_num_pos (n + 1)).le
        (sub_nonneg.mpr ((one_le_div hluc_pos).mpr hluc_le))) (hfib_den_pos (n + 1)).le
    linarith
  have hB_le : ∀ n : ℕ, B n ≤ (Nat.lucas (2 ^ (n + 2)) : ℝ)⁻¹ := fun n ↦ by
    have heven : Even (2 ^ (n + 1)) := even_two.pow_of_ne_zero (Nat.succ_ne_zero n)
    have hmul_int := fib_two_mul_add_one_mul (2 ^ (n + 1)) 1
    simp only [one_mul, zero_mul, pow_zero, Finset.sum_range_one, tsub_zero,
      heven.neg_one_pow] at hmul_int
    have hfib3 :
        Nat.fib (3 * 2 ^ (n + 1)) = Nat.fib (2 ^ (n + 1)) * (1 + Nat.lucas (2 ^ (n + 2))) := by
      have hcast : Nat.fib (3 * 2 ^ (n + 1)) =
          Nat.fib (2 ^ (n + 1)) * (1 + Nat.lucas (2 * 2 ^ (n + 1))) := by exact_mod_cast hmul_int
      simpa only [show 2 * 2 ^ (n + 1) = 2 ^ (n + 2) by ring] using hcast
    have hden_ge_r :
        (Nat.fib (2 ^ (n + 1)) : ℝ) * (Nat.lucas (2 ^ (n + 2)) : ℝ) ≤
          (Nat.fib ((2 * m + 1) * 2 ^ (n + 1)) : ℝ) := by
      exact_mod_cast (show Nat.fib (2 ^ (n + 1)) * Nat.lucas (2 ^ (n + 2)) ≤
          Nat.fib ((2 * m + 1) * 2 ^ (n + 1)) from
        (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans <|
          hfib3.symm.le.trans (Nat.fib_mono (Nat.mul_le_mul_right _ (by omega))))
    have hluc_pos : 0 < (Nat.lucas (2 ^ (n + 2)) : ℝ) := by exact_mod_cast Nat.lucas_pos _
    dsimp [B]; rw [div_le_iff₀ (hfib_den_pos n)]
    calc (Nat.fib (2 ^ (n + 1)) : ℝ)
        = (Nat.lucas (2 ^ (n + 2)) : ℝ)⁻¹ *
            ((Nat.fib (2 ^ (n + 1)) : ℝ) * (Nat.lucas (2 ^ (n + 2)) : ℝ)) := by
          field_simp [hluc_pos.ne']
      _ ≤ (Nat.lucas (2 ^ (n + 2)) : ℝ)⁻¹ * (Nat.fib ((2 * m + 1) * 2 ^ (n + 1)) : ℝ) :=
          mul_le_mul_of_nonneg_left hden_ge_r (inv_nonneg.mpr hluc_pos.le)
  have htend : Filter.Tendsto B Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_inv_lucas_atTop_zero.comp
        ((tendsto_pow_atTop_of_two_le le_rfl).comp (Filter.tendsto_add_atTop_nat 2)))
      (fun n ↦ div_nonneg (hfib_num_pos n).le (hfib_den_pos n).le) hB_le
  have hB0 : B 0 = 1 / ((Nat.fib (2 * m + 1) : ℝ) * (Nat.lucas (2 * m + 1) : ℝ)) := by
    dsimp [B]
    rw [Nat.cast_one, mul_comm (2 * m + 1) 2, Nat.fib_two_mul_eq_fib_mul_lucas, Nat.cast_mul]
  have htel := hasSum_sub_succ_of_antitone hanti htend
  simp_rw [hdiff] at htel; rwa [hB0, sub_zero] at htel

/-- Binary-scaled odd-multiple Fibonacci telescoping series for `1 ≤ m`:
`∑' n, F_{2^(n+2)} * ((-1)^m - 1 + ∑_{k < m} (-1)^k L_{2(m-k) 2^(n+1)}) / F_{(2m+1) 2^(n+2)} =`
`1 / (F_{2m+1} L_{2m+1})`. -/
theorem tsum_fib_two_pow_mul_odd_telescope {m : ℕ} (hm : 1 ≤ m) :
    ∑' n : ℕ,
        (Nat.fib (2 ^ (n + 2)) : ℝ) *
            ((-1 : ℝ) ^ m - 1 +
              ∑ k ∈ Finset.range m,
                (-1 : ℝ) ^ k * (Nat.lucas (2 * (m - k) * 2 ^ (n + 1)) : ℝ)) /
          (Nat.fib ((2 * m + 1) * 2 ^ (n + 2)) : ℝ) =
      1 / ((Nat.fib (2 * m + 1) : ℝ) * (Nat.lucas (2 * m + 1) : ℝ)) :=
  (hasSum_fib_two_pow_mul_odd_telescope hm).tsum_eq

private lemma thm5_rhs_one :
    (1 : ℝ) / ((Nat.fib (2 * 1 + 1) : ℝ) * (Nat.lucas (2 * 1 + 1) : ℝ)) = 1 / 8 := by
  have hf3 : Nat.fib 3 = 2 := by decide
  rw [show 2 * 1 + 1 = 3 by decide, hf3, lucas_three_eq]; norm_num

/-- `m = 1` specialization of the binary-scaled odd-multiple telescoping series (`HasSum` form):
`HasSum (fun n ↦ (F_{2^(n+3)} - 2 F_{2^(n+2)}) / F_{3 * 2^(n+2)}) (1 / 8)`. -/
theorem hasSum_fib_two_pow_add_three_sub_two_fib_add_two :
    HasSum
      (fun n : ℕ ↦
        ((Nat.fib (2 ^ (n + 3)) : ℝ) - 2 * (Nat.fib (2 ^ (n + 2)) : ℝ)) /
          (Nat.fib (3 * 2 ^ (n + 2)) : ℝ))
      (1 / 8) := by
  have h := hasSum_fib_two_pow_mul_odd_telescope (m := 1) le_rfl
  rw [thm5_rhs_one] at h
  refine h.congr_fun fun n ↦ ?_
  have hdouble :
      (Nat.fib (2 ^ (n + 2)) : ℝ) * (Nat.lucas (2 ^ (n + 2)) : ℝ) =
        (Nat.fib (2 ^ (n + 3)) : ℝ) := by
    exact_mod_cast (by
      rw [← Nat.fib_two_mul_eq_fib_mul_lucas, show 2 * 2 ^ (n + 2) = 2 ^ (n + 3) by ring])
  simp only [Finset.sum_range_one, pow_zero, one_mul, pow_one, tsub_zero, mul_one,
    show 2 * 2 ^ (n + 1) = 2 ^ (n + 2) by ring, show 2 * 1 + 1 = 3 by decide]
  rw [← hdouble]; ring

/-- `m = 1` specialization of the binary-scaled odd-multiple telescoping series:
`∑' n, (F_{2^(n+3)} - 2 F_{2^(n+2)}) / F_{3 * 2^(n+2)} = 1 / 8`. -/
theorem tsum_fib_two_pow_add_three_sub_two_fib_add_two :
    ∑' n : ℕ,
        ((Nat.fib (2 ^ (n + 3)) : ℝ) - 2 * (Nat.fib (2 ^ (n + 2)) : ℝ)) /
          (Nat.fib (3 * 2 ^ (n + 2)) : ℝ) =
      1 / 8 :=
  hasSum_fib_two_pow_add_three_sub_two_fib_add_two.tsum_eq

private lemma fib_two_pow_add_three_sub_two_fib_eq (n : ℕ) :
    ((Nat.fib (2 ^ (n + 3)) : ℝ) - 2 * (Nat.fib (2 ^ (n + 2)) : ℝ)) /
        (Nat.fib (3 * 2 ^ (n + 2)) : ℝ) =
      (Nat.fib (2 ^ (n + 2)) : ℝ) * ((Nat.lucas (2 ^ (n + 2)) : ℝ) - 2) /
        (Nat.fib (3 * 2 ^ (n + 2)) : ℝ) := by
  have hdouble :
      (Nat.fib (2 ^ (n + 3)) : ℝ) =
        (Nat.fib (2 ^ (n + 2)) : ℝ) * (Nat.lucas (2 ^ (n + 2)) : ℝ) := by
    exact_mod_cast (by
      rw [show 2 ^ (n + 3) = 2 * 2 ^ (n + 2) by ring, Nat.fib_two_mul_eq_fib_mul_lucas])
  rw [hdouble]; ring

/-- Counterexample at `m = 1` refuting the unshifted `L_{(m-k) 2^(n+1)}` form without `- 1`
under `j = n`. -/
theorem not_thm5_as_written_j_eq_n :
    ¬ (∀ m : ℕ, 1 ≤ m →
        ∑' n : ℕ,
            (Nat.fib (2 ^ (n + 2)) : ℝ) *
                ((-1 : ℝ) ^ m +
                  ∑ k ∈ Finset.range m,
                    (-1 : ℝ) ^ k * (Nat.lucas ((m - k) * 2 ^ (n + 1)) : ℝ)) /
              (Nat.fib ((2 * m + 1) * 2 ^ (n + 2)) : ℝ) =
          1 / ((Nat.fib (2 * m + 1) : ℝ) * (Nat.lucas (2 * m + 1) : ℝ))) := by
  intro h
  have h1 := h 1 le_rfl
  let a : ℕ → ℝ := fun n ↦
    (Nat.fib (2 ^ (n + 2)) : ℝ) * ((Nat.lucas (2 ^ (n + 1)) : ℝ) - 1) /
      (Nat.fib (3 * 2 ^ (n + 2)) : ℝ)
  let b : ℕ → ℝ := fun n ↦
    ((Nat.fib (2 ^ (n + 3)) : ℝ) - 2 * (Nat.fib (2 ^ (n + 2)) : ℝ)) /
      (Nat.fib (3 * 2 ^ (n + 2)) : ℝ)
  have ha_eq :
      ∑' n : ℕ,
          (Nat.fib (2 ^ (n + 2)) : ℝ) *
              ((-1 : ℝ) ^ 1 +
                ∑ k ∈ Finset.range 1,
                  (-1 : ℝ) ^ k * (Nat.lucas ((1 - k) * 2 ^ (n + 1)) : ℝ)) /
            (Nat.fib ((2 * 1 + 1) * 2 ^ (n + 2)) : ℝ) =
        ∑' n : ℕ, a n := tsum_congr fun n ↦ by
    simp only [a, Finset.sum_range_one, pow_zero, one_mul, pow_one, tsub_zero,
      show 2 * 1 + 1 = 3 by decide]; ring
  rw [ha_eq, thm5_rhs_one] at h1
  have hb_sum : HasSum b (1 / 8) := hasSum_fib_two_pow_add_three_sub_two_fib_add_two
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    have hluc : (1 : ℝ) ≤ (Nat.lucas (2 ^ (n + 1)) : ℝ) := by exact_mod_cast Nat.one_le_lucas _
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hluc)) (Nat.cast_nonneg _)
  have ha_le_b : ∀ n : ℕ, a n ≤ b n := fun n ↦ by
    dsimp [a, b]; rw [fib_two_pow_add_three_sub_two_fib_eq]
    have h2_le : 2 ^ (n + 1) + 2 ≤ 2 ^ (n + 2) := by
      have : 2 ≤ 2 ^ (n + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n + 1)
      rw [show 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) by ring]; omega
    have hmono := Nat.lucas_strictMonoOn.monotoneOn (Nat.succ_le_succ (Nat.zero_le _))
      (Nat.one_le_pow _ _ (by decide)) h2_le
    rw [Nat.lucas_add_two] at hmono
    have hpos := Nat.one_le_lucas (2 ^ (n + 1) + 1)
    have hluc_r : (Nat.lucas (2 ^ (n + 1)) : ℝ) - 1 ≤ (Nat.lucas (2 ^ (n + 2)) : ℝ) - 2 := by
      have : (Nat.lucas (2 ^ (n + 1)) : ℝ) + 1 ≤ (Nat.lucas (2 ^ (n + 2)) : ℝ) := by
        exact_mod_cast (by omega : Nat.lucas (2 ^ (n + 1)) + 1 ≤ Nat.lucas (2 ^ (n + 2)))
      linarith
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hluc_r (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nonneg ha_le_b hb_sum.summable
  have ha0_lt_b0 : a 0 < b 0 := by
    dsimp [a, b]
    norm_num [(by decide : Nat.fib 4 = 3), (by decide : Nat.fib 8 = 21),
      (by decide : Nat.fib 12 = 144), Nat.lucas_two]
  have hlt := ha_sum.tsum_lt_tsum ha_le_b ha0_lt_b0 hb_sum.summable
  rw [h1, hb_sum.tsum_eq] at hlt; exact lt_irrefl _ hlt

/-- Counterexample at `m = 1` refuting the unshifted `L_{(m-k) 2^(n+2)}` form without `- 1`
under `j = n + 1`. -/
theorem not_thm5_as_written_j_eq_n_add_one :
    ¬ (∀ m : ℕ, 1 ≤ m →
        ∑' n : ℕ,
            (Nat.fib (2 ^ (n + 2)) : ℝ) *
                ((-1 : ℝ) ^ m +
                  ∑ k ∈ Finset.range m,
                    (-1 : ℝ) ^ k * (Nat.lucas ((m - k) * 2 ^ (n + 2)) : ℝ)) /
              (Nat.fib ((2 * m + 1) * 2 ^ (n + 2)) : ℝ) =
          1 / ((Nat.fib (2 * m + 1) : ℝ) * (Nat.lucas (2 * m + 1) : ℝ))) := by
  intro h
  have h1 := h 1 le_rfl
  let b : ℕ → ℝ := fun n ↦
    ((Nat.fib (2 ^ (n + 3)) : ℝ) - 2 * (Nat.fib (2 ^ (n + 2)) : ℝ)) /
      (Nat.fib (3 * 2 ^ (n + 2)) : ℝ)
  let c : ℕ → ℝ := fun n ↦
    (Nat.fib (2 ^ (n + 2)) : ℝ) * ((Nat.lucas (2 ^ (n + 2)) : ℝ) - 1) /
      (Nat.fib (3 * 2 ^ (n + 2)) : ℝ)
  have hc_eq :
      ∑' n : ℕ,
          (Nat.fib (2 ^ (n + 2)) : ℝ) *
              ((-1 : ℝ) ^ 1 +
                ∑ k ∈ Finset.range 1,
                  (-1 : ℝ) ^ k * (Nat.lucas ((1 - k) * 2 ^ (n + 2)) : ℝ)) /
            (Nat.fib ((2 * 1 + 1) * 2 ^ (n + 2)) : ℝ) =
        ∑' n : ℕ, c n := tsum_congr fun n ↦ by
    simp only [c, Finset.sum_range_one, pow_zero, one_mul, pow_one, tsub_zero,
      show 2 * 1 + 1 = 3 by decide]; ring
  rw [hc_eq, thm5_rhs_one] at h1
  have hc_sum : Summable c := by
    by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at h1; norm_num at h1
  have hb_sum : HasSum b (1 / 8) := hasSum_fib_two_pow_add_three_sub_two_fib_add_two
  have hb_le_c : ∀ n : ℕ, b n ≤ c n := fun n ↦ by
    dsimp [b, c]; rw [fib_two_pow_add_three_sub_two_fib_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hb0_lt_c0 : b 0 < c 0 := by
    dsimp [b, c]
    norm_num [(by decide : Nat.fib 4 = 3), (by decide : Nat.fib 8 = 21),
      (by decide : Nat.fib 12 = 144), lucas_four_eq]
  have hlt := hb_sum.summable.tsum_lt_tsum hb_le_c hb0_lt_c0 hc_sum
  rw [hb_sum.tsum_eq, h1] at hlt; exact lt_irrefl _ hlt

end Papers.arxiv_1603_03765
