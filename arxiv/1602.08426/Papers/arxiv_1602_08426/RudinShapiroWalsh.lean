module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Makarychev, Yury Makarychev, "A
   Union of Euclidean Metric Spaces is Euclidean", arXiv:1602.08426,
   https://arxiv.org/abs/1602.08426, DOI: https://doi.org/10.19086/da.876. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Log

/-!
# Rudin--Shapiro and Walsh--Hadamard Sign Matrix Bounds

This module constructs the Rudin--Shapiro-weighted Walsh--Hadamard sign matrix `rsSign` and proves
its `±1` symmetry, `O(√n)` row/column sum bounds, and `√(2n)/2` bilinear form bound, used in
the formalization of Konstantin Makarychev and Yury Makarychev, *"A Union of Euclidean Metric
Spaces is Euclidean"* (`arXiv:1602.08426`, Discrete Analysis 2016:14), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1602_08426.rsSign`: symmetric `±1` sign entry `rsA i * rsA j * walsh i j`.
* `Papers.arxiv_1602_08426.rsSign_comm`, `Papers.arxiv_1602_08426.rsSign_pm_one`: symmetry and
  `±1` range.
* `Papers.arxiv_1602_08426.rsSign_row_sum_bound`,
  `Papers.arxiv_1602_08426.rsSign_col_sum_bound`: row and column sum discrepancy bounds
  `≤ 12 √n`.
* `Papers.arxiv_1602_08426.rsSign_bilinear_bound`: bilinear form bound
  `≤ (√(2n) / 2)(‖u‖² + ‖v‖²)`.
-/

namespace Papers.arxiv_1602_08426

public section

private def rsPair (n : ℕ) : ℝ × ℝ :=
  if n = 0 then (1, 1)
  else let p := rsPair (n / 2); if n % 2 = 0 then (p.1, p.1) else (p.2, -p.2)
termination_by n
decreasing_by omega

private def rsA (n : ℕ) : ℝ := (rsPair n).1
private def rsB (n : ℕ) : ℝ := (rsPair n).2

private lemma rsPair_zero : rsPair 0 = (1, 1) := by rw [rsPair]; simp
private lemma rsA_zero : rsA 0 = 1 := by simp [rsA, rsPair_zero]
private lemma rsB_zero : rsB 0 = 1 := by simp [rsB, rsPair_zero]

private lemma rsPair_two_mul (m : ℕ) : rsA (2 * m) = rsA m ∧ rsB (2 * m) = rsA m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [rsA_zero, rsB_zero]
  · have heq : rsPair (2 * m) = (rsA m, rsA m) := by
      rw [rsPair]
      simp only [show 2 * m ≠ 0 by omega, ↓reduceIte,
        show (2 * m) % 2 = 0 by omega, rsA, show (2 * m) / 2 = m by omega]
    simp [rsA, rsB, heq]

private lemma rsPair_two_mul_add_one (m : ℕ) :
    rsA (2 * m + 1) = rsB m ∧ rsB (2 * m + 1) = -rsB m := by
  have heq : rsPair (2 * m + 1) = (rsB m, -rsB m) := by
    rw [rsPair]
    simp only [show 2 * m + 1 ≠ 0 by omega, ↓reduceIte,
      show (2 * m + 1) % 2 ≠ 0 by omega, rsB, show (2 * m + 1) / 2 = m by omega]
  simp [rsA, rsB, heq]

private lemma rsPair_pm_one (n : ℕ) :
    (rsA n = 1 ∨ rsA n = -1) ∧ (rsB n = 1 ∨ rsB n = -1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [rsA_zero, rsB_zero]
    · have ih' := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by norm_num))
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : (m + m) / 2 = m := by omega
        rw [hm] at ih'; rw [← two_mul, (rsPair_two_mul m).1, (rsPair_two_mul m).2]
        exact ⟨ih'.1, ih'.1⟩
      · have hm : (2 * m + 1) / 2 = m := by omega
        rw [hm] at ih'; rw [(rsPair_two_mul_add_one m).1, (rsPair_two_mul_add_one m).2]
        rcases ih'.2 with h | h <;> simp [h]

private lemma rsA_sq (n : ℕ) : rsA n ^ 2 = 1 := by
  rcases (rsPair_pm_one n).1 with h | h <;> simp [h]

private lemma rsA_block_formula :
    ∀ k : ℕ, 1 ≤ k → ∀ t s : ℕ, s < 2 ^ k →
      ((s < 2 ^ (k - 1) → rsA (2 ^ k * t + s) = rsA t * rsA s ∧
          rsB (2 ^ k * t + s) = rsA t * rsB s) ∧
        (2 ^ (k - 1) ≤ s → rsA (2 ^ k * t + s) = rsB t * rsA s ∧
          rsB (2 ^ k * t + s) = rsB t * rsB s)) := by
  intro k hk; induction k with
  | zero => omega
  | succ k ih =>
    intro t s hs
    rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hkpos
    · have hk0' : k = 0 := hk0.symm; subst hk0'
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · exact ⟨fun _ ↦ by simpa [rsA_zero, rsB_zero] using rsPair_two_mul t, fun h ↦ by omega⟩
      · refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
        have ha1 : rsA 1 = 1 := by simpa [rsB_zero] using (rsPair_two_mul_add_one 0).1
        have hb1 : rsB 1 = -1 := by simpa [rsB_zero] using (rsPair_two_mul_add_one 0).2
        simpa [ha1, hb1] using rsPair_two_mul_add_one t
    · have ih' := ih hkpos t (s / 2) (by rw [pow_succ'] at hs; omega)
      have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rcases Nat.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : (m + m) / 2 = m := by omega
        rw [hm] at ih'
        have hpow : 2 ^ (k + 1) * t + (m + m) = 2 * (2 ^ k * t + m) := by rw [pow_succ]; ring
        have hm2 : m + m = 2 * m := (two_mul m).symm
        rw [hpow, hm2, (rsPair_two_mul _).1, (rsPair_two_mul _).2,
          (rsPair_two_mul m).1, (rsPair_two_mul m).2, Nat.add_sub_cancel,
          (by omega : 2 * m < 2 ^ k ↔ m < 2 ^ (k - 1)),
          (by omega : 2 ^ k ≤ 2 * m ↔ 2 ^ (k - 1) ≤ m)]
        exact ⟨fun h ↦ ⟨(ih'.1 h).1, (ih'.1 h).1⟩, fun h ↦ ⟨(ih'.2 h).1, (ih'.2 h).1⟩⟩
      · have hm : (2 * m + 1) / 2 = m := by omega
        rw [hm] at ih'
        have hpow : 2 ^ (k + 1) * t + (2 * m + 1) = 2 * (2 ^ k * t + m) + 1 := by
          rw [pow_succ]; ring
        rw [hpow, (rsPair_two_mul_add_one _).1, (rsPair_two_mul_add_one _).2,
          (rsPair_two_mul_add_one m).1, (rsPair_two_mul_add_one m).2, Nat.add_sub_cancel,
          (by omega : 2 * m + 1 < 2 ^ k ↔ m < 2 ^ (k - 1)),
          (by omega : 2 ^ k ≤ 2 * m + 1 ↔ 2 ^ (k - 1) ≤ m)]
        exact ⟨fun h ↦ ⟨(ih'.1 h).2, by rw [(ih'.1 h).2]; ring⟩,
          fun h ↦ ⟨(ih'.2 h).2, by rw [(ih'.2 h).2]; ring⟩⟩

private def walsh (i j : ℕ) : ℝ :=
  if i = 0 ∨ j = 0 then 1
  else (if i % 2 = 1 ∧ j % 2 = 1 then -1 else 1) * walsh (i / 2) (j / 2)
termination_by i + j
decreasing_by omega

private lemma walsh_zero_left (j : ℕ) : walsh 0 j = 1 := by rw [walsh]; simp
private lemma walsh_zero_right (i : ℕ) : walsh i 0 = 1 := by rw [walsh]; simp

private lemma walsh_comm (i j : ℕ) : walsh i j = walsh j i := by
  induction hn : i + j using Nat.strong_induction_on generalizing i j with
  | ind s ih =>
    rcases eq_or_ne i 0 with rfl | hi; · rw [walsh_zero_left, walsh_zero_right]
    rcases eq_or_ne j 0 with rfl | hj; · rw [walsh_zero_left, walsh_zero_right]
    have hrec := ih (i / 2 + j / 2) (by omega) (i / 2) (j / 2) rfl
    conv_lhs => rw [walsh]
    conv_rhs => rw [walsh]
    simp only [hi, hj, or_self, ↓reduceIte, hrec, and_comm]

private lemma walsh_pm_one (i j : ℕ) : walsh i j = 1 ∨ walsh i j = -1 := by
  induction hn : i + j using Nat.strong_induction_on generalizing i j with
  | ind s ih =>
    rcases eq_or_ne i 0 with rfl | hi; · exact Or.inl (walsh_zero_left j)
    rcases eq_or_ne j 0 with rfl | hj; · exact Or.inl (walsh_zero_right i)
    have hrec := ih (i / 2 + j / 2) (by omega) (i / 2) (j / 2) rfl
    rw [walsh]; simp only [hi, hj, or_self, ↓reduceIte]
    split_ifs <;> rcases hrec with h | h <;> simp [h]

private lemma walsh_two_mul (i m : ℕ) : walsh i (2 * m) = walsh (i / 2) m := by
  rcases eq_or_ne i 0 with rfl | hi; · simp [walsh_zero_left]
  rcases eq_or_ne m 0 with rfl | hm; · simp [walsh_zero_right]
  rw [walsh]
  simp only [hi, show 2 * m ≠ 0 by omega, or_self, ↓reduceIte,
    show (2 * m) % 2 ≠ 1 by omega, and_false, one_mul, show (2 * m) / 2 = m by omega]

private lemma walsh_two_mul_add_one (i m : ℕ) :
    walsh i (2 * m + 1) = (if i % 2 = 1 then -1 else 1) * walsh (i / 2) m := by
  rcases eq_or_ne i 0 with rfl | hi; · simp [walsh_zero_left]
  rw [walsh]
  simp only [hi, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, ↓reduceIte,
    Nat.mul_add_mod_self_left, and_true, show (2 * m + 1) / 2 = m by omega]

private lemma walsh_pow_two_add :
    ∀ k : ℕ, ∀ i s : ℕ, s < 2 ^ k →
      walsh i (2 ^ k + s) = walsh i (2 ^ k) * walsh i s := by
  intro k; induction k with
  | zero => intro i s hs; rw [pow_zero] at hs; obtain rfl : s = 0 := by omega
            simp [walsh_zero_right]
  | succ k ih =>
    intro i s hs
    rcases Nat.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : m < 2 ^ k := by rw [pow_succ'] at hs; omega
      have heq1 : 2 ^ (k + 1) + (m + m) = 2 * (2 ^ k + m) := by rw [pow_succ]; ring
      rw [heq1, (by rw [two_mul] : m + m = 2 * m), walsh_two_mul, walsh_two_mul, pow_succ',
        walsh_two_mul]
      exact ih (i / 2) m hm
    · have hm : m < 2 ^ k := by rw [pow_succ'] at hs; omega
      have heq1 : 2 ^ (k + 1) + (2 * m + 1) = 2 * (2 ^ k + m) + 1 := by rw [pow_succ]; ring
      rw [heq1, walsh_two_mul_add_one, walsh_two_mul_add_one, pow_succ', walsh_two_mul,
        ih (i / 2) m hm]
      ring

private lemma sum_range_two_mul (n : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.range (2 * n), f x =
      ∑ m ∈ Finset.range n, f (2 * m) + ∑ m ∈ Finset.range n, f (2 * m + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma walsh_orthog :
    ∀ k : ℕ, ∀ j₁ j₂ : ℕ, j₁ < 2 ^ k → j₂ < 2 ^ k →
      (∑ x ∈ Finset.range (2 ^ k), walsh x j₁ * walsh x j₂) =
        if j₁ = j₂ then (2 ^ k : ℝ) else 0 := by
  intro k; induction k with
  | zero =>
    intro j₁ j₂ h₁ h₂
    rw [pow_zero] at h₁ h₂
    obtain rfl : j₁ = 0 := Nat.lt_one_iff.mp h₁
    obtain rfl : j₂ = 0 := Nat.lt_one_iff.mp h₂
    simp [walsh_zero_left]
  | succ k ih =>
    intro j₁ j₂ h₁ h₂
    rw [pow_succ', sum_range_two_mul]
    have heven : ∀ m : ℕ, walsh (2 * m) j₁ * walsh (2 * m) j₂ =
        walsh m (j₁ / 2) * walsh m (j₂ / 2) := fun m ↦ by
      rw [walsh_comm (2 * m) j₁, walsh_comm (2 * m) j₂, walsh_two_mul, walsh_two_mul,
        walsh_comm (j₁ / 2) m, walsh_comm (j₂ / 2) m]
    have hodd : ∀ m : ℕ, walsh (2 * m + 1) j₁ * walsh (2 * m + 1) j₂ =
        (if j₁ % 2 = 1 then (-1 : ℝ) else 1) * (if j₂ % 2 = 1 then (-1 : ℝ) else 1) *
          (walsh m (j₁ / 2) * walsh m (j₂ / 2)) := fun m ↦ by
      rw [walsh_comm (2 * m + 1) j₁, walsh_comm (2 * m + 1) j₂,
        walsh_two_mul_add_one, walsh_two_mul_add_one, walsh_comm (j₁ / 2) m, walsh_comm (j₂ / 2) m]
      ring
    simp_rw [heven, hodd, ← Finset.mul_sum]
    by_cases hmod : j₁ % 2 = j₂ % 2
    · have hsign : (if j₁ % 2 = 1 then (-1 : ℝ) else 1) *
          (if j₂ % 2 = 1 then (-1 : ℝ) else 1) = 1 := by rw [hmod]; split_ifs <;> norm_num
      rw [hsign, one_mul, ← two_mul, ih (j₁ / 2) (j₂ / 2) (by omega) (by omega)]
      by_cases hj : j₁ = j₂
      · subst hj; simp [pow_succ']
      · simp [hj, show j₁ / 2 ≠ j₂ / 2 by omega]
    · have hsign : (if j₁ % 2 = 1 then (-1 : ℝ) else 1) *
          (if j₂ % 2 = 1 then (-1 : ℝ) else 1) = -1 := by
        rcases (by omega : j₁ % 2 = 1 ∧ j₂ % 2 = 0 ∨ j₁ % 2 = 0 ∧ j₂ % 2 = 1) with
          ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
      rw [hsign, ite_eq_right_iff.mpr fun h ↦ absurd h (fun heq ↦ hmod (by rw [heq]))]; ring

private def rsSumA (N i : ℕ) : ℝ := ∑ j ∈ Finset.range N, rsA j * walsh i j
private def rsSumB (N i : ℕ) : ℝ := ∑ j ∈ Finset.range N, rsB j * walsh i j

private lemma rsSum_pow_two_sq (k i : ℕ) :
    rsSumA (2 ^ k) i ^ 2 + rsSumB (2 ^ k) i ^ 2 = (2 : ℝ) ^ (k + 1) := by
  induction k generalizing i with
  | zero => simp [rsSumA, rsSumB, rsA_zero, rsB_zero, walsh_zero_right]; norm_num
  | succ k ih =>
    have hsplitA : rsSumA (2 ^ (k + 1)) i =
        rsSumA (2 ^ k) (i / 2) +
          (if i % 2 = 1 then (-1 : ℝ) else 1) * rsSumB (2 ^ k) (i / 2) := by
      simp only [rsSumA, rsSumB, pow_succ', sum_range_two_mul]
      have h1 : ∀ m, rsA (2 * m) * walsh i (2 * m) = rsA m * walsh (i / 2) m := fun m ↦ by
        rw [(rsPair_two_mul m).1, walsh_two_mul]
      have h2 : ∀ m, rsA (2 * m + 1) * walsh i (2 * m + 1) =
          (if i % 2 = 1 then (-1 : ℝ) else 1) * (rsB m * walsh (i / 2) m) := fun m ↦ by
        rw [(rsPair_two_mul_add_one m).1, walsh_two_mul_add_one]; ring
      simp_rw [h1, h2, ← Finset.mul_sum]
    have hsplitB : rsSumB (2 ^ (k + 1)) i =
        rsSumA (2 ^ k) (i / 2) -
          (if i % 2 = 1 then (-1 : ℝ) else 1) * rsSumB (2 ^ k) (i / 2) := by
      simp only [rsSumA, rsSumB, pow_succ', sum_range_two_mul]
      have h1 : ∀ m, rsB (2 * m) * walsh i (2 * m) = rsA m * walsh (i / 2) m := fun m ↦ by
        rw [(rsPair_two_mul m).2, walsh_two_mul]
      have h2 : ∀ m, rsB (2 * m + 1) * walsh i (2 * m + 1) =
          -((if i % 2 = 1 then (-1 : ℝ) else 1) * (rsB m * walsh (i / 2) m)) := fun m ↦ by
        rw [(rsPair_two_mul_add_one m).2, walsh_two_mul_add_one]; ring
      simp_rw [h1, h2, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_eq_add_neg]
    have hsq : (if i % 2 = 1 then (-1 : ℝ) else 1) ^ 2 = 1 := by split_ifs <;> norm_num
    rw [hsplitA, hsplitB,
      show (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) by rw [pow_succ'],
      ← ih (i / 2)]
    calc
      _ = 2 * (rsSumA (2 ^ k) (i / 2) ^ 2 +
            (if i % 2 = 1 then (-1 : ℝ) else 1) ^ 2 * rsSumB (2 ^ k) (i / 2) ^ 2) := by ring
      _ = _ := by rw [hsq, one_mul]

private lemma abs_rsSumA_pow_two_le (k i : ℕ) :
    |rsSumA (2 ^ k) i| ≤ Real.sqrt 2 * Real.sqrt (2 ^ k : ℝ) := by
  have hsq : rsSumA (2 ^ k) i ^ 2 ≤ 2 * (2 ^ k : ℝ) := by
    have h := rsSum_pow_two_sq k i
    rw [pow_succ' (2 : ℝ) k] at h
    nlinarith [sq_nonneg (rsSumB (2 ^ k) i)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt hsq

private lemma sqrt_gap_le {n m k : ℕ} (hn : n = 2 ^ k + m) (hm : m < 2 ^ k)
    {D : ℝ} (hD : 0 ≤ D) (hD4 : D ≤ 4) :
    D * Real.sqrt (2 ^ k : ℝ) ≤ 12 * (Real.sqrt n - Real.sqrt m) := by
  have hn_pos : 0 < n := by omega
  have hpow_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hm_real : (m : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hm.le
  have hn_real : (n : ℝ) = (2 ^ k : ℝ) + (m : ℝ) := by exact_mod_cast hn
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsum_sqrt : Real.sqrt n + Real.sqrt m ≤ 3 * Real.sqrt (2 ^ k : ℝ) := by
    have h1 : Real.sqrt n ≤ Real.sqrt 2 * Real.sqrt (2 ^ k : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.sqrt_le_sqrt hm_real, Real.sqrt_nonneg (2 ^ k : ℝ)]
  have hden_pos : 0 < Real.sqrt n + Real.sqrt m := by
    linarith [Real.sqrt_pos.mpr (by exact_mod_cast hn_pos : (0 : ℝ) < n), Real.sqrt_nonneg m]
  have hdiff_mul : (Real.sqrt n - Real.sqrt m) * (Real.sqrt n + Real.sqrt m) = (2 ^ k : ℝ) := by
    nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), Real.mul_self_sqrt (Nat.cast_nonneg m)]
  have h1 : D * Real.sqrt (2 ^ k : ℝ) * (Real.sqrt n + Real.sqrt m) ≤ 12 * (2 ^ k : ℝ) := by
    have hsk : Real.sqrt (2 ^ k : ℝ) ^ 2 = (2 ^ k : ℝ) := Real.sq_sqrt hpow_pos.le
    calc
      _ ≤ D * Real.sqrt (2 ^ k : ℝ) * (3 * Real.sqrt (2 ^ k : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_sqrt (mul_nonneg hD (Real.sqrt_nonneg _))
      _ = 3 * D * (2 ^ k : ℝ) := by nlinarith
      _ ≤ 12 * (2 ^ k : ℝ) := by nlinarith
  exact le_of_mul_le_mul_right (by linarith) hden_pos

private lemma abs_rsSumA_le (n i : ℕ) : |rsSumA n i| ≤ 12 * Real.sqrt n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 1 with hn1 | hn2
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl <;>
        simp [rsSumA, rsA_zero, walsh_zero_right]
    · let k := Nat.log 2 n
      have hk1 : 1 ≤ k := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
      have hpow_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      let m := n - 2 ^ k
      have hm_lt : m < 2 ^ k := by dsimp [m]; rw [pow_succ'] at hlt_pow; omega
      have hn_eq : n = 2 ^ k + m := by dsimp [m]; omega
      have hsplit : rsSumA n i =
          rsSumA (2 ^ k) i + ∑ s ∈ Finset.range m, rsA (2 ^ k + s) * walsh i (2 ^ k + s) := by
        rw [hn_eq, rsSumA, Finset.sum_range_add]; rfl
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hw_sign : |walsh i (2 ^ k)| = 1 := by
        rcases walsh_pm_one i (2 ^ k) with h | h <;> simp [h]
      have ha1 : rsA 1 = 1 := by simpa [rsB_zero] using (rsPair_two_mul_add_one 0).1
      have hb1 : rsB 1 = -1 := by simpa [rsB_zero] using (rsPair_two_mul_add_one 0).2
      have hpow_sub : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      by_cases hm_half : m ≤ 2 ^ (k - 1)
      · have htail : ∑ s ∈ Finset.range m, rsA (2 ^ k + s) * walsh i (2 ^ k + s) =
            walsh i (2 ^ k) * rsSumA m i := by
          rw [rsSumA, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [Finset.mem_range] at hs
          have hs_k : s < 2 ^ k := lt_of_lt_of_le (lt_of_lt_of_le hs hm_half) hpow_sub
          have hrs := ((rsA_block_formula k hk1 1 s hs_k).1 (lt_of_lt_of_le hs hm_half)).1
          rw [mul_one] at hrs; rw [hrs, ha1, one_mul, walsh_pow_two_add k i s hs_k]; ring
        have hbound : |rsSumA n i| ≤ Real.sqrt 2 * Real.sqrt (2 ^ k : ℝ) + 12 * Real.sqrt m := by
          rw [hsplit, htail]
          calc
            _ ≤ |rsSumA (2 ^ k) i| + |walsh i (2 ^ k) * rsSumA m i| := abs_add_le _ _
            _ = |rsSumA (2 ^ k) i| + |rsSumA m i| := by rw [abs_mul, hw_sign, one_mul]
            _ ≤ _ := add_le_add (abs_rsSumA_pow_two_le k i) (ih m (by omega))
        linarith [sqrt_gap_le hn_eq hm_lt (Real.sqrt_nonneg 2) (by linarith : Real.sqrt 2 ≤ 4)]
      · push Not at hm_half
        have htail : ∑ s ∈ Finset.range m, rsA (2 ^ k + s) * walsh i (2 ^ k + s) =
            walsh i (2 ^ k) * (2 * rsSumA (2 ^ (k - 1)) i - rsSumA m i) := by
          have hsum_split := (Finset.sum_range_add_sum_Ico
            (fun s ↦ rsA (2 ^ k + s) * walsh i (2 ^ k + s)) hm_half.le).symm
          have hfirst :
              (∑ s ∈ Finset.range (2 ^ (k - 1)), rsA (2 ^ k + s) * walsh i (2 ^ k + s)) =
                walsh i (2 ^ k) * rsSumA (2 ^ (k - 1)) i := by
            rw [rsSumA, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [Finset.mem_range] at hs
            have hs_k : s < 2 ^ k := lt_of_lt_of_le hs hpow_sub
            have hrs := ((rsA_block_formula k hk1 1 s hs_k).1 hs).1
            rw [mul_one] at hrs; rw [hrs, ha1, one_mul, walsh_pow_two_add k i s hs_k]; ring
          have hsecond :
              (∑ s ∈ Finset.Ico (2 ^ (k - 1)) m, rsA (2 ^ k + s) * walsh i (2 ^ k + s)) =
                -(walsh i (2 ^ k) * ∑ s ∈ Finset.Ico (2 ^ (k - 1)) m, rsA s * walsh i s) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [Finset.mem_Ico] at hs
            have hs_k : s < 2 ^ k := lt_trans hs.2 hm_lt
            have hrs := ((rsA_block_formula k hk1 1 s hs_k).2 hs.1).1
            rw [mul_one] at hrs; rw [hrs, hb1, walsh_pow_two_add k i s hs_k]; ring
          have hm_split : rsSumA m i =
              rsSumA (2 ^ (k - 1)) i + ∑ s ∈ Finset.Ico (2 ^ (k - 1)) m, rsA s * walsh i s := by
            rw [rsSumA, ← Finset.sum_range_add_sum_Ico _ hm_half.le]; rfl
          rw [hsum_split, hfirst, hsecond, hm_split]; ring
        have hsqrt_half : 2 * (Real.sqrt 2 * Real.sqrt (2 ^ (k - 1) : ℝ)) =
            2 * Real.sqrt (2 ^ k : ℝ) := by
          have hk_pow : (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
            exact_mod_cast (by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ'] :
              2 ^ k = 2 * 2 ^ (k - 1))
          rw [hk_pow, Real.sqrt_mul (by norm_num)]
        have hbound : |rsSumA n i| ≤
            (Real.sqrt 2 + 2) * Real.sqrt (2 ^ k : ℝ) + 12 * Real.sqrt m := by
          rw [hsplit, htail]
          have h1 : |rsSumA (2 ^ k) i +
              walsh i (2 ^ k) * (2 * rsSumA (2 ^ (k - 1)) i - rsSumA m i)| ≤
              |rsSumA (2 ^ k) i| + |2 * rsSumA (2 ^ (k - 1)) i - rsSumA m i| := by
            calc
              _ ≤ |rsSumA (2 ^ k) i| +
                  |walsh i (2 ^ k) * (2 * rsSumA (2 ^ (k - 1)) i - rsSumA m i)| := abs_add_le _ _
              _ = _ := by rw [abs_mul, hw_sign, one_mul]
          have h2 : |2 * rsSumA (2 ^ (k - 1)) i - rsSumA m i| ≤
              2 * |rsSumA (2 ^ (k - 1)) i| + |rsSumA m i| := by
            calc
              _ ≤ |2 * rsSumA (2 ^ (k - 1)) i| + |rsSumA m i| := abs_sub _ _
              _ = _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith [abs_rsSumA_pow_two_le k i, abs_rsSumA_pow_two_le (k - 1) i, ih m (by omega)]
        linarith [sqrt_gap_le hn_eq hm_lt (by positivity : 0 ≤ Real.sqrt 2 + 2)
          (by linarith : Real.sqrt 2 + 2 ≤ 4)]

/-- Symmetric Rudin--Shapiro-weighted Walsh--Hadamard sign entry `rsA i * rsA j * walsh i j`. -/
noncomputable def rsSign (i j : ℕ) : ℝ := rsA i * rsA j * walsh i j

/-- Symmetry of `rsSign`. -/
theorem rsSign_comm (i j : ℕ) : rsSign i j = rsSign j i := by
  simp only [rsSign, walsh_comm]; ring

/-- Every entry of `rsSign` equals `1` or `-1`. -/
theorem rsSign_pm_one (i j : ℕ) : rsSign i j = 1 ∨ rsSign i j = -1 := by
  rcases (rsPair_pm_one i).1 with hi | hi <;> rcases (rsPair_pm_one j).1 with hj | hj <;>
    rcases walsh_pm_one i j with hw | hw <;> simp [rsSign, hi, hj, hw]

/-- Row sum bound `|∑ j < n, rsSign i j| ≤ 12 √n`. -/
theorem rsSign_row_sum_bound (n i : ℕ) :
    |∑ j : Fin n, rsSign i j.1| ≤ 12 * Real.sqrt n := by
  have hsum : (∑ j : Fin n, rsSign i j.1) = rsA i * rsSumA n i := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ rsSign i j), rsSumA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [rsSign]; ring
  have ha : |rsA i| = 1 := by rcases (rsPair_pm_one i).1 with h | h <;> simp [h]
  rw [hsum, abs_mul, ha, one_mul]; exact abs_rsSumA_le n i

/-- Column sum bound `|∑ i < n, rsSign i j| ≤ 12 √n`. -/
theorem rsSign_col_sum_bound (n j : ℕ) :
    |∑ i : Fin n, rsSign i.1 j| ≤ 12 * Real.sqrt n := by
  simp_rw [fun i : Fin n ↦ rsSign_comm i.1 j]; exact rsSign_row_sum_bound n j

/-- Bilinear form bound for the `n × n` `rsSign` matrix (`n ≥ 1`). -/
theorem rsSign_bilinear_bound {n : ℕ} (hn : 1 ≤ n) (u v : Fin n → ℝ) :
    |∑ i : Fin n, ∑ j : Fin n, rsSign i.1 j.1 * u i * v j| ≤
      Real.sqrt (2 * n) / 2 * (∑ i : Fin n, u i ^ 2 + ∑ j : Fin n, v j ^ 2) := by
  let k := Nat.clog 2 n; let M := 2 ^ k
  have hnM : n ≤ M := Nat.le_pow_clog (by norm_num) n
  have hM2n : M < 2 * n := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [M, k]
    · have hk_pos : 1 ≤ k := Nat.clog_pos (by norm_num) hn2
      have hlt := Nat.pow_pred_clog_lt_self 2 hn2
      have hlt' : 2 ^ (k - 1) < n := by simpa [k, Nat.pred_eq_sub_one] using hlt
      have hM_eq : M = 2 * 2 ^ (k - 1) := by
        dsimp [M]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      omega
  let a : Fin n → ℝ := fun i ↦ rsA i.1 * u i; let b : Fin n → ℝ := fun j ↦ rsA j.1 * v j
  have hrewrite : (∑ i : Fin n, ∑ j : Fin n, rsSign i.1 j.1 * u i * v j) =
      ∑ i : Fin n, a i * (∑ j : Fin n, walsh i.1 j.1 * b j) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [rsSign, a, b]; ring
  have hcs :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i ↦ ∑ j : Fin n, walsh i.1 j.1 * b j)
  have ha_sq : ∑ i : Fin n, a i ^ 2 = ∑ i : Fin n, u i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp [a]; rw [mul_pow, rsA_sq, one_mul]
  let g : ℕ → ℝ := fun i ↦ (∑ j : Fin n, walsh i j.1 * b j) ^ 2
  have hM_le : (∑ i : Fin n, (∑ j : Fin n, walsh i.1 j.1 * b j) ^ 2) ≤
      ∑ i ∈ Finset.range M, g i := by
    rw [Fin.sum_univ_eq_sum_range g]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnM) fun _ _ _ ↦ sq_nonneg _
  have hparseval : ∑ i ∈ Finset.range M, g i = (M : ℝ) * ∑ j : Fin n, v j ^ 2 := by
    simp only [g, sq]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    have h1 : (∑ j₁ : Fin n, ∑ i ∈ Finset.range M,
        ∑ j₂ : Fin n, walsh i j₁.1 * b j₁ * (walsh i j₂.1 * b j₂)) =
        ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (b j₁ * b j₂) * ∑ i ∈ Finset.range M, walsh i j₁.1 * walsh i j₂.1 :=
      Finset.sum_congr rfl fun j₁ _ ↦ by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∀ j₁ j₂ : Fin n, (∑ i ∈ Finset.range M, walsh i j₁.1 * walsh i j₂.1) =
        if j₁ = j₂ then (M : ℝ) else 0 := fun j₁ j₂ ↦ by
      have hw := walsh_orthog k j₁.1 j₂.1 (lt_of_lt_of_le j₁.2 hnM) (lt_of_lt_of_le j₂.2 hnM)
      simpa [M, Fin.ext_iff.symm] using hw
    rw [h1]; simp_rw [h2]
    have h3 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, b j₁ * b j₂ * (if j₁ = j₂ then (M : ℝ) else 0)) =
        (M : ℝ) * ∑ j : Fin n, b j ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_eq_single j₁ (fun j₂ _ hj ↦ by simp [hj.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp; ring
    rw [h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [b]; rw [mul_pow, rsA_sq, one_mul, sq]
  have hM_real : (M : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hM2n.le
  have hu_nn : 0 ≤ ∑ i : Fin n, u i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv_nn : 0 ≤ ∑ j : Fin n, v j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_bound :
      (∑ i : Fin n, ∑ j : Fin n, rsSign i.1 j.1 * u i * v j) ^ 2 ≤
        2 * (n : ℝ) * (∑ i : Fin n, u i ^ 2) * (∑ j : Fin n, v j ^ 2) := by
    rw [hrewrite]; calc
      _ ≤ (∑ i : Fin n, a i ^ 2) * (∑ i : Fin n, (∑ j : Fin n, walsh i.1 j.1 * b j) ^ 2) := hcs
      _ ≤ (∑ i : Fin n, u i ^ 2) * ((M : ℝ) * ∑ j : Fin n, v j ^ 2) := by
          rw [ha_sq]; exact mul_le_mul_of_nonneg_left (hM_le.trans_eq hparseval) hu_nn
      _ ≤ (∑ i : Fin n, u i ^ 2) * ((2 * (n : ℝ)) * ∑ j : Fin n, v j ^ 2) := by gcongr
      _ = 2 * (n : ℝ) * (∑ i : Fin n, u i ^ 2) * (∑ j : Fin n, v j ^ 2) := by ring
  have hprod_le : (∑ i : Fin n, u i ^ 2) * (∑ j : Fin n, v j ^ 2) ≤
      ((∑ i : Fin n, u i ^ 2 + ∑ j : Fin n, v j ^ 2) / 2) ^ 2 := by
    nlinarith [sq_nonneg (∑ i : Fin n, u i ^ 2 - ∑ j : Fin n, v j ^ 2)]
  have hsq2 : (∑ i : Fin n, ∑ j : Fin n, rsSign i.1 j.1 * u i * v j) ^ 2 ≤
      (Real.sqrt (2 * n) / 2 * (∑ i : Fin n, u i ^ 2 + ∑ j : Fin n, v j ^ 2)) ^ 2 := by
    have h1 : (2 * (n : ℝ)) * (∑ i : Fin n, u i ^ 2) * (∑ j : Fin n, v j ^ 2) ≤
        2 * (n : ℝ) * (((∑ i : Fin n, u i ^ 2 + ∑ j : Fin n, v j ^ 2) / 2) ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have h2 : 2 * (n : ℝ) * (((∑ i : Fin n, u i ^ 2 + ∑ j : Fin n, v j ^ 2) / 2) ^ 2) =
        (Real.sqrt (2 * n) / 2 * (∑ i : Fin n, u i ^ 2 + ∑ j : Fin n, v j ^ 2)) ^ 2 := by
      conv_rhs => rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
      ring
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt hsq2).trans_eq (Real.sqrt_sq (by positivity))

end

end Papers.arxiv_1602_08426
