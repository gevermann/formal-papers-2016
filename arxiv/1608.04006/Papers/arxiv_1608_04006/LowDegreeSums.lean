module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Zielinski, "Induction and Analogy in a
   Problem of Finite Sums", arXiv:1608.04006 (v2), https://arxiv.org/abs/1608.04006. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_04006.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Degree Power Sums (Degrees 2 through 9)

Explicit derivations of the power sums `∑ k ∈ Icc 1 n, (k : ℚ) ^ m` for `m = 2, 3, 4, 5, 6, 7, 8,
9` in Parts 1 and 2 and Appendix A.1 of *Induction and Analogy in a Problem of Finite Sums*
(`arXiv:1608.04006v2`).

Each degree is derived using the paper's exact inductive-algebraic method: apply
`powerSum_succ_eq_sub_iterated`, rewrite the iterated sum `∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, l ^ m`
from the previously established expanded polynomial form of `∑ l ∈ Icc 1 k, l ^ m`, and solve
algebraically for `∑ k ∈ Icc 1 n, k ^ (m + 1)`.

## Main declarations

- Degree 2: `sum_Icc_sq`, `sum_Icc_sq_expanded`, `sum_Icc_sq_pos`, `sum_Icc_sq_ne_zero`,
  `sum_Icc_sq_nat`.
- Degree 3: `sum_Icc_cube`, `sum_Icc_cube_expanded`, `sum_Icc_cube_pos`, `sum_Icc_cube_ne_zero`.
- Degree 4: `evenFaulhaberPoly_two`, `sum_Icc_pow_four`, `sum_Icc_pow_four_factored`,
  `sum_Icc_pow_four_expanded`.
- Degree 5: `oddFaulhaberPoly_two`, `sum_Icc_pow_five`, `sum_Icc_pow_five_factored`,
  `sum_Icc_pow_five_expanded`.
- Degree 6: `evenFaulhaberPoly_three`, `sum_Icc_pow_six`, `sum_Icc_pow_six_factored`,
  `sum_Icc_pow_six_expanded`.
- Degree 7: `oddFaulhaberPoly_three`, `sum_Icc_pow_seven_first_derivation`, `sum_Icc_pow_seven`,
  `sum_Icc_pow_seven_factored`, `sum_Icc_pow_seven_expanded`.
- Degree 8: `evenFaulhaberPoly_four`, `sum_Icc_pow_eight`, `sum_Icc_pow_eight_add_pow_four`,
  `sum_Icc_pow_eight_factored`, `sum_Icc_pow_eight_expanded`.
- Degree 9: `oddFaulhaberPoly_four`, `sum_Icc_pow_nine`, `sum_Icc_pow_nine_factored`,
  `sum_Icc_pow_nine_expanded`.

## Source correspondence

- `main.tex` Section 4, Eqs. (4)–(7): degrees 2 and 3.
- `main.tex` Section 6, Eqs. (8)–(11): degrees 4 and 5.
- `main.tex` Section 8.1, Eqs. (12)–(14): degree 6.
- `main.tex` Section 9, Eq. (15), and Appendix A.1, Eqs. (76)–(80): degree 7.
- `main.tex` Section 10.1, Eqs. (16)–(18) and Footnote 5: degree 8.
- `main.tex` Section 11, Eqs. (19)–(23): degree 9.

## Formalization notes

No statement discrepancies in the results of this module.
-/

public section

namespace Papers.arxiv_1608_04006

open Finset Polynomial

private theorem sq_two_mul_add_one (n : ℕ) : (2 * n + 1 : ℚ) ^ 2 = 8 * tri n + 1 := by
  rw [tri_def]
  ring

/-! ### Squares (`m = 2`) -/

/-- Closed form for the sum of squares in terms of the triangular number `tri n`. -/
theorem sum_Icc_sq (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 = (2 * n + 1 : ℚ) / 3 * tri n := by
  have hrec := powerSum_succ_eq_sub_iterated (R := ℚ) 1 n
  have hiter :
      ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : ℚ) ^ 1 =
        ((∑ k ∈ Icc 1 n, (k : ℚ)) + ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [pow_one]
    rw [sum_Icc_id]
    ring
  rw [hiter] at hrec
  simp only [pow_one] at hrec
  rw [← tri_eq_sum_Icc] at hrec
  have hstep : (3 / 2 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 = ((n : ℚ) + 1 / 2) * tri n := by
    linear_combination hrec
  linear_combination (2 / 3 : ℚ) * hstep

/-- Expanded polynomial form of the sum of squares. -/
theorem sum_Icc_sq_expanded (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 = ((n : ℚ) + 3 * n ^ 2 + 2 * n ^ 3) / 6 := by
  rw [sum_Icc_sq, tri_def]
  ring

/-- The sum of the first `n` positive squares is strictly positive for `1 ≤ n`. -/
theorem sum_Icc_sq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 := by
  rw [sum_Icc_sq]
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have h1 : (0 : ℚ) < (2 * n + 1 : ℚ) / 3 := by linarith
  exact mul_pos h1 (tri_pos hn)

/-- The sum of the first `n` positive squares is nonzero for `1 ≤ n`. -/
theorem sum_Icc_sq_ne_zero {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 ≠ 0 :=
  ne_of_gt (sum_Icc_sq_pos hn)

/-- Natural-number identity for six times the sum of the first `n` positive squares. -/
theorem sum_Icc_sq_nat (n : ℕ) :
    6 * ∑ k ∈ Icc 1 n, k ^ 2 = n * (n + 1) * (2 * n + 1) := by
  have hq :
      ((6 * ∑ k ∈ Icc 1 n, k ^ 2 : ℕ) : ℚ) = ((n * (n + 1) * (2 * n + 1) : ℕ) : ℚ) := by
    push_cast
    rw [sum_Icc_sq, tri_def]
    ring
  exact_mod_cast hq

/-! ### Cubes (`m = 3`) -/

/-- Closed form for the sum of cubes: Nicomachus's identity `∑ k ∈ Icc 1 n, k ^ 3 = tri n ^ 2`. -/
theorem sum_Icc_cube (n : ℕ) : ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 = tri n ^ 2 := by
  have hrec := powerSum_succ_eq_sub_iterated (R := ℚ) 2 n
  have hiter :
      ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : ℚ) ^ 2 =
        ((∑ k ∈ Icc 1 n, (k : ℚ)) + 3 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 2) +
          2 * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3) / 6 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => sum_Icc_sq_expanded k
  rw [hiter] at hrec
  have hstep :
      (4 / 3 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 =
        ((2 * n + 1 : ℚ) / 2) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 2) -
          (1 / 6 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) := by
    linear_combination hrec
  rw [sum_Icc_sq, ← tri_eq_sum_Icc] at hstep
  have hsq : ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 = (1 / 8 : ℚ) * ((2 * n + 1 : ℚ) ^ 2 - 1) * tri n := by
    linear_combination (3 / 4 : ℚ) * hstep
  rw [hsq, sq_two_mul_add_one]
  ring

/-- Expanded polynomial form of the sum of cubes. -/
theorem sum_Icc_cube_expanded (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 = ((n : ℚ) ^ 2 + 2 * n ^ 3 + n ^ 4) / 4 := by
  rw [sum_Icc_cube, tri_def]
  ring

/-- The sum of the first `n` positive cubes is strictly positive for `1 ≤ n`. -/
theorem sum_Icc_cube_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 := by
  rw [sum_Icc_cube]
  exact pow_pos (tri_pos hn) 2

/-- The sum of the first `n` positive cubes is nonzero for `1 ≤ n`. -/
theorem sum_Icc_cube_ne_zero {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 ≠ 0 :=
  ne_of_gt (sum_Icc_cube_pos hn)

private theorem mul_sum_Icc_cube_eq (n : ℕ) :
    ((2 * n + 1 : ℚ) / 2) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 =
      (3 / 2 : ℚ) * tri n * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 := by
  rw [sum_Icc_cube, sum_Icc_sq]
  ring

private theorem mul_sum_Icc_sq_eq (n : ℕ) :
    ((2 * n + 1 : ℚ) / 2) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 =
      ((4 / 3 : ℚ) * tri n + 1 / 6) * tri n := by
  rw [sum_Icc_sq]
  linear_combination (tri n / 6) * sq_two_mul_add_one n

/-! ### Fourth powers (`m = 4`) -/

/-- Explicit formula for the even Faulhaber polynomial `E_4(X) = (1 / 5) * (6 X - 1)`. -/
theorem evenFaulhaberPoly_two :
    evenFaulhaberPoly 2 = C (1 / 5 : ℚ) * (C 6 * X - 1) := by
  rw [evenFaulhaberPoly_rec (by decide), show Icc 1 (2 / 2) = {1} by decide, sum_singleton,
    evenFaulhaberPoly_one, show evenCoeff 2 1 = 1 by rw [evenCoeff_def]; decide]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.cast_ofNat, Nat.cast_one, pow_one,
    map_one, mul_one]
  norm_num

/-- Faulhaber factorization of the sum of fourth powers in terms of `evenFaulhaberPoly 2`. -/
theorem sum_Icc_pow_four (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 4 =
      (evenFaulhaberPoly 2).eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 := by
  have hrec := powerSum_succ_eq_sub_iterated (R := ℚ) 3 n
  have hiter :
      ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : ℚ) ^ 3 =
        ((∑ k ∈ Icc 1 n, (k : ℚ) ^ 2) + 2 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 3) +
          ∑ k ∈ Icc 1 n, (k : ℚ) ^ 4) / 4 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => sum_Icc_cube_expanded k
  rw [hiter] at hrec
  have hstep :
      (5 / 4 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 4 =
        ((2 * n + 1 : ℚ) / 2) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 3) -
          (1 / 4 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 := by
    linear_combination hrec
  rw [mul_sum_Icc_cube_eq] at hstep
  rw [evenFaulhaberPoly_two]
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one]
  linear_combination (4 / 5 : ℚ) * hstep

/-- Factored closed form for the sum of fourth powers. -/
theorem sum_Icc_pow_four_factored (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 4 =
      (3 * (n : ℚ) * (n + 1) - 1) / 5 * ((2 * n + 1 : ℚ) / 3) * tri n := by
  rw [sum_Icc_pow_four, evenFaulhaberPoly_two, sum_Icc_sq]
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one]
  rw [tri_def]
  ring

/-- Expanded polynomial form of the sum of fourth powers. -/
theorem sum_Icc_pow_four_expanded (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 4 = (-(n : ℚ) + 10 * n ^ 3 + 15 * n ^ 4 + 6 * n ^ 5) / 30 := by
  rw [sum_Icc_pow_four_factored, tri_def]
  ring

/-! ### Fifth powers (`m = 5`) -/

/-- Explicit formula for the odd Faulhaber polynomial `O_5(X) = (1 / 3) * (4 X - 1)`. -/
theorem oddFaulhaberPoly_two :
    oddFaulhaberPoly 2 = C (1 / 3 : ℚ) * (C 4 * X - 1) := by
  rw [oddFaulhaberPoly_rec (by decide), show Icc 1 (2 / 2) = {1} by decide, sum_singleton,
    oddFaulhaberPoly_one, show oddCoeff 2 1 = 1 by rw [oddCoeff_def]; decide]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, pow_one, map_one,
    mul_one]
  norm_num

/-- Faulhaber factorization of the sum of fifth powers in terms of `oddFaulhaberPoly 2`. -/
theorem sum_Icc_pow_five (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 5 =
      (oddFaulhaberPoly 2).eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 := by
  have hrec := powerSum_succ_eq_sub_iterated (R := ℚ) 4 n
  have hiter :
      ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : ℚ) ^ 4 =
        (-(∑ k ∈ Icc 1 n, (k : ℚ)) + 10 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 3) +
          15 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 4) + 6 * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 5) / 30 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => sum_Icc_pow_four_expanded k
  rw [hiter] at hrec
  have hstep :
      (6 / 5 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 5 =
        ((2 * n + 1 : ℚ) / 2) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 4) +
          (1 / 30 : ℚ) * (∑ k ∈ Icc 1 n, (k : ℚ)) -
          (1 / 3 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 := by
    linear_combination hrec
  rw [sum_Icc_pow_four, mul_left_comm, mul_sum_Icc_sq_eq, evenFaulhaberPoly_two,
    ← tri_eq_sum_Icc, sum_Icc_cube] at hstep
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one] at hstep
  rw [oddFaulhaberPoly_two, sum_Icc_cube]
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one]
  linear_combination (5 / 6 : ℚ) * hstep

/-- Factored closed form for the sum of fifth powers. -/
theorem sum_Icc_pow_five_factored (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 5 = (2 * (n : ℚ) * (n + 1) - 1) / 3 * tri n ^ 2 := by
  rw [sum_Icc_pow_five, oddFaulhaberPoly_two, sum_Icc_cube]
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one]
  rw [tri_def]
  ring

/-- Expanded polynomial form of the sum of fifth powers. -/
theorem sum_Icc_pow_five_expanded (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 5 = (-(n : ℚ) ^ 2 + 5 * n ^ 4 + 6 * n ^ 5 + 2 * n ^ 6) / 12 := by
  rw [sum_Icc_pow_five_factored, tri_def]
  ring

/-! ### Sixth powers (`m = 6`) -/

/-- Explicit formula for the even Faulhaber polynomial
`E_6(X) = (1 / 7) * (12 X ^ 2 - 6 X + 1)`. -/
theorem evenFaulhaberPoly_three :
    evenFaulhaberPoly 3 = C (1 / 7 : ℚ) * (C 12 * X ^ 2 - C 6 * X + 1) := by
  rw [evenFaulhaberPoly_rec (by decide), show Icc 1 (3 / 2) = {1} by decide, sum_singleton,
    evenFaulhaberPoly_two, show evenCoeff 3 1 = 5 by rw [evenCoeff_def]; decide]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.cast_ofNat]
  have h5 : C (5 : ℚ) * (C (1 / 5 : ℚ) * (C 6 * X - 1)) = C 6 * X - 1 := by
    rw [← mul_assoc, ← C_mul]
    norm_num
  rw [h5]
  norm_num [sub_sub, add_comm]
  ring

/-- Faulhaber factorization of the sum of sixth powers in terms of `evenFaulhaberPoly 3`. -/
theorem sum_Icc_pow_six (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 6 =
      (evenFaulhaberPoly 3).eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 := by
  have hrec := powerSum_succ_eq_sub_iterated (R := ℚ) 5 n
  have hiter :
      ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : ℚ) ^ 5 =
        (-(∑ k ∈ Icc 1 n, (k : ℚ) ^ 2) + 5 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 4) +
          6 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 5) + 2 * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 6) / 12 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => sum_Icc_pow_five_expanded k
  rw [hiter] at hrec
  have hstep :
      (7 / 6 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 6 =
        ((2 * n + 1 : ℚ) / 2) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 5) +
          (1 / 12 : ℚ) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 2) -
          (5 / 12 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 4 := by
    linear_combination hrec
  rw [sum_Icc_pow_five, mul_left_comm, mul_sum_Icc_cube_eq, oddFaulhaberPoly_two,
    sum_Icc_pow_four, evenFaulhaberPoly_two] at hstep
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one] at hstep
  rw [evenFaulhaberPoly_three]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]
  linear_combination (6 / 7 : ℚ) * hstep

/-- Factored closed form for the sum of sixth powers. -/
theorem sum_Icc_pow_six_factored (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 6 =
      (3 * ((n : ℚ) * (n + 1)) ^ 2 - 3 * ((n : ℚ) * (n + 1)) + 1) / 7 *
        ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 := by
  rw [sum_Icc_pow_six, evenFaulhaberPoly_three]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]
  rw [tri_def]
  ring

/-- Expanded polynomial form of the sum of sixth powers. -/
theorem sum_Icc_pow_six_expanded (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 6 =
      ((n : ℚ) - 7 * n ^ 3 + 21 * n ^ 5 + 21 * n ^ 6 + 6 * n ^ 7) / 42 := by
  rw [sum_Icc_pow_six_factored, sum_Icc_sq_expanded]
  ring

/-! ### Seventh powers (`m = 7`) -/

/-- Explicit formula for the odd Faulhaber polynomial
`O_7(X) = (1 / 3) * (6 X ^ 2 - 4 X + 1)`. -/
theorem oddFaulhaberPoly_three :
    oddFaulhaberPoly 3 = C (1 / 3 : ℚ) * (C 6 * X ^ 2 - C 4 * X + 1) := by
  rw [oddFaulhaberPoly_rec (by decide), show Icc 1 (3 / 2) = {1} by decide, sum_singleton,
    oddFaulhaberPoly_two, show oddCoeff 3 1 = 4 by rw [oddCoeff_def]; decide]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat]
  calc
    C ((4 : ℚ)⁻¹) * (C ((2 : ℚ) ^ 3) * X ^ 2 - C 4 * (C (1 / 3 : ℚ) * (C 4 * X - 1)))
        = (C ((4 : ℚ)⁻¹) * C ((2 : ℚ) ^ 3)) * X ^ 2 -
            (C ((4 : ℚ)⁻¹) * C 4 * C (1 / 3 : ℚ) * C 4) * X +
            (C ((4 : ℚ)⁻¹) * C 4 * C (1 / 3 : ℚ)) := by ring
    _ = (C (1 / 3 : ℚ) * C 6) * X ^ 2 - (C (1 / 3 : ℚ) * C 4) * X + C (1 / 3 : ℚ) := by
          simp only [← C_mul]
          norm_num
    _ = C (1 / 3 : ℚ) * (C 6 * X ^ 2 - C 4 * X + 1) := by ring

/-- First derivation of the sum of seventh powers, expressing it as a multiple of
`∑ k ∈ Icc 1 n, k` before extracting the second triangular factor. -/
theorem sum_Icc_pow_seven_first_derivation (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 7 =
      (1 / 8 : ℚ) *
        ((2 * (n : ℚ) + 1) ^ 2 *
            ((3 * ((n : ℚ) * (n + 1)) ^ 2 - 3 * ((n : ℚ) * (n + 1)) + 1) / 6) -
          (7 * ((n : ℚ) * (n + 1)) ^ 2 - 7 * ((n : ℚ) * (n + 1)) + 1) / 6) *
        ∑ k ∈ Icc 1 n, (k : ℚ) := by
  have hrec := powerSum_succ_eq_sub_iterated (R := ℚ) 6 n
  have hiter :
      ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : ℚ) ^ 6 =
        ((∑ k ∈ Icc 1 n, (k : ℚ)) - 7 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 3) +
          21 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 5) + 21 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 6) +
          6 * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 7) / 42 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => sum_Icc_pow_six_expanded k
  rw [hiter] at hrec
  have hstep :
      (8 / 7 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 7 =
        ((2 * n + 1 : ℚ) / 2) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 6) -
          (1 / 42 : ℚ) * (∑ k ∈ Icc 1 n, (k : ℚ)) +
          (1 / 6 : ℚ) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 3) -
          (1 / 2 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 5 := by
    linear_combination hrec
  rw [sum_Icc_pow_six_factored, sum_Icc_pow_five_factored, sum_Icc_cube, sum_Icc_sq,
    ← tri_eq_sum_Icc] at hstep
  have htri : tri n ^ 2 = ((n : ℚ) * (n + 1) / 2) * tri n := by
    rw [pow_two, tri_def]
  rw [htri] at hstep
  rw [← tri_eq_sum_Icc]
  linear_combination (7 / 8 : ℚ) * hstep

/-- Faulhaber factorization of the sum of seventh powers in terms of `oddFaulhaberPoly 3`. -/
theorem sum_Icc_pow_seven (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 7 =
      (oddFaulhaberPoly 3).eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 := by
  rw [sum_Icc_pow_seven_first_derivation, ← tri_eq_sum_Icc, oddFaulhaberPoly_three, sum_Icc_cube]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]
  rw [← two_mul_tri, sq_two_mul_add_one]
  ring

/-- Factored closed form for the sum of seventh powers. -/
theorem sum_Icc_pow_seven_factored (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 7 =
      (3 * ((n : ℚ) * (n + 1)) ^ 2 - 4 * ((n : ℚ) * (n + 1)) + 2) / 6 *
        ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 := by
  rw [sum_Icc_pow_seven, oddFaulhaberPoly_three]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]
  rw [tri_def]
  ring

/-- Expanded polynomial form of the sum of seventh powers. -/
theorem sum_Icc_pow_seven_expanded (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 7 =
      (2 * (n : ℚ) ^ 2 - 7 * n ^ 4 + 14 * n ^ 6 + 12 * n ^ 7 + 3 * n ^ 8) / 24 := by
  rw [sum_Icc_pow_seven_factored, sum_Icc_cube_expanded]
  ring

/-! ### Eighth powers (`m = 8`) -/

/-- Explicit formula for the even Faulhaber polynomial
`E_8(X) = (1 / 9) * (24 X ^ 3 - 24 X ^ 2 + (54 / 5) X - 9 / 5)`. -/
theorem evenFaulhaberPoly_four :
    evenFaulhaberPoly 4 =
      C (1 / 9 : ℚ) * (C 24 * X ^ 3 - C 24 * X ^ 2 + C (54 / 5) * X - C (9 / 5)) := by
  rw [evenFaulhaberPoly_rec (by decide), show Icc 1 (4 / 2) = {1, 2} by decide,
    sum_pair (by decide), evenFaulhaberPoly_three, evenFaulhaberPoly_two,
    show evenCoeff 4 1 = 14 by rw [evenCoeff_def]; decide,
    show evenCoeff 4 2 = 1 by rw [evenCoeff_def]; decide]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.cast_ofNat, Nat.cast_one]
  congr 1
  · norm_num
  · calc
      C (3 * (2 : ℚ) ^ 3) * X ^ 3 -
          (C 14 * (C (1 / 7 : ℚ) * (C 12 * X ^ 2 - C 6 * X + 1)) +
            C 1 * (C (1 / 5 : ℚ) * (C 6 * X - 1)))
          = C (3 * (2 : ℚ) ^ 3) * X ^ 3 - (C 14 * C (1 / 7 : ℚ) * C 12) * X ^ 2 +
              (C 14 * C (1 / 7 : ℚ) * C 6 - C 1 * C (1 / 5 : ℚ) * C 6) * X -
              (C 14 * C (1 / 7 : ℚ) - C 1 * C (1 / 5 : ℚ)) := by ring
      _ = C 24 * X ^ 3 - C 24 * X ^ 2 + C (54 / 5 : ℚ) * X - C (9 / 5 : ℚ) := by
            simp only [← C_mul, ← C_sub]
            norm_num

/-- Faulhaber factorization of the sum of eighth powers in terms of `evenFaulhaberPoly 4`. -/
theorem sum_Icc_pow_eight (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 8 =
      (evenFaulhaberPoly 4).eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 := by
  have hrec := powerSum_succ_eq_sub_iterated (R := ℚ) 7 n
  have hiter :
      ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : ℚ) ^ 7 =
        (2 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 2) - 7 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 4) +
          14 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 6) + 12 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 7) +
          3 * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 8) / 24 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => sum_Icc_pow_seven_expanded k
  rw [hiter] at hrec
  have hstep :
      (9 / 8 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 8 =
        ((2 * n + 1 : ℚ) / 2) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 7) -
          (1 / 12 : ℚ) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 2) +
          (7 / 24 : ℚ) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 4) -
          (7 / 12 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 6 := by
    linear_combination hrec
  rw [sum_Icc_pow_seven, mul_left_comm, mul_sum_Icc_cube_eq, sum_Icc_pow_six, sum_Icc_pow_four,
    oddFaulhaberPoly_three, evenFaulhaberPoly_three, evenFaulhaberPoly_two] at hstep
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one] at hstep
  rw [evenFaulhaberPoly_four]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
  linear_combination (8 / 9 : ℚ) * hstep

/-- Decomposition of the sum of eighth powers splitting off the sum of fourth powers. -/
theorem sum_Icc_pow_eight_add_pow_four (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 8 =
      (1 / 9 : ℚ) * (24 * tri n ^ 3 - 24 * tri n ^ 2) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 2) +
        ∑ k ∈ Icc 1 n, (k : ℚ) ^ 4 := by
  rw [sum_Icc_pow_eight, evenFaulhaberPoly_four, sum_Icc_pow_four, evenFaulhaberPoly_two]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]
  ring

/-- Factored closed form for the sum of eighth powers. -/
theorem sum_Icc_pow_eight_factored (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 8 =
      (5 * ((n : ℚ) * (n + 1)) ^ 3 - 10 * ((n : ℚ) * (n + 1)) ^ 2 +
        9 * ((n : ℚ) * (n + 1)) - 3) / 15 * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 := by
  rw [sum_Icc_pow_eight, evenFaulhaberPoly_four]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
  rw [tri_def]
  ring

/-- Expanded polynomial form of the sum of eighth powers. -/
theorem sum_Icc_pow_eight_expanded (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 8 =
      (-3 * (n : ℚ) + 20 * n ^ 3 - 42 * n ^ 5 + 60 * n ^ 7 + 45 * n ^ 8 + 10 * n ^ 9) / 90 := by
  rw [sum_Icc_pow_eight_factored, sum_Icc_sq_expanded]
  ring

/-! ### Ninth powers (`m = 9`) -/

/-- Explicit formula for the odd Faulhaber polynomial
`O_9(X) = (1 / 5) * (16 X ^ 3 - 20 X ^ 2 + 12 X - 3)`. -/
theorem oddFaulhaberPoly_four :
    oddFaulhaberPoly 4 = C (1 / 5 : ℚ) * (C 16 * X ^ 3 - C 20 * X ^ 2 + C 12 * X - C 3) := by
  rw [oddFaulhaberPoly_rec (by decide), show Icc 1 (4 / 2) = {1, 2} by decide,
    sum_pair (by decide), oddFaulhaberPoly_three, oddFaulhaberPoly_two,
    show oddCoeff 4 1 = 10 by rw [oddCoeff_def]; decide,
    show oddCoeff 4 2 = 1 by rw [oddCoeff_def]; decide]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one]
  congr 1
  · norm_num
  · calc
      C ((2 : ℚ) ^ 4) * X ^ 3 -
          (C 10 * (C (1 / 3 : ℚ) * (C 6 * X ^ 2 - C 4 * X + 1)) +
            C 1 * (C (1 / 3 : ℚ) * (C 4 * X - 1)))
          = C ((2 : ℚ) ^ 4) * X ^ 3 - (C 10 * C (1 / 3 : ℚ) * C 6) * X ^ 2 +
              (C 10 * C (1 / 3 : ℚ) * C 4 - C 1 * C (1 / 3 : ℚ) * C 4) * X -
              (C 10 * C (1 / 3 : ℚ) - C 1 * C (1 / 3 : ℚ)) := by ring
      _ = C 16 * X ^ 3 - C 20 * X ^ 2 + C 12 * X - C 3 := by
            simp only [← C_mul, ← C_sub]
            norm_num

/-- Faulhaber factorization of the sum of ninth powers in terms of `oddFaulhaberPoly 4`. -/
theorem sum_Icc_pow_nine (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 9 =
      (oddFaulhaberPoly 4).eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 := by
  have hrec := powerSum_succ_eq_sub_iterated (R := ℚ) 8 n
  have hiter :
      ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, (l : ℚ) ^ 8 =
        (-3 * (∑ k ∈ Icc 1 n, (k : ℚ)) + 20 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 3) -
          42 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 5) + 60 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 7) +
          45 * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 8) + 10 * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 9) / 90 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => sum_Icc_pow_eight_expanded k
  rw [hiter] at hrec
  have hstep :
      (10 / 9 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 9 =
        ((2 * n + 1 : ℚ) / 2) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 8) +
          (1 / 30 : ℚ) * (∑ k ∈ Icc 1 n, (k : ℚ)) -
          (2 / 9 : ℚ) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 3) +
          (7 / 15 : ℚ) * (∑ k ∈ Icc 1 n, (k : ℚ) ^ 5) -
          (2 / 3 : ℚ) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 7 := by
    linear_combination hrec
  rw [sum_Icc_pow_eight, mul_left_comm, mul_sum_Icc_sq_eq, sum_Icc_pow_seven, sum_Icc_pow_five,
    sum_Icc_cube, ← tri_eq_sum_Icc, evenFaulhaberPoly_four, oddFaulhaberPoly_three,
    oddFaulhaberPoly_two] at hstep
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one] at hstep
  rw [oddFaulhaberPoly_four, sum_Icc_cube]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
  linear_combination (9 / 10 : ℚ) * hstep

/-- Factored closed form for the sum of ninth powers. -/
theorem sum_Icc_pow_nine_factored (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 9 =
      (2 * ((n : ℚ) * (n + 1)) ^ 3 - 5 * ((n : ℚ) * (n + 1)) ^ 2 +
        6 * ((n : ℚ) * (n + 1)) - 3) / 5 * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 := by
  rw [sum_Icc_pow_nine, oddFaulhaberPoly_four]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
  rw [tri_def]
  ring

/-- Expanded polynomial form of the sum of ninth powers. -/
theorem sum_Icc_pow_nine_expanded (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 9 =
      (-3 * (n : ℚ) ^ 2 + 10 * n ^ 4 - 14 * n ^ 6 + 15 * n ^ 8 + 10 * n ^ 9 + 2 * n ^ 10) /
        20 := by
  rw [sum_Icc_pow_nine_factored, sum_Icc_cube_expanded]
  ring

end Papers.arxiv_1608_04006
