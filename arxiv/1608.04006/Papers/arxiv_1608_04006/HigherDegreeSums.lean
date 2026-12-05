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
public import Papers.arxiv_1608_04006.LowDegreeSums
public import Papers.arxiv_1608_04006.GeneralFaulhaber

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Higher-Degree Faulhaber Relations and Binomial Identities

Explicit polynomial linear relations, divisibility observations, higher-degree Faulhaber formulas
(`E_{10}`, `O_{11}`, `E_{12}`, `O_{13}`, `E_{14}`, `E_{16}`), Pascal-triangle identities, and
numerical checks from Parts 3–4 and Section 23 (Final Remarks) of *Induction and Analogy in a
Problem of Finite Sums* (`arXiv:1608.04006v2`).

All results are proved unconditionally under standard Lean axioms from the Pascal-triangle
recurrences and general Faulhaber identities established in `Basic.lean`, `LowDegreeSums.lean`,
and `GeneralFaulhaber.lean`.

## Main declarations

- Low-degree polynomial relations and recast forms: `even_rel_two`, `even_rel_three`,
  `even_rel_four`, `odd_rel_two`, `odd_rel_three`, `odd_rel_four`,
  `evenFaulhaberPoly_three_recast`, `evenFaulhaberPoly_four_recast`,
  `oddFaulhaberPoly_three_recast`, `oddFaulhaberPoly_four_recast`.
- Tenth powers (`E_{10}`): `e8_dvd_three_of_system`, `e6_dvd_seven_of_system`, `even_rel_five`,
  `evenFaulhaberPoly_five`, `sum_Icc_pow_ten`, `sum_Icc_pow_ten_div`, `sum_Icc_pow_ten_check`.
- Eleventh powers (`O_{11}`): `o9_dvd_five_of_system`, `b3_even_of_system`, `odd_rel_five`,
  `oddFaulhaberPoly_five`, `sum_Icc_pow_eleven`, `sum_Icc_pow_eleven_div`,
  `sum_Icc_pow_eleven_check`.
- Pascal-triangle summation identities: `sum_Icc_id_eq_choose`, `sum_Icc_sq_eq_choose`,
  `iterated_sum_Icc_id_eq_choose`, `iterated_sum_Icc_sq_eq_choose`, `sec19_sum_id_five`,
  `sec19_sum_sq_five`, `sec19_iterated_sum_id_five`, `sec19_iterated_sum_sq_five`.
- Twelfth and thirteenth powers (`E_{12}`, `O_{13}`): `even_rel_six`, `evenFaulhaberPoly_six`,
  `sum_Icc_pow_twelve`, `sum_Icc_pow_twelve_check`, `odd_rel_six`, `oddFaulhaberPoly_six`,
  `sum_Icc_pow_thirteen`, `sum_Icc_pow_thirteen_check`.
- Higher recurrences (`E_{14}`, `E_{16}`): `even_rel_seven`, `even_rel_eight`.

## Source correspondence

- `main.tex` Section 14, Eqs. (24)–(27) and (29)–(32), and Section 16: `even_rel_two` through
  `odd_rel_four` and the four `*_recast` identities.
- `main.tex` Section 15.1, Eqs. (38) and (45)–(47): `e8_dvd_three_of_system`,
  `e6_dvd_seven_of_system`, `even_rel_five`, `evenFaulhaberPoly_five`, `sum_Icc_pow_ten`,
  `sum_Icc_pow_ten_div`, `sum_Icc_pow_ten_check`.
- `main.tex` Section 15.2, Eqs. (57) and (60)–(62): `o9_dvd_five_of_system`, `b3_even_of_system`,
  `odd_rel_five`, `oddFaulhaberPoly_five`, `sum_Icc_pow_eleven`, `sum_Icc_pow_eleven_div`,
  `sum_Icc_pow_eleven_check`.
- `main.tex` Sections 18–19: `sum_Icc_id_eq_choose`, `sum_Icc_sq_eq_choose`,
  `iterated_sum_Icc_id_eq_choose`, `iterated_sum_Icc_sq_eq_choose`, and `sec19_*`.
- `main.tex` Section 20, Eqs. (67)–(74): `even_rel_six`, `evenFaulhaberPoly_six`,
  `sum_Icc_pow_twelve`, `sum_Icc_pow_twelve_check`, `odd_rel_six`, `oddFaulhaberPoly_six`,
  `sum_Icc_pow_thirteen`, `sum_Icc_pow_thirteen_check`.
- `main.tex` Section 23, Eq. (75): `even_rel_seven`, `even_rel_eight`.

## Formalization notes

In `main.tex` Section 15.2 (item 2 following Eq. (57), line 1864), the algebraic rearrangement of
`4 * o_9 - 2 * o_7 = b_3` reverses the sign inside the parenthesis as `2 * (o_7 - 2 * o_9) = b_3`;
`b3_even_of_system` proves the intended parity consequence `(2 : ℤ) ∣ b3` using the
sign-consistent factorization `b3 = 2 * (2 * o9 - o7)`.
-/

public section

namespace Papers.arxiv_1608_04006

open Finset Polynomial

private theorem ofNat_ne_zero_poly (n : ℕ) [h : n.AtLeastTwo] :
    (OfNat.ofNat n : ℚ[X]) ≠ 0 := by
  rw [← map_ofNat C n]
  refine C_ne_zero.mpr ?_
  have h2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast h.prop
  have hEq : (OfNat.ofNat n : ℚ) = (n : ℚ) := (Nat.cast_ofNat (R := ℚ)).symm
  linarith

private theorem ofNat_mul_C_eq (n k : ℕ) [n.AtLeastTwo] [k.AtLeastTwo] {q : ℚ}
    (h : (OfNat.ofNat n : ℚ) * q = OfNat.ofNat k) :
    (OfNat.ofNat n : ℚ[X]) * C q = OfNat.ofNat k := by
  rw [← map_ofNat C n, ← C_mul, h, map_ofNat]

/-! ### Low-degree polynomial relations and recast expressions -/

/-- Linear relation relating `evenFaulhaberPoly 1` (`E_2`) and `evenFaulhaberPoly 2` (`E_4`). -/
theorem even_rel_two :
    evenFaulhaberPoly 1 + C 5 * evenFaulhaberPoly 2 = C 6 * X := by
  have h := mul_evenFaulhaberPoly_rec (m := 2) (by decide)
  rw [show (2 / 2 : ℕ) = 1 by decide, Icc_self, sum_singleton,
    show evenCoeff 2 1 = 1 by rw [evenCoeff_def]; decide] at h
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, pow_one,
    map_one, one_mul] at h
  have h6 : C (3 * (2 : ℚ)) = C 6 := by norm_num
  rw [h6] at h
  linear_combination h

/-- Linear relation relating `evenFaulhaberPoly 2` (`E_4`) and `evenFaulhaberPoly 3` (`E_6`). -/
theorem even_rel_three :
    C 5 * evenFaulhaberPoly 2 + C 7 * evenFaulhaberPoly 3 = C 12 * X ^ 2 := by
  have h := mul_evenFaulhaberPoly_rec (m := 3) (by decide)
  rw [show (3 / 2 : ℕ) = 1 by decide, Icc_self, sum_singleton,
    show evenCoeff 3 1 = 5 by rw [evenCoeff_def]; decide] at h
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat] at h
  have h12 : C (3 * (2 : ℚ) ^ 2) = C 12 := by norm_num
  rw [h12] at h
  linear_combination h

/-- Linear relation relating `evenFaulhaberPoly 2`, `3`, and `4` (`E_4`, `E_6`, `E_8`). -/
theorem even_rel_four :
    evenFaulhaberPoly 2 + C 14 * evenFaulhaberPoly 3 + C 9 * evenFaulhaberPoly 4 =
      C 24 * X ^ 3 := by
  have h := mul_evenFaulhaberPoly_rec (m := 4) (by decide)
  rw [show (4 / 2 : ℕ) = 2 by decide, sum_Icc_succ_top, Icc_self, sum_singleton,
    show evenCoeff 4 1 = 14 by rw [evenCoeff_def]; decide,
    show evenCoeff 4 2 = 1 by rw [evenCoeff_def]; decide] at h
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, map_one,
    one_mul] at h
  have h24 : C (3 * (2 : ℚ) ^ 3) = C 24 := by norm_num
  rw [h24] at h
  linear_combination h

/-- Linear relation relating `oddFaulhaberPoly 1` (`O_3`) and `oddFaulhaberPoly 2` (`O_5`). -/
theorem odd_rel_two :
    oddFaulhaberPoly 1 + C 3 * oddFaulhaberPoly 2 = C 4 * X := by
  have h := mul_oddFaulhaberPoly_rec (m := 2) (by decide)
  rw [show (2 / 2 : ℕ) = 1 by decide, Icc_self, sum_singleton,
    show oddCoeff 2 1 = 1 by rw [oddCoeff_def]; decide] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, pow_one, map_one,
    one_mul] at h
  have h4 : C ((2 : ℚ) ^ 2) = C 4 := by norm_num
  rw [h4] at h
  linear_combination h

/-- Linear relation relating `oddFaulhaberPoly 2` (`O_5`) and `oddFaulhaberPoly 3` (`O_7`). -/
theorem odd_rel_three :
    C 4 * oddFaulhaberPoly 2 + C 4 * oddFaulhaberPoly 3 = C 8 * X ^ 2 := by
  have h := mul_oddFaulhaberPoly_rec (m := 3) (by decide)
  rw [show (3 / 2 : ℕ) = 1 by decide, Icc_self, sum_singleton,
    show oddCoeff 3 1 = 4 by rw [oddCoeff_def]; decide] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat] at h
  have h8 : C ((2 : ℚ) ^ 3) = C 8 := by norm_num
  rw [h8] at h
  linear_combination h

/-- Linear relation relating `oddFaulhaberPoly 2`, `3`, and `4` (`O_5`, `O_7`, `O_9`). -/
theorem odd_rel_four :
    oddFaulhaberPoly 2 + C 10 * oddFaulhaberPoly 3 + C 5 * oddFaulhaberPoly 4 =
      C 16 * X ^ 3 := by
  have h := mul_oddFaulhaberPoly_rec (m := 4) (by decide)
  rw [show (4 / 2 : ℕ) = 2 by decide, sum_Icc_succ_top, Icc_self, sum_singleton,
    show oddCoeff 4 1 = 10 by rw [oddCoeff_def]; decide,
    show oddCoeff 4 2 = 1 by rw [oddCoeff_def]; decide] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, map_one, one_mul] at h
  have h16 : C ((2 : ℚ) ^ 4) = C 16 := by norm_num
  rw [h16] at h
  linear_combination h

/-- Recast form expressing `7 * E_6` in terms of `X ^ 2` and `E_4`. -/
theorem evenFaulhaberPoly_three_recast :
    C 7 * evenFaulhaberPoly 3 = C 12 * X ^ 2 - C 5 * evenFaulhaberPoly 2 := by
  linear_combination even_rel_three

/-- Recast form expressing `9 * E_8` in terms of `X ^ 3`, `X ^ 2`, and `E_4`. -/
theorem evenFaulhaberPoly_four_recast :
    C 9 * evenFaulhaberPoly 4 =
      C 24 * X ^ 3 - C 24 * X ^ 2 + C 9 * evenFaulhaberPoly 2 := by
  have h3 := evenFaulhaberPoly_three_recast
  have h4 := even_rel_four
  simp only [map_ofNat] at h3 h4 ⊢
  linear_combination h4 - 2 * h3

/-- Recast form expressing `4 * O_7` in terms of `X ^ 2` and `O_5`. -/
theorem oddFaulhaberPoly_three_recast :
    C 4 * oddFaulhaberPoly 3 = C 8 * X ^ 2 - C 4 * oddFaulhaberPoly 2 := by
  linear_combination odd_rel_three

/-- Recast form expressing `5 * O_9` in terms of `X ^ 3`, `X ^ 2`, and `O_5`. -/
theorem oddFaulhaberPoly_four_recast :
    C 5 * oddFaulhaberPoly 4 =
      C 16 * X ^ 3 - C 20 * X ^ 2 + C 9 * oddFaulhaberPoly 2 := by
  have h3 := oddFaulhaberPoly_three_recast
  have h4 := odd_rel_four
  simp only [map_ofNat] at h3 h4 ⊢
  have h2 : (2 : ℚ[X]) * (5 * oddFaulhaberPoly 4) =
      2 * (16 * X ^ 3 - 20 * X ^ 2 + 9 * oddFaulhaberPoly 2) := by
    linear_combination 2 * h4 - 5 * h3
  exact mul_left_cancel₀ (ofNat_ne_zero_poly 2) h2

/-! ### Tenth powers (`E_{10}`) -/

/-- Divisibility consequence of `(8 / 3) * e8 = a2` for integers `e8` and `a2`:
`3 ∣ e8` and `8 ∣ a2`. -/
theorem e8_dvd_three_of_system {e8 a2 : ℤ} (h : (8 / 3 : ℚ) * e8 = a2) :
    (3 : ℤ) ∣ e8 ∧ (8 : ℤ) ∣ a2 := by
  have hq : (8 : ℚ) * e8 = 3 * a2 := by linarith
  have hz : (8 : ℤ) * e8 = 3 * a2 := by exact_mod_cast hq
  exact ⟨⟨3 * e8 - a2, by linarith⟩, ⟨3 * e8 - a2, by linarith⟩⟩

/-- Divisibility consequence of `-(12 / 7) * e6 + (8 / 3) * e8 = a3` for integers `e6`, `e8`,
and `a3`: `7 ∣ e6`. -/
theorem e6_dvd_seven_of_system {e6 e8 a3 : ℤ}
    (h : -(12 / 7 : ℚ) * e6 + (8 / 3 : ℚ) * e8 = a3) :
    (7 : ℤ) ∣ e6 := by
  have hq : -(36 : ℚ) * e6 + 56 * e8 = 21 * a3 := by linarith
  have hz : -(36 : ℤ) * e6 + 56 * e8 = 21 * a3 := by exact_mod_cast hq
  exact ⟨8 * e8 - 3 * a3 - 5 * e6, by linarith⟩

/-- Linear recurrence relation relating `E_6`, `E_8`, and `E_{10}`. -/
theorem even_rel_five :
    C 7 * evenFaulhaberPoly 3 + C 30 * evenFaulhaberPoly 4 + C 11 * evenFaulhaberPoly 5 =
      C 48 * X ^ 4 := by
  have h := mul_evenFaulhaberPoly_rec (m := 5) (by decide)
  rw [show (5 / 2 : ℕ) = 2 by decide, sum_Icc_succ_top, Icc_self, sum_singleton,
    show evenCoeff 5 1 = 30 by rw [evenCoeff_def]; decide,
    show evenCoeff 5 2 = 7 by rw [evenCoeff_def]; decide] at h
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat] at h
  have h48 : C (3 * (2 : ℚ) ^ 4) = C 48 := by norm_num
  rw [h48] at h
  linear_combination h

/-- Explicit polynomial formula for `evenFaulhaberPoly 5` (`E_{10}`) in terms of `X` and `E_4`. -/
theorem evenFaulhaberPoly_five :
    evenFaulhaberPoly 5 =
      C (1 / 11 : ℚ) *
        (C 48 * X ^ 4 - C 80 * X ^ 3 + C 68 * X ^ 2 - C 25 * evenFaulhaberPoly 2) := by
  have h3 := evenFaulhaberPoly_three_recast
  have h4 := evenFaulhaberPoly_four_recast
  have h5 := even_rel_five
  simp only [map_ofNat] at h3 h4 h5 ⊢
  have h33 : (3 : ℚ[X]) * (11 * evenFaulhaberPoly 5) =
      3 * (48 * X ^ 4 - 80 * X ^ 3 + 68 * X ^ 2 - 25 * evenFaulhaberPoly 2) := by
    linear_combination 3 * h5 - 3 * h3 - 10 * h4
  have h11 : (11 : ℚ[X]) * evenFaulhaberPoly 5 =
      48 * X ^ 4 - 80 * X ^ 3 + 68 * X ^ 2 - 25 * evenFaulhaberPoly 2 :=
    mul_left_cancel₀ (ofNat_ne_zero_poly 3) h33
  have hinv : C (1 / 11 : ℚ) * (11 : ℚ[X]) = 1 := by
    rw [← map_ofNat C 11, ← C_mul]
    norm_num
  calc
    evenFaulhaberPoly 5 = (C (1 / 11 : ℚ) * (11 : ℚ[X])) * evenFaulhaberPoly 5 := by
      rw [hinv, one_mul]
    _ = C (1 / 11 : ℚ) * ((11 : ℚ[X]) * evenFaulhaberPoly 5) := by rw [mul_assoc]
    _ = C (1 / 11 : ℚ) *
          (48 * X ^ 4 - 80 * X ^ 3 + 68 * X ^ 2 - 25 * evenFaulhaberPoly 2) := by rw [h11]

/-- Faulhaber factorization of the sum of tenth powers via `evenFaulhaberPoly 5`. -/
theorem sum_Icc_pow_ten (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 10 =
      (evenFaulhaberPoly 5).eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 :=
  sum_Icc_pow_even (m := 5) (by decide) n

/-- Evaluated division form of the tenth-power sum formula for `1 ≤ n`. -/
theorem sum_Icc_pow_ten_div {n : ℕ} (hn : 1 ≤ n) :
    11 * ((∑ k ∈ Icc 1 n, (k : ℚ) ^ 10) / (∑ k ∈ Icc 1 n, (k : ℚ) ^ 2)) =
      48 * tri n ^ 4 - 80 * tri n ^ 3 + 68 * tri n ^ 2 -
        25 * ((1 / 5 : ℚ) * (6 * tri n - 1)) := by
  rw [sum_Icc_pow_even_div (m := 5) (by decide) hn, evenFaulhaberPoly_five, evenFaulhaberPoly_two]
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_one]
  ring

/-- Concrete numerical verification of the sum of tenth powers up to `10`. -/
theorem sum_Icc_pow_ten_check :
    ∑ k ∈ Icc (1 : ℕ) 10, (k : ℚ) ^ 10 = 14914341925 := by
  rw [sum_Icc_pow_ten 10, evenFaulhaberPoly_five, evenFaulhaberPoly_two, sum_Icc_sq, tri_def]
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_one]
  norm_num

/-! ### Eleventh powers (`O_{11}`) -/

/-- Divisibility consequence of `(16 / 5) * o9 = b2` for integers `o9` and `b2`:
`5 ∣ o9` and `16 ∣ b2`. -/
theorem o9_dvd_five_of_system {o9 b2 : ℤ} (h : (16 / 5 : ℚ) * o9 = b2) :
    (5 : ℤ) ∣ o9 ∧ (16 : ℤ) ∣ b2 := by
  have hq : (16 : ℚ) * o9 = 5 * b2 := by linarith
  have hz : (16 : ℤ) * o9 = 5 * b2 := by exact_mod_cast hq
  exact ⟨⟨b2 - 3 * o9, by linarith⟩, ⟨b2 - 3 * o9, by linarith⟩⟩

/-- Parity consequence of `4 * o9 - 2 * o7 = b3` for integers `o7`, `o9`, and `b3`: `2 ∣ b3`. -/
theorem b3_even_of_system {o7 o9 b3 : ℤ} (h : 4 * o9 - 2 * o7 = b3) :
    (2 : ℤ) ∣ b3 :=
  ⟨2 * o9 - o7, by linarith⟩

/-- Linear recurrence relation relating `O_7`, `O_9`, and `O_{11}`. -/
theorem odd_rel_five :
    C 6 * oddFaulhaberPoly 3 + C 20 * oddFaulhaberPoly 4 + C 6 * oddFaulhaberPoly 5 =
      C 32 * X ^ 4 := by
  have h := mul_oddFaulhaberPoly_rec (m := 5) (by decide)
  rw [show (5 / 2 : ℕ) = 2 by decide, sum_Icc_succ_top, Icc_self, sum_singleton,
    show oddCoeff 5 1 = 20 by rw [oddCoeff_def]; decide,
    show oddCoeff 5 2 = 6 by rw [oddCoeff_def]; decide] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat] at h
  have h32 : C ((2 : ℚ) ^ 5) = C 32 := by norm_num
  rw [h32] at h
  linear_combination h

/-- Explicit polynomial formula for `oddFaulhaberPoly 5` (`O_{11}`) in terms of `X` and `O_5`. -/
theorem oddFaulhaberPoly_five :
    oddFaulhaberPoly 5 =
      C (1 / 6 : ℚ) *
        (C 32 * X ^ 4 - C 64 * X ^ 3 + C 68 * X ^ 2 - C 30 * oddFaulhaberPoly 2) := by
  have h3 := oddFaulhaberPoly_three_recast
  have h4 := oddFaulhaberPoly_four_recast
  have h5 := odd_rel_five
  simp only [map_ofNat] at h3 h4 h5 ⊢
  have h12 : (2 : ℚ[X]) * (6 * oddFaulhaberPoly 5) =
      2 * (32 * X ^ 4 - 64 * X ^ 3 + 68 * X ^ 2 - 30 * oddFaulhaberPoly 2) := by
    linear_combination 2 * h5 - 3 * h3 - 8 * h4
  have h6 : (6 : ℚ[X]) * oddFaulhaberPoly 5 =
      32 * X ^ 4 - 64 * X ^ 3 + 68 * X ^ 2 - 30 * oddFaulhaberPoly 2 :=
    mul_left_cancel₀ (ofNat_ne_zero_poly 2) h12
  have hinv : C (1 / 6 : ℚ) * (6 : ℚ[X]) = 1 := by
    rw [← map_ofNat C 6, ← C_mul]
    norm_num
  calc
    oddFaulhaberPoly 5 = (C (1 / 6 : ℚ) * (6 : ℚ[X])) * oddFaulhaberPoly 5 := by
      rw [hinv, one_mul]
    _ = C (1 / 6 : ℚ) * ((6 : ℚ[X]) * oddFaulhaberPoly 5) := by rw [mul_assoc]
    _ = C (1 / 6 : ℚ) *
          (32 * X ^ 4 - 64 * X ^ 3 + 68 * X ^ 2 - 30 * oddFaulhaberPoly 2) := by rw [h6]

/-- Faulhaber factorization of the sum of eleventh powers via `oddFaulhaberPoly 5`. -/
theorem sum_Icc_pow_eleven (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 11 =
      (oddFaulhaberPoly 5).eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 :=
  sum_Icc_pow_odd (m := 5) (by decide) n

/-- Evaluated division form of the eleventh-power sum formula for `1 ≤ n`. -/
theorem sum_Icc_pow_eleven_div {n : ℕ} (hn : 1 ≤ n) :
    6 * ((∑ k ∈ Icc 1 n, (k : ℚ) ^ 11) / (∑ k ∈ Icc 1 n, (k : ℚ) ^ 3)) =
      32 * tri n ^ 4 - 64 * tri n ^ 3 + 68 * tri n ^ 2 -
        30 * ((1 / 3 : ℚ) * (4 * tri n - 1)) := by
  rw [sum_Icc_pow_odd_div (m := 5) (by decide) hn, oddFaulhaberPoly_five, oddFaulhaberPoly_two]
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_one]
  ring

/-- Concrete numerical verification of the sum of eleventh powers up to `9`. -/
theorem sum_Icc_pow_eleven_check :
    ∑ k ∈ Icc (1 : ℕ) 9, (k : ℚ) ^ 11 = 42364319625 := by
  rw [sum_Icc_pow_eleven 9, oddFaulhaberPoly_five, oddFaulhaberPoly_two, sum_Icc_cube, tri_def]
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_one]
  norm_num

/-! ### Pascal-triangle summation identities -/

/-- The sum of the first `n` positive integers equals the binomial coefficient `(n + 1).choose 2`.
-/
theorem sum_Icc_id_eq_choose (n : ℕ) :
    ∑ k ∈ Icc 1 n, k = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top, ih, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]

/-- The sum of the first `n` positive squares equals `(n + 1).choose 3 + (n + 2).choose 3`. -/
theorem sum_Icc_sq_eq_choose (n : ℕ) :
    ∑ k ∈ Icc 1 n, k ^ 2 = (n + 1).choose 3 + (n + 2).choose 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_Icc_succ_top, ih]
    have h1 : 2 * (n + 1).choose 2 = n * (n + 1) := by
      rw [← sum_Icc_id_eq_choose, sum_Icc_id_nat]
    have h2 : 2 * (n + 2).choose 2 = (n + 1) * (n + 2) := by
      rw [← sum_Icc_id_eq_choose (n + 1), sum_Icc_id_nat]
    have hsq : (n + 1).choose 2 + (n + 2).choose 2 = (n + 1) ^ 2 := by
      have hdouble : 2 * ((n + 1).choose 2 + (n + 2).choose 2) = 2 * (n + 1) ^ 2 := by
        calc
          2 * ((n + 1).choose 2 + (n + 2).choose 2)
              = 2 * (n + 1).choose 2 + 2 * (n + 2).choose 2 := by ring
          _ = n * (n + 1) + (n + 1) * (n + 2) := by rw [h1, h2]
          _ = 2 * (n + 1) ^ 2 := by ring
      omega
    have hc1 : (n + 2).choose 3 = (n + 1).choose 2 + (n + 1).choose 3 :=
      Nat.choose_succ_succ (n + 1) 2
    have hc2 : (n + 3).choose 3 = (n + 2).choose 2 + (n + 2).choose 3 :=
      Nat.choose_succ_succ (n + 2) 2
    rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega, hc1, hc2]
    omega

/-- The iterated sum of the first `n` positive integers equals `(n + 2).choose 3`. -/
theorem iterated_sum_Icc_id_eq_choose (n : ℕ) :
    ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, l = (n + 2).choose 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top, ih, sum_Icc_id_eq_choose (n + 1), Nat.choose_succ_succ (n + 2) 2,
      add_comm]

/-- The iterated sum of the first `n` positive squares equals
`(n + 2).choose 4 + (n + 3).choose 4`. -/
theorem iterated_sum_Icc_sq_eq_choose (n : ℕ) :
    ∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k, l ^ 2 = (n + 2).choose 4 + (n + 3).choose 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_Icc_succ_top, ih, sum_Icc_sq_eq_choose (n + 1)]
    have hc1 : (n + 3).choose 4 = (n + 2).choose 3 + (n + 2).choose 4 :=
      Nat.choose_succ_succ (n + 2) 3
    have hc2 : (n + 4).choose 4 = (n + 3).choose 3 + (n + 3).choose 4 :=
      Nat.choose_succ_succ (n + 3) 3
    rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
      show n + 1 + 3 = n + 4 by omega, hc1, hc2]
    omega

/-- Concrete binomial identity for the sum of the first five positive integers. -/
theorem sec19_sum_id_five : ∑ k ∈ Icc 1 5, k = Nat.choose 6 4 := by
  rw [sum_Icc_id_eq_choose 5]
  decide

/-- Concrete binomial identity for the sum of the first five positive squares. -/
theorem sec19_sum_sq_five : ∑ k ∈ Icc 1 5, k ^ 2 = Nat.choose 6 3 + Nat.choose 7 4 := by
  rw [sum_Icc_sq_eq_choose 5]
  decide

/-- Concrete binomial identity for the iterated sum of the first five positive integers. -/
theorem sec19_iterated_sum_id_five :
    ∑ k ∈ Icc 1 5, ∑ l ∈ Icc 1 k, l = Nat.choose 7 4 := by
  rw [iterated_sum_Icc_id_eq_choose 5]
  decide

/-- Concrete binomial identity for the iterated sum of the first five positive squares. -/
theorem sec19_iterated_sum_sq_five :
    ∑ k ∈ Icc 1 5, ∑ l ∈ Icc 1 k, l ^ 2 = Nat.choose 7 3 + Nat.choose 8 4 := by
  rw [iterated_sum_Icc_sq_eq_choose 5]
  decide

/-! ### Twelfth and thirteenth powers (`E_{12}` and `O_{13}`) -/

/-- Linear recurrence relation relating `E_6`, `E_8`, `E_{10}`, and `E_{12}`. -/
theorem even_rel_six :
    evenFaulhaberPoly 3 + C 27 * evenFaulhaberPoly 4 + C 55 * evenFaulhaberPoly 5 +
        C 13 * evenFaulhaberPoly 6 =
      C 96 * X ^ 5 := by
  have h := mul_evenFaulhaberPoly_rec (m := 6) (by decide)
  rw [show (6 / 2 : ℕ) = 3 by decide, sum_Icc_succ_top, sum_Icc_succ_top, Icc_self, sum_singleton,
    show evenCoeff 6 1 = 55 by rw [evenCoeff_def]; decide,
    show evenCoeff 6 2 = 27 by rw [evenCoeff_def]; decide,
    show evenCoeff 6 3 = 1 by rw [evenCoeff_def]; decide] at h
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, map_one,
    one_mul] at h
  have h96 : C (3 * (2 : ℚ) ^ 5) = C 96 := by norm_num
  rw [h96] at h
  linear_combination h

/-- Explicit polynomial formula for `13 * E_{12}` in terms of `X` and `E_4`. -/
theorem evenFaulhaberPoly_six :
    C 13 * evenFaulhaberPoly 6 =
      C 96 * X ^ 5 - C 240 * X ^ 4 + C 328 * X ^ 3 - C (1888 / 7 : ℚ) * X ^ 2 +
        C (691 / 7 : ℚ) * evenFaulhaberPoly 2 := by
  have h3 := evenFaulhaberPoly_three_recast
  have h4 := evenFaulhaberPoly_four_recast
  have h5 : C 11 * evenFaulhaberPoly 5 =
      C 48 * X ^ 4 - C 80 * X ^ 3 + C 68 * X ^ 2 - C 25 * evenFaulhaberPoly 2 := by
    rw [evenFaulhaberPoly_five, ← mul_assoc, ← C_mul]
    norm_num
  have h6 := even_rel_six
  simp only [map_ofNat] at h3 h4 h5 h6 ⊢
  have h7 : (7 : ℚ[X]) * (13 * evenFaulhaberPoly 6) =
      7 * (96 * X ^ 5 - 240 * X ^ 4 + 328 * X ^ 3 - C (1888 / 7 : ℚ) * X ^ 2 +
        C (691 / 7 : ℚ) * evenFaulhaberPoly 2) := by
    have hc1 : (7 : ℚ[X]) * C (1888 / 7 : ℚ) = 1888 := ofNat_mul_C_eq 7 1888 (by norm_num)
    have hc2 : (7 : ℚ[X]) * C (691 / 7 : ℚ) = 691 := ofNat_mul_C_eq 7 691 (by norm_num)
    linear_combination 7 * h6 - h3 - 21 * h4 - 35 * h5 + X ^ 2 * hc1 -
      evenFaulhaberPoly 2 * hc2
  exact mul_left_cancel₀ (ofNat_ne_zero_poly 7) h7

/-- Faulhaber factorization of the sum of twelfth powers via `evenFaulhaberPoly 6`. -/
theorem sum_Icc_pow_twelve (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 12 =
      (evenFaulhaberPoly 6).eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 2 :=
  sum_Icc_pow_even (m := 6) (by decide) n

/-- Concrete numerical verification of the sum of twelfth powers up to `9`. -/
theorem sum_Icc_pow_twelve_check :
    ∑ k ∈ Icc (1 : ℕ) 9, (k : ℚ) ^ 12 = 367428536133 := by
  have htri : tri 9 = 45 := by rw [tri_def]; norm_num
  have heval := congr_arg (Polynomial.eval 45) evenFaulhaberPoly_six
  rw [evenFaulhaberPoly_two] at heval
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one] at heval
  have hE : (evenFaulhaberPoly 6).eval 45 = 83799490697 / 65 := by
    linarith
  rw [sum_Icc_pow_twelve 9, htri, hE, sum_Icc_sq, htri]
  norm_num

/-- Linear recurrence relation relating `O_7`, `O_9`, `O_{11}`, and `O_{13}`. -/
theorem odd_rel_six :
    oddFaulhaberPoly 3 + C 21 * oddFaulhaberPoly 4 + C 35 * oddFaulhaberPoly 5 +
        C 7 * oddFaulhaberPoly 6 =
      C 64 * X ^ 5 := by
  have h := mul_oddFaulhaberPoly_rec (m := 6) (by decide)
  rw [show (6 / 2 : ℕ) = 3 by decide, sum_Icc_succ_top, sum_Icc_succ_top, Icc_self, sum_singleton,
    show oddCoeff 6 1 = 35 by rw [oddCoeff_def]; decide,
    show oddCoeff 6 2 = 21 by rw [oddCoeff_def]; decide,
    show oddCoeff 6 3 = 1 by rw [oddCoeff_def]; decide] at h
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, map_one, one_mul] at h
  have h64 : C ((2 : ℚ) ^ 6) = C 64 := by norm_num
  rw [h64] at h
  linear_combination h

/-- Explicit polynomial formula for `7 * O_{13}` in terms of `X` and `O_5`. -/
theorem oddFaulhaberPoly_six :
    C 7 * oddFaulhaberPoly 6 =
      C 64 * X ^ 5 - C (560 / 3 : ℚ) * X ^ 4 + C (4592 / 15 : ℚ) * X ^ 3 -
        C (944 / 3 : ℚ) * X ^ 2 + C (691 / 5 : ℚ) * oddFaulhaberPoly 2 := by
  have h3 := oddFaulhaberPoly_three_recast
  have h4 := oddFaulhaberPoly_four_recast
  have h5 : C 6 * oddFaulhaberPoly 5 =
      C 32 * X ^ 4 - C 64 * X ^ 3 + C 68 * X ^ 2 - C 30 * oddFaulhaberPoly 2 := by
    rw [oddFaulhaberPoly_five, ← mul_assoc, ← C_mul]
    norm_num
  have h6 := odd_rel_six
  simp only [map_ofNat] at h3 h4 h5 h6 ⊢
  have h60 : (60 : ℚ[X]) * (7 * oddFaulhaberPoly 6) =
      60 * (64 * X ^ 5 - C (560 / 3 : ℚ) * X ^ 4 + C (4592 / 15 : ℚ) * X ^ 3 -
        C (944 / 3 : ℚ) * X ^ 2 + C (691 / 5 : ℚ) * oddFaulhaberPoly 2) := by
    have hc1 : (60 : ℚ[X]) * C (560 / 3 : ℚ) = 11200 := ofNat_mul_C_eq 60 11200 (by norm_num)
    have hc2 : (60 : ℚ[X]) * C (4592 / 15 : ℚ) = 18368 := ofNat_mul_C_eq 60 18368 (by norm_num)
    have hc3 : (60 : ℚ[X]) * C (944 / 3 : ℚ) = 18880 := ofNat_mul_C_eq 60 18880 (by norm_num)
    have hc4 : (60 : ℚ[X]) * C (691 / 5 : ℚ) = 8292 := ofNat_mul_C_eq 60 8292 (by norm_num)
    linear_combination 60 * h6 - 15 * h3 - 252 * h4 - 350 * h5 + X ^ 4 * hc1 - X ^ 3 * hc2 +
      X ^ 2 * hc3 - oddFaulhaberPoly 2 * hc4
  exact mul_left_cancel₀ (ofNat_ne_zero_poly 60) h60

/-- Faulhaber factorization of the sum of thirteenth powers via `oddFaulhaberPoly 6`. -/
theorem sum_Icc_pow_thirteen (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ 13 =
      (oddFaulhaberPoly 6).eval (tri n) * ∑ k ∈ Icc 1 n, (k : ℚ) ^ 3 :=
  sum_Icc_pow_odd (m := 6) (by decide) n

/-- Concrete numerical verification of the sum of thirteenth powers up to `9`. -/
theorem sum_Icc_pow_thirteen_check :
    ∑ k ∈ Icc (1 : ℕ) 9, (k : ℚ) ^ 13 = 3202860761145 := by
  have htri : tri 9 = 45 := by rw [tri_def]; norm_num
  have heval := congr_arg (Polynomial.eval 45) oddFaulhaberPoly_six
  rw [oddFaulhaberPoly_two] at heval
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one] at heval
  have hO : (oddFaulhaberPoly 6).eval 45 = 166074261689 / 105 := by
    linarith
  rw [sum_Icc_pow_thirteen 9, htri, hO, sum_Icc_cube, htri]
  norm_num

/-! ### Higher recurrences (`E_{14}`, `E_{16}`) -/

/-- Linear recurrence relation relating `E_8`, `E_{10}`, `E_{12}`, and `E_{14}`. -/
theorem even_rel_seven :
    C 9 * evenFaulhaberPoly 4 + C 77 * evenFaulhaberPoly 5 + C 91 * evenFaulhaberPoly 6 +
        C 15 * evenFaulhaberPoly 7 =
      C 192 * X ^ 6 := by
  have h := mul_evenFaulhaberPoly_rec (m := 7) (by decide)
  rw [show (7 / 2 : ℕ) = 3 by decide, sum_Icc_succ_top, sum_Icc_succ_top, Icc_self, sum_singleton,
    show evenCoeff 7 1 = 91 by rw [evenCoeff_def]; decide,
    show evenCoeff 7 2 = 77 by rw [evenCoeff_def]; decide,
    show evenCoeff 7 3 = 9 by rw [evenCoeff_def]; decide] at h
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat] at h
  have h192 : C (3 * (2 : ℚ) ^ 6) = C 192 := by norm_num
  rw [h192] at h
  linear_combination h

/-- Linear recurrence relation relating `E_8`, `E_{10}`, `E_{12}`, `E_{14}`, and `E_{16}`. -/
theorem even_rel_eight :
    evenFaulhaberPoly 4 + C 44 * evenFaulhaberPoly 5 + C 182 * evenFaulhaberPoly 6 +
        C 140 * evenFaulhaberPoly 7 + C 17 * evenFaulhaberPoly 8 =
      C 384 * X ^ 7 := by
  have h := mul_evenFaulhaberPoly_rec (m := 8) (by decide)
  rw [show (8 / 2 : ℕ) = 4 by decide, sum_Icc_succ_top, sum_Icc_succ_top, sum_Icc_succ_top,
    Icc_self, sum_singleton,
    show evenCoeff 8 1 = 140 by rw [evenCoeff_def]; decide,
    show evenCoeff 8 2 = 182 by rw [evenCoeff_def]; decide,
    show evenCoeff 8 3 = 44 by rw [evenCoeff_def]; decide,
    show evenCoeff 8 4 = 1 by rw [evenCoeff_def]; decide] at h
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, map_one,
    one_mul] at h
  have h384 : C (3 * (2 : ℚ) ^ 7) = C 384 := by norm_num
  rw [h384] at h
  linear_combination h

end Papers.arxiv_1608_04006
