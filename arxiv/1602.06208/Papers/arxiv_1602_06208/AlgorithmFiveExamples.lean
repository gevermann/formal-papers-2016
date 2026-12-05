module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cilleruelo, Florian Luca, Lewis
   Baxter, "Every positive integer is a sum of three palindromes", arXiv:1602.06208v2,
   https://arxiv.org/abs/1602.06208v2. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1602_06208.AlgorithmFive
import Mathlib.Tactic.NormNum

/-!
# Algorithm V: Worked Decimal Example and Proof-Remark Witnesses

This module formalizes the twenty-digit decimal Fibonacci factorial constant benchmark for
Algorithm V (`algVExampleN`) together with concrete counterexamples and witnesses illustrating two
narrow proof remarks in Section 3.4 of `arXiv:1602.06208v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1602_06208.algVExampleN`, `Papers.arxiv_1602_06208.algVExampleP1`,
  `Papers.arxiv_1602_06208.algVExampleP2`, `Papers.arxiv_1602_06208.algVExampleP3`:
  twenty-digit Fibonacci factorial constant decimal benchmark and its three palindrome summands.
* `Papers.arxiv_1602_06208.algV_example4_matches_algorithm`,
  `Papers.arxiv_1602_06208.algV_example4_correct`: verification that `algVP1`, `algVP2`, and
  `algVP3` reproduce `algVExampleP1`–`algVExampleP3` on `algVExampleN`.
* `Papers.arxiv_1602_06208.algV_case_ii_not_104_counterexample`: base-`5` witness showing that
  the `2 * m - 1` branch of Algorithm V (`assocP1Len g n' = 2 * m - 1`) also occurs on `103…`
  inputs shifting to `102…`.
* `Papers.arxiv_1602_06208.algV_central_digit_gt_three_witness`: base-`6` witness showing that
  the central digits of `p₁` in Algorithm V can reach `5 > 3` while remaining strictly below `g`.

## Source correspondence

* Section 3.4, worked example (`n = 12267420107203532444`): `algVExampleN`, `algVExampleP1`,
  `algVExampleP2`, `algVExampleP3`, `algV_example4_matches_algorithm`, `algV_example4_correct`.
* Section 3.4, proof-remark edge cases: `algV_case_ii_not_104_counterexample`,
  `algV_central_digit_gt_three_witness`.

## Formalization Notes

* In Section 3.4 (`arXiv:1602.06208v2`, line 1017), the proof of Algorithm V Case ii states that
  `assocP1Len g n' = 2 * m - 1` is only possible when `n` begins with `104…` and `n'` begins
  with `103…`. In fact, a Type B.2 number starting with `103…` (and matching `δ_0 = 3`) shifts
  to a Type A.5 number starting with `102…` whose associated leading palindrome likewise has length
  `2 * m - 1` (`algV_case_ii_not_104_counterexample`), where the same extended B.1-style
  Algorithm IV still succeeds (`algIV_b1_ext_correct`).
* In Section 3.4 (`arXiv:1602.06208v2`, line 1011), the proof states that after Algorithm IV the
  central digits of `p₁'` lie in `{0, 1}` so those of `p₁ = p₁' + k * s` are at most `3`. Under
  Adjustment IV.4.iii.a (as well as IV.2.ii.b, IV.2.iii.b, IV.4.iii.b, IV.5.iii.b, IV.5.iv.a,
  IV.5.v.a), the central digits of `p₁'` can take value `2` or `g - 2`, so the central digits of
  `p₁` can exceed `3` (`algV_central_digit_gt_three_witness`), while remaining `< g` because `k = 2`
  forces `δ'_{m-1} ∈ {g - 1, g - 2}` and restricts `p₁'` central digits to `≤ 2`.
-/

public section

namespace Papers.arxiv_1602_06208

/-! ### Twenty-Digit Decimal Fibonacci Factorial Constant Worked Example -/

/-- Target twenty-digit decimal integer `n = 12267420107203532444` (first `20` digits of the
Fibonacci factorial constant) for the Algorithm V decimal benchmark. -/
def algVExampleN : ℕ := 12267420107203532444

/-- First decimal palindrome `p₁ = 11310000111100001311` for the twenty-digit Fibonacci factorial
constant benchmark. -/
def algVExampleP1 : ℕ := 11310000111100001311

/-- Second decimal palindrome `p₂ = 915785072270587519` for the twenty-digit Fibonacci factorial
constant benchmark. -/
def algVExampleP2 : ℕ := 915785072270587519

/-- Third decimal palindrome `p₃ = 41634923832943614` for the twenty-digit Fibonacci factorial
constant benchmark. -/
def algVExampleP3 : ℕ := 41634923832943614

private def algVExampleShiftedN : ℕ := 12267420096203532444

private lemma digits_algVExampleN :
    Nat.digits 10 algVExampleN =
      [4, 4, 4, 2, 3, 5, 3, 0, 2, 7, 0, 1, 0, 2, 4, 7, 6, 2, 2, 1] := by
  have h : algVExampleN = Nat.ofDigits 10
      [4, 4, 4, 2, 3, 5, 3, 0, 2, 7, 0, 1, 0, 2, 4, 7, 6, 2, 2, 1] := by
    norm_num [algVExampleN, Nat.ofDigits]
  rw [h]
  exact Nat.digits_ofDigits 10 (by norm_num) _ (fun d hd ↦ by simp at hd; omega) (by simp)

private lemma digit_algVExampleN (k : ℕ) :
    digit 10 algVExampleN k =
      ([4, 4, 4, 2, 3, 5, 3, 0, 2, 7, 0, 1, 0, 2, 4, 7, 6, 2, 2, 1] : List ℕ).getD k 0 := by
  rw [digit_def, ← Nat.getD_digits algVExampleN k (by decide), digits_algVExampleN]

private lemma classifyType_algVExampleN :
    (Nat.digits 10 algVExampleN).length = 20 ∧ classifyType 10 algVExampleN = .B5 := by
  have hlen : (Nat.digits 10 algVExampleN).length = 20 := by rw [digits_algVExampleN]; rfl
  refine ⟨hlen, ?_⟩
  have hspec := classifyType_spec (g := 10) (n := algVExampleN) (by decide) (by rw [hlen]; decide)
  dsimp only at hspec
  have hd19 : digit 10 algVExampleN 19 = 1 := by rw [digit_algVExampleN]; rfl
  have hd18 : digit 10 algVExampleN 18 = 2 := by rw [digit_algVExampleN]; rfl
  have hd17 : digit 10 algVExampleN 17 = 2 := by rw [digit_algVExampleN]; rfl
  have hd0 : digit 10 algVExampleN 0 = 4 := by rw [digit_algVExampleN]; rfl
  cases hc : classifyType 10 algVExampleN <;>
    first | rfl | (simp only [hc, hlen, Nat.reduceSub, hd19, hd18, hd17, hd0] at hspec; omega)

private lemma digits_algVExampleShiftedN :
    Nat.digits 10 algVExampleShiftedN =
      [4, 4, 4, 2, 3, 5, 3, 0, 2, 6, 9, 0, 0, 2, 4, 7, 6, 2, 2, 1] := by
  have h : algVExampleShiftedN = Nat.ofDigits 10
      [4, 4, 4, 2, 3, 5, 3, 0, 2, 6, 9, 0, 0, 2, 4, 7, 6, 2, 2, 1] := by
    norm_num [algVExampleShiftedN, Nat.ofDigits]
  rw [h]
  exact Nat.digits_ofDigits 10 (by norm_num) _ (fun d hd ↦ by simp at hd; omega) (by simp)

private lemma digit_algVExampleShiftedN (k : ℕ) :
    digit 10 algVExampleShiftedN k =
      ([4, 4, 4, 2, 3, 5, 3, 0, 2, 6, 9, 0, 0, 2, 4, 7, 6, 2, 2, 1] : List ℕ).getD k 0 := by
  rw [digit_def, ← Nat.getD_digits algVExampleShiftedN k (by decide), digits_algVExampleShiftedN]

private lemma classifyType_algVExampleShiftedN :
    (Nat.digits 10 algVExampleShiftedN).length = 20 ∧
      classifyType 10 algVExampleShiftedN = .B5 := by
  have hlen : (Nat.digits 10 algVExampleShiftedN).length = 20 := by
    rw [digits_algVExampleShiftedN]; rfl
  refine ⟨hlen, ?_⟩
  have hspec :=
    classifyType_spec (g := 10) (n := algVExampleShiftedN) (by decide) (by rw [hlen]; decide)
  dsimp only at hspec
  have hd19 : digit 10 algVExampleShiftedN 19 = 1 := by rw [digit_algVExampleShiftedN]; rfl
  have hd18 : digit 10 algVExampleShiftedN 18 = 2 := by rw [digit_algVExampleShiftedN]; rfl
  have hd17 : digit 10 algVExampleShiftedN 17 = 2 := by rw [digit_algVExampleShiftedN]; rfl
  have hd0 : digit 10 algVExampleShiftedN 0 = 4 := by rw [digit_algVExampleShiftedN]; rfl
  cases hc : classifyType 10 algVExampleShiftedN <;>
    first | rfl | (simp only [hc, hlen, Nat.reduceSub, hd19, hd18, hd17, hd0] at hspec; omega)

private lemma algVK_and_shifted_algVExampleN :
    assocP1Len 10 algVExampleN = 20 ∧
      algVK 10 algVExampleN = 1 ∧
      algVShiftedN 10 algVExampleN = algVExampleShiftedN := by
  obtain ⟨hlen, htype⟩ := classifyType_algVExampleN
  have hL : assocP1Len 10 algVExampleN = 20 := by rw [assocP1Len_def, htype, hlen]
  have hn1 : algVExampleN - algVShift 10 10 = algVExampleShiftedN := by
    norm_num [algVExampleN, algVExampleShiftedN, algVShift_def]
  have hd9 : digit 10 algVExampleShiftedN 9 = 6 := by rw [digit_algVExampleShiftedN]; rfl
  have hd10 : digit 10 algVExampleShiftedN 10 = 9 := by rw [digit_algVExampleShiftedN]; rfl
  have hk : algVK 10 algVExampleN = 1 := by
    rw [algVK_def]
    dsimp only
    rw [hL, show 20 / 2 = 10 by rfl, hn1, show 10 - 1 = 9 by rfl, hd9, hd10]
    decide
  have hshift : algVShiftedN 10 algVExampleN = algVExampleShiftedN := by
    rw [algVShiftedN_def, hL, show 20 / 2 = 10 by rfl, hk, Nat.one_mul, hn1]
  exact ⟨hL, hk, hshift⟩

private lemma example4_step_ge3 (i xp zp cp x y z c : ℕ) (hi3 : 3 ≤ i) (him : i ≤ 9)
    (hxp : algIVX 10 algVExampleShiftedN 10 (i - 1) = xp)
    (hzp : algIVZ 10 algVExampleShiftedN 10 (i - 1) = zp)
    (hcp : algIVC 10 algVExampleShiftedN 10 (i - 1) = cp)
    (hx : (if zp + 1 ≤ digit 10 algVExampleShiftedN (20 - i - 2) then 1 else 0) = x)
    (hy : modDigit 10 ((digit 10 algVExampleShiftedN (20 - i - 2) : ℤ) - (zp : ℤ) - 1) = y)
    (hz : modDigit 10 ((digit 10 algVExampleShiftedN (i - 1) : ℤ) - (xp : ℤ) - (y : ℤ) -
      (cp : ℤ)) = z)
    (hc : (xp + y + z + cp - digit 10 algVExampleShiftedN (i - 1)) / 10 = c) :
    algIVX 10 algVExampleShiftedN 10 i = x ∧ algIVY 10 algVExampleShiftedN 10 i = y ∧
      algIVZ 10 algVExampleShiftedN 10 i = z ∧ algIVC 10 algVExampleShiftedN 10 i = c := by
  have ex : algIVX 10 algVExampleShiftedN 10 i = x := by
    rw [algIVX_of_ge_three_le hi3 him, hzp]; exact hx
  have ey : algIVY 10 algVExampleShiftedN 10 i = y := by
    rw [algIVY_of_ge_two_le (by omega) him, hzp]; exact hy
  have ez : algIVZ 10 algVExampleShiftedN 10 i = z := by
    rw [algIVZ_of_ge_two_le (by omega) him, hxp, ey, hcp]; exact hz
  have ec : algIVC 10 algVExampleShiftedN 10 i = c := by
    rw [algIVC_of_ge_two_le (by omega) him, hxp, ey, ez, hcp]; exact hc
  exact ⟨ex, ey, ez, ec⟩

/-- Running `algVP1`, `algVP2`, and `algVP3` on `algVExampleN` in base `10` produces the exact
three decimal palindromes of the Fibonacci factorial constant benchmark. -/
theorem algV_example4_matches_algorithm :
    algVP1 10 algVExampleN = algVExampleP1 ∧
      algVP2 10 algVExampleN = algVExampleP2 ∧
      algVP3 10 algVExampleN = algVExampleP3 := by
  obtain ⟨hL, hk, hshift⟩ := algVK_and_shifted_algVExampleN
  obtain ⟨hlen', htype'⟩ := classifyType_algVExampleShiftedN
  have hL' : assocP1Len 10 algVExampleShiftedN = 20 := by rw [assocP1Len_def, htype', hlen']
  have hA'_false : (classifyType 10 algVExampleShiftedN).isTypeA = false := by simp [htype']
  have hinitX : initX1 10 algVExampleShiftedN = 1 := by
    rw [initX1_def, hlen', htype']; simp [digit_algVExampleShiftedN]
  have hinitY : initY1 10 algVExampleShiftedN = 9 := by
    rw [initY1_def, hlen', htype']
  have hinitZ : initZ1 10 algVExampleShiftedN = 4 := by
    rw [initZ1_def, hlen', htype']; dsimp only; rw [digit_algVExampleShiftedN]; rfl
  have hc1 : algIVC 10 algVExampleShiftedN 10 1 = 1 := by rw [algIVC_one, hinitY, hinitZ]
  have hx2 : algIVX 10 algVExampleShiftedN 10 2 = 3 := by
    rw [algIVX_two, hinitY, hinitZ]; simp [digit_algVExampleShiftedN, modDigit_def]
  have hy2 : algIVY 10 algVExampleShiftedN 10 2 = 1 := by
    rw [algIVY_two, hinitZ]; simp [digit_algVExampleShiftedN, modDigit_def]
  have hz2 : algIVZ 10 algVExampleShiftedN 10 2 = 1 := by
    rw [algIVZ_two, hinitX, hy2, hc1]; simp [digit_algVExampleShiftedN, modDigit_def]
  have hc2 : algIVC 10 algVExampleShiftedN 10 2 = 0 := by
    rw [algIVC_two, hinitX, hy2, hz2, hc1]; simp [digit_algVExampleShiftedN]
  obtain ⟨hx3, hy3, hz3, hc3⟩ := example4_step_ge3 3 3 1 0 1 5 6 1 (by decide) (by decide)
    hx2 hz2 hc2 (by simp [digit_algVExampleShiftedN])
    (by simp [digit_algVExampleShiftedN, modDigit_def])
    (by simp [digit_algVExampleShiftedN, modDigit_def]) (by simp [digit_algVExampleShiftedN])
  obtain ⟨hx4, hy4, hz4, hc4⟩ := example4_step_ge3 4 1 6 1 0 7 3 1 (by decide) (by decide)
    hx3 hz3 hc3 (by simp [digit_algVExampleShiftedN])
    (by simp [digit_algVExampleShiftedN, modDigit_def])
    (by simp [digit_algVExampleShiftedN, modDigit_def]) (by simp [digit_algVExampleShiftedN])
  obtain ⟨hx5, hy5, hz5, hc5⟩ := example4_step_ge3 5 0 3 1 0 8 4 1 (by decide) (by decide)
    hx4 hz4 hc4 (by simp [digit_algVExampleShiftedN])
    (by simp [digit_algVExampleShiftedN, modDigit_def])
    (by simp [digit_algVExampleShiftedN, modDigit_def]) (by simp [digit_algVExampleShiftedN])
  obtain ⟨hx6, hy6, hz6, hc6⟩ := example4_step_ge3 6 0 4 1 0 5 9 1 (by decide) (by decide)
    hx5 hz5 hc5 (by simp [digit_algVExampleShiftedN])
    (by simp [digit_algVExampleShiftedN, modDigit_def])
    (by simp [digit_algVExampleShiftedN, modDigit_def]) (by simp [digit_algVExampleShiftedN])
  obtain ⟨hx7, hy7, hz7, hc7⟩ := example4_step_ge3 7 0 9 1 0 0 2 0 (by decide) (by decide)
    hx6 hz6 hc6 (by simp [digit_algVExampleShiftedN])
    (by simp [digit_algVExampleShiftedN, modDigit_def])
    (by simp [digit_algVExampleShiftedN, modDigit_def]) (by simp [digit_algVExampleShiftedN])
  obtain ⟨hx8, hy8, hz8, hc8⟩ := example4_step_ge3 8 0 2 0 1 6 4 1 (by decide) (by decide)
    hx7 hz7 hc7 (by simp [digit_algVExampleShiftedN])
    (by simp [digit_algVExampleShiftedN, modDigit_def])
    (by simp [digit_algVExampleShiftedN, modDigit_def]) (by simp [digit_algVExampleShiftedN])
  obtain ⟨hx9, hy9, hz9, hc9⟩ := example4_step_ge3 9 1 4 1 1 1 9 1 (by decide) (by decide)
    hx8 hz8 hc8 (by simp [digit_algVExampleShiftedN])
    (by simp [digit_algVExampleShiftedN, modDigit_def])
    (by simp [digit_algVExampleShiftedN, modDigit_def]) (by simp [digit_algVExampleShiftedN])
  have hcore : algIVAdjCoreInit 10 algVExampleShiftedN 10
      (initX1 10 algVExampleShiftedN) (initY1 10 algVExampleShiftedN)
      (initZ1 10 algVExampleShiftedN) = ((1, 0), (7, 2), (3, 8)) := by
    rw [algIVAdjCoreInit_def, show 10 - 2 = 8 by rfl, show 10 - 1 = 9 by rfl,
      ← algIVX_def, ← algIVX_def, ← algIVY_def, ← algIVY_def,
      ← algIVZ_def, ← algIVZ_def, ← algIVC_def,
      hx8, hx9, hy8, hy9, hz8, hz9, hc9, algIVAdjCore_def]
    decide
  set p1' : ℕ := 11310000100100001311
  have hp1'_digits : Nat.digits 10 p1' =
      [1, 1, 3, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 3, 1, 1] := by
    have hv : p1' = Nat.ofDigits 10
        [1, 1, 3, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 3, 1, 1] := by
      norm_num [p1', Nat.ofDigits]
    rw [hv]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (fun d hd ↦ by simp at hd; omega) (by simp)
  have hp2_digits : Nat.digits 10 algVExampleP2 =
      [9, 1, 5, 7, 8, 5, 0, 7, 2, 2, 7, 0, 5, 8, 7, 5, 1, 9] := by
    have hv : algVExampleP2 = Nat.ofDigits 10
        [9, 1, 5, 7, 8, 5, 0, 7, 2, 2, 7, 0, 5, 8, 7, 5, 1, 9] := by
      norm_num [algVExampleP2, Nat.ofDigits]
    rw [hv]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (fun d hd ↦ by simp at hd; omega) (by simp)
  have hp3_digits : Nat.digits 10 algVExampleP3 =
      [4, 1, 6, 3, 4, 9, 2, 3, 8, 3, 2, 9, 4, 3, 6, 1, 4] := by
    have hv : algVExampleP3 = Nat.ofDigits 10
        [4, 1, 6, 3, 4, 9, 2, 3, 8, 3, 2, 9, 4, 3, 6, 1, 4] := by
      norm_num [algVExampleP3, Nat.ofDigits]
    rw [hv]
    exact Nat.digits_ofDigits 10 (by norm_num) _ (fun d hd ↦ by simp at hd; omega) (by simp)
  have hadjX_val : ∀ k < 10, (if k = 0 then 1 else
      algIVAdjXInit 10 algVExampleShiftedN 10 (initX1 10 algVExampleShiftedN)
        (initY1 10 algVExampleShiftedN) (initZ1 10 algVExampleShiftedN) k) =
        ([1, 1, 3, 1, 0, 0, 0, 0, 1, 0] : List ℕ).getD k 0 := by
    intro k hk
    rw [algIVAdjXInit_def, hcore, ← algIVX_def]
    interval_cases k <;> simp [hinitX, hx2, hx3, hx4, hx5, hx6, hx7]
  have hadjY_val : ∀ k < 9,
      algIVAdjYInit 10 algVExampleShiftedN 10 (initX1 10 algVExampleShiftedN)
        (initY1 10 algVExampleShiftedN) (initZ1 10 algVExampleShiftedN) (k + 1) =
        ([9, 1, 5, 7, 8, 5, 0, 7, 2] : List ℕ).getD k 0 := by
    intro k hk
    rw [algIVAdjYInit_def, hcore, ← algIVY_def]
    interval_cases k <;> simp [hinitY, hy2, hy3, hy4, hy5, hy6, hy7]
  have hadjZ_val : ∀ k ≤ 8,
      algIVAdjZInit 10 algVExampleShiftedN 10 (initX1 10 algVExampleShiftedN)
        (initY1 10 algVExampleShiftedN) (initZ1 10 algVExampleShiftedN) (k + 1) =
        ([4, 1, 6, 3, 4, 9, 2, 3, 8] : List ℕ).getD k 0 := by
    intro k hk
    rw [algIVAdjZInit_def, hcore, ← algIVZ_def]
    interval_cases k <;> simp [hinitZ, hz2, hz3, hz4, hz5, hz6, hz7]
  have hadjX_lt : ∀ k < 10, (if k = 0 then 1 else
      algIVAdjXInit 10 algVExampleShiftedN 10 (initX1 10 algVExampleShiftedN)
        (initY1 10 algVExampleShiftedN) (initZ1 10 algVExampleShiftedN) k) < 10 := by
    intro k hk; rw [hadjX_val k hk]; interval_cases k <;> decide
  have hadjY_lt : ∀ k < 9,
      algIVAdjYInit 10 algVExampleShiftedN 10 (initX1 10 algVExampleShiftedN)
        (initY1 10 algVExampleShiftedN) (initZ1 10 algVExampleShiftedN) (k + 1) < 10 := by
    intro k hk; rw [hadjY_val k hk]; interval_cases k <;> decide
  have hadjZ_lt : ∀ k ≤ 8,
      algIVAdjZInit 10 algVExampleShiftedN 10 (initX1 10 algVExampleShiftedN)
        (initY1 10 algVExampleShiftedN) (initZ1 10 algVExampleShiftedN) (k + 1) < 10 := by
    intro k hk; rw [hadjZ_val k hk]; interval_cases k <;> decide
  have hp1'_eq : algIVP1 10 algVExampleShiftedN 10 = p1' := by
    refine eq_of_forall_digit_eq (show 2 ≤ 10 by decide) fun i ↦ ?_
    rw [algIVP1_def, algIVP1Init_def, digit_mkEvenPalindrome (by decide) hadjX_lt,
      digit_def, ← Nat.getD_digits p1' i (by decide), hp1'_digits]
    rcases lt_or_ge i 20 with hi | hi
    · rw [ite_eq_left_iff.mpr (by omega), hadjX_val _ (by omega)]
      interval_cases i <;> rfl
    · simp only [not_lt.mpr hi, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
  have hp2_eq : algIVP2 10 algVExampleShiftedN 10 = algVExampleP2 := by
    refine eq_of_forall_digit_eq (show 2 ≤ 10 by decide) fun i ↦ ?_
    rw [algIVP2_def, algIVP2Init_def, show 10 - 1 = 9 by rfl,
      digit_mkEvenPalindrome (by decide) hadjY_lt,
      digit_def, ← Nat.getD_digits algVExampleP2 i (by decide), hp2_digits]
    rcases lt_or_ge i 18 with hi | hi
    · rw [ite_eq_left_iff.mpr (by omega), hadjY_val _ (by omega)]
      interval_cases i <;> rfl
    · simp only [not_lt.mpr hi, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
  have hp3_eq : algIVP3 10 algVExampleShiftedN 10 = algVExampleP3 := by
    refine eq_of_forall_digit_eq (show 2 ≤ 10 by decide) fun i ↦ ?_
    rw [algIVP3_def, algIVP3Init_def, show 10 - 2 = 8 by rfl,
      digit_mkOddPalindrome (by decide) hadjZ_lt,
      digit_def, ← Nat.getD_digits algVExampleP3 i (by decide), hp3_digits]
    rcases lt_or_ge i 17 with hi | hi
    · rw [ite_eq_left_iff.mpr (by omega), hadjZ_val _ (by omega)]
      interval_cases i <;> rfl
    · simp only [not_lt.mpr hi, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
  refine ⟨?_, ?_, ?_⟩
  · rw [algVP1_def]
    simp only [hL, show 20 / 2 = 10 by rfl, show 2 * 10 = 20 by rfl, hshift, hL', ↓reduceIte,
      hA'_false, Bool.false_eq_true, hk, Nat.one_mul, hp1'_eq]
    norm_num [p1', algVShift_def, algVExampleP1]
  · rw [algVP2_def]
    simp only [hL, show 20 / 2 = 10 by rfl, show 2 * 10 = 20 by rfl, hshift, hL', ↓reduceIte,
      hA'_false, Bool.false_eq_true, hp2_eq]
  · rw [algVP3_def]
    simp only [hL, show 20 / 2 = 10 by rfl, show 2 * 10 = 20 by rfl, hshift, hL', ↓reduceIte,
      hA'_false, Bool.false_eq_true, hp3_eq]

/-- Complete verification of the twenty-digit Fibonacci factorial constant benchmark:
`algVExampleN` has `20` decimal digits, Type B.5, is a special number (`δ_10 = 0`) with normal
shifted value `12267420096203532444`, and equals `algVExampleP1 + algVExampleP2 + algVExampleP3`
where the three summands are base-`10` palindromes of exact lengths `20`, `18`, and `17`. -/
theorem algV_example4_correct :
    (Nat.digits 10 algVExampleN).length = 20 ∧
      classifyType 10 algVExampleN = .B5 ∧
      IsSpecialNumber 10 algVExampleN ∧
      algVShiftedN 10 algVExampleN = 12267420096203532444 ∧
      algVExampleP1 ∈ Nat.basePalindromesOfLength 10 20 ∧
      algVExampleP2 ∈ Nat.basePalindromesOfLength 10 18 ∧
      algVExampleP3 ∈ Nat.basePalindromesOfLength 10 17 ∧
      algVExampleN = algVExampleP1 + algVExampleP2 + algVExampleP3 := by
  obtain ⟨hlen, htype⟩ := classifyType_algVExampleN
  obtain ⟨hL, _, hshift⟩ := algVK_and_shifted_algVExampleN
  obtain ⟨hlen', htype'⟩ := classifyType_algVExampleShiftedN
  have hd10 : digit 10 algVExampleN 10 = 0 := by rw [digit_algVExampleN]; rfl
  have hspec_num : IsSpecialNumber 10 algVExampleN := by
    rw [isSpecialNumber_iff, hL, show 20 / 2 = 10 by rfl]
    exact ⟨⟨10, rfl⟩, Or.inr hd10⟩
  have hd9' : digit 10 algVExampleShiftedN 9 ≠ 0 := by rw [digit_algVExampleShiftedN]; decide
  have hd10' : digit 10 algVExampleShiftedN 10 ≠ 0 := by rw [digit_algVExampleShiftedN]; decide
  obtain ⟨_, hp2', hp3', _, _⟩ :=
    algIV_correct (g := 10) (n := algVExampleShiftedN) (m := 10) (by decide) (by decide)
      (by simp [htype']) hlen' hd9' hd10'
  obtain ⟨hp1, _, _, _, _, hsum⟩ :=
    algV_correct (g := 10) (n := algVExampleN) (by decide) (by rw [hlen]; decide) hspec_num
  obtain ⟨e1, e2, e3⟩ := algV_example4_matches_algorithm
  have hL' : assocP1Len 10 algVExampleShiftedN = 20 := by rw [assocP1Len_def, htype', hlen']
  have hA'_false : (classifyType 10 algVExampleShiftedN).isTypeA = false := by simp [htype']
  have he2' : algIVP2 10 algVExampleShiftedN 10 = algVExampleP2 := by
    rw [← e2, algVP2_def]
    simp [hL, hshift, hL', hA'_false]
  have he3' : algIVP3 10 algVExampleShiftedN 10 = algVExampleP3 := by
    rw [← e3, algVP3_def]
    simp [hL, hshift, hL', hA'_false]
  rw [hL, e1] at hp1
  rw [he2'] at hp2'
  rw [he3'] at hp3'
  rw [e1, e2, e3] at hsum
  exact ⟨hlen, htype, hspec_num, hshift, hp1, hp2', hp3', hsum⟩

/-! ### Witnesses for Proof-Remark Edge Cases -/

/-- Base-`5` counterexample (`g = 5`, `n = 87503 = 10300003₅`) showing that the `2 * m - 1`
associated-palindrome-length branch of Algorithm V can also arise when `n` starts with `103…`
(`δ_5 = 3 ≠ 4`) and `n' = n - s = 86753 = 10234003₅` starts with `102…` (`δ'_5 = 2 ≠ 3`), rather
than exclusively `n = 104…` and `n' = 103…`. -/
theorem algV_case_ii_not_104_counterexample :
    (Nat.digits 5 87503).length = 8 ∧
      classifyType 5 87503 = .B2 ∧
      assocP1Len 5 87503 = 8 ∧
      IsSpecialNumber 5 87503 ∧
      digit 5 87503 5 = 3 ∧
      algVK 5 87503 = 1 ∧
      algVShiftedN 5 87503 = 86753 ∧
      classifyType 5 86753 = .A5 ∧
      assocP1Len 5 86753 = 7 ∧
      digit 5 86753 5 = 2 := by
  have hd1 : Nat.digits 5 87503 = [3, 0, 0, 0, 0, 3, 0, 1] := by
    have hv : (87503 : ℕ) = Nat.ofDigits 5 [3, 0, 0, 0, 0, 3, 0, 1] := by norm_num [Nat.ofDigits]
    rw [hv]; exact Nat.digits_ofDigits 5 (by decide) _ (fun d hd ↦ by simp at hd; omega) (by simp)
  have hd2 : Nat.digits 5 86753 = [3, 0, 0, 4, 3, 2, 0, 1] := by
    have hv : (86753 : ℕ) = Nat.ofDigits 5 [3, 0, 0, 4, 3, 2, 0, 1] := by norm_num [Nat.ofDigits]
    rw [hv]; exact Nat.digits_ofDigits 5 (by decide) _ (fun d hd ↦ by simp at hd; omega) (by simp)
  have hdig1 : ∀ k, digit 5 87503 k = ([3, 0, 0, 0, 0, 3, 0, 1] : List ℕ).getD k 0 := fun k ↦ by
    rw [digit_def, ← Nat.getD_digits 87503 k (by decide), hd1]
  have hdig2 : ∀ k, digit 5 86753 k = ([3, 0, 0, 4, 3, 2, 0, 1] : List ℕ).getD k 0 := fun k ↦ by
    rw [digit_def, ← Nat.getD_digits 86753 k (by decide), hd2]
  have hlen1 : (Nat.digits 5 87503).length = 8 := by rw [hd1]; rfl
  have hlen2 : (Nat.digits 5 86753).length = 8 := by rw [hd2]; rfl
  have h1_7 : digit 5 87503 7 = 1 := by rw [hdig1]; rfl
  have h1_6 : digit 5 87503 6 = 0 := by rw [hdig1]; rfl
  have h1_5 : digit 5 87503 5 = 3 := by rw [hdig1]; rfl
  have h1_3 : digit 5 87503 3 = 0 := by rw [hdig1]; rfl
  have h1_0 : digit 5 87503 0 = 3 := by rw [hdig1]; rfl
  have h2_7 : digit 5 86753 7 = 1 := by rw [hdig2]; rfl
  have h2_6 : digit 5 86753 6 = 0 := by rw [hdig2]; rfl
  have h2_5 : digit 5 86753 5 = 2 := by rw [hdig2]; rfl
  have h2_4 : digit 5 86753 4 = 3 := by rw [hdig2]; rfl
  have h2_3 : digit 5 86753 3 = 4 := by rw [hdig2]; rfl
  have h2_0 : digit 5 86753 0 = 3 := by rw [hdig2]; rfl
  have hmod1 : modDigit 5 (((3 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) = 0 := by rw [modDigit_def]; decide
  have hmod2 : modDigit 5 (((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = 1 := by rw [modDigit_def]; decide
  have htype1 : classifyType 5 87503 = .B2 := by
    have hspec := classifyType_spec (g := 5) (n := 87503) (by decide) (by rw [hlen1]; decide)
    dsimp only at hspec
    cases hc : classifyType 5 87503 <;>
      first
        | rfl
        | (simp only [hc, hlen1, Nat.reduceSub, h1_7, h1_6, h1_5, h1_0] at hspec
           try rw [hmod1] at hspec
           omega)
  have htype2 : classifyType 5 86753 = .A5 := by
    have hspec := classifyType_spec (g := 5) (n := 86753) (by decide) (by rw [hlen2]; decide)
    dsimp only at hspec
    cases hc : classifyType 5 86753 <;>
      first
        | rfl
        | (simp only [hc, hlen2, Nat.reduceSub, h2_7, h2_6, h2_5, h2_0] at hspec
           try rw [hmod2] at hspec
           omega)
  have hL1 : assocP1Len 5 87503 = 8 := by rw [assocP1Len_def, htype1, hlen1]
  have hL2 : assocP1Len 5 86753 = 7 := by rw [assocP1Len_def, htype2, hlen2]
  have hsp : IsSpecialNumber 5 87503 := by
    rw [isSpecialNumber_iff, hL1]; exact ⟨⟨4, rfl⟩, Or.inl h1_3⟩
  have hn1 : 87503 - algVShift 5 4 = 86753 := by norm_num [algVShift_def]
  have hk1 : algVK 5 87503 = 1 := by
    rw [algVK_def]; dsimp only
    rw [hL1, show 8 / 2 = 4 by rfl, hn1, show 4 - 1 = 3 by rfl, h2_3, h2_4]; decide
  have hsh : algVShiftedN 5 87503 = 86753 := by
    rw [algVShiftedN_def, hL1, show 8 / 2 = 4 by rfl, hk1, Nat.one_mul, hn1]
  exact ⟨hlen1, htype1, hL1, hsp, h1_5, hk1, hsh, htype2, hL2, h2_5⟩

/-- Base-`6` witness (`g = 6`, `n = 343026 = 11204030₆`) showing that when Algorithm V invokes
Algorithm IV on `n' = n - s = 341514 = 11153030₆`, the adjusted central digit of `p₁'` can equal
`g - 2 = 4` (`> 1`), so the central digit of `p₁ = p₁' + s` equals `5` (`> 3`, while still strictly
less than `g = 6`). -/
theorem algV_central_digit_gt_three_witness :
    (Nat.digits 6 343026).length = 8 ∧
      classifyType 6 343026 = .B4 ∧
      assocP1Len 6 343026 = 8 ∧
      IsSpecialNumber 6 343026 ∧
      algVK 6 343026 = 1 ∧
      algVShiftedN 6 343026 = 341514 ∧
      digit 6 (algIVP1 6 341514 4) 3 = 4 ∧
      digit 6 (algVP1 6 343026) 3 = 5 := by
  have hd1 : Nat.digits 6 343026 = [0, 3, 0, 4, 0, 2, 1, 1] := by
    have hv : (343026 : ℕ) = Nat.ofDigits 6 [0, 3, 0, 4, 0, 2, 1, 1] := by norm_num [Nat.ofDigits]
    rw [hv]; exact Nat.digits_ofDigits 6 (by decide) _ (fun d hd ↦ by simp at hd; omega) (by simp)
  have hd2 : Nat.digits 6 341514 = [0, 3, 0, 3, 5, 1, 1, 1] := by
    have hv : (341514 : ℕ) = Nat.ofDigits 6 [0, 3, 0, 3, 5, 1, 1, 1] := by norm_num [Nat.ofDigits]
    rw [hv]; exact Nat.digits_ofDigits 6 (by decide) _ (fun d hd ↦ by simp at hd; omega) (by simp)
  have hdig1 : ∀ k, digit 6 343026 k = ([0, 3, 0, 4, 0, 2, 1, 1] : List ℕ).getD k 0 := fun k ↦ by
    rw [digit_def, ← Nat.getD_digits 343026 k (by decide), hd1]
  have hdig2 : ∀ k, digit 6 341514 k = ([0, 3, 0, 3, 5, 1, 1, 1] : List ℕ).getD k 0 := fun k ↦ by
    rw [digit_def, ← Nat.getD_digits 341514 k (by decide), hd2]
  have hlen1 : (Nat.digits 6 343026).length = 8 := by rw [hd1]; rfl
  have hlen2 : (Nat.digits 6 341514).length = 8 := by rw [hd2]; rfl
  have h1_7 : digit 6 343026 7 = 1 := by rw [hdig1]; rfl
  have h1_6 : digit 6 343026 6 = 1 := by rw [hdig1]; rfl
  have h1_5 : digit 6 343026 5 = 2 := by rw [hdig1]; rfl
  have h1_4 : digit 6 343026 4 = 0 := by rw [hdig1]; rfl
  have h1_0 : digit 6 343026 0 = 0 := by rw [hdig1]; rfl
  have h2_7 : digit 6 341514 7 = 1 := by rw [hdig2]; rfl
  have h2_6 : digit 6 341514 6 = 1 := by rw [hdig2]; rfl
  have h2_5 : digit 6 341514 5 = 1 := by rw [hdig2]; rfl
  have h2_4 : digit 6 341514 4 = 5 := by rw [hdig2]; rfl
  have h2_3 : digit 6 341514 3 = 3 := by rw [hdig2]; rfl
  have h2_0 : digit 6 341514 0 = 0 := by rw [hdig2]; rfl
  have htype1 : classifyType 6 343026 = .B4 := by
    have hspec := classifyType_spec (g := 6) (n := 343026) (by decide) (by rw [hlen1]; decide)
    dsimp only at hspec
    cases hc : classifyType 6 343026 <;>
      first
        | rfl
        | (simp only [hc, hlen1, Nat.reduceSub, h1_7, h1_6, h1_5, h1_0] at hspec; omega)
  have htype2 : classifyType 6 341514 = .B3 := by
    have hspec := classifyType_spec (g := 6) (n := 341514) (by decide) (by rw [hlen2]; decide)
    dsimp only at hspec
    cases hc : classifyType 6 341514 <;>
      first
        | rfl
        | (simp only [hc, hlen2, Nat.reduceSub, h2_7, h2_6, h2_5, h2_0] at hspec; omega)
  have hL1 : assocP1Len 6 343026 = 8 := by rw [assocP1Len_def, htype1, hlen1]
  have hL2 : assocP1Len 6 341514 = 8 := by rw [assocP1Len_def, htype2, hlen2]
  have hsp : IsSpecialNumber 6 343026 := by
    rw [isSpecialNumber_iff, hL1]; exact ⟨⟨4, rfl⟩, Or.inr h1_4⟩
  have hn1 : 343026 - algVShift 6 4 = 341514 := by norm_num [algVShift_def]
  have hk1 : algVK 6 343026 = 1 := by
    rw [algVK_def]; dsimp only
    rw [hL1, show 8 / 2 = 4 by rfl, hn1, show 4 - 1 = 3 by rfl, h2_3, h2_4]; decide
  have hsh : algVShiftedN 6 343026 = 341514 := by
    rw [algVShiftedN_def, hL1, show 8 / 2 = 4 by rfl, hk1, Nat.one_mul, hn1]
  have hinitX : initX1 6 341514 = 0 := by rw [initX1_def, hlen2, htype2]; simp [hdig2]
  have hinitY : initY1 6 341514 = 4 := by rw [initY1_def, hlen2, htype2]
  have hinitZ : initZ1 6 341514 = 1 := by rw [initZ1_def, hlen2, htype2]
  have hc1 : algIVC 6 341514 4 1 = 1 := by rw [algIVC_one, hinitY, hinitZ]
  have hx2 : algIVX 6 341514 4 2 = 3 := by
    rw [algIVX_two, hinitY, hinitZ]; simp [hdig2, modDigit_def]
  have hy2 : algIVY 6 341514 4 2 = 3 := by rw [algIVY_two, hinitZ]; simp [hdig2, modDigit_def]
  have hz2 : algIVZ 6 341514 4 2 = 5 := by
    rw [algIVZ_two, hinitX, hy2, hc1]; simp [hdig2, modDigit_def]
  have hc2 : algIVC 6 341514 4 2 = 1 := by rw [algIVC_two, hinitX, hy2, hz2, hc1]; simp [hdig2]
  have hx3 : algIVX 6 341514 4 3 = 0 := by
    rw [algIVX_of_ge_three_le (by decide) (by decide), hz2]; simp [hdig2]
  have hy3 : algIVY 6 341514 4 3 = 3 := by
    rw [algIVY_of_ge_two_le (by decide) (by decide), hz2]; simp [hdig2, modDigit_def]
  have hz3 : algIVZ 6 341514 4 3 = 5 := by
    rw [algIVZ_of_ge_two_le (by decide) (by decide), hx2, hy3, hc2]; simp [hdig2, modDigit_def]
  have hc3 : algIVC 6 341514 4 3 = 2 := by
    rw [algIVC_of_ge_two_le (by decide) (by decide), hx2, hy3, hz3, hc2]; simp [hdig2]
  have hcore : algIVAdjCoreInit 6 341514 4 (initX1 6 341514) (initY1 6 341514) (initZ1 6 341514) =
      ((2, 4), (4, 5), (4, 4)) := by
    rw [algIVAdjCoreInit_def, show 4 - 2 = 2 by rfl, show 4 - 1 = 3 by rfl,
      ← algIVX_def, ← algIVX_def, ← algIVY_def, ← algIVY_def,
      ← algIVZ_def, ← algIVZ_def, ← algIVC_def, hx2, hx3, hy2, hy3, hz2, hz3, hc3,
      algIVAdjCore_def]
    decide
  have hadjX_lt : ∀ k < 4, (if k = 0 then 1 else
      algIVAdjXInit 6 341514 4 (initX1 6 341514) (initY1 6 341514) (initZ1 6 341514) k) < 6 := by
    intro k hk
    rw [algIVAdjXInit_def, hcore, ← algIVX_def]
    interval_cases k <;> simp [hinitX]
  have hd_p1'_3 : digit 6 (algIVP1 6 341514 4) 3 = 4 := by
    rw [algIVP1_def, algIVP1Init_def, digit_mkEvenPalindrome (by decide) hadjX_lt]
    simp [algIVAdjXInit_def, hcore]
  have hd_p1'_4 : digit 6 (algIVP1 6 341514 4) 4 = 4 := by
    rw [algIVP1_def, algIVP1Init_def, digit_mkEvenPalindrome (by decide) hadjX_lt]
    simp [algIVAdjXInit_def, hcore]
  have hd_p1_3 : digit 6 (algVP1 6 343026) 3 = 5 := by
    have hA_false : (classifyType 6 341514).isTypeA = false := by simp [htype2]
    have hp1_eq : algVP1 6 343026 = algIVP1 6 341514 4 + 1 * algVShift 6 4 := by
      rw [algVP1_def]
      simp [hL1, hsh, hL2, hA_false, hk1]
    rw [hp1_eq, digit_add_mul_algVShift (by decide) (by decide)
      (by rw [show 4 - 1 = 3 by rfl, hd_p1'_3]; decide) (by rw [hd_p1'_4]; decide) 3]
    simp [hd_p1'_3]
  exact ⟨hlen1, htype1, hL1, hsp, hk1, hsh, hd_p1'_3, hd_p1_3⟩

end Papers.arxiv_1602_06208
