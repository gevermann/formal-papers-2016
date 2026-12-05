# Every Positive Integer is a Sum of Three Palindromes (`arXiv:1602.06208v2`)

This directory contains a Lean 4 formalization of Javier Cilleruelo, Florian Luca, and Lewis Baxter, *Every positive integer is a sum of three palindromes* (`arXiv:1602.06208v2`). Every formalizable compiled definition, algorithm, worked decimal example, proposition, lemma, and theorem of the preprint is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the shared base-`g` palindrome carriers in `PaperLib.Data.Nat.Palindrome`.

## Formalization Notes

The notes below record verified statement and proof discrepancies observed while formalizing Javier Cilleruelo, Florian Luca, and Lewis Baxter, *Every positive integer is a sum of three palindromes*, `arXiv:1602.06208v2` (`main.tex`, lines `1..1560`). None affects the truth of Theorems 1.2, 1.3, 1.4, Proposition 4.1, or Lemmas 4.2–4.6.

### 1. Proposition 3.2 Index Range (`main.tex`, §3.2, lines 655–656)

- **Source location**: Section 3.2 (Algorithm III, Proposition at lines 655–656 of `arXiv:1602.06208v2`).
- **Note**: The compiled statement reads: "We have that $\Delta_i = \delta_i$ for all $0 \le i \le m - 2$. Furthermore, for any $-1 \le i \le m - 2$, if $\Delta_{m+i} = \delta_{m+i}$, then $\Delta_{m+i+1} = \delta_{m+i+1}$." Because $p_1, p_2, p_3$ in Algorithm III have lengths $2m+1, 2m-1, 2m-2$, the lower-half $z_i$-definition already ensures $\Delta_{m-1} = \delta_{m-1}$ unconditionally (so $0 \le i \le m - 1$), whereas at $i = -1$ the step premise $\Delta_{m-1} = \delta_{m-1}$ always holds while the conclusion $\Delta_m = \delta_m$ fails whenever $c_m \ne 1$.
- **Lean witness**: [`algIII_prop_neg_one_counterexample`](Papers/arxiv_1602_06208/AlgorithmThree.lean) exhibits the valid normal Type B.1 integer $n = 24460 = (1240320)_5$ ($g = 5$, $m = 3$), where Algorithm III's temporary configuration satisfies $\Delta_2 = \delta_2 = 3$ (matching at index $m - 1 = 2$) while $c_3 = 0 \ne 1$ gives $\Delta_3 = 4 \ne 0 = \delta_3$ (failing at index $m = 3$).
- **Formalized statement**: [`algIII_temp_digit_eq_of_lt`](Papers/arxiv_1602_06208/AlgorithmThree.lean) proves $\Delta_i = \delta_i$ for all $0 \le i \le m - 1$, and [`algIII_temp_digit_succ_eq`](Papers/arxiv_1602_06208/AlgorithmThree.lean) proves the upper-half step $\Delta_{m+i} = \delta_{m+i} \implies \Delta_{m+i+1} = \delta_{m+i+1}$ for $0 \le i \le m - 1$.

### 2. Worked Example 1 Initial Type Label (`main.tex`, §2.6, line 449)

- **Source location**: Section 2.6 (Algorithm I worked decimal example, lines 446–451 of `arXiv:1602.06208v2`).
- **Note**: Line 449 writes of $n = 314159265358979323846$ that "We see that $n$ is of type A1". In fact $\delta_{20} = 3$ and $\delta_{19} = 1 \in \{0, 1, 2\}$, which places $n$ in Type A.3 (not A.1), where $x_1 = \delta_{20} - 1 = 2$, $y_1 = g - 1 = 9$, and $z_1 = D(6 - 3 + 2) = 5$. The table on line 450 and all subsequent steps of the example already use $(2, 9, 5)$ from Type A.3.
- **Lean witness & verification**: [`algI_example1_correct`](Papers/arxiv_1602_06208/OddLengthAlgorithms.lean) proves `classifyType 10 algIExampleN = .A3` and `classifyType 10 algIExampleN ≠ .A1`, and verifies that running Algorithm I from this Type A.3 configuration produces the exact three decimal palindromes reported on line 471 ([`algI_example1_matches_algorithm`](Papers/arxiv_1602_06208/OddLengthAlgorithms.lean)).

### 3. Algorithm V Case ii Top-Digit Form (`main.tex`, §3.4, line 1017)

- **Source location**: Section 3.4 (Algorithm V, Case ii, lines 1015–1018 of `arXiv:1602.06208v2`).
- **Note**: Line 1017 states that `assocP1Len g n' = 2 * m - 1` "is only possible if $n$ is of the form $n = 104\dots$ and $n' = 103\dots$". Because Type B.2 requires $\delta_{l-3} \ge 3$ and $D(\delta_0 - \delta_{l-3}) = 0$, a Type B.2 integer $n$ beginning with $103\dots$ ($\delta_{2m-1} = 1$, $\delta_{2m-2} = 0$, $\delta_{2m-3} = 3$, $\delta_0 = 3$) has associated palindrome length $2m$ and can shift by $s = g^m + g^{m-1}$ to a Type A.5 integer $n'$ beginning with $102\dots$ ($\delta'_{2m-3} = 2$), which also has associated palindrome length $2m - 1$.
- **Lean witness & repaired proof**: [`algV_case_ii_not_104_counterexample`](Papers/arxiv_1602_06208/AlgorithmFiveExamples.lean) exhibits $g = 5$, $n = 87503 = (10300003)_5$ (Type B.2, `assocP1Len = 8`) shifting to $n' = 86753 = (10234003)_5$ (Type A.5, `assocP1Len = 7`, $\delta'_5 = 2$). The B.1-style Algorithm IV extension works identically for $\delta'_{2m-3} \in \{2, 3\}$ (`algIV_b1_ext_correct` in [`AlgorithmFour.lean`](Papers/arxiv_1602_06208/AlgorithmFour.lean)) and covers all Case ii inputs uniformly in [`algV_correct`](Papers/arxiv_1602_06208/AlgorithmFive.lean).

### 4. Algorithm V Central-Digit Bound (`main.tex`, §3.4, line 1011)

- **Source location**: Section 3.4 (Algorithm V, Case i, line 1011 of `arXiv:1602.06208v2`).
- **Note**: Line 1011 states that after Algorithm IV the two central digits of $p_1'$ are $0$ or $1$, so adding $k \in \{1, 2\}$ keeps the central digits of $p_1 = p_1' + k s$ at most $3$. In Adjustment IV.4.iii.a, the central digits of $p_1'$ are set to $g - 2$ (and in IV.2.ii.b, IV.2.iii.b, IV.4.iii.b, IV.5.iii.b, IV.5.iv.a, and IV.5.v.a they are set to $2$), so the central digits of $p_1$ can exceed $3$.
- **Lean witness & amended bound**: [`algV_central_digit_gt_three_witness`](Papers/arxiv_1602_06208/AlgorithmFiveExamples.lean) exhibits $g = 6$, $n = 343026 = (11204030)_6$, where $n' = 341514 = (11153030)_6$ enters Adjustment IV.4.iii.a so `p₁'` has central digit $4 = g - 2$ and `p₁ = p₁' + s` has central digit $5 > 3$ (still $< 6$). For general $g \ge 5$, [`algIV_correct`](Papers/arxiv_1602_06208/AlgorithmFour.lean) proves the sharp bounds $\le g - 2$ unconditionally and $\le 2$ whenever $\delta'_{m-1} \in \{g - 1, g - 2\}$ (which holds whenever $k = 2$), ensuring $p_1$ always has legal base-$g$ digits in [`algV_correct`](Papers/arxiv_1602_06208/AlgorithmFive.lean).

### 5. Proof Remark for Lemma 4.5 (`m = 2`) and Lemma 4.6 Column-1 Carry Display (`main.tex`, §4, lines 1130 & 1420)

- **Source locations**: Section 4, Lemma 4.5 proof line 1130 and Lemma 4.6 Case $\delta_5 = 1$, Subcase v.d display line 1420 of `arXiv:1602.06208v2`.
- **Note**:
  1. Line 1130 remarks that for $l = 5$ with $\delta_4 \ne 1$, one can apply Algorithm I at $m = 2$. However, Adjustment I.3 ($c_m = 2$) relies on $x_m \le 1$ (valid for $m \ge 3$) to force $z_m = g - 1$; at $m = 2$, $x_2$ comes from Step 2 and can exceed $1$, allowing $c_2 = 2$ with $z_2 < g - 1$. [`algI_m_eq_two_z2_ne_pred_counterexample`](Papers/arxiv_1602_06208/SmallDigits.lean) verifies this at $g = 5$, $n = 1400 = (21100)_5$ ($c_2 = 2$, $z_2 = 3 \ne 4$).
  2. Line 1420 prints $c_1 = (2 + y + D(\delta_1 - 1 - y) - \delta_1)/g$ in Subcase v.d, whereas column $0$ has carry $1$ ($1 + 2 + (g - 1) = g + 2$) and column $1$ sums to $0 + (y - c_2 + 1 + c_1) + (D(\delta_1 - 1 - y) + (c_2 - 1) - c_1) + 1 = 1 + y + D(\delta_1 - 1 - y)$, giving $c_1 = (1 + y + D(\delta_1 - 1 - y) - \delta_1)/g \in \{0, 1\}$.
- **Lean verification**: [`five_digit_isSumOfThreePalindromes`](Papers/arxiv_1602_06208/SmallDigits.lean) proves Lemma 4.5 uniformly for all $1 \le \delta_4 < g$ without invoking Algorithm I at $m = 2$, and [`six_digit_isSumOfThreePalindromes`](Papers/arxiv_1602_06208/SixDigits.lean) proves Subcase v.d using the exact column-1 sum $1 + y + D(\delta_1 - 1 - y)$ (`exists_y_case_vde` and `six_digit_one_case_v_de`).

## Source & Attribution

- **Title**: *Every positive integer is a sum of three palindromes*
- **Author(s)**: Javier Cilleruelo, Florian Luca, Lewis Baxter
- **Copyright**: Copyright © 2016 Javier Cilleruelo, Florian Luca, Lewis Baxter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1602.06208v2 (`arXiv:1602.06208v2`); arXiv math.NT (2016; v2 updated 2017-06-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s, zero custom axioms, and zero external megatheorems.
- **Coverage**:
  - Main Theorem (Theorem 1.2): `every_pos_isSumOfThreePalindromes` and `every_nat_isSumOfThreePalindromes` for every base `g ≥ 5` (under Banks' convention including `0` as a palindrome).
  - Counting Lower Bound (Theorem 1.3): `exists_pos_const_rpow_le_card_posTwoPalindromeSumsBelow` and `exists_pos_const_rpow_le_card_twoPalindromeSumsBelow` for all `g ≥ 2` and `x ≥ 2`.
  - Positive-Density Non-Two-Palindrome Upper Bound (Theorem 1.4): `not_isSumOfTwoPalindromes_of_pattern`, `pow_sub_four_le_card_Icc_not_isSumOfTwoPalindromes`, and `exists_const_lt_one_eventually_card_twoPalindromeSumsBelow_le` for all `g ≥ 3`.
  - Small Cases (Section 4, Proposition 4.1 and Lemmas 4.2–4.6): complete base cases for `1`–`6` base-`g` digits (`g ≥ 5`), including sharp two-palindrome characterizations for two and three digits.
  - Algorithms I–V & Examples 1–4 (Sections 2–3): full step recurrences, temporary configuration propagation (Propositions 2.2, 3.1, repaired 3.2, 3.3), all adjustment cases (I.1–I.3, II.1–II.3, III.1–III.3, IV.1–IV.6), special-number shifting (Algorithm V), and decimal benchmarks on digits of $\pi$, $e$, $\zeta(3)$, and the Fibonacci factorial constant.
- **Source discrepancy notes**: See `## Formalization Notes` for five narrow statement/proof discrepancies recorded against `arXiv:1602.06208v2`, each accompanied by a compiling Lean witness or counterexample and a repaired formal statement.

## Module Structure & Source Map

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_1602_06208/Defs.lean` | §§1–2.3 | `IsBaseGPalindrome`, `IsSumOfTwoPalindromes`, `IsSumOfThreePalindromes`, `PalindromeType`, `classifyType`, `assocP1Len`, `initX1`/`Y1`/`Z1`, `IsSpecialNumber`, `IsNormalNumber` |
| `Papers/arxiv_1602_06208/SmallDigits.lean` | §4 (Lemmas 4.2–4.5) | `one_digit_*`, `two_digit_isSumOfTwoPalindromes_iff`, `three_digit_isSumOfTwoPalindromes_iff`, `four_digit_isSumOfThreePalindromes`, `five_digit_isSumOfThreePalindromes`, `algI_m_eq_two_z2_ne_pred_counterexample` |
| `Papers/arxiv_1602_06208/SixDigits.lean` | §4 (Prop. 4.1, Lemma 4.6) | `six_digit_isSumOfThreePalindromes`, `small_cases_isSumOfThreePalindromes`, `lt_pow_six_isSumOfThreePalindromes` |
| `Papers/arxiv_1602_06208/TwoPalindromes.lean` | §§1, 5 (Thms. 1.3, 1.4) | `twoPalindromeSumsBelow`, `card_fiber_basePalindromesOfLength_add_le`, `exists_pos_const_rpow_le_card_twoPalindromeSumsBelow`, `exists_const_lt_one_eventually_card_twoPalindromeSumsBelow_le` |
| `Papers/arxiv_1602_06208/OddLengthAlgorithms.lean` | §§2.4–2.6 (Alg. I, Prop. 2.2) | `algIStep`, `algI_temp_digit_succ_eq`, `algI_correct`, `algI_isSumOfThreePalindromes`, `algI_example1_correct` |
| `Papers/arxiv_1602_06208/AlgorithmTwoTemp.lean` | §3.1 (Alg. II temp., Prop. 3.1) | `algIIStep`, `algIITempP1`–`P3`, `algII_temp_digit_succ_eq`, `algII_temp_sum_eq_of_digit_eq` |
| `Papers/arxiv_1602_06208/AlgorithmTwo.lean` | §3.1 (Alg. II adj., Ex. 2) | `algIIP1`–`P3`, `algII_correct`, `algII_six_digit_correct_of_not_exc`, `algII_example2_correct` |
| `Papers/arxiv_1602_06208/AlgorithmThree.lean` | §3.2 (Alg. III, Prop. 3.2, Ex. 3) | `algIIIStep`, `algIII_temp_digit_succ_eq`, `algIII_prop_neg_one_counterexample`, `algIII_correct`, `algIII_example3_correct` |
| `Papers/arxiv_1602_06208/AlgorithmFourSteps.lean` | §3.3 (Alg. IV steps) | `algIVStepInit`, `algIVStep`, `algIVC_spec`, `algIV_typeB_init_top` |
| `Papers/arxiv_1602_06208/AlgorithmFourTemp.lean` | §3.3 (Alg. IV temp., Prop. 3.3) | `algIVTempP1`–`P3`, `algIV_temp_digit_succ_eq`, `algIV_adjusted_sum_eq_of_carries` |
| `Papers/arxiv_1602_06208/AlgorithmFour.lean` | §3.3 (Alg. IV adj.) | `algIVAdjCore`, `algIV_init_correct`, `algIV_correct`, `algIV_b1_ext_correct` |
| `Papers/arxiv_1602_06208/AlgorithmFive.lean` | §3.4 (Alg. V) | `algVShift`, `algVK`, `algVShiftedN`, `algVP1`–`P3`, `algV_correct`, `algV_isSumOfThreePalindromes` |
| `Papers/arxiv_1602_06208/AlgorithmFiveExamples.lean` | §3.4 (Ex. 4, remarks) | `algV_example4_matches_algorithm`, `algV_example4_correct`, `algV_case_ii_not_104_counterexample`, `algV_central_digit_gt_three_witness` |
| `Papers/arxiv_1602_06208/MainTheorem.lean` | §1 (Thm. 1.2) | `every_pos_isSumOfThreePalindromes`, `every_nat_isSumOfThreePalindromes` |
