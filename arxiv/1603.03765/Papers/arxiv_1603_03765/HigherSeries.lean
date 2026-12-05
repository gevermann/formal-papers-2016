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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Series Identities (Theorems 6–9)

This module formalizes the four higher-order Apéry-type telescoping infinite series evaluations and
all four accompanying remarks from Section 3 (Theorems 6–9) of Chance Sanford's *Infinite Series
Involving Fibonacci Numbers Via Apéry-Like Formulae* (`arXiv:1603.03765v1`), in both `HasSum` and
`tsum` forms, together with boundary counterexamples at `p = 1` for Theorems 7–8.

## Main declarations

* `hasSum_even_base_fib_telescope`, `tsum_even_base_fib_telescope`: telescoping Fibonacci–Lucas
  series with even base `p ≥ 2` and multiplier `m ≥ 1`.
* `summable_inv_fib_mul_even_pow`, `summable_even_base_fib_num_div`, `hasSum_inv_fib_mul_even_pow`,
  `tsum_inv_fib_mul_even_pow`: summability and series representation for reciprocals of
  even-base-power Fibonacci numbers `1 / F_{m p^{n + 2}}`.
* `hasSum_odd_base_even_mul_fib_telescope`, `tsum_odd_base_even_mul_fib_telescope`,
  `not_thm7_at_p_one`: telescoping Fibonacci–Lucas series with odd base `p ≥ 3` and even multiplier
  `m ≥ 2`, plus counterexample at `p = 1`, `m = 2`.
* `hasSum_lucas_eight_add_sixteen_five_pow_div_fib`,
  `tsum_lucas_eight_add_sixteen_five_pow_div_fib`: concrete specialization at `p = 5`, `m = 4`
  evaluating to `1 / 6765`.
* `hasSum_odd_base_alt_fib_telescope`, `tsum_odd_base_alt_fib_telescope`, `not_thm8_at_p_one`:
  alternating telescoping Fibonacci–Lucas series for odd base `p ≥ 3`, plus counterexample at
  `p = 1`.
* `hasSum_alt_lucas_two_mul_three_pow_div_fib`, `tsum_alt_lucas_two_mul_three_pow_div_fib`:
  concrete specialization at `p = 3` evaluating to `1 / 2`.
* `hasSum_even_base_lucas_sub_two_telescope`, `tsum_even_base_lucas_sub_two_telescope`: telescoping
  series with denominators `L_{p^{n + 3}} - 2` for even base `p ≥ 2`.
* `hasSum_lucas_two_pow_sq_sub_one_div_lucas_sub_two`,
  `tsum_lucas_two_pow_sq_sub_one_div_lucas_sub_two`: concrete specialization at `p = 2` evaluating
  to `1 / 5`.

## Source correspondence

* Section 3 (`main.tex`, Results):
  * Theorem 6 (Eq. (27)) — `hasSum_even_base_fib_telescope`, `tsum_even_base_fib_telescope`.
  * Remark 6 (Eq. (30), `main.tex`, line 583) — `summable_inv_fib_mul_even_pow`,
    `summable_even_base_fib_num_div`, `hasSum_inv_fib_mul_even_pow`,
    `tsum_inv_fib_mul_even_pow`.
  * Theorem 7 (Eq. (31)) — `hasSum_odd_base_even_mul_fib_telescope`,
    `tsum_odd_base_even_mul_fib_telescope`, `not_thm7_at_p_one`.
  * Remark 7 (Eq. (32), `main.tex`, line 605) —
    `hasSum_lucas_eight_add_sixteen_five_pow_div_fib`,
    `tsum_lucas_eight_add_sixteen_five_pow_div_fib`.
  * Theorem 8 (Eq. (33)) — `hasSum_odd_base_alt_fib_telescope`,
    `tsum_odd_base_alt_fib_telescope`, `not_thm8_at_p_one`.
  * Remark 8 (Eq. (35), `main.tex`, line 646) —
    `hasSum_alt_lucas_two_mul_three_pow_div_fib`, `tsum_alt_lucas_two_mul_three_pow_div_fib`.
  * Theorem 9 (Eq. (36)) — `hasSum_even_base_lucas_sub_two_telescope`,
    `tsum_even_base_lucas_sub_two_telescope`.
  * Remark 9 (Eq. (37), `main.tex`, line 692) —
    `hasSum_lucas_two_pow_sq_sub_one_div_lucas_sub_two`,
    `tsum_lucas_two_pow_sq_sub_one_div_lucas_sub_two`.

## Formalization Notes

* Theorems 7 and 8, Eqs. (31) and (33) (`main.tex`, lines 591–595 and 612–617): at the positive
  odd boundary value `p = 1`, all denominators remain positive while the empty inner sum yields
  `0 ≠ 1 / F_{m}` and `0 ≠ 1 / F_1 = 1` (because the telescoping sequence `B_n = 1` does not tend
  to `0`). Both identities are proved with the sharp guard `3 ≤ p` (and `2 ≤ m` for Theorem 7),
  and the `p = 1` counterexamples are formalized in `not_thm7_at_p_one` and `not_thm8_at_p_one`.
  Theorem 7 itself prints the factor `L_{2 k m p^n}` correctly; its proof uses the repaired
  `fib_even_mul_odd_pow` from `Preliminaries`. See `README.md` (`## Formalization Notes`) for full
  details.
-/

public section

namespace Papers.arxiv_1603_03765

/-! ### Growth and summability helpers -/

private lemma add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ']
    omega

private lemma add_three_le_three_pow_succ (n : ℕ) : n + 3 ≤ 3 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ']
    omega

private lemma add_three_le_mul_pow {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (n : ℕ) :
    n + 3 ≤ m * p ^ (n + 2) := by
  have hlin : n + 3 ≤ 2 ^ (n + 2) := add_one_le_two_pow (n + 2)
  have hpow : 2 ^ (n + 2) ≤ p ^ (n + 2) := Nat.pow_le_pow_left hp (n + 2)
  have hmul : p ^ (n + 2) ≤ m * p ^ (n + 2) := Nat.le_mul_of_pos_left (p ^ (n + 2)) hm
  exact hlin.trans (hpow.trans hmul)

private lemma tendsto_mul_pow_atTop {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    Filter.Tendsto (fun n : ℕ ↦ m * p ^ (n + 1)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_) Filter.tendsto_id
  have hlin : n ≤ 2 ^ (n + 1) := le_trans (Nat.le_add_right n 2) (add_one_le_two_pow (n + 1))
  have hpow : 2 ^ (n + 1) ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp (n + 1)
  have hmul : p ^ (n + 1) ≤ m * p ^ (n + 1) := Nat.le_mul_of_pos_left (p ^ (n + 1)) hm
  exact hlin.trans (hpow.trans hmul)

private lemma summable_inv_fib_of_add_three_le {f : ℕ → ℕ} (hf : ∀ n, n + 3 ≤ f n) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib (f n) : ℝ)) := by
  have hgeom : Summable (fun n : ℕ ↦ (2 / 3 : ℝ) ^ (n + 1)) := by
    have h0 : Summable (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ'] using h0.mul_left (2 / 3 : ℝ)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
  have hfn3 : 3 ≤ f n := le_trans (by omega) (hf n)
  have hfib_lb : (3 / 2 : ℝ) ^ (f n - 2) ≤ (Nat.fib (f n) : ℝ) := pow_le_fib_of_three_le hfn3
  have hpow_le : (3 / 2 : ℝ) ^ (n + 1) ≤ (3 / 2 : ℝ) ^ (f n - 2) :=
    pow_le_pow_right₀ (by norm_num) (by have := hf n; omega)
  have hlb : (3 / 2 : ℝ) ^ (n + 1) ≤ (Nat.fib (f n) : ℝ) := hpow_le.trans hfib_lb
  have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ (n + 1)) hlb
  have heq : (1 : ℝ) / (3 / 2 : ℝ) ^ (n + 1) = (2 / 3 : ℝ) ^ (n + 1) := by
    rw [one_div, ← inv_pow]
    norm_num
  exact heq ▸ hinv

private lemma inv_sub_inv_mul {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : b = a * c) :
    1 / a - 1 / b = (c - 1) / b := by
  have hc : c ≠ 0 := right_ne_zero_of_mul (h ▸ hb)
  subst h
  field_simp

private lemma alt_inv_sub_inv_mul {a b s t A : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : s ≠ 0) (h : b = s * a * (1 + A)) :
    t / a - t * s / b = t * s * A / b := by
  have h1A : 1 + A ≠ 0 := right_ne_zero_of_mul (h ▸ hb)
  subst h
  field_simp
  ring

/-! ### Even base and general multiplier (Theorem 6 and Remark) -/

/-- Even-base Fibonacci–Lucas telescoping series (`HasSum` form): for even `p ≥ 2` and `m ≥ 1`,
the series `∑' n, ((∑ k ∈ Icc 1 (p / 2), L_{(2k - 1) m p^{n + 1}}) - 1) / F_{m p^{n + 2}}`
equals `1 / F_{m p}`. -/
theorem hasSum_even_base_fib_telescope {p m : ℕ} (hp_even : Even p) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    HasSum
      (fun n : ℕ ↦
        ((∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * m * p ^ (n + 1)) : ℝ)) - 1) /
          (Nat.fib (m * p ^ (n + 2)) : ℝ))
      (1 / (Nat.fib (m * p) : ℝ)) := by
  let B : ℕ → ℝ := fun n ↦ 1 / (Nat.fib (m * p ^ (n + 1)) : ℝ)
  have hanti : ∀ n, B (n + 1) ≤ B n := by
    intro n
    have hidx : m * p ^ (n + 1) ≤ m * p ^ (n + 2) :=
      Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) (by omega))
    have hpos : (0 : ℝ) < (Nat.fib (m * p ^ (n + 1)) : ℝ) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.mul_pos hm (pow_pos (by omega) (n + 1)))
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.fib_mono hidx)
  have htend : Filter.Tendsto B Filter.atTop (nhds 0) := by
    simp only [B, one_div]
    exact tendsto_inv_fib_atTop_zero.comp (tendsto_mul_pow_atTop hp hm)
  have hsum := hasSum_sub_succ_of_antitone hanti htend
  have hB0 : B 0 - 0 = 1 / (Nat.fib (m * p) : ℝ) := by
    simp [B]
  rw [hB0] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  let S : ℕ → ℝ := fun j ↦
    ∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * m * p ^ j) : ℝ)
  have h1 : (Nat.fib (m * p ^ (n + 1)) : ℝ) =
      (Nat.fib (m * p) : ℝ) * ∏ j ∈ Finset.Ico 1 (n + 1), S j := by
    dsimp only [S]
    exact_mod_cast fib_mul_even_pow hp_even hm (by omega : 1 ≤ n + 1)
  have h2 : (Nat.fib (m * p ^ (n + 2)) : ℝ) =
      (Nat.fib (m * p) : ℝ) * ∏ j ∈ Finset.Ico 1 (n + 2), S j := by
    dsimp only [S]
    exact_mod_cast fib_mul_even_pow hp_even hm (by omega : 1 ≤ n + 2)
  have hrec : (Nat.fib (m * p ^ (n + 2)) : ℝ) =
      (Nat.fib (m * p ^ (n + 1)) : ℝ) * S (n + 1) := by
    rw [h2, Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), ← mul_assoc, ← h1]
  have ha : (Nat.fib (m * p ^ (n + 1)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (Nat.mul_pos hm (pow_pos (by omega) (n + 1)))).ne'
  have hb : (Nat.fib (m * p ^ (n + 2)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (Nat.mul_pos hm (pow_pos (by omega) (n + 2)))).ne'
  exact (inv_sub_inv_mul ha hb hrec).symm

/-- Even-base Fibonacci–Lucas telescoping series (`tsum` form): for even `p ≥ 2` and `m ≥ 1`,
`∑' n, ((∑ k ∈ Icc 1 (p / 2), L_{(2k - 1) m p^{n + 1}}) - 1) / F_{m p^{n + 2}} = 1 / F_{m p}`. -/
theorem tsum_even_base_fib_telescope {p m : ℕ} (hp_even : Even p) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    ∑' n : ℕ,
      ((∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * m * p ^ (n + 1)) : ℝ)) - 1) /
        (Nat.fib (m * p ^ (n + 2)) : ℝ) =
      1 / (Nat.fib (m * p) : ℝ) :=
  (hasSum_even_base_fib_telescope hp_even hp hm).tsum_eq

/-- Summability of the reciprocal Fibonacci series `∑' n, 1 / F_{m p^{n + 2}}` for `p ≥ 2`
and `m ≥ 1`. -/
theorem summable_inv_fib_mul_even_pow {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib (m * p ^ (n + 2)) : ℝ)) :=
  summable_inv_fib_of_add_three_le (add_three_le_mul_pow hp hm)

/-- Summability of the Lucas-sum numerator series
`∑' n, (∑ k ∈ Icc 1 (p / 2), L_{(2k - 1) m p^{n + 1}}) / F_{m p^{n + 2}}` for even `p ≥ 2` and
`m ≥ 1`. -/
theorem summable_even_base_fib_num_div {p m : ℕ} (hp_even : Even p) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    Summable
      (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * m * p ^ (n + 1)) : ℝ)) /
          (Nat.fib (m * p ^ (n + 2)) : ℝ)) := by
  have hs1 := (hasSum_even_base_fib_telescope hp_even hp hm).summable
  have hs2 := summable_inv_fib_mul_even_pow hp hm
  convert hs1.add hs2 using 1
  ext n
  ring

/-- Series representation (`HasSum` form) for reciprocals of even-base-power Fibonacci numbers:
for even `p ≥ 2` and `m ≥ 1`, `∑' n, 1 / F_{m p^{n + 2}}` equals
`(∑' n, (∑ k ∈ Icc 1 (p / 2), L_{(2k - 1) m p^{n + 1}}) / F_{m p^{n + 2}}) - 1 / F_{m p}`. -/
theorem hasSum_inv_fib_mul_even_pow {p m : ℕ} (hp_even : Even p) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    HasSum
      (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib (m * p ^ (n + 2)) : ℝ))
      ((∑' n : ℕ,
        (∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * m * p ^ (n + 1)) : ℝ)) /
          (Nat.fib (m * p ^ (n + 2)) : ℝ)) -
        1 / (Nat.fib (m * p) : ℝ)) := by
  have htel := tsum_even_base_fib_telescope hp_even hp hm
  have hs1 := (hasSum_even_base_fib_telescope hp_even hp hm).summable
  have hs2 := summable_inv_fib_mul_even_pow hp hm
  have hnum :
      (∑' n : ℕ,
        (∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * m * p ^ (n + 1)) : ℝ)) /
          (Nat.fib (m * p ^ (n + 2)) : ℝ)) =
        (∑' n : ℕ,
          ((∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * m * p ^ (n + 1)) : ℝ)) - 1) /
            (Nat.fib (m * p ^ (n + 2)) : ℝ)) +
          ∑' n : ℕ, (1 : ℝ) / (Nat.fib (m * p ^ (n + 2)) : ℝ) := by
    rw [← hs1.tsum_add hs2]
    congr 1
    ext n
    ring
  have htsum :
      ∑' n : ℕ, (1 : ℝ) / (Nat.fib (m * p ^ (n + 2)) : ℝ) =
        (∑' n : ℕ,
          (∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * m * p ^ (n + 1)) : ℝ)) /
            (Nat.fib (m * p ^ (n + 2)) : ℝ)) -
          1 / (Nat.fib (m * p) : ℝ) := by
    linarith
  exact hs2.hasSum_iff.mpr htsum

/-- Series representation (`tsum` form) for reciprocals of even-base-power Fibonacci numbers:
for even `p ≥ 2` and `m ≥ 1`, `∑' n, 1 / F_{m p^{n + 2}}` equals
`(∑' n, (∑ k ∈ Icc 1 (p / 2), L_{(2k - 1) m p^{n + 1}}) / F_{m p^{n + 2}}) - 1 / F_{m p}`. -/
theorem tsum_inv_fib_mul_even_pow {p m : ℕ} (hp_even : Even p) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    ∑' n : ℕ, (1 : ℝ) / (Nat.fib (m * p ^ (n + 2)) : ℝ) =
      (∑' n : ℕ,
        (∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * m * p ^ (n + 1)) : ℝ)) /
          (Nat.fib (m * p ^ (n + 2)) : ℝ)) -
        1 / (Nat.fib (m * p) : ℝ) :=
  (hasSum_inv_fib_mul_even_pow hp_even hp hm).tsum_eq

/-! ### Odd base and even multiplier (Theorem 7 and Remark) -/

/-- Odd-base, even-multiplier Fibonacci–Lucas telescoping series (`HasSum` form): for odd `p ≥ 3`
and even `m ≥ 2`, `∑' n, (∑ k ∈ Icc 1 ((p - 1) / 2), L_{2 k m p^{n + 1}}) / F_{m p^{n + 2}}`
equals `1 / F_{m p}`. -/
theorem hasSum_odd_base_even_mul_fib_telescope {p m : ℕ} (hp_odd : Odd p) (hp : 3 ≤ p)
    (hm_even : Even m) (hm : 2 ≤ m) :
    HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (Nat.lucas (2 * k * m * p ^ (n + 1)) : ℝ)) /
          (Nat.fib (m * p ^ (n + 2)) : ℝ))
      (1 / (Nat.fib (m * p) : ℝ)) := by
  let B : ℕ → ℝ := fun n ↦ 1 / (Nat.fib (m * p ^ (n + 1)) : ℝ)
  have hanti : ∀ n, B (n + 1) ≤ B n := by
    intro n
    have hidx : m * p ^ (n + 1) ≤ m * p ^ (n + 2) :=
      Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) (by omega))
    have hpos : (0 : ℝ) < (Nat.fib (m * p ^ (n + 1)) : ℝ) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.mul_pos (by omega) (pow_pos (by omega) (n + 1)))
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.fib_mono hidx)
  have htend : Filter.Tendsto B Filter.atTop (nhds 0) := by
    simp only [B, one_div]
    exact tendsto_inv_fib_atTop_zero.comp (tendsto_mul_pow_atTop (by omega) (by omega))
  have hsum := hasSum_sub_succ_of_antitone hanti htend
  have hB0 : B 0 - 0 = 1 / (Nat.fib (m * p) : ℝ) := by
    simp [B]
  rw [hB0] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  let S : ℕ → ℝ := fun j ↦
    1 + ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (Nat.lucas (2 * k * m * p ^ j) : ℝ)
  have h1 : (Nat.fib (m * p ^ (n + 1)) : ℝ) =
      (Nat.fib (m * p) : ℝ) * ∏ j ∈ Finset.Ico 1 (n + 1), S j := by
    dsimp only [S]
    exact_mod_cast fib_even_mul_odd_pow hp_odd hm_even (by omega : 1 ≤ n + 1)
  have h2 : (Nat.fib (m * p ^ (n + 2)) : ℝ) =
      (Nat.fib (m * p) : ℝ) * ∏ j ∈ Finset.Ico 1 (n + 2), S j := by
    dsimp only [S]
    exact_mod_cast fib_even_mul_odd_pow hp_odd hm_even (by omega : 1 ≤ n + 2)
  have hrec : (Nat.fib (m * p ^ (n + 2)) : ℝ) =
      (Nat.fib (m * p ^ (n + 1)) : ℝ) * S (n + 1) := by
    rw [h2, Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), ← mul_assoc, ← h1]
  have ha : (Nat.fib (m * p ^ (n + 1)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (Nat.mul_pos (by omega) (pow_pos (by omega) (n + 1)))).ne'
  have hb : (Nat.fib (m * p ^ (n + 2)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (Nat.mul_pos (by omega) (pow_pos (by omega) (n + 2)))).ne'
  have hdiff := inv_sub_inv_mul ha hb hrec
  dsimp only [B, S] at hdiff
  rw [add_sub_cancel_left] at hdiff
  exact hdiff.symm

/-- Odd-base, even-multiplier Fibonacci–Lucas telescoping series (`tsum` form): for odd `p ≥ 3`
and even `m ≥ 2`, `∑' n, (∑ k ∈ Icc 1 ((p - 1) / 2), L_{2 k m p^{n + 1}}) / F_{m p^{n + 2}}`
equals `1 / F_{m p}`. -/
theorem tsum_odd_base_even_mul_fib_telescope {p m : ℕ} (hp_odd : Odd p) (hp : 3 ≤ p)
    (hm_even : Even m) (hm : 2 ≤ m) :
    ∑' n : ℕ,
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (Nat.lucas (2 * k * m * p ^ (n + 1)) : ℝ)) /
        (Nat.fib (m * p ^ (n + 2)) : ℝ) =
      1 / (Nat.fib (m * p) : ℝ) :=
  (hasSum_odd_base_even_mul_fib_telescope hp_odd hp hm_even hm).tsum_eq

/-- Counterexample at `p = 1`, `m = 2` showing that Theorem 7 (Eq. (31)) requires `3 ≤ p`:
for positive odd `p = 1` and positive even `m = 2`, all denominators remain positive (`F_2 = 1`),
yet the empty inner sum yields `0 ≠ 1 / F_2`. -/
theorem not_thm7_at_p_one :
    ¬ (∀ p m : ℕ, Odd p → Even m → 2 ≤ m →
        ∑' n : ℕ,
          (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (Nat.lucas (2 * k * m * p ^ (n + 1)) : ℝ)) /
            (Nat.fib (m * p ^ (n + 2)) : ℝ) =
          1 / (Nat.fib (m * p) : ℝ)) := by
  intro h
  have h12 := h 1 2 (by decide) (by decide) (by decide)
  simp [Nat.fib] at h12

/-- Evaluation (`HasSum` form) of the series
`∑' n, (L_{8 · 5^{n + 1}} + L_{16 · 5^{n + 1}}) / F_{4 · 5^{n + 2}}` as `1 / 6765`. -/
theorem hasSum_lucas_eight_add_sixteen_five_pow_div_fib :
    HasSum
      (fun n : ℕ ↦
        ((Nat.lucas (8 * 5 ^ (n + 1)) : ℝ) + (Nat.lucas (16 * 5 ^ (n + 1)) : ℝ)) /
          (Nat.fib (4 * 5 ^ (n + 2)) : ℝ))
      (1 / 6765) := by
  have h := hasSum_odd_base_even_mul_fib_telescope
    (p := 5) (m := 4) (by decide) (by decide) (by decide) (by decide)
  have hfib20 : Nat.fib (4 * 5) = 6765 := by decide
  have hIcc : Finset.Icc 1 ((5 - 1) / 2) = {1, 2} := by decide
  rw [hfib20] at h
  refine h.congr_fun fun n ↦ ?_
  rw [hIcc, Finset.sum_pair (by decide)]

/-- Evaluation (`tsum` form) of the series
`∑' n, (L_{8 · 5^{n + 1}} + L_{16 · 5^{n + 1}}) / F_{4 · 5^{n + 2}}` as `1 / 6765`. -/
theorem tsum_lucas_eight_add_sixteen_five_pow_div_fib :
    ∑' n : ℕ,
      ((Nat.lucas (8 * 5 ^ (n + 1)) : ℝ) + (Nat.lucas (16 * 5 ^ (n + 1)) : ℝ)) /
        (Nat.fib (4 * 5 ^ (n + 2)) : ℝ) =
      1 / 6765 :=
  hasSum_lucas_eight_add_sixteen_five_pow_div_fib.tsum_eq

/-! ### Odd base alternating series (Theorem 8 and Remark) -/

/-- Odd-base alternating Fibonacci–Lucas telescoping series (`HasSum` form): for odd `p ≥ 3`,
the series `∑' n, (-1)^{(n + 1)(p - 1)/2}` times
`(∑ k ∈ Icc 1 ((p - 1) / 2), (-1)^k L_{2 k p^{n + 1}}) / F_{p^{n + 2}}` equals `1 / F_p`. -/
theorem hasSum_odd_base_alt_fib_telescope {p : ℕ} (hp_odd : Odd p) (hp : 3 ≤ p) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ ((n + 1) * ((p - 1) / 2)) *
          (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
            (-1 : ℝ) ^ k * (Nat.lucas (2 * k * p ^ (n + 1)) : ℝ)) /
          (Nat.fib (p ^ (n + 2)) : ℝ))
      (1 / (Nat.fib p : ℝ)) := by
  let r : ℕ := (p - 1) / 2
  let B : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (n * r) / (Nat.fib (p ^ (n + 1)) : ℝ)
  have hBnorm_eq : ∀ n, ‖B n‖ = (1 : ℝ) / (Nat.fib (p ^ (n + 1)) : ℝ) := by
    intro n
    simp only [B, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast]
  have hBnorm_sum : Summable (fun n ↦ ‖B n‖) := by
    simp_rw [hBnorm_eq]
    refine summable_inv_fib_of_add_three_le fun n ↦ ?_
    exact (add_three_le_three_pow_succ n).trans (Nat.pow_le_pow_left hp (n + 1))
  have hBnorm_succ_sum : Summable (fun n ↦ ‖B (n + 1)‖) :=
    (summable_nat_add_iff 1).mpr hBnorm_sum
  have hsum : Summable (fun n ↦ ‖B n - B (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_sub_le _ _)
      (hBnorm_sum.add hBnorm_succ_sum)
  have htend : Filter.Tendsto B Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hBnorm_eq, one_div]
    have hpow : Filter.Tendsto (fun n : ℕ ↦ p ^ (n + 1)) Filter.atTop Filter.atTop := by
      simpa [one_mul] using tendsto_mul_pow_atTop (p := p) (m := 1) (by omega) le_rfl
    exact tendsto_inv_fib_atTop_zero.comp hpow
  have htel := hasSum_sub_succ_of_summable_norm hsum htend
  have hB0 : B 0 - 0 = 1 / (Nat.fib p : ℝ) := by
    simp [B]
  rw [hB0] at htel
  refine htel.congr_fun fun n ↦ ?_
  let A : ℕ → ℝ := fun j ↦
    ∑ k ∈ Finset.Icc 1 r, (-1 : ℝ) ^ k * (Nat.lucas (2 * k * p ^ j) : ℝ)
  have h1 : (Nat.fib (p ^ (n + 1)) : ℝ) =
      (-1 : ℝ) ^ (n * r) * (Nat.fib p : ℝ) * ∏ j ∈ Finset.Ico 1 (n + 1), (1 + A j) := by
    dsimp only [r, A]
    have hz := fib_odd_pow_alt hp_odd (by omega : 1 ≤ n + 1)
    rw [Nat.add_sub_cancel] at hz
    have hr := congrArg (Int.cast (R := ℝ)) hz
    push_cast at hr
    exact hr
  have h2 : (Nat.fib (p ^ (n + 2)) : ℝ) =
      (-1 : ℝ) ^ ((n + 1) * r) * (Nat.fib p : ℝ) * ∏ j ∈ Finset.Ico 1 (n + 2), (1 + A j) := by
    dsimp only [r, A]
    have hz := fib_odd_pow_alt hp_odd (by omega : 1 ≤ n + 2)
    rw [show n + 2 - 1 = n + 1 by omega] at hz
    have hr := congrArg (Int.cast (R := ℝ)) hz
    push_cast at hr
    exact hr
  have hpow : (-1 : ℝ) ^ ((n + 1) * r) = (-1 : ℝ) ^ (n * r) * (-1 : ℝ) ^ r := by
    rw [← pow_add, add_mul, one_mul]
  have hrec : (Nat.fib (p ^ (n + 2)) : ℝ) =
      (-1 : ℝ) ^ r * (Nat.fib (p ^ (n + 1)) : ℝ) * (1 + A (n + 1)) := by
    rw [h2, Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), hpow, h1]
    ring
  have ha : (Nat.fib (p ^ (n + 1)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (pow_pos (by omega) (n + 1))).ne'
  have hb : (Nat.fib (p ^ (n + 2)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (pow_pos (by omega) (n + 2))).ne'
  have hs : (-1 : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdiff := alt_inv_sub_inv_mul (t := (-1 : ℝ) ^ (n * r)) ha hb hs hrec
  rw [← hpow] at hdiff
  simpa [B, r, A] using hdiff.symm

/-- Odd-base alternating Fibonacci–Lucas telescoping series (`tsum` form): for odd `p ≥ 3`,
the series `∑' n, (-1)^{(n + 1)(p - 1)/2}` times
`(∑ k ∈ Icc 1 ((p - 1) / 2), (-1)^k L_{2 k p^{n + 1}}) / F_{p^{n + 2}}` equals `1 / F_p`. -/
theorem tsum_odd_base_alt_fib_telescope {p : ℕ} (hp_odd : Odd p) (hp : 3 ≤ p) :
    ∑' n : ℕ,
      (-1 : ℝ) ^ ((n + 1) * ((p - 1) / 2)) *
        (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
          (-1 : ℝ) ^ k * (Nat.lucas (2 * k * p ^ (n + 1)) : ℝ)) /
        (Nat.fib (p ^ (n + 2)) : ℝ) =
      1 / (Nat.fib p : ℝ) :=
  (hasSum_odd_base_alt_fib_telescope hp_odd hp).tsum_eq

/-- Counterexample at `p = 1` showing that Theorem 8 (Eq. (33)) requires `3 ≤ p`: for positive
odd `p = 1`, all denominators remain positive (`F_1 = 1`), yet the empty inner sum yields
`0 ≠ 1 / F_1`. -/
theorem not_thm8_at_p_one :
    ¬ (∀ p : ℕ, Odd p →
        ∑' n : ℕ,
          (-1 : ℝ) ^ ((n + 1) * ((p - 1) / 2)) *
            (∑ k ∈ Finset.Icc 1 ((p - 1) / 2),
              (-1 : ℝ) ^ k * (Nat.lucas (2 * k * p ^ (n + 1)) : ℝ)) /
            (Nat.fib (p ^ (n + 2)) : ℝ) =
          1 / (Nat.fib p : ℝ)) := by
  intro h
  have h1 := h 1 (by decide)
  simp [Nat.fib] at h1

/-- Evaluation (`HasSum` form) of `∑' n, (-1)^{(n + 1) + 1} L_{2 · 3^{n + 1}} / F_{3^{n + 2}}`
as `1 / 2`. -/
theorem hasSum_alt_lucas_two_mul_three_pow_div_fib :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ ((n + 1) + 1) * (Nat.lucas (2 * 3 ^ (n + 1)) : ℝ) /
          (Nat.fib (3 ^ (n + 2)) : ℝ))
      (1 / 2) := by
  have h := hasSum_odd_base_alt_fib_telescope (p := 3) (by decide) (by decide)
  have hfib3 : Nat.fib 3 = 2 := by decide
  have hIcc : Finset.Icc 1 ((3 - 1) / 2) = {1} := by decide
  rw [hfib3] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [hIcc, Finset.sum_singleton, show (3 - 1) / 2 = 1 by decide, mul_one, pow_one]
  rw [pow_add, pow_one]
  ring

/-- Evaluation (`tsum` form) of `∑' n, (-1)^{(n + 1) + 1} L_{2 · 3^{n + 1}} / F_{3^{n + 2}}`
as `1 / 2`. -/
theorem tsum_alt_lucas_two_mul_three_pow_div_fib :
    ∑' n : ℕ,
      (-1 : ℝ) ^ ((n + 1) + 1) * (Nat.lucas (2 * 3 ^ (n + 1)) : ℝ) /
        (Nat.fib (3 ^ (n + 2)) : ℝ) =
      1 / 2 :=
  hasSum_alt_lucas_two_mul_three_pow_div_fib.tsum_eq

/-! ### Even base Lucas difference series (Theorem 9 and Remark) -/

/-- Even-base Lucas-difference telescoping series (`HasSum` form): for even `p ≥ 2`,
`∑' n, ((∑ k ∈ Icc 1 (p / 2), L_{(2k - 1) p^{n + 2} / 2}) ^ 2 - 1) / (L_{p^{n + 3}} - 2)`
equals `1 / (L_{p^2} - 2)`. -/
theorem hasSum_even_base_lucas_sub_two_telescope {p : ℕ} (hp_even : Even p) (hp : 2 ≤ p) :
    HasSum
      (fun n : ℕ ↦
        ((∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * p ^ (n + 2) / 2) : ℝ)) ^ 2 - 1) /
          ((Nat.lucas (p ^ (n + 3)) : ℝ) - 2))
      (1 / ((Nat.lucas (p ^ 2) : ℝ) - 2)) := by
  let B : ℕ → ℝ := fun n ↦ 1 / ((Nat.lucas (p ^ (n + 2)) : ℝ) - 2)
  have hp_ge2 : ∀ k ≥ 2, 2 ≤ p ^ k := fun k hk ↦
    le_trans (by decide : 2 ≤ 2 ^ 2)
      (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk) (Nat.pow_le_pow_left hp k))
  have hluc_ge3 : ∀ k ≥ 2, 3 ≤ Nat.lucas (p ^ k) := fun k hk ↦
    three_le_lucas_of_two_le (hp_ge2 k hk)
  have hanti : ∀ n, B (n + 1) ≤ B n := by
    intro n
    have hidx : p ^ (n + 2) ≤ p ^ (n + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hge1 : 1 ≤ p ^ (n + 2) := le_trans (by decide) (hp_ge2 (n + 2) (by omega))
    have hge1' : 1 ≤ p ^ (n + 3) := le_trans hge1 hidx
    have hluc_le : Nat.lucas (p ^ (n + 2)) ≤ Nat.lucas (p ^ (n + 3)) :=
      Nat.lucas_strictMonoOn.monotoneOn hge1 hge1' hidx
    have hpos : (0 : ℝ) < (Nat.lucas (p ^ (n + 2)) : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (Nat.lucas (p ^ (n + 2)) : ℝ) := by
        exact_mod_cast hluc_ge3 (n + 2) (by omega)
      linarith
    have hle : (Nat.lucas (p ^ (n + 2)) : ℝ) - 2 ≤ (Nat.lucas (p ^ (n + 3)) : ℝ) - 2 := by
      have : (Nat.lucas (p ^ (n + 2)) : ℝ) ≤ (Nat.lucas (p ^ (n + 3)) : ℝ) := by
        exact_mod_cast hluc_le
      linarith
    exact one_div_le_one_div_of_le hpos hle
  have htend : Filter.Tendsto B Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ p ^ (n + 2)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun n ↦ ?_) Filter.tendsto_id
      exact le_trans (Nat.le_add_right n 3)
        ((add_one_le_two_pow (n + 2)).trans (Nat.pow_le_pow_left hp (n + 2)))
    have hluc : Filter.Tendsto (fun n : ℕ ↦ (Nat.lucas (p ^ (n + 2)) : ℝ) - 2)
        Filter.atTop Filter.atTop := by
      have hreal : Filter.Tendsto (fun n : ℕ ↦ (Nat.lucas (p ^ (n + 2)) : ℝ))
          Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_lucas_atTop.comp hpow)
      simpa [sub_eq_add_neg] using hreal.atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))
    simp only [B, one_div]
    exact tendsto_inv_atTop_zero.comp hluc
  have hsum := hasSum_sub_succ_of_antitone hanti htend
  have hB0 : B 0 - 0 = 1 / ((Nat.lucas (p ^ 2) : ℝ) - 2) := by
    simp [B]
  rw [hB0] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  let S : ℕ → ℝ := fun j ↦
    (∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * p ^ (j + 1) / 2) : ℝ)) ^ 2
  have h1 : (Nat.lucas (p ^ (n + 2)) : ℝ) - 2 =
      ((Nat.lucas (p ^ 2) : ℝ) - 2) * ∏ j ∈ Finset.Ico 1 (n + 1), S j := by
    dsimp only [S]
    have hz := lucas_even_pow hp_even (by omega : 2 ≤ n + 2)
    rw [show n + 2 - 1 = n + 1 by omega] at hz
    have hr := congrArg (Int.cast (R := ℝ)) hz
    push_cast at hr
    linarith
  have h2 : (Nat.lucas (p ^ (n + 3)) : ℝ) - 2 =
      ((Nat.lucas (p ^ 2) : ℝ) - 2) * ∏ j ∈ Finset.Ico 1 (n + 2), S j := by
    dsimp only [S]
    have hz := lucas_even_pow hp_even (by omega : 2 ≤ n + 3)
    rw [show n + 3 - 1 = n + 2 by omega] at hz
    have hr := congrArg (Int.cast (R := ℝ)) hz
    push_cast at hr
    linarith
  have hrec : (Nat.lucas (p ^ (n + 3)) : ℝ) - 2 =
      ((Nat.lucas (p ^ (n + 2)) : ℝ) - 2) * S (n + 1) := by
    rw [h2, Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), ← mul_assoc, ← h1]
  have ha : (Nat.lucas (p ^ (n + 2)) : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (Nat.lucas (p ^ (n + 2)) : ℝ) := by exact_mod_cast hluc_ge3 (n + 2) (by omega)
    linarith
  have hb : (Nat.lucas (p ^ (n + 3)) : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (Nat.lucas (p ^ (n + 3)) : ℝ) := by exact_mod_cast hluc_ge3 (n + 3) (by omega)
    linarith
  exact (inv_sub_inv_mul ha hb hrec).symm

/-- Even-base Lucas-difference telescoping series (`tsum` form): for even `p ≥ 2`,
`∑' n, ((∑ k ∈ Icc 1 (p / 2), L_{(2k - 1) p^{n + 2} / 2}) ^ 2 - 1) / (L_{p^{n + 3}} - 2)`
equals `1 / (L_{p^2} - 2)`. -/
theorem tsum_even_base_lucas_sub_two_telescope {p : ℕ} (hp_even : Even p) (hp : 2 ≤ p) :
    ∑' n : ℕ,
      ((∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * p ^ (n + 2) / 2) : ℝ)) ^ 2 - 1) /
        ((Nat.lucas (p ^ (n + 3)) : ℝ) - 2) =
      1 / ((Nat.lucas (p ^ 2) : ℝ) - 2) :=
  (hasSum_even_base_lucas_sub_two_telescope hp_even hp).tsum_eq

/-- Evaluation (`HasSum` form) of `∑' n, (L_{2^{n + 1}} ^ 2 - 1) / (L_{2^{n + 3}} - 2)` as
`1 / 5`. -/
theorem hasSum_lucas_two_pow_sq_sub_one_div_lucas_sub_two :
    HasSum
      (fun n : ℕ ↦
        ((Nat.lucas (2 ^ (n + 1)) : ℝ) ^ 2 - 1) / ((Nat.lucas (2 ^ (n + 3)) : ℝ) - 2))
      (1 / 5) := by
  have h := hasSum_even_base_lucas_sub_two_telescope (p := 2) (by decide) (by decide)
  have hluc4 : Nat.lucas (2 ^ 2) = 7 := by
    simp [show 2 ^ 2 = 4 by decide]
  have hIcc : Finset.Icc 1 (2 / 2) = {1} := by decide
  rw [hluc4, show ((7 : ℕ) : ℝ) - 2 = 5 by norm_num] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [hIcc, Finset.sum_singleton, show 2 * 1 - 1 = 1 by decide, one_mul,
    show 2 ^ (n + 2) / 2 = 2 ^ (n + 1) by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]]

/-- Evaluation (`tsum` form) of `∑' n, (L_{2^{n + 1}} ^ 2 - 1) / (L_{2^{n + 3}} - 2)` as
`1 / 5`. -/
theorem tsum_lucas_two_pow_sq_sub_one_div_lucas_sub_two :
    ∑' n : ℕ,
      ((Nat.lucas (2 ^ (n + 1)) : ℝ) ^ 2 - 1) / ((Nat.lucas (2 ^ (n + 3)) : ℝ) - 2) =
      1 / 5 :=
  hasSum_lucas_two_pow_sq_sub_one_div_lucas_sub_two.tsum_eq

end Papers.arxiv_1603_03765
