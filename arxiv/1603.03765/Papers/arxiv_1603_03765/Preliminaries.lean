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

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Preliminaries: Apéry Telescoping, Binet Formulae, and Fibonacci–Lucas Factorizations

This module establishes the finite and infinite Apéry telescoping identities, Binet's formula and
exponential growth bounds for companion Lucas numbers `Nat.lucas`, and the eight Fibonacci–Lucas
product and sum factorizations from Sections 1–2 of Chance Sanford's *Infinite Series Involving
Fibonacci Numbers Via Apéry-Like Formulae* (`arXiv:1603.03765v1`).

## Main declarations

* `aperyB`, `aperyB_def`, `aperyB_zero`, `aperyB_sub_succ`, `apery_finite_telescoping`,
  `apery_finite_telescoping_range`: Apéry's finite telescoping sequence and telescoping identity
  over any field `K`.
* `hasSum_sub_succ_of_antitone`, `hasSum_sub_succ_of_summable_norm`: infinite telescoping `HasSum`
  bridges for antitone sequences and absolutely convergent difference series.
* `coe_lucas_eq`, `two_le_lucas_of_two_le`, `three_le_lucas_of_two_le`, `pow_two_le_fib`,
  `goldenRatio_pow_le_fib`, `pow_le_fib_of_three_le`, `fib_succ_le_goldenRatio_pow`,
  `goldenRatio_pow_le_lucas`, `lucas_le_two_mul_goldenRatio_pow`, `tendsto_fib_atTop`,
  `tendsto_lucas_atTop`, `tendsto_inv_fib_atTop_zero`, `tendsto_inv_lucas_atTop_zero`,
  `tendsto_inv_fib_pow_atTop_zero`, `tendsto_inv_lucas_pow_atTop_zero`,
  `tendsto_inv_fib_rpow_atTop_zero`, `tendsto_inv_lucas_rpow_atTop_zero`: Binet's formula for
  `Nat.lucas`, exponential growth bounds in terms of `Real.goldenRatio`, and decay-to-zero limits.
* `one_add_goldenRatio_two_mul_pow`, `one_add_goldenRatio_two_mul_pow_odd`,
  `one_add_goldenRatio_two_mul_pow_even`: exact evaluation of `1 + φ ^ (2 * n)` by parity of `n`.
* `fib_two_pow_mul`: binary power factorization `F_{2^n m} = F_m ∏_{j < n} L_{2^j m}`.
* `fib_two_mul_add_one_mul`, `lucas_two_mul_add_one_mul`, `fib_odd_div_fib_odd`,
  `lucas_odd_div_lucas_odd`: odd-multiple expansions of `F_{(2m+1)q}` and `L_{(2m+1)q}` and the
  resulting rational ratio identities for odd-indexed Fibonacci and Lucas numbers.
* `fib_odd_pow_eq`, `lucas_odd_pow_eq`, `fib_odd_pow_eq_of_odd`, `lucas_odd_pow_eq_of_odd`:
  iterated product representations for `F_{p^n}` and `L_{p^n}` when `p` is odd.
* `fib_mul_even_pow`, `fib_even_mul_odd_pow`, `fib_odd_pow_alt`, `lucas_even_pow`: Filipponi-type
  product expansions for `F_{mp^n}`, `F_{p^n}`, and `L_{p^n}`.
* `not_lemma6_as_written`: explicit counterexample (`p = 5, m = 2, n = 2`) refuting the literal
  printed form of the even-`m`, odd-`p` factorization without the factor `k` in the Lucas
  subscript.

## Source correspondence

* Section 1 (`main.tex`, Introduction):
  * Apéry sequence `B_k` and finite telescoping identity — `aperyB`, `aperyB_def`, `aperyB_zero`,
    `aperyB_sub_succ`, `apery_finite_telescoping`, `apery_finite_telescoping_range`.
* Section 2 (`main.tex`, Preliminaries):
  * Binet form for `L_n` — `coe_lucas_eq`.
  * Lemma 1 (Eq. (1)) — `one_add_goldenRatio_two_mul_pow`,
    `one_add_goldenRatio_two_mul_pow_odd`, `one_add_goldenRatio_two_mul_pow_even`.
  * Lemma 2 (Eq. (2)) — `fib_two_pow_mul`.
  * Lemma 3 (Eqs. (3)–(4)) — `fib_two_mul_add_one_mul`, `lucas_two_mul_add_one_mul`.
  * Remark 1 (after Lemma 3) — `fib_odd_div_fib_odd`, `lucas_odd_div_lucas_odd`.
  * Lemma 4 (Eqs. (5)–(6)) — `fib_odd_pow_eq`, `lucas_odd_pow_eq`,
    `fib_odd_pow_eq_of_odd`, `lucas_odd_pow_eq_of_odd`.
  * Lemma 5 (Eq. (7)) — `fib_mul_even_pow`.
  * Lemma 6 (Eq. (8), repaired) — `fib_even_mul_odd_pow`.
  * Lemma 7 (Eq. (9)) — `fib_odd_pow_alt`.
  * Lemma 8 (Eq. (10)) — `lucas_even_pow`.

## Formalization Notes

* Lemma 6, Eq. (8) (`main.tex`, line 230): the printed sum writes `L_{2 m p^j}`, omitting the
  summation index `k`. At `p = 5`, `m = 2`, `n = 2`, the printed right-hand side evaluates to
  `1664025` while `F_{50} = 12586269025`. The corrected statement with `L_{2 k m p^j}` is proved
  in `fib_even_mul_odd_pow`, and the literal printed formula is refuted in
  `not_lemma6_as_written`. See `README.md` (`## Formalization Notes`) for full details.
-/

public section

namespace Papers.arxiv_1603_03765

/-! ### Apéry finite telescoping sequence and infinite telescoping bridges -/

/-- The `0`-indexed Apéry telescoping sequence `(B_{k + 1})_{k ∈ ℕ}` associated with `x : K` and
sequence `a : ℕ → K`, given at `k = 0` by `1 / x` and at general `k` by
`(∏ j ∈ Finset.range k, a j) / (x * ∏ j ∈ Finset.range k, (x + a j))`. -/
@[expose]
def aperyB {K : Type*} [Field K] (x : K) (a : ℕ → K) (k : ℕ) : K :=
  (∏ j ∈ Finset.range k, a j) / (x * ∏ j ∈ Finset.range k, (x + a j))

/-- Definitional expansion of `aperyB`. -/
theorem aperyB_def {K : Type*} [Field K] (x : K) (a : ℕ → K) (k : ℕ) :
    aperyB x a k = (∏ j ∈ Finset.range k, a j) / (x * ∏ j ∈ Finset.range k, (x + a j)) :=
  rfl

/-- Base value of `aperyB` at index `0`: `aperyB x a 0 = 1 / x`. -/
@[simp]
theorem aperyB_zero {K : Type*} [Field K] (x : K) (a : ℕ → K) : aperyB x a 0 = 1 / x := by
  simp [aperyB]

/-- Consecutive difference of `aperyB` under nonvanishing denominators:
`aperyB x a k - aperyB x a (k + 1)` equals
`(∏ j ∈ Finset.range k, a j) / ∏ j ∈ Finset.range (k + 1), (x + a j)`. -/
theorem aperyB_sub_succ {K : Type*} [Field K] {x : K} {a : ℕ → K} {k : ℕ}
    (hx : x ≠ 0) (hxa : ∀ j ≤ k, x + a j ≠ 0) :
    aperyB x a k - aperyB x a (k + 1) =
      (∏ j ∈ Finset.range k, a j) / (∏ j ∈ Finset.range (k + 1), (x + a j)) := by
  have hprod_k : (∏ j ∈ Finset.range k, (x + a j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hxa j (Nat.le_of_lt (Finset.mem_range.mp hj))
  have hxa_k : x + a k ≠ 0 := hxa k le_rfl
  simp only [aperyB, Finset.prod_range_succ]
  field_simp
  ring

/-- Apéry's finite telescoping identity summed over `Finset.range n`. -/
theorem apery_finite_telescoping_range {K : Type*} [Field K] {x : K} {a : ℕ → K} {n : ℕ}
    (hx : x ≠ 0) (hxa : ∀ j < n, x + a j ≠ 0) :
    ∑ k ∈ Finset.range n,
        (∏ j ∈ Finset.range k, a j) / (∏ j ∈ Finset.range (k + 1), (x + a j)) =
      1 / x - (∏ j ∈ Finset.range n, a j) / (x * ∏ j ∈ Finset.range n, (x + a j)) := by
  have hterm :
      ∑ k ∈ Finset.range n,
          (∏ j ∈ Finset.range k, a j) / (∏ j ∈ Finset.range (k + 1), (x + a j)) =
        ∑ k ∈ Finset.range n, (aperyB x a k - aperyB x a (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    exact (aperyB_sub_succ hx fun j hj ↦ hxa j (lt_of_le_of_lt hj hkn)).symm
  rw [hterm, Finset.sum_range_sub' (aperyB x a) n, aperyB_zero, aperyB]

/-- Apéry's finite telescoping identity for `1 ≤ n`, splitting off the `k = 0` term
`1 / (x + a 0)` from the sum over `Finset.Ico 1 n`. -/
theorem apery_finite_telescoping {K : Type*} [Field K] {x : K} {a : ℕ → K} {n : ℕ}
    (hn : 1 ≤ n) (hx : x ≠ 0) (hxa : ∀ j < n, x + a j ≠ 0) :
    1 / (x + a 0) +
        ∑ k ∈ Finset.Ico 1 n,
          (∏ j ∈ Finset.range k, a j) / (∏ j ∈ Finset.range (k + 1), (x + a j)) =
      1 / x - (∏ j ∈ Finset.range n, a j) / (x * ∏ j ∈ Finset.range n, (x + a j)) := by
  have h := apery_finite_telescoping_range hx hxa
  rwa [Finset.sum_range_eq_add_Ico _ hn, Finset.prod_range_zero, Finset.prod_range_one] at h

/-- Infinite telescoping sum for an antitone real sequence converging to `L`: the difference series
`fun n ↦ B n - B (n + 1)` has sum `B 0 - L`. -/
theorem hasSum_sub_succ_of_antitone {B : ℕ → ℝ} {L : ℝ}
    (hanti : ∀ n, B (n + 1) ≤ B n) (htend : Filter.Tendsto B Filter.atTop (nhds L)) :
    HasSum (fun n ↦ B n - B (n + 1)) (B 0 - L) := by
  have hnonneg : ∀ n, 0 ≤ B n - B (n + 1) := fun n ↦ sub_nonneg.mpr (hanti n)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  simp_rw [Finset.sum_range_sub']
  exact tendsto_const_nhds.sub htend

/-- Infinite telescoping sum for an absolutely summable real difference series whose sequence `B`
converges to `L`: the difference series `fun n ↦ B n - B (n + 1)` has sum `B 0 - L`. -/
theorem hasSum_sub_succ_of_summable_norm {B : ℕ → ℝ} {L : ℝ}
    (hsum : Summable (fun n ↦ ‖B n - B (n + 1)‖))
    (htend : Filter.Tendsto B Filter.atTop (nhds L)) :
    HasSum (fun n ↦ B n - B (n + 1)) (B 0 - L) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  simp_rw [Finset.sum_range_sub']
  exact tendsto_const_nhds.sub htend

/-! ### Binet formula for `Nat.lucas`, exponential growth bounds, and decay limits -/

private lemma goldenRatio_pow_add_two (k : ℕ) :
    Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
  calc
    Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by ring
    _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
    _ = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by ring

/-- Binet's formula for companion Lucas numbers:
`(Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n`. -/
theorem coe_lucas_eq (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    rw [Nat.lucas_one, Nat.cast_one, pow_one, pow_one, Real.goldenRatio_add_goldenConj]
  | more n ih0 ih1 =>
    have hrec : (Nat.lucas (n + 2) : ℝ) = Nat.lucas n + Nat.lucas (n + 1) := by
      exact_mod_cast Nat.lucas_add_two n
    have h1 := goldenRatio_pow_add_two n
    have h2 : Real.goldenConj ^ (n + 2) = Real.goldenConj ^ n + Real.goldenConj ^ (n + 1) := by
      calc
        Real.goldenConj ^ (n + 2) = Real.goldenConj ^ n * Real.goldenConj ^ 2 := by ring
        _ = Real.goldenConj ^ n * (Real.goldenConj + 1) := by rw [Real.goldenConj_sq]
        _ = Real.goldenConj ^ n + Real.goldenConj ^ (n + 1) := by ring
    linarith

/-- Every Lucas number with index `n ≥ 2` is at least `3`. -/
theorem three_le_lucas_of_two_le {n : ℕ} (hn : 2 ≤ n) : 3 ≤ Nat.lucas n := by
  have h2 : Nat.lucas 2 ≤ Nat.lucas n :=
    Nat.lucas_strictMonoOn.monotoneOn (by simp) (by simp; omega) hn
  rwa [Nat.lucas_two] at h2

/-- Every Lucas number with index `n ≥ 2` is at least `2`. -/
theorem two_le_lucas_of_two_le {n : ℕ} (hn : 2 ≤ n) : 2 ≤ Nat.lucas n :=
  le_trans (by decide) (three_le_lucas_of_two_le hn)

/-- Exponential lower bound in `ℕ` on odd-indexed Fibonacci numbers:
`2 ^ k ≤ Nat.fib (2 * k + 1)`. -/
theorem pow_two_le_fib (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : Nat.fib (2 * (k + 1) + 1) =
        Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
      exact Nat.fib_add_two
    have h2 : Nat.fib (2 * k + 1) ≤ Nat.fib (2 * k + 2) := Nat.fib_le_fib_succ
    rw [pow_succ']
    omega

/-- Golden-ratio lower bound on Fibonacci numbers:
`Real.goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ)` for every `k : ℕ`. -/
theorem goldenRatio_pow_le_fib (k : ℕ) :
    Real.goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := Real.goldenRatio_lt_two
    have hf3 : Nat.fib 3 = 2 := by decide
    rw [pow_one, hf3]
    norm_num
    linarith
  | more k ih0 ih1 =>
    have hrec : (Nat.fib (k + 4) : ℝ) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
      exact_mod_cast Nat.fib_add_two (n := k + 2)
    have hsq := goldenRatio_pow_add_two k
    linarith

/-- Exponential lower bound on Fibonacci numbers for `3 ≤ n`:
`(3 / 2 : ℝ) ^ (n - 2) ≤ (Nat.fib n : ℝ)`. -/
theorem pow_le_fib_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (3 / 2 : ℝ) ^ (n - 2) ≤ (Nat.fib n : ℝ) := by
  have hsqrt5 : (2 : ℝ) ≤ Real.sqrt 5 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have h32 : (3 / 2 : ℝ) ≤ Real.goldenRatio := by
    rw [Real.goldenRatio]
    linarith
  have hpow : (3 / 2 : ℝ) ^ (n - 2) ≤ Real.goldenRatio ^ (n - 2) :=
    pow_le_pow_left₀ (by norm_num) h32 _
  have hfib := goldenRatio_pow_le_fib (n - 2)
  rw [show n - 2 + 2 = n by omega] at hfib
  exact hpow.trans hfib

/-- Golden-ratio upper bound on Fibonacci numbers:
`(Nat.fib (k + 1) : ℝ) ≤ Real.goldenRatio ^ k` for every `k : ℕ`. -/
theorem fib_succ_le_goldenRatio_pow (k : ℕ) :
    (Nat.fib (k + 1) : ℝ) ≤ Real.goldenRatio ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := Real.one_lt_goldenRatio
    have hf2 : Nat.fib 2 = 1 := by decide
    rw [pow_one, hf2]
    norm_num
    linarith
  | more k ih0 ih1 =>
    have hrec : (Nat.fib (k + 3) : ℝ) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
      exact_mod_cast Nat.fib_add_two (n := k + 1)
    have hsq := goldenRatio_pow_add_two k
    linarith

/-- Golden-ratio lower bound on Lucas numbers:
`Real.goldenRatio ^ k ≤ (Nat.lucas (k + 1) : ℝ)` for every `k : ℕ`. -/
theorem goldenRatio_pow_le_lucas (k : ℕ) :
    Real.goldenRatio ^ k ≤ (Nat.lucas (k + 1) : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := Real.goldenRatio_lt_two
    have h2 : (Nat.lucas 2 : ℝ) = 3 := by
      exact_mod_cast Nat.lucas_two
    linarith
  | more k ih0 ih1 =>
    have hrec : (Nat.lucas (k + 3) : ℝ) = Nat.lucas (k + 1) + Nat.lucas (k + 2) := by
      exact_mod_cast Nat.lucas_add_two (k + 1)
    have hsq := goldenRatio_pow_add_two k
    linarith

/-- Golden-ratio upper bound on Lucas numbers:
`(Nat.lucas k : ℝ) ≤ 2 * Real.goldenRatio ^ k` for every `k : ℕ`. -/
theorem lucas_le_two_mul_goldenRatio_pow (k : ℕ) :
    (Nat.lucas k : ℝ) ≤ 2 * Real.goldenRatio ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := Real.one_lt_goldenRatio
    simp only [Nat.lucas_one, Nat.cast_one, pow_one]
    linarith
  | more k ih0 ih1 =>
    have hrec : (Nat.lucas (k + 2) : ℝ) = Nat.lucas k + Nat.lucas (k + 1) := by
      exact_mod_cast Nat.lucas_add_two k
    have hsq := goldenRatio_pow_add_two k
    linarith

/-- The Fibonacci sequence tends to `∞` along `Filter.atTop`. -/
theorem tendsto_fib_atTop : Filter.Tendsto Nat.fib Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_atTop.mpr ⟨5, fun _ hn ↦ Nat.le_fib_self hn⟩) Filter.tendsto_id

/-- The Lucas sequence tends to `∞` along `Filter.atTop`. -/
theorem tendsto_lucas_atTop : Filter.Tendsto Nat.lucas Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_) tendsto_fib_atTop
  have h1 := Nat.two_mul_fib_succ n
  have h2 : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_le_fib_succ
  omega

/-- Reciprocals of Fibonacci numbers tend to `0`. -/
theorem tendsto_inv_fib_atTop_zero :
    Filter.Tendsto (fun n ↦ (Nat.fib n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_fib_atTop)

/-- Reciprocals of Lucas numbers tend to `0`. -/
theorem tendsto_inv_lucas_atTop_zero :
    Filter.Tendsto (fun n ↦ (Nat.lucas n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_lucas_atTop)

/-- Reciprocal natural-number powers of Fibonacci numbers tend to `0` for `1 ≤ k`. -/
theorem tendsto_inv_fib_pow_atTop_zero {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun n ↦ ((Nat.fib n : ℝ) ^ k)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp
    ((Filter.tendsto_pow_atTop (by omega)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_fib_atTop))

/-- Reciprocal natural-number powers of Lucas numbers tend to `0` for `1 ≤ k`. -/
theorem tendsto_inv_lucas_pow_atTop_zero {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun n ↦ ((Nat.lucas n : ℝ) ^ k)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp
    ((Filter.tendsto_pow_atTop (by omega)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_lucas_atTop))

/-- Reciprocal positive real powers of Fibonacci numbers tend to `0`. -/
theorem tendsto_inv_fib_rpow_atTop_zero {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun n ↦ ((Nat.fib n : ℝ) ^ a)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp tendsto_fib_atTop))

/-- Reciprocal positive real powers of Lucas numbers tend to `0`. -/
theorem tendsto_inv_lucas_rpow_atTop_zero {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun n ↦ ((Nat.lucas n : ℝ) ^ a)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp tendsto_lucas_atTop))

/-! ### Golden-ratio parity identity and binary power factorization -/

/-- For odd `n`, `1 + φ ^ (2 * n) = √5 * F_n * φ ^ n`. -/
theorem one_add_goldenRatio_two_mul_pow_odd {n : ℕ} (hn : Odd n) :
    1 + Real.goldenRatio ^ (2 * n) =
      Real.sqrt 5 * (Nat.fib n : ℝ) * Real.goldenRatio ^ n := by
  have hsqrt : Real.sqrt 5 ≠ 0 := by positivity
  have hbin := Real.coe_fib_eq n
  have hneg : Real.goldenConj ^ n * Real.goldenRatio ^ n = -1 := by
    rw [← mul_pow, Real.goldenConj_mul_goldenRatio, hn.neg_one_pow]
  have hmul :
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) * Real.goldenRatio ^ n =
        Real.goldenRatio ^ (2 * n) - Real.goldenConj ^ n * Real.goldenRatio ^ n := by
    rw [sub_mul, ← pow_add, ← two_mul]
  rw [hbin]
  calc
    1 + Real.goldenRatio ^ (2 * n)
      = Real.goldenRatio ^ (2 * n) - (-1) := by ring
    _ = Real.goldenRatio ^ (2 * n) - Real.goldenConj ^ n * Real.goldenRatio ^ n := by rw [hneg]
    _ = (Real.goldenRatio ^ n - Real.goldenConj ^ n) * Real.goldenRatio ^ n := hmul.symm
    _ = Real.sqrt 5 * ((Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5) *
          Real.goldenRatio ^ n := by
        field_simp

/-- For even `n`, `1 + φ ^ (2 * n) = L_n * φ ^ n`. -/
theorem one_add_goldenRatio_two_mul_pow_even {n : ℕ} (hn : Even n) :
    1 + Real.goldenRatio ^ (2 * n) = (Nat.lucas n : ℝ) * Real.goldenRatio ^ n := by
  have hbin := coe_lucas_eq n
  have hpos : Real.goldenConj ^ n * Real.goldenRatio ^ n = 1 := by
    rw [← mul_pow, Real.goldenConj_mul_goldenRatio, hn.neg_one_pow]
  have hmul :
      (Real.goldenRatio ^ n + Real.goldenConj ^ n) * Real.goldenRatio ^ n =
        Real.goldenRatio ^ (2 * n) + Real.goldenConj ^ n * Real.goldenRatio ^ n := by
    rw [add_mul, ← pow_add, ← two_mul]
  rw [hbin, hmul, hpos, add_comm]

/-- For `0 < n`, `1 + φ ^ (2 * n)` equals `√5 * F_n * φ ^ n` when `n` is odd and `L_n * φ ^ n`
when `n` is even. -/
theorem one_add_goldenRatio_two_mul_pow {n : ℕ} (hn : 0 < n) :
    1 + Real.goldenRatio ^ (2 * n) =
      if Odd n then Real.sqrt 5 * (Nat.fib n : ℝ) * Real.goldenRatio ^ n
      else (Nat.lucas n : ℝ) * Real.goldenRatio ^ n := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n =>
    split_ifs with hodd
    · exact one_add_goldenRatio_two_mul_pow_odd hodd
    · exact one_add_goldenRatio_two_mul_pow_even (Nat.not_odd_iff_even.mp hodd)

/-- Binary power factorization in `ℕ`:
`Nat.fib (2 ^ n * m) = Nat.fib m * ∏ j ∈ Finset.range n, Nat.lucas (2 ^ j * m)`. -/
theorem fib_two_pow_mul (m n : ℕ) :
    Nat.fib (2 ^ n * m) = Nat.fib m * ∏ j ∈ Finset.range n, Nat.lucas (2 ^ j * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, Nat.fib_two_mul_eq_fib_mul_lucas, ih, Finset.prod_range_succ,
      mul_assoc]

/-! ### Odd-multiple expansions and ratio identities -/

private lemma fib_add_two_mul_intCast (a b : ℕ) :
    (Nat.fib (a + 2 * b) : ℤ) =
      (-1 : ℤ) ^ b * (Nat.fib a : ℤ) + (Nat.fib b : ℤ) * (Nat.lucas (a + b) : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  have hsqrt : Real.sqrt 5 ≠ 0 := by positivity
  have hprod : (Real.goldenRatio * Real.goldenConj) ^ b = (-1 : ℝ) ^ b := by
    rw [Real.goldenRatio_mul_goldenConj]
  have halg :
      ∀ x y : ℝ,
        x ^ (a + 2 * b) - y ^ (a + 2 * b) =
          (x * y) ^ b * (x ^ a - y ^ a) + (x ^ b - y ^ b) * (x ^ (a + b) + y ^ (a + b)) := by
    intro x y
    rw [show a + 2 * b = a + b + b by omega, pow_add, pow_add, mul_pow]
    ring
  push_cast
  simp only [Real.coe_fib_eq, coe_lucas_eq]
  field_simp
  rw [halg Real.goldenRatio Real.goldenConj, hprod]

private lemma lucas_add_two_mul_intCast (a b : ℕ) :
    (Nat.lucas (a + 2 * b) : ℤ) =
      (-1 : ℤ) ^ (b + 1) * (Nat.lucas a : ℤ) +
        (Nat.lucas b : ℤ) * (Nat.lucas (a + b) : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  have hprod : (Real.goldenRatio * Real.goldenConj) ^ b = (-1 : ℝ) ^ b := by
    rw [Real.goldenRatio_mul_goldenConj]
  have halg :
      ∀ x y : ℝ,
        x ^ (a + 2 * b) + y ^ (a + 2 * b) =
          -(x * y) ^ b * (x ^ a + y ^ a) + (x ^ b + y ^ b) * (x ^ (a + b) + y ^ (a + b)) := by
    intro x y
    rw [show a + 2 * b = a + b + b by omega, pow_add, pow_add, mul_pow]
    ring
  push_cast
  simp only [coe_lucas_eq]
  rw [halg Real.goldenRatio Real.goldenConj, hprod, pow_succ]
  ring

/-- Odd-multiple factorization of Fibonacci numbers in `ℤ`:
`F_{(2m+1)q} = F_q ((-1)^{mq} + ∑ k ∈ Finset.range m, (-1)^{kq} L_{2(m-k)q})`. -/
theorem fib_two_mul_add_one_mul (q m : ℕ) :
    (Nat.fib ((2 * m + 1) * q) : ℤ) =
      (Nat.fib q : ℤ) *
        ((-1 : ℤ) ^ (m * q) +
          ∑ k ∈ Finset.range m, (-1 : ℤ) ^ (k * q) * (Nat.lucas (2 * (m - k) * q) : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hidx1 : (2 * (m + 1) + 1) * q = (2 * m + 1) * q + 2 * q := by ring
    have hidx2 : (2 * m + 1) * q + q = 2 * (m + 1) * q := by ring
    rw [hidx1, fib_add_two_mul_intCast, hidx2, ih]
    rw [Finset.sum_range_succ']
    have hcongr :
        ∑ k ∈ Finset.range m,
            (-1 : ℤ) ^ ((k + 1) * q) * (Nat.lucas (2 * (m + 1 - (k + 1)) * q) : ℤ) =
          (-1 : ℤ) ^ q *
            ∑ k ∈ Finset.range m,
              (-1 : ℤ) ^ (k * q) * (Nat.lucas (2 * (m - k) * q) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show m + 1 - (k + 1) = m - k by omega, show (k + 1) * q = q + k * q by ring, pow_add]
      ring
    rw [hcongr]
    simp only [zero_mul, pow_zero, one_mul, tsub_zero]
    rw [show (m + 1) * q = q + m * q by ring, pow_add]
    ring

/-- Odd-multiple factorization of Lucas numbers in `ℤ`:
`L_{(2m+1)q} = L_q ((-1)^{m(q+1)} + ∑ k ∈ Finset.range m, (-1)^{k(q+1)} L_{2(m-k)q})`. -/
theorem lucas_two_mul_add_one_mul (q m : ℕ) :
    (Nat.lucas ((2 * m + 1) * q) : ℤ) =
      (Nat.lucas q : ℤ) *
        ((-1 : ℤ) ^ (m * (q + 1)) +
          ∑ k ∈ Finset.range m,
            (-1 : ℤ) ^ (k * (q + 1)) * (Nat.lucas (2 * (m - k) * q) : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hidx1 : (2 * (m + 1) + 1) * q = (2 * m + 1) * q + 2 * q := by ring
    have hidx2 : (2 * m + 1) * q + q = 2 * (m + 1) * q := by ring
    rw [hidx1, lucas_add_two_mul_intCast, hidx2, ih]
    rw [Finset.sum_range_succ']
    have hcongr :
        ∑ k ∈ Finset.range m,
            (-1 : ℤ) ^ ((k + 1) * (q + 1)) * (Nat.lucas (2 * (m + 1 - (k + 1)) * q) : ℤ) =
          (-1 : ℤ) ^ (q + 1) *
            ∑ k ∈ Finset.range m,
              (-1 : ℤ) ^ (k * (q + 1)) * (Nat.lucas (2 * (m - k) * q) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show m + 1 - (k + 1) = m - k by omega,
        show (k + 1) * (q + 1) = (q + 1) + k * (q + 1) by ring, pow_add]
      ring
    rw [hcongr]
    simp only [zero_mul, pow_zero, one_mul, tsub_zero]
    rw [show (m + 1) * (q + 1) = (q + 1) + m * (q + 1) by ring, pow_add]
    ring

private lemma neg_one_pow_mul_odd {a b : ℕ} (hb : Odd b) :
    (-1 : ℤ) ^ (a * b) = (-1 : ℤ) ^ a := by
  rw [mul_comm, pow_mul, hb.neg_one_pow]

private lemma neg_one_pow_mul_even {a b : ℕ} (hb : Even b) :
    (-1 : ℤ) ^ (a * b) = 1 := by
  rw [mul_comm, pow_mul, hb.neg_one_pow, one_pow]

/-- Rational ratio of two odd-indexed Fibonacci numbers `F_{2l+1} / F_{2m+1}` for `0 < l` and
`0 < m`, expressed via alternating Lucas sums. -/
theorem fib_odd_div_fib_odd {l m : ℕ} (hl : 0 < l) (hm : 0 < m) :
    (Nat.fib (2 * l + 1) : ℚ) / (Nat.fib (2 * m + 1) : ℚ) =
      ((-1 : ℚ) ^ l +
          ∑ k ∈ Finset.range l, (-1 : ℚ) ^ k * (Nat.lucas (2 * (l - k) * (2 * m + 1)) : ℚ)) /
        ((-1 : ℚ) ^ m +
          ∑ k ∈ Finset.range m, (-1 : ℚ) ^ k * (Nat.lucas (2 * (m - k) * (2 * l + 1)) : ℚ)) := by
  have hl_odd : Odd (2 * l + 1) := ⟨l, rfl⟩
  have hm_odd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hl_pos : 0 < 2 * l + 1 := lt_trans hl (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left l two_pos))
  have hm_pos : 0 < 2 * m + 1 := lt_trans hm (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left m two_pos))
  have h1 :
      (Nat.fib ((2 * l + 1) * (2 * m + 1)) : ℚ) =
        (Nat.fib (2 * m + 1) : ℚ) *
          ((-1 : ℚ) ^ l +
            ∑ k ∈ Finset.range l,
              (-1 : ℚ) ^ k * (Nat.lucas (2 * (l - k) * (2 * m + 1)) : ℚ)) := by
    have hz := fib_two_mul_add_one_mul (2 * m + 1) l
    simp only [neg_one_pow_mul_odd hm_odd] at hz
    exact_mod_cast hz
  have h2 :
      (Nat.fib ((2 * m + 1) * (2 * l + 1)) : ℚ) =
        (Nat.fib (2 * l + 1) : ℚ) *
          ((-1 : ℚ) ^ m +
            ∑ k ∈ Finset.range m,
              (-1 : ℚ) ^ k * (Nat.lucas (2 * (m - k) * (2 * l + 1)) : ℚ)) := by
    have hz := fib_two_mul_add_one_mul (2 * l + 1) m
    simp only [neg_one_pow_mul_odd hl_odd] at hz
    exact_mod_cast hz
  have hprod_ne : (Nat.fib ((2 * m + 1) * (2 * l + 1)) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr (Nat.mul_pos hm_pos hl_pos)).ne'
  have hfm_ne : (Nat.fib (2 * m + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr hm_pos).ne'
  have hden_ne :
      ((-1 : ℚ) ^ m +
          ∑ k ∈ Finset.range m,
            (-1 : ℚ) ^ k * (Nat.lucas (2 * (m - k) * (2 * l + 1)) : ℚ)) ≠ 0 :=
    right_ne_zero_of_mul (h2 ▸ hprod_ne)
  rw [mul_comm (2 * l + 1) (2 * m + 1)] at h1
  rw [div_eq_div_iff hfm_ne hden_ne]
  linarith

/-- Rational ratio of two odd-indexed Lucas numbers `L_{2l+1} / L_{2m+1}` for `0 < l` and
`0 < m`, expressed via Lucas sums. -/
theorem lucas_odd_div_lucas_odd {l m : ℕ} (hl : 0 < l) (hm : 0 < m) :
    (Nat.lucas (2 * l + 1) : ℚ) / (Nat.lucas (2 * m + 1) : ℚ) =
      (1 + ∑ k ∈ Finset.range l, (Nat.lucas (2 * (l - k) * (2 * m + 1)) : ℚ)) /
        (1 + ∑ k ∈ Finset.range m, (Nat.lucas (2 * (m - k) * (2 * l + 1)) : ℚ)) := by
  have hl_even : Even (2 * l + 1 + 1) := ⟨l + 1, by omega⟩
  have hm_even : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
  have hml_ge : 2 ≤ (2 * m + 1) * (2 * l + 1) := by nlinarith [hl, hm]
  have h1 :
      (Nat.lucas ((2 * l + 1) * (2 * m + 1)) : ℚ) =
        (Nat.lucas (2 * m + 1) : ℚ) *
          (1 + ∑ k ∈ Finset.range l, (Nat.lucas (2 * (l - k) * (2 * m + 1)) : ℚ)) := by
    have hz := lucas_two_mul_add_one_mul (2 * m + 1) l
    simp only [neg_one_pow_mul_even hm_even, one_mul] at hz
    exact_mod_cast hz
  have h2 :
      (Nat.lucas ((2 * m + 1) * (2 * l + 1)) : ℚ) =
        (Nat.lucas (2 * l + 1) : ℚ) *
          (1 + ∑ k ∈ Finset.range m, (Nat.lucas (2 * (m - k) * (2 * l + 1)) : ℚ)) := by
    have hz := lucas_two_mul_add_one_mul (2 * l + 1) m
    simp only [neg_one_pow_mul_even hl_even, one_mul] at hz
    exact_mod_cast hz
  have hprod_ge : 3 ≤ Nat.lucas ((2 * m + 1) * (2 * l + 1)) :=
    three_le_lucas_of_two_le hml_ge
  have hprod_ne : (Nat.lucas ((2 * m + 1) * (2 * l + 1)) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : 0 < Nat.lucas ((2 * m + 1) * (2 * l + 1))).ne'
  have hlm_ne : (Nat.lucas (2 * m + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.lucas_pos _).ne'
  have hden_ne :
      (1 + ∑ k ∈ Finset.range m, (Nat.lucas (2 * (m - k) * (2 * l + 1)) : ℚ)) ≠ 0 :=
    right_ne_zero_of_mul (h2 ▸ hprod_ne)
  rw [mul_comm (2 * l + 1) (2 * m + 1)] at h1
  rw [div_eq_div_iff hlm_ne hden_ne]
  linarith

/-! ### Prime- and odd-power Fibonacci–Lucas product factorizations -/

/-- Iterated product factorization of `F_{(2m+1)^n}` in `ℤ`. -/
theorem fib_odd_pow_eq (m n : ℕ) :
    (Nat.fib ((2 * m + 1) ^ n) : ℤ) =
      ∏ j ∈ Finset.range n,
        ((-1 : ℤ) ^ m +
          ∑ k ∈ Finset.range m,
            (-1 : ℤ) ^ k * (Nat.lucas (2 * (m - k) * (2 * m + 1) ^ j) : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hodd : Odd ((2 * m + 1) ^ n) := Odd.pow ⟨m, rfl⟩
    rw [pow_succ', fib_two_mul_add_one_mul, ih, Finset.prod_range_succ]
    simp only [neg_one_pow_mul_odd hodd]

/-- Iterated product factorization of `L_{(2m+1)^n}` in `ℕ`. -/
theorem lucas_odd_pow_eq (m n : ℕ) :
    Nat.lucas ((2 * m + 1) ^ n) =
      ∏ j ∈ Finset.range n,
        (1 + ∑ k ∈ Finset.range m, Nat.lucas (2 * (m - k) * (2 * m + 1) ^ j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.cast_injective (R := ℤ)
    have hodd : Odd ((2 * m + 1) ^ n) := Odd.pow ⟨m, rfl⟩
    have heven : Even ((2 * m + 1) ^ n + 1) := hodd.add_one
    rw [pow_succ', lucas_two_mul_add_one_mul]
    simp only [neg_one_pow_mul_even heven, one_mul]
    rw [ih]
    push_cast
    rw [Finset.prod_range_succ]

/-- Iterated product factorization of `F_{p^n}` in `ℤ` for arbitrary odd `p : ℕ`. -/
theorem fib_odd_pow_eq_of_odd {p n : ℕ} (hp : Odd p) :
    (Nat.fib (p ^ n) : ℤ) =
      ∏ j ∈ Finset.range n,
        ((-1 : ℤ) ^ ((p - 1) / 2) +
          ∑ k ∈ Finset.range ((p - 1) / 2),
            (-1 : ℤ) ^ k * (Nat.lucas (2 * ((p - 1) / 2 - k) * p ^ j) : ℤ)) := by
  obtain ⟨m, rfl⟩ := hp
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm]
  exact fib_odd_pow_eq m n

/-- Iterated product factorization of `L_{p^n}` in `ℕ` for arbitrary odd `p : ℕ`. -/
theorem lucas_odd_pow_eq_of_odd {p n : ℕ} (hp : Odd p) :
    Nat.lucas (p ^ n) =
      ∏ j ∈ Finset.range n,
        (1 + ∑ k ∈ Finset.range ((p - 1) / 2), Nat.lucas (2 * ((p - 1) / 2 - k) * p ^ j)) := by
  obtain ⟨m, rfl⟩ := hp
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm]
  exact lucas_odd_pow_eq m n

private lemma fib_two_mul_mul_of_even {q : ℕ} (hq : Even q) (r : ℕ) :
    Nat.fib (2 * r * q) = Nat.fib q * ∑ k ∈ Finset.Icc 1 r, Nat.lucas ((2 * k - 1) * q) := by
  apply Nat.cast_injective (R := ℤ)
  induction r with
  | zero => simp
  | succ r ih =>
    have hidx1 : 2 * (r + 1) * q = 2 * r * q + 2 * q := by ring
    have hidx2 : 2 * r * q + q = (2 * (r + 1) - 1) * q := by
      rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
      ring
    rw [hidx1, fib_add_two_mul_intCast, hidx2, hq.neg_one_pow, one_mul]
    rw [ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring

/-- Filipponi-type factorization of `F_{m p^n}` for even `p` and `1 ≤ m, n`. -/
theorem fib_mul_even_pow {p m n : ℕ} (hp : Even p) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.fib (m * p ^ n) =
      Nat.fib (m * p) *
        ∏ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Icc 1 (p / 2), Nat.lucas ((2 * k - 1) * m * p ^ j) := by
  cases m with
  | zero => exact absurd hm (by decide)
  | succ m =>
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hpn_even : Even ((m + 1) * p ^ n) :=
        Even.mul_left (hp.pow_of_ne_zero (by omega)) (m + 1)
      have hp_eq : p = 2 * (p / 2) := by
        rcases hp with ⟨r, rfl⟩
        omega
      have hidx : (m + 1) * p ^ (n + 1) = 2 * (p / 2) * ((m + 1) * p ^ n) := by
        rw [pow_succ']
        nth_rw 1 [hp_eq]
        ring
      rw [hidx, fib_two_mul_mul_of_even hpn_even (p / 2), ih, Finset.prod_Ico_succ_top hn,
        mul_assoc]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc]

private lemma fib_odd_mul_of_even {q : ℕ} (hq : Even q) (r : ℕ) :
    Nat.fib ((2 * r + 1) * q) =
      Nat.fib q * (1 + ∑ k ∈ Finset.Icc 1 r, Nat.lucas (2 * k * q)) := by
  apply Nat.cast_injective (R := ℤ)
  have hz := fib_two_mul_add_one_mul q r
  simp only [neg_one_pow_mul_even hq, one_mul] at hz
  rw [hz]
  push_cast
  congr 2
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right]
  rw [← Finset.sum_range_reflect (fun k ↦ (Nat.lucas (2 * (1 + k) * q) : ℤ)) r]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k < r := Finset.mem_range.mp hk
  rw [show 1 + (r - 1 - k) = r - k by omega]

/-- Corrected Filipponi-type factorization of `F_{m p^n}` for odd `p`, even `m`, and `1 ≤ n`. -/
theorem fib_even_mul_odd_pow {p m n : ℕ} (hp : Odd p) (hm : Even m) (hn : 1 ≤ n) :
    Nat.fib (m * p ^ n) =
      Nat.fib (m * p) *
        ∏ j ∈ Finset.Ico 1 n,
          (1 + ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), Nat.lucas (2 * k * m * p ^ j)) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hpn_even : Even (m * p ^ n) := hm.mul_right (p ^ n)
    have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by
      rcases hp with ⟨r, rfl⟩
      omega
    have hidx : m * p ^ (n + 1) = (2 * ((p - 1) / 2) + 1) * (m * p ^ n) := by
      rw [pow_succ', mul_left_comm, ← hp_eq]
    rw [hidx, fib_odd_mul_of_even hpn_even ((p - 1) / 2), ih, Finset.prod_Ico_succ_top hn,
      mul_assoc]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_assoc]

/-- Counterexample (`p = 5, m = 2, n = 2`) refuting the literal printed even-`m`, odd-`p`
factorization in which the summation index `k` is omitted from `L_{2 m p^j}`. -/
theorem not_lemma6_as_written :
    ¬ (∀ p m n : ℕ, Odd p → Even m → 1 ≤ n →
        Nat.fib (m * p ^ n) =
          Nat.fib (m * p) *
            ∏ j ∈ Finset.Ico 1 n,
              (1 + ∑ _k ∈ Finset.Icc 1 ((p - 1) / 2), Nat.lucas (2 * m * p ^ j))) := by
  intro h
  have h522 := h 5 2 2 (by decide) (by decide) (by decide)
  have hluc20 : Nat.lucas 20 = 2 * Nat.fib 21 - Nat.fib 20 := by
    have hlin := Nat.two_mul_fib_succ 20
    rw [show (20 + 1 : ℕ) = 21 from rfl] at hlin
    omega
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have hIcc : Finset.Icc 1 ((5 - 1) / 2) = {1, 2} := by decide
  rw [hIco, Finset.prod_singleton, hIcc, Finset.sum_pair (by decide)] at h522
  rw [show 2 * 5 ^ 2 = 50 by decide, show 2 * 5 = 10 by decide,
    show 2 * 2 * 5 ^ 1 = 20 by decide, hluc20] at h522
  have hfib :
      Nat.fib 50 ≠
        Nat.fib 10 * (1 + ((2 * Nat.fib 21 - Nat.fib 20) + (2 * Nat.fib 21 - Nat.fib 20))) := by
    decide
  exact hfib h522

private lemma fib_odd_mul_intCast {q : ℕ} (hq : Odd q) (r : ℕ) :
    (Nat.fib ((2 * r + 1) * q) : ℤ) =
      (-1 : ℤ) ^ r * (Nat.fib q : ℤ) *
        (1 + ∑ k ∈ Finset.Icc 1 r, (-1 : ℤ) ^ k * (Nat.lucas (2 * k * q) : ℤ)) := by
  have hz := fib_two_mul_add_one_mul q r
  simp only [neg_one_pow_mul_odd hq] at hz
  rw [hz]
  have hsum :
      ∑ k ∈ Finset.range r, (-1 : ℤ) ^ k * (Nat.lucas (2 * (r - k) * q) : ℤ) =
        (-1 : ℤ) ^ r *
          ∑ k ∈ Finset.Icc 1 r, (-1 : ℤ) ^ k * (Nat.lucas (2 * k * q) : ℤ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right]
    rw [← Finset.sum_range_reflect
      (fun k ↦ (-1 : ℤ) ^ (1 + k) * (Nat.lucas (2 * (1 + k) * q) : ℤ)) r]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k < r := Finset.mem_range.mp hk
    have hpow : (-1 : ℤ) ^ k = (-1 : ℤ) ^ r * (-1 : ℤ) ^ (r - k) := by
      have h1 : (-1 : ℤ) ^ r = (-1 : ℤ) ^ k * (-1 : ℤ) ^ (r - k) := by
        rw [← pow_add, show k + (r - k) = r by omega]
      have hsq : (-1 : ℤ) ^ (r - k) * (-1 : ℤ) ^ (r - k) = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (-1 : ℤ) ^ k = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ (r - k) * (-1 : ℤ) ^ (r - k)) := by
          rw [hsq, mul_one]
        _ = (-1 : ℤ) ^ r * (-1 : ℤ) ^ (r - k) := by
          rw [← mul_assoc, ← h1]
    rw [show 1 + (r - 1 - k) = r - k by omega, hpow]
    ring
  rw [hsum]
  ring

/-- Alternating Filipponi-type factorization of `F_{p^n}` for odd `p` and `1 ≤ n`. -/
theorem fib_odd_pow_alt {p n : ℕ} (hp : Odd p) (hn : 1 ≤ n) :
    (Nat.fib (p ^ n) : ℤ) =
      (-1 : ℤ) ^ ((n - 1) * ((p - 1) / 2)) * (Nat.fib p : ℤ) *
        ∏ j ∈ Finset.Ico 1 n,
          (1 +
            ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (-1 : ℤ) ^ k * (Nat.lucas (2 * k * p ^ j) : ℤ)) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hpn_odd : Odd (p ^ n) := hp.pow
    have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by
      rcases hp with ⟨r, rfl⟩
      omega
    have hidx : p ^ (n + 1) = (2 * ((p - 1) / 2) + 1) * p ^ n := by
      rw [pow_succ']
      nth_rw 1 [hp_eq]
    rw [hidx, fib_odd_mul_intCast hpn_odd ((p - 1) / 2), ih, Finset.prod_Ico_succ_top hn]
    have hexp : n * ((p - 1) / 2) = (n - 1) * ((p - 1) / 2) + (p - 1) / 2 := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    rw [Nat.add_sub_cancel, hexp, pow_add]
    ring

private lemma lucas_two_mul_sub_two_of_even {t : ℕ} (ht : Even t) :
    (Nat.lucas (2 * t) : ℤ) - 2 = 5 * (Nat.fib t : ℤ) ^ 2 := by
  have h1 := Nat.lucas_two_mul_intCast t
  have h2 := Nat.lucas_sq_sub_five_mul_fib_sq t
  rw [ht.neg_one_pow] at h1 h2
  linarith

private lemma two_dvd_pow_of_even {p m : ℕ} (hp : Even p) (hm : 1 ≤ m) : 2 ∣ p ^ m := by
  obtain ⟨r, rfl⟩ := hp
  rw [show m = (m - 1) + 1 by omega, pow_add, pow_one, ← two_mul, mul_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _

private lemma even_pow_div_two_of_even {p m : ℕ} (hp : Even p) (hm : 2 ≤ m) :
    Even (p ^ m / 2) := by
  obtain ⟨r, rfl⟩ := hp
  have hm2 : m = (m - 2) + 2 := by omega
  rw [hm2, pow_add, pow_two, show r + r = 2 * r by omega]
  rw [show (2 * r) ^ (m - 2) * (2 * r * (2 * r)) = 2 * (2 * (r * r * (2 * r) ^ (m - 2))) by ring]
  rw [Nat.mul_div_cancel_left _ (by decide)]
  exact ⟨r * r * (2 * r) ^ (m - 2), by ring⟩

/-- Filipponi-type factorization of `L_{p^n}` for even `p` and `2 ≤ n`. -/
theorem lucas_even_pow {p n : ℕ} (hp : Even p) (hn : 2 ≤ n) :
    (Nat.lucas (p ^ n) : ℤ) =
      2 + ((Nat.lucas (p ^ 2) : ℤ) - 2) *
        ∏ j ∈ Finset.Ico 1 (n - 1),
          (∑ k ∈ Finset.Icc 1 (p / 2), (Nat.lucas ((2 * k - 1) * p ^ (j + 1) / 2) : ℤ)) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h2_dvd_pn : 2 ∣ p ^ n := two_dvd_pow_of_even hp (by omega)
    have ht_even : Even (p ^ n / 2) := even_pow_div_two_of_even hp hn
    have hpt_even : Even (p * (p ^ n / 2)) := hp.mul_right _
    have hpn_eq : p ^ n = 2 * (p ^ n / 2) := (Nat.mul_div_cancel' h2_dvd_pn).symm
    have hp_eq : p = 2 * (p / 2) := by
      rcases hp with ⟨r, rfl⟩
      omega
    have hpn1_eq : p ^ (n + 1) = 2 * (p * (p ^ n / 2)) := by
      rw [pow_succ']
      nth_rw 1 [hpn_eq]
      ring
    have hpt_eq : p * (p ^ n / 2) = 2 * (p / 2) * (p ^ n / 2) := by
      nth_rw 1 [hp_eq]
    have hfib :
        (Nat.fib (p * (p ^ n / 2)) : ℤ) =
          (Nat.fib (p ^ n / 2) : ℤ) *
            ∑ k ∈ Finset.Icc 1 (p / 2),
              (Nat.lucas ((2 * k - 1) * p ^ n / 2) : ℤ) := by
      have hf := fib_two_mul_mul_of_even ht_even (p / 2)
      rw [← hpt_eq] at hf
      have hf' :
          Nat.fib (p * (p ^ n / 2)) =
            Nat.fib (p ^ n / 2) *
              ∑ k ∈ Finset.Icc 1 (p / 2), Nat.lucas ((2 * k - 1) * p ^ n / 2) := by
        rw [hf]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.mul_div_assoc _ h2_dvd_pn]
      exact_mod_cast hf'
    have hstep :
        (Nat.lucas (p ^ (n + 1)) : ℤ) - 2 =
          ((Nat.lucas (p ^ n) : ℤ) - 2) *
            (∑ k ∈ Finset.Icc 1 (p / 2),
              (Nat.lucas ((2 * k - 1) * p ^ n / 2) : ℤ)) ^ 2 := by
      rw [hpn1_eq, lucas_two_mul_sub_two_of_even hpt_even, hfib]
      conv_rhs =>
        lhs
        rw [hpn_eq, lucas_two_mul_sub_two_of_even ht_even]
      ring
    have hIco :
        ∏ j ∈ Finset.Ico 1 (n + 1 - 1),
            (∑ k ∈ Finset.Icc 1 (p / 2),
              (Nat.lucas ((2 * k - 1) * p ^ (j + 1) / 2) : ℤ)) ^ 2 =
          (∏ j ∈ Finset.Ico 1 (n - 1),
              (∑ k ∈ Finset.Icc 1 (p / 2),
                (Nat.lucas ((2 * k - 1) * p ^ (j + 1) / 2) : ℤ)) ^ 2) *
            (∑ k ∈ Finset.Icc 1 (p / 2),
              (Nat.lucas ((2 * k - 1) * p ^ n / 2) : ℤ)) ^ 2 := by
      rw [Nat.add_sub_cancel, show n = (n - 1) + 1 by omega, Finset.prod_Ico_succ_top (by omega)]
      simp only [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hsub : (Nat.lucas (p ^ n) : ℤ) - 2 =
        ((Nat.lucas (p ^ 2) : ℤ) - 2) *
          ∏ j ∈ Finset.Ico 1 (n - 1),
            (∑ k ∈ Finset.Icc 1 (p / 2),
              (Nat.lucas ((2 * k - 1) * p ^ (j + 1) / 2) : ℤ)) ^ 2 := by
      linarith [ih]
    calc
      (Nat.lucas (p ^ (n + 1)) : ℤ)
        = 2 + ((Nat.lucas (p ^ (n + 1)) : ℤ) - 2) := by ring
      _ = 2 + ((Nat.lucas (p ^ 2) : ℤ) - 2) *
            ∏ j ∈ Finset.Ico 1 (n + 1 - 1),
              (∑ k ∈ Finset.Icc 1 (p / 2),
                (Nat.lucas ((2 * k - 1) * p ^ (j + 1) / 2) : ℤ)) ^ 2 := by
          rw [hstep, hsub, hIco]
          ring

end Papers.arxiv_1603_03765
