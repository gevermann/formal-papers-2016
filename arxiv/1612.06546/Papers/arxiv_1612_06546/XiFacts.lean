module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashley Montanaro, "Quantum states cannot be
   transmitted efficiently classically", arXiv:1612.06546, https://arxiv.org/abs/1612.06546,
   DOI: https://doi.org/10.22331/q-2019-06-28-154. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1612_06546.Defs
public import Mathlib.GroupTheory.Perm.Basic

import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Technical Facts for the Correlated Hypercube Distributions `ξ_p` and `ξ'_p`

This module formalizes Section 5 (`commcomp-v7.tex:559-628`) of Ashley Montanaro,
*Quantum states cannot be transmitted efficiently classically* (`arXiv:1612.06546`):

- **Fact `claim:avgprob`** (`xiDist_expect_sq_inner_div`):
  `𝔼_{(x,y) ~ ξ_p} [(⟨x, y⟩ / N)²] = 1 / N + (1 - 1 / N) p²`.
- Stirling-based binary entropy bounds on binomial coefficients (`choose_le_exp_binEntropy`,
  `choose_le_stirling_binEntropy`, `stirling_binEntropy_le_choose`).
- The binary-entropy second-derivative inequality (`binEntropy_diff_le_neg_sq`).
- **Fact `fact:techbound`** (`xiPaddedDist_inner_prob_le` and `xiPaddedSignedDist_le_uniform`):
  likelihood-ratio domination of the padded permuted distribution `ξ'_p` by the uniform
  distribution `ξ_0^{2N}` with factor `C * exp (p² * N)` for all `p ∈ [-0.01, 0.01]` and even
  `N ≥ 2`.
-/

public section

open scoped BigOperators ENNReal Nat
open Cslib Cslib.BitString Cslib.Probability Real

namespace Papers.arxiv_1612_06546

/-! ### Fact `claim:avgprob`: second moment of `⟨x, y⟩ / N` under `ξ_p` -/

/-- Single-coordinate expectation of `signVal a * signVal b` under `xiCoordWeight p` equals `p`. -/
private theorem sum_xiCoordWeight_mul_sign (p : ℝ) :
    ∑ ab : Bool × Bool, xiCoordWeight p ab.1 ab.2 * (signVal ab.1 * signVal ab.2) = p := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, xiCoordWeight_eq, signVal_false,
    signVal_true]
  ring

/-- For distinct coordinates `i ≠ j`, `𝔼_{(x,y) ~ ξ_p}[x_i y_i x_j y_j] = p²`. -/
private theorem sum_xiWeight_mul_pair {N : ℕ} (p : ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∑ xy : BitString N × BitString N,
      xiWeight N p xy * ((signVal (xy.1 i) * signVal (xy.2 i)) *
        (signVal (xy.1 j) * signVal (xy.2 j))) = p ^ 2 := by
  let e : (Fin N → Bool × Bool) ≃ (BitString N × BitString N) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun xy i => (xy.1 i, xy.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e]
  let g : Fin N → Bool × Bool → ℝ := fun k ab =>
    if k = i ∨ k = j then xiCoordWeight p ab.1 ab.2 * (signVal ab.1 * signVal ab.2)
    else xiCoordWeight p ab.1 ab.2
  have hterm (f : Fin N → Bool × Bool) :
      xiWeight N p (e f) *
          ((signVal ((e f).1 i) * signVal ((e f).2 i)) *
            (signVal ((e f).1 j) * signVal ((e f).2 j))) =
        ∏ k : Fin N, g k (f k) := by
    have hprod :
        ∏ k : Fin N, g k (f k) =
          (∏ k : Fin N, xiCoordWeight p (f k).1 (f k).2) *
          (∏ k : Fin N, if k = i ∨ k = j then signVal (f k).1 * signVal (f k).2 else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [g]
      split_ifs <;> ring
    rw [hprod]
    have hpair :
        ∏ k : Fin N, (if k = i ∨ k = j then signVal (f k).1 * signVal (f k).2 else 1) =
          (signVal (f i).1 * signVal (f i).2) * (signVal (f j).1 * signVal (f j).2) := by
      rw [← Finset.prod_filter]
      have hfilt : (Finset.univ.filter fun k : Fin N => k = i ∨ k = j) = {i, j} := by
        ext k
        simp
      rw [hfilt, Finset.prod_pair hij]
    rw [hpair, xiWeight_eq_prod]
    rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hsum (k : Fin N) :
      ∑ ab : Bool × Bool, g k ab = if k = i ∨ k = j then p else 1 := by
    dsimp only [g]
    split_ifs
    · exact sum_xiCoordWeight_mul_sign p
    · exact sum_xiCoordWeight p
  simp_rw [hsum]
  rw [← Finset.prod_filter]
  have hfilt : (Finset.univ.filter fun k : Fin N => k = i ∨ k = j) = {i, j} := by
    ext k
    simp
  rw [hfilt, Finset.prod_pair hij, sq]

/-- **Fact `claim:avgprob`** (`commcomp-v7.tex:392-395, 563-575`):
for `N ≥ 1` and `p ∈ [-1, 1]`,
`𝔼_{(x,y) ~ ξ_p}[(⟨x, y⟩ / N)²] = 1 / N + (1 - 1 / N) p²`. -/
theorem xiDist_expect_sq_inner_div {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ xy : BitString N × BitString N,
        (xiDist N p hp xy).toReal * (pmInner xy.1 xy.2 / (N : ℝ)) ^ 2 =
      1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * p ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp_rw [toReal_xiDist_apply]
  have hexpand :
      ∑ xy : BitString N × BitString N, xiWeight N p xy * (pmInner xy.1 xy.2) ^ 2 =
        (N : ℝ) + ((N : ℝ) * ((N : ℝ) - 1)) * p ^ 2 := by
    have hsq (xy : BitString N × BitString N) :
        (pmInner xy.1 xy.2) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N,
            (signVal (xy.1 i) * signVal (xy.2 i)) * (signVal (xy.1 j) * signVal (xy.2 j)) := by
      rw [pmInner_eq_sum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (i : Fin N) :
        ∑ xy : BitString N × BitString N, ∑ j : Fin N,
            xiWeight N p xy *
              ((signVal (xy.1 i) * signVal (xy.2 i)) * (signVal (xy.1 j) * signVal (xy.2 j))) =
          1 + ((N : ℝ) - 1) * p ^ 2 := by
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag :
          ∑ xy : BitString N × BitString N,
              xiWeight N p xy *
                ((signVal (xy.1 i) * signVal (xy.2 i)) *
                  (signVal (xy.1 i) * signVal (xy.2 i))) = 1 := by
        have hone (xy : BitString N × BitString N) :
            (signVal (xy.1 i) * signVal (xy.2 i)) * (signVal (xy.1 i) * signVal (xy.2 i)) = 1 := by
          calc
            (signVal (xy.1 i) * signVal (xy.2 i)) * (signVal (xy.1 i) * signVal (xy.2 i))
                = (signVal (xy.1 i) * signVal (xy.1 i)) *
                  (signVal (xy.2 i) * signVal (xy.2 i)) := by ring
            _ = 1 := by rw [signVal_mul_self, signVal_mul_self, mul_one]
        simp_rw [hone, mul_one]
        exact sum_xiWeight N p
      have hoff :
          ∑ j ∈ Finset.univ.erase i,
              ∑ xy : BitString N × BitString N,
                xiWeight N p xy *
                  ((signVal (xy.1 i) * signVal (xy.2 i)) *
                    (signVal (xy.1 j) * signVal (xy.2 j))) = ((N : ℝ) - 1) * p ^ 2 := by
        have hterm (j : Fin N) (hj : j ∈ Finset.univ.erase i) :
            ∑ xy : BitString N × BitString N,
                xiWeight N p xy *
                  ((signVal (xy.1 i) * signVal (xy.2 i)) *
                    (signVal (xy.1 j) * signVal (xy.2 j))) = p ^ 2 :=
          sum_xiWeight_mul_pair p (Finset.ne_of_mem_erase hj).symm
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      rw [hdiag, hoff]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hdiv :
      ∑ xy : BitString N × BitString N, xiWeight N p xy * (pmInner xy.1 xy.2 / (N : ℝ)) ^ 2 =
        (∑ xy : BitString N × BitString N, xiWeight N p xy * (pmInner xy.1 xy.2) ^ 2) /
          (N : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [div_pow, mul_div_assoc]
  rw [hdiv, hexpand]
  field_simp [hN0]

/-! ### Binary entropy and Stirling bounds on binomial coefficients -/

/-- Binary entropy in nats: `h(x) = -x ln x - (1 - x) ln(1 - x)` (`commcomp-v7.tex:597`). -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- Explicit formula for `binEntropy`. -/
theorem binEntropy_eq (x : ℝ) : binEntropy x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  rfl

/-- Binary entropy is symmetric around `1 / 2`. -/
theorem binEntropy_one_sub (x : ℝ) : binEntropy (1 - x) = binEntropy x := by
  unfold binEntropy
  ring_nf

/-- Binary entropy vanishes at `0` and `1`. -/
@[simp]
theorem binEntropy_zero : binEntropy 0 = 0 := by
  simp [binEntropy]

@[simp]
theorem binEntropy_one : binEntropy 1 = 0 := by
  simp [binEntropy]

/-- Binary entropy at `1 / 2` is `log 2`. -/
theorem binEntropy_half : binEntropy (1 / 2) = Real.log 2 := by
  unfold binEntropy
  have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

/-- Binary entropy is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_binEntropy : Continuous binEntropy := by
  unfold binEntropy
  have h1 : Continuous (fun x : ℝ => -(x * Real.log x)) :=
    (Real.continuous_mul_log).neg
  have h2 : Continuous (fun x : ℝ => -((1 - x) * Real.log (1 - x))) :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg
  have heq : (fun x : ℝ => -x * Real.log x - (1 - x) * Real.log (1 - x)) =
      fun x => -(x * Real.log x) + -((1 - x) * Real.log (1 - x)) := by
    ext x
    ring
  rw [heq]
  exact h1.add h2

/-- Derivative of `binEntropy` on `(0, 1)`. -/
theorem hasDerivAt_binEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEntropy (Real.log (1 - x) - Real.log x) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hd1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-(Real.log x + 1)) x := by
    have h := (Real.hasDerivAt_mul_log hx0.ne').neg
    have hfun : (fun t : ℝ => -t * Real.log t) = -(fun t : ℝ => t * Real.log t) := by
      funext t; simp [Pi.neg_apply]
    rwa [hfun]
  have hd2 : HasDerivAt (fun t : ℝ => -((1 - t) * Real.log (1 - t))) (Real.log (1 - x) + 1) x := by
    have hinner : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hfun : (fun t : ℝ => 1 - t) = (fun _ : ℝ => (1 : ℝ)) - id := by
        funext t; rfl
      rw [hfun]
      simpa using h
    have hcomp := (Real.hasDerivAt_mul_log h1x.ne').comp x hinner
    have hfun : (fun t : ℝ => -((1 - t) * Real.log (1 - t))) =
        -((fun u : ℝ => u * Real.log u) ∘ fun t : ℝ => 1 - t) := by
      funext t; simp [Pi.neg_apply]
    rw [hfun]
    convert hcomp.neg using 1
    ring
  have hfun : binEntropy =
      (fun t : ℝ => -t * Real.log t) + (fun t : ℝ => -((1 - t) * Real.log (1 - t))) := by
    funext t
    simp only [binEntropy, Pi.add_apply]
    ring
  rw [hfun]
  convert hd1.add hd2 using 1
  ring

/-- Binary entropy is nondecreasing on `[0, 1 / 2]`. -/
theorem binEntropy_mono_Icc_half {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEntropy x ≤ binEntropy y := by
  have hmono : MonotoneOn binEntropy (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact continuous_binEntropy.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_binEntropy ht.1 (by linarith [ht.2])).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_binEntropy ht.1 (by linarith [ht.2])).deriv]
      exact sub_nonneg.mpr (Real.log_le_log ht.1 (by linarith [ht.2]))
  exact hmono ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy

/-- Elementary upper bound `C(n, k) ≤ exp (n * h(k / n))` valid for all `n ≥ 1` and `0 ≤ k ≤ n`. -/
theorem choose_le_exp_binEntropy {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ Real.exp ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ))) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp
  rcases eq_or_lt_of_le hk with rfl | hkn
  · have hk0' : (k : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [div_self hk0']
  set x : ℝ := (k : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 < x := div_pos (by exact_mod_cast hk0) hn_pos
  have hx1 : x < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hbinom : (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) ≤ 1 := by
    have hsum := add_pow x (1 - x) n
    rw [add_sub_cancel, one_pow] at hsum
    have hle : x ^ k * (1 - x) ^ (n - k) * (n.choose k : ℝ) ≤
        ∑ m ∈ Finset.range (n + 1), x ^ m * (1 - x) ^ (n - m) * (n.choose m : ℝ) :=
      Finset.single_le_sum (f := fun m => x ^ m * (1 - x) ^ (n - m) * (n.choose m : ℝ))
        (fun m _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    linarith [hsum.symm ▸ hle]
  have hexp_eq : Real.exp ((n : ℝ) * binEntropy x) = (x ^ k * (1 - x) ^ (n - k))⁻¹ := by
    have hnx : (n : ℝ) * x = k := mul_div_cancel₀ _ hn_pos.ne'
    have hn1x : (n : ℝ) * (1 - x) = ((n - k : ℕ) : ℝ) := by
      rw [mul_sub, mul_one, hnx, Nat.cast_sub hk]
    have hlog : (n : ℝ) * binEntropy x = -(Real.log (x ^ k * (1 - x) ^ (n - k))) := by
      rw [binEntropy, Real.log_mul (pow_pos hx0 k).ne' (pow_pos h1x (n - k)).ne',
        Real.log_pow, Real.log_pow]
      calc
        (n : ℝ) * (-x * Real.log x - (1 - x) * Real.log (1 - x))
            = -((n : ℝ) * x) * Real.log x - ((n : ℝ) * (1 - x)) * Real.log (1 - x) := by ring
        _ = -(k * Real.log x + ((n - k : ℕ) : ℝ) * Real.log (1 - x)) := by rw [hnx, hn1x]; ring
    rw [hlog, Real.exp_neg, Real.exp_log (mul_pos (pow_pos hx0 k) (pow_pos h1x (n - k)))]
  rw [hexp_eq, ← one_div, le_div_iff₀ (mul_pos (pow_pos hx0 k) (pow_pos h1x (n - k)))]
  linarith [hbinom]

/-- Global Stirling upper bound on `n!` valid for all `n ≥ 1`:
`n! ≤ e * √n * (n / e)^n`. -/
theorem factorial_le_stirling_upper {n : ℕ} (hn : 0 < n) :
    (Nat.factorial n : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hanti
  have hden : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m +
    1) := by
    positivity
  have h1 := (div_le_iff₀ hden).mp hanti
  have hsqrt : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (m + 1 : ℕ) :=
    Real.sqrt_mul (by positivity) _
  rw [hsqrt] at h1
  calc
    ((m + 1)! : ℝ)
        ≤ Real.exp 1 / Real.sqrt 2 *
            (Real.sqrt 2 * Real.sqrt (m + 1 : ℕ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := h1
    _ = Real.exp 1 * Real.sqrt (m + 1 : ℕ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
          have h2 : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [h2]

/-- Algebraic identity relating `(n/e)^n / ((k/e)^k * ((n-k)/e)^(n-k))` to `exp(n * h(k/n))`. -/
private theorem pow_div_exp_ratio_eq_binEntropy {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ((n : ℝ) / Real.exp 1) ^ n /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) =
      Real.exp ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hk0.trans hkn)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
  have h1sub : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [hcast]
    field_simp [hn_pos.ne']
  have hlhs_pos :
      0 < ((n : ℝ) / Real.exp 1) ^ n /
          (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) := by
    positivity
  rw [← Real.exp_log hlhs_pos]
  congr 1
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_div hn_pos.ne' he, Real.log_div hk_pos.ne' he, Real.log_div hnk_pos.ne' he,
    Real.log_exp, binEntropy, h1sub,
    Real.log_div hk_pos.ne' hn_pos.ne', Real.log_div hnk_pos.ne' hn_pos.ne']
  rw [hcast] at hnk_pos ⊢
  field_simp [hn_pos.ne']
  ring

/-- Stirling upper bound on `C(n, k)` for `1 ≤ k ≤ n - 1`:
`C(n, k) ≤ (e / (2π)) * √(n / (k (n - k))) * exp (n * h(k / n))`. -/
theorem choose_le_stirling_binEntropy {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (n.choose k : ℝ) ≤
      (Real.exp 1 / (2 * Real.pi)) *
        Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) *
        Real.exp ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ))) := by
  have hn_pos : 0 < n := hk0.trans hkn
  have hnk_pos : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hchoose :
      (n.choose k : ℝ) =
        (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := by
    rw [Nat.cast_choose ℝ hkn.le]
  have hnum := factorial_le_stirling_upper hn_pos
  have hden1 := Stirling.le_factorial_stirling k
  have hden2 := Stirling.le_factorial_stirling (n - k)
  rw [hchoose, ← pow_div_exp_ratio_eq_binEntropy hk0 hkn]
  have hprod_den :
      Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k *
          (Real.sqrt (2 * Real.pi * (n - k : ℕ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) ≤
        (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) :=
    mul_le_mul hden1 hden2 (by positivity) (by positivity)
  calc
    (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ))
        ≤ (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) /
            (Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k *
              (Real.sqrt (2 * Real.pi * (n - k : ℕ)) *
                (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) :=
          div_le_div₀ (by positivity) hnum (by positivity) hprod_den
    _ = (Real.exp 1 / (2 * Real.pi)) *
          Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) *
          (((n : ℝ) / Real.exp 1) ^ n /
            (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) := by
          have hs1 : Real.sqrt (2 * Real.pi * k) = Real.sqrt (2 * Real.pi) * Real.sqrt k :=
            Real.sqrt_mul (by positivity) _
          have hs2 : Real.sqrt (2 * Real.pi * (n - k : ℕ)) =
              Real.sqrt (2 * Real.pi) * Real.sqrt (n - k : ℕ) :=
            Real.sqrt_mul (by positivity) _
          have hs3 : Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) =
              Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ)) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
          rw [hs1, hs2, hs3]
          have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
          have hk0' : Real.sqrt k ≠ 0 := by positivity
          have hnk0' : Real.sqrt (n - k : ℕ) ≠ 0 := by positivity
          have h2pi0 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
          have hek : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
          have henk : (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) ≠ 0 := by positivity
          field_simp [hpi0, hk0', hnk0', h2pi0, hek, henk]
          rw [Real.sq_sqrt (by positivity)]

/-- Stirling lower bound on `C(n, k)` for `1 ≤ k ≤ n - 1`:
`(√(2π) / e²) * √(n / (k (n - k))) * exp (n * h(k / n)) ≤ C(n, k)`. -/
theorem stirling_binEntropy_le_choose {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) *
        Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) *
        Real.exp ((n : ℝ) * binEntropy ((k : ℝ) / (n : ℝ))) ≤
      (n.choose k : ℝ) := by
  have hnk_pos : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hchoose :
      (n.choose k : ℝ) =
        (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := by
    rw [Nat.cast_choose ℝ hkn.le]
  have hnum := Stirling.le_factorial_stirling n
  have hden1 := factorial_le_stirling_upper hk0
  have hden2 := factorial_le_stirling_upper hnk_pos
  rw [hchoose, ← pow_div_exp_ratio_eq_binEntropy hk0 hkn]
  have hprod_den :
      (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) ≤
        (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) *
          (Real.exp 1 * Real.sqrt (n - k : ℕ) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) :=
    mul_le_mul hden1 hden2 (by positivity) (by positivity)
  have hdiv :
      (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) /
          ((Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) *
            (Real.exp 1 * Real.sqrt (n - k : ℕ) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) ≤
        (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) :=
    div_le_div₀ (by positivity) hnum (by positivity) hprod_den
  refine le_trans (le_of_eq ?_) hdiv
  have hs1 : Real.sqrt (2 * Real.pi * n) = Real.sqrt (2 * Real.pi) * Real.sqrt n :=
    Real.sqrt_mul (by positivity) _
  have hs3 : Real.sqrt ((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) =
      Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  rw [hs1, hs3]
  have hk0' : Real.sqrt k ≠ 0 := by positivity
  have hnk0' : Real.sqrt (n - k : ℕ) ≠ 0 := by positivity
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hek : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
  have henk : (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) ≠ 0 := by positivity
  field_simp [hk0', hnk0', he, hek, henk]

/-! ### Binary-entropy inequality `log 2 + h(u + 1/2) - 2 h(u/2 + 1/2) ≤ -u²` -/

/-- The auxiliary function `F(u) = log 2 + h(u + 1/2) - 2 h(u/2 + 1/2)` (`commcomp-v7.tex:615`). -/
private noncomputable def entropyAux (u : ℝ) : ℝ :=
  Real.log 2 + binEntropy (u + 1 / 2) - 2 * binEntropy (u / 2 + 1 / 2)

/-- First derivative of `entropyAux` on `(-1/2, 1/2)`. -/
private noncomputable def entropyAuxDeriv (u : ℝ) : ℝ :=
  (Real.log (1 / 2 - u) - Real.log (1 / 2 + u)) -
    (Real.log (1 / 2 - u / 2) - Real.log (1 / 2 + u / 2))

private theorem hasDerivAt_entropyAux {u : ℝ} (hu1 : -1 / 2 < u) (hu2 : u < 1 / 2) :
    HasDerivAt entropyAux (entropyAuxDeriv u) u := by
  have hd1 : HasDerivAt (fun t : ℝ => binEntropy (t + 1 / 2))
      ((Real.log (1 - (u + 1 / 2)) - Real.log (u + 1 / 2)) * 1) u :=
    (hasDerivAt_binEntropy (by linarith) (by linarith)).comp u
      ((hasDerivAt_id u).add_const (1 / 2 : ℝ))
  have hd2 : HasDerivAt (fun t : ℝ => binEntropy (t / 2 + 1 / 2))
      ((Real.log (1 - (u / 2 + 1 / 2)) - Real.log (u / 2 + 1 / 2)) * (1 / 2)) u := by
    have hlin : HasDerivAt (fun t : ℝ => t / 2 + 1 / 2) (1 / 2) u := by
      simpa using ((hasDerivAt_id u).div_const (2 : ℝ)).add_const (1 / 2 : ℝ)
    exact (hasDerivAt_binEntropy (by linarith) (by linarith)).comp u hlin
  have hsub := ((hasDerivAt_const u (Real.log 2)).add hd1).sub (hd2.const_mul 2)
  convert hsub using 1
  · ext t
    rfl
  · unfold entropyAuxDeriv
    have ha : 1 - (u + 1 / 2) = 1 / 2 - u := by ring
    have hb : u + 1 / 2 = 1 / 2 + u := by ring
    have hc : 1 - (u / 2 + 1 / 2) = 1 / 2 - u / 2 := by ring
    have hd : u / 2 + 1 / 2 = 1 / 2 + u / 2 := by ring
    rw [ha, hb, hc, hd]
    ring

private theorem hasDerivAt_entropyAuxDeriv {u : ℝ} (hu1 : -1 / 2 < u) (hu2 : u < 1 / 2) :
    HasDerivAt entropyAuxDeriv (-(4 / (1 - 4 * u ^ 2)) + 2 / (1 - u ^ 2)) u := by
  have ha : 1 / 2 - u ≠ 0 := by linarith
  have hb : 1 / 2 + u ≠ 0 := by linarith
  have hc : 1 / 2 - u / 2 ≠ 0 := by linarith
  have hd : 1 / 2 + u / 2 ≠ 0 := by linarith
  have hlin (a b : ℝ) (hab : a + b * u ≠ 0) :
      HasDerivAt (fun t : ℝ => Real.log (a + b * t)) (b / (a + b * u)) u := by
    have hl : HasDerivAt (fun t : ℝ => a + b * t) b u := by
      convert (hasDerivAt_const u a).add ((hasDerivAt_id u).const_mul b) using 1
      · funext t; simp
      · simp
    convert (Real.hasDerivAt_log hab).comp u hl using 1
    · rfl
    · ring
  have h1 : HasDerivAt (fun t : ℝ => Real.log (1 / 2 - t)) ((-1) / (1 / 2 - u)) u := by
    convert hlin (1 / 2) (-1) (by linarith) using 1 <;> [funext t; skip] <;> ring_nf
  have h2 : HasDerivAt (fun t : ℝ => Real.log (1 / 2 + t)) (1 / (1 / 2 + u)) u := by
    convert hlin (1 / 2) 1 (by linarith) using 1 <;> [funext t; skip] <;> ring_nf
  have h3 : HasDerivAt (fun t : ℝ => Real.log (1 / 2 - t / 2))
      ((-1 / 2) / (1 / 2 - u / 2)) u := by
    convert hlin (1 / 2) (-1 / 2) (by linarith) using 1 <;> [funext t; skip] <;> ring_nf
  have h4 : HasDerivAt (fun t : ℝ => Real.log (1 / 2 + t / 2))
      ((1 / 2) / (1 / 2 + u / 2)) u := by
    convert hlin (1 / 2) (1 / 2) (by linarith) using 1 <;> [funext t; skip] <;> ring_nf
  have hall := (h1.sub h2).sub (h3.sub h4)
  have hfun : entropyAuxDeriv =
      ((fun t : ℝ => Real.log (1 / 2 - t)) - (fun t : ℝ => Real.log (1 / 2 + t))) -
        ((fun t : ℝ => Real.log (1 / 2 - t / 2)) - (fun t : ℝ => Real.log (1 / 2 + t / 2))) := by
    funext t; rfl
  rw [hfun]
  convert hall using 1
  have hden1 : 1 - 4 * u ^ 2 ≠ 0 := by nlinarith
  have hden2 : 1 - u ^ 2 ≠ 0 := by nlinarith
  have halg1 : -(4 / (1 - 4 * u ^ 2)) = (-1) / (1 / 2 - u) - 1 / (1 / 2 + u) := by
    rw [div_sub_div _ _ ha hb, ← neg_div, div_eq_div_iff hden1 (mul_ne_zero ha hb)]
    ring
  have halg2 : 2 / (1 - u ^ 2) = -((-1 / 2) / (1 / 2 - u / 2) - (1 / 2) / (1 / 2 + u / 2)) := by
    rw [div_sub_div _ _ hc hd, ← neg_div, div_eq_div_iff hden2 (mul_ne_zero hc hd)]
    ring
  linarith

/-- Key analytic inequality from the proof of Fact `fact:techbound` (`commcomp-v7.tex:615-627`):
`log 2 + h(u + 1/2) - 2 h(u/2 + 1/2) ≤ -u²` for all `u ∈ [-1/2, 1/2]`. -/
theorem binEntropy_diff_le_neg_sq {u : ℝ} (hu1 : -1 / 2 ≤ u) (hu2 : u ≤ 1 / 2) :
    Real.log 2 + binEntropy (u + 1 / 2) - 2 * binEntropy (u / 2 + 1 / 2) ≤ -u ^ 2 := by
  have heven (t : ℝ) : entropyAux (-t) = entropyAux t := by
    unfold entropyAux
    have h1 : -t + 1 / 2 = 1 - (t + 1 / 2) := by ring
    have h2 : -t / 2 + 1 / 2 = 1 - (t / 2 + 1 / 2) := by ring
    rw [h1, h2, binEntropy_one_sub, binEntropy_one_sub]
  -- Reduce to `0 ≤ u ≤ 1 / 2` by evenness.
  suffices hpos : ∀ v ∈ Set.Icc (0 : ℝ) (1 / 2), entropyAux v ≤ -v ^ 2 by
    by_cases h0 : 0 ≤ u
    · exact hpos u ⟨h0, hu2⟩
    · have h := hpos (-u) ⟨by linarith, by linarith⟩
      rwa [heven, neg_sq] at h
  -- First prove `entropyAux v + v ^ 2 ≤ 0` on `[0, 1 / 2)` via derivative monotonicity.
  have hopen : ∀ v ∈ Set.Ico (0 : ℝ) (1 / 2), entropyAux v + v ^ 2 ≤ 0 := by
    let G : ℝ → ℝ := fun t => entropyAux t + t ^ 2
    let G' : ℝ → ℝ := fun t => entropyAuxDeriv t + 2 * t
    have hG'deriv (s : ℝ) (hs1 : 0 ≤ s) (hs2 : s < 1 / 2) :
        HasDerivAt G' (-(4 / (1 - 4 * s ^ 2)) + 2 / (1 - s ^ 2) + 2) s := by
      have h := (hasDerivAt_entropyAuxDeriv (by linarith) hs2).add ((hasDerivAt_id s).const_mul 2)
      have hfun : G' = entropyAuxDeriv + (fun t : ℝ => 2 * id t) := by funext t; rfl
      rw [hfun]; convert h using 1; ring
    have hG'le : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), G' t ≤ 0 := by
      intro t ht
      have hG'0 : G' 0 = 0 := by simp [G', entropyAuxDeriv]
      rw [← hG'0]
      have hanti : AntitoneOn G' (Set.Ico 0 (1 / 2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ico 0 (1 / 2))
        · intro s hs
          exact (hG'deriv s hs.1 hs.2).continuousAt.continuousWithinAt
        · intro s hs
          rw [interior_Ico] at hs
          exact (hG'deriv s hs.1.le hs.2).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Ico] at hs
          rw [(hG'deriv s hs.1.le hs.2).deriv]
          have hd1 : 0 < 1 - 4 * s ^ 2 := by nlinarith [hs.1, hs.2]
          have hd2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
          have hnum : -(4 / (1 - 4 * s ^ 2)) + 2 / (1 - s ^ 2) + 2 =
              -(s ^ 2 * (14 - 8 * s ^ 2)) / ((1 - 4 * s ^ 2) * (1 - s ^ 2)) := by
            field_simp [hd1.ne', hd2.ne']
            ring
          rw [hnum]
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hs.1, hs.2]) (mul_pos hd1 hd2).le
      exact hanti ⟨le_rfl, by norm_num⟩ ht ht.1
    have hG0 : G 0 = 0 := by
      dsimp only [G, entropyAux]
      rw [zero_add, zero_div, zero_add, zero_pow two_ne_zero, add_zero, binEntropy_half]
      ring
    have hGderiv (s : ℝ) (hs1 : 0 ≤ s) (hs2 : s < 1 / 2) : HasDerivAt G (G' s) s := by
      have h := (hasDerivAt_entropyAux (by linarith) hs2).add (hasDerivAt_pow 2 s)
      have hfun : G = entropyAux + (fun t : ℝ => t ^ 2) := by funext t; rfl
      rw [hfun]; convert h using 1; simp [G']
    have hGanti : AntitoneOn G (Set.Ico 0 (1 / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ico 0 (1 / 2))
      · intro s hs
        exact (hGderiv s hs.1 hs.2).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ico] at hs
        exact (hGderiv s hs.1.le hs.2).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ico] at hs
        rw [(hGderiv s hs.1.le hs.2).deriv]
        exact hG'le s ⟨hs.1.le, hs.2⟩
    intro v hv
    simpa [hG0] using hGanti ⟨le_rfl, by norm_num⟩ hv hv.1
  intro v hv
  rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
  · -- Endpoint `v = 1 / 2`: `log 2 + 0 - 2 * h(3 / 4) ≤ -1 / 4`, by continuity from `[0, 1/2)`.
    have hcont : Continuous (fun t : ℝ => entropyAux t + t ^ 2) := by
      unfold entropyAux
      fun_prop
    have hclosed : IsClosed {t : ℝ | entropyAux t + t ^ 2 ≤ 0} :=
      isClosed_le hcont continuous_const
    have hmem : (1 / 2 : ℝ) ∈ closure (Set.Ico (0 : ℝ) (1 / 2)) := by
      rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1 / 2)]
      exact ⟨by norm_num, le_rfl⟩
    have hsub : Set.Ico (0 : ℝ) (1 / 2) ⊆ {t : ℝ | entropyAux t + t ^ 2 ≤ 0} := hopen
    have hle : entropyAux (1 / 2) + (1 / 2 : ℝ) ^ 2 ≤ 0 :=
      (closure_minimal hsub hclosed) hmem
    linarith
  · linarith [hopen v ⟨hv.1, hv_lt⟩]

/-! ### Fact `fact:techbound`: padded distribution and inner-product likelihood ratio -/

/-- Concatenate two length-`N` bit strings into a length-`2N` bit string. -/
def concatBitString {N : ℕ} (a b : BitString N) : BitString (2 * N) :=
  fun i =>
    if h : i.val < N then a ⟨i.val, h⟩
    else b ⟨i.val - N, by omega⟩

/-- Permute a bit string by `σ : Equiv.Perm (Fin M)`. -/
def permBitString {M : ℕ} (σ : Equiv.Perm (Fin M)) (a : BitString M) : BitString M :=
  fun i => a (σ i)

/-- Coordinatewise XOR of two bit strings. -/
def xorBitString {M : ℕ} (u a : BitString M) : BitString M :=
  fun i => xor (u i) (a i)

/-- Permuting both arguments preserves `pmInner`. -/
theorem pmInner_permBitString {M : ℕ} (σ : Equiv.Perm (Fin M)) (a b : BitString M) :
    pmInner (permBitString σ a) (permBitString σ b) = pmInner a b := by
  rw [pmInner_eq_sum, pmInner_eq_sum]
  exact Equiv.sum_comp σ fun i => signVal (a i) * signVal (b i)

/-- Coordinatewise XORing both arguments with the same string `u` preserves `pmInner`. -/
theorem pmInner_xorBitString {M : ℕ} (u a b : BitString M) :
    pmInner (xorBitString u a) (xorBitString u b) = pmInner a b := by
  rw [pmInner_eq_sum, pmInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [xorBitString]
  rw [signVal_xor, signVal_xor]
  calc
    signVal (u i) * signVal (a i) * (signVal (u i) * signVal (b i))
        = (signVal (u i) * signVal (u i)) * (signVal (a i) * signVal (b i)) := by ring
    _ = signVal (a i) * signVal (b i) := by rw [signVal_mul_self, one_mul]

/-- `pmInner` is additive under concatenation of bit strings. -/
theorem pmInner_concatBitString {N : ℕ} (a₁ a₂ b₁ b₂ : BitString N) :
    pmInner (concatBitString a₁ a₂) (concatBitString b₁ b₂) = pmInner a₁ b₁ + pmInner a₂ b₂ := by
  let e : Fin (2 * N) ≃ Fin N ⊕ Fin N :=
    (finCongr (two_mul N)).trans finSumFinEquiv.symm
  rw [pmInner_eq_sum, pmInner_eq_sum, pmInner_eq_sum, ← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (e.symm (Sum.inl i)).val = i.val := by simp [e]
    simp [concatBitString, hi, i.isLt]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (e.symm (Sum.inr i)).val = N + i.val := by simp [e, add_comm]
    have hnot : ¬ (N + i.val < N) := by omega
    have hsub : N + i.val - N = i.val := by omega
    simp [concatBitString, hi, hnot, hsub]

/-- The padded permuted distribution `ξ'_p` on `{±1}^{2N} × {±1}^{2N}` (`commcomp-v7.tex:399`):
draw `(x, y) ~ ξ_p^N` and a uniform permutation `σ ∈ S_{2N}`, and return
`(σ(x, x''), σ(y, y''))`. -/
noncomputable def xiPaddedDist {N : ℕ} (p : ℝ) (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (x'' y'' : BitString N) : PMF (BitString (2 * N) × BitString (2 * N)) :=
  (xiDist N p hp).bind fun xy =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * N)))).map fun σ =>
      (permBitString σ (concatBitString xy.1 x''), permBitString σ (concatBitString xy.2 y''))

/-- Bind formula for `xiPaddedDist`. -/
theorem xiPaddedDist_eq {N : ℕ} (p : ℝ) (hp : p ∈ Set.Icc (-1 : ℝ) 1) (x'' y'' : BitString N) :
    xiPaddedDist p hp x'' y'' = (xiDist N p hp).bind fun xy =>
      (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * N)))).map fun σ =>
        (permBitString σ (concatBitString xy.1 x''), permBitString σ (concatBitString xy.2 y'')) :=
  by rfl

/-- Sign-randomized version of `ξ'_p` obtained by additionally XORing both strings with a uniform
shared-random string `u ∈ {0, 1}^{2N}`. This preserves `⟨x', y'⟩` identically while making the
distribution constant on every inner-product level set. -/
noncomputable def xiPaddedSignedDist {N : ℕ} (p : ℝ) (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (x'' y'' : BitString N) : PMF (BitString (2 * N) × BitString (2 * N)) :=
  (xiPaddedDist p hp x'' y'').bind fun xy =>
    (PMF.uniformOfFintype (BitString (2 * N))).map fun u =>
      (xorBitString u xy.1, xorBitString u xy.2)

/-- Bind formula for `xiPaddedSignedDist`. -/
theorem xiPaddedSignedDist_eq {N : ℕ} (p : ℝ) (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (x'' y'' : BitString N) :
    xiPaddedSignedDist p hp x'' y'' = (xiPaddedDist p hp x'' y'').bind fun xy =>
      (PMF.uniformOfFintype (BitString (2 * N))).map fun u =>
        (xorBitString u xy.1, xorBitString u xy.2) := by rfl

/-- Number of matching coordinates between `x` and `y`. -/
def agreeCount {M : ℕ} (x y : BitString M) : ℕ :=
  (Finset.univ.filter fun i : Fin M => x i = y i).card

/-- `pmInner x y = 2 * agreeCount x y - M`. -/
theorem pmInner_eq_two_mul_agreeCount_sub {M : ℕ} (x y : BitString M) :
    pmInner x y = 2 * (agreeCount x y : ℝ) - (M : ℝ) := by
  rw [pmInner_eq_sum]
  unfold agreeCount
  have hterm (i : Fin M) :
      signVal (x i) * signVal (y i) = (if x i = y i then (2 : ℝ) else 0) - 1 := by
    rw [signVal_mul_signVal]
    split_ifs <;> norm_num
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- Exact inner-product probability mass under `ξ_p^N`:
`Pr_{(x,y) ~ ξ_p^N}[agreeCount x y = k] = ((1+p)/2)^k ((1-p)/2)^(N-k) * C(N, k)`. -/
theorem xiDist_agreeCount_prob {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    ∑ xy : BitString N × BitString N with agreeCount xy.1 xy.2 = k,
        (xiDist N p hp xy).toReal =
      ((1 + p) / 2) ^ k * ((1 - p) / 2) ^ (N - k) * (N.choose k : ℝ) := by
  by_cases hk : k ≤ N
  · have hwt (xy : BitString N × BitString N) (hxy : agreeCount xy.1 xy.2 = k) :
        (xiDist N p hp xy).toReal =
          ((1 + p) / 4) ^ k * ((1 - p) / 4) ^ (N - k) := by
      rw [toReal_xiDist_apply, xiWeight_eq_prod]
      let S := Finset.univ.filter fun i : Fin N => xy.1 i = xy.2 i
      have hScard : S.card = k := hxy
      have hScCard : Sᶜ.card = N - k := by
        rw [Finset.card_compl, Fintype.card_fin, hScard]
      rw [← Finset.prod_mul_prod_compl S]
      have hSprod : ∏ i ∈ S, xiCoordWeight p (xy.1 i) (xy.2 i) = ((1 + p) / 4) ^ k := by
        have h1 (i : Fin N) (hi : i ∈ S) : xiCoordWeight p (xy.1 i) (xy.2 i) = (1 + p) / 4 := by
          have heq : xy.1 i = xy.2 i := (Finset.mem_filter.mp hi).2
          simp [xiCoordWeight_eq, signVal_mul_signVal, heq]
        rw [Finset.prod_congr rfl h1, Finset.prod_const, hScard]
      have hScprod : ∏ i ∈ Sᶜ, xiCoordWeight p (xy.1 i) (xy.2 i) = ((1 - p) / 4) ^ (N - k) := by
        have h1 (i : Fin N) (hi : i ∈ Sᶜ) : xiCoordWeight p (xy.1 i) (xy.2 i) = (1 - p) / 4 := by
          have hne : xy.1 i ≠ xy.2 i := by simpa [S] using hi
          rw [xiCoordWeight_eq, signVal_mul_signVal, ite_eq_right_iff.mpr fun h => absurd h hne]
          ring
        rw [Finset.prod_congr rfl h1, Finset.prod_const, hScCard]
      rw [hSprod, hScprod]
    rw [Finset.sum_congr rfl fun xy hxy => hwt xy (Finset.mem_filter.mp hxy).2,
      Finset.sum_const, nsmul_eq_mul]
    have hcard :
        (Finset.univ.filter fun xy : BitString N × BitString N => agreeCount xy.1 xy.2 = k).card =
          2 ^ N * N.choose k := by
      let e : {xy : BitString N × BitString N // agreeCount xy.1 xy.2 = k} ≃
          BitString N × {S : Finset (Fin N) // S.card = k} :=
        { toFun := fun ⟨⟨x, y⟩, hxy⟩ => ⟨x, ⟨Finset.univ.filter fun i => x i = y i, hxy⟩⟩
          invFun := fun ⟨x, ⟨S, hS⟩⟩ =>
            ⟨⟨x, fun i => if i ∈ S then x i else !(x i)⟩, by
              unfold agreeCount
              have hf : (Finset.univ.filter fun i : Fin N =>
                  x i = if i ∈ S then x i else !(x i)) = S := by
                ext i
                by_cases hi : i ∈ S <;> simp [hi]
              rw [hf, hS]⟩
          left_inv := fun ⟨⟨x, y⟩, _⟩ => by
            ext i
            · rfl
            · dsimp
              by_cases h : x i = y i
              · simp [h]
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, ite_false]
                cases hx : x i <;> cases hy : y i <;> simp_all
          right_inv := fun ⟨x, ⟨S, _⟩⟩ => by
            ext i
            · rfl
            · dsimp
              by_cases hi : i ∈ S <;> simp [hi] }
      have h1 :
          (Finset.univ.filter fun xy : BitString N × BitString N => agreeCount xy.1 xy.2 = k).card =
            Fintype.card {xy : BitString N × BitString N // agreeCount xy.1 xy.2 = k} :=
        (Fintype.card_subtype _).symm
      rw [h1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      congr 1
      have hps : (Finset.univ.powersetCard k : Finset (Finset (Fin N))).card = N.choose k := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← hps, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
          invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard]
    push_cast
    have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ k * (2 : ℝ) ^ (N - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hpow]
    calc
      (2 : ℝ) ^ k * (2 : ℝ) ^ (N - k) * (N.choose k : ℝ) *
          (((1 + p) / 4) ^ k * ((1 - p) / 4) ^ (N - k))
          = ((2 : ℝ) * ((1 + p) / 4)) ^ k * ((2 : ℝ) * ((1 - p) / 4)) ^ (N - k) *
              (N.choose k : ℝ) := by
            rw [mul_pow, mul_pow]
            ring
      _ = ((1 + p) / 2) ^ k * ((1 - p) / 2) ^ (N - k) * (N.choose k : ℝ) := by
            ring_nf
  · have hchoose0 : N.choose k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)
    rw [hchoose0, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun xy hxy => ?_
    exfalso
    have hle : agreeCount xy.1 xy.2 ≤ N := by
      unfold agreeCount
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun i => xy.1 i = xy.2 i)
    have heq := (Finset.mem_filter.mp hxy).2
    omega

/-- Pushing `xiPaddedDist p hp x'' y''` forward along `pmInner` agrees with `xiDist N p hp`
whenever `pmInner x'' y'' = 0`. -/
theorem xiPaddedDist_inner_prob_eq {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    {x'' y'' : BitString N} (hxy'' : pmInner x'' y'' = 0) (Δ : ℝ) :
    ∑ xy' : BitString (2 * N) × BitString (2 * N) with pmInner xy'.1 xy'.2 = Δ,
        (xiPaddedDist p hp x'' y'' xy').toReal =
      ∑ xy : BitString N × BitString N with pmInner xy.1 xy.2 = Δ,
        (xiDist N p hp xy).toReal := by
  classical
  have hleft :
      ∑ xy' : BitString (2 * N) × BitString (2 * N) with pmInner xy'.1 xy'.2 = Δ,
          (xiPaddedDist p hp x'' y'' xy').toReal =
        ∑ xy' : BitString (2 * N) × BitString (2 * N),
          (xiPaddedDist p hp x'' y'' xy').toReal * (if pmInner xy'.1 xy'.2 = Δ then 1 else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun xy' _ => by split_ifs <;> simp
  rw [hleft, xiPaddedDist, Cslib.Probability.PMF.sum_bind_mul]
  have hinner (xy : BitString N × BitString N) :
      ∑ xy' : BitString (2 * N) × BitString (2 * N),
          ((PMF.uniformOfFintype (Equiv.Perm (Fin (2 * N)))).map
            (fun σ => (permBitString σ (concatBitString xy.1 x''),
              permBitString σ (concatBitString xy.2 y''))) xy').toReal *
            (if pmInner xy'.1 xy'.2 = Δ then 1 else 0) =
        if pmInner xy.1 xy.2 = Δ then 1 else 0 := by
    rw [Cslib.Probability.PMF.sum_map_mul]
    have hconst (σ : Equiv.Perm (Fin (2 * N))) :
        pmInner (permBitString σ (concatBitString xy.1 x''))
          (permBitString σ (concatBitString xy.2 y'')) = pmInner xy.1 xy.2 := by
      rw [pmInner_permBitString, pmInner_concatBitString, hxy'', add_zero]
    simp_rw [hconst]
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  simp_rw [hinner]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun xy _ => by split_ifs <;> simp

/-- Pushing `xiPaddedSignedDist p hp x'' y''` forward along `pmInner` agrees with `xiPaddedDist`. -/
theorem xiPaddedSignedDist_inner_prob_eq {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    {x'' y'' : BitString N} (hxy'' : pmInner x'' y'' = 0) (Δ : ℝ) :
    ∑ xy' : BitString (2 * N) × BitString (2 * N) with pmInner xy'.1 xy'.2 = Δ,
        (xiPaddedSignedDist p hp x'' y'' xy').toReal =
      ∑ xy : BitString N × BitString N with pmInner xy.1 xy.2 = Δ,
        (xiDist N p hp xy).toReal := by
  classical
  have h1 :
      ∑ xy' : BitString (2 * N) × BitString (2 * N) with pmInner xy'.1 xy'.2 = Δ,
          (xiPaddedSignedDist p hp x'' y'' xy').toReal =
        ∑ xy' : BitString (2 * N) × BitString (2 * N),
          (xiPaddedSignedDist p hp x'' y'' xy').toReal *
            (if pmInner xy'.1 xy'.2 = Δ then 1 else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun xy' _ => by split_ifs <;> simp
  rw [h1, xiPaddedSignedDist, Cslib.Probability.PMF.sum_bind_mul]
  have hinner (xy' : BitString (2 * N) × BitString (2 * N)) :
      ∑ xy'' : BitString (2 * N) × BitString (2 * N),
          ((PMF.uniformOfFintype (BitString (2 * N))).map
            (fun u => (xorBitString u xy'.1, xorBitString u xy'.2)) xy'').toReal *
            (if pmInner xy''.1 xy''.2 = Δ then 1 else 0) =
        if pmInner xy'.1 xy'.2 = Δ then 1 else 0 := by
    rw [Cslib.Probability.PMF.sum_map_mul]
    simp_rw [pmInner_xorBitString]
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  simp_rw [hinner, ← xiPaddedDist_inner_prob_eq hp hxy'' Δ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun xy' _ => by split_ifs <;> simp

/-- Numerical entropy margin for the tail region `k ≤ 0.1 N` or `k ≥ 0.9 N`:
`log 2 + 0.01 + binEntropy (1 / 10) - 2 * binEntropy (1 / 4) ≤ -0.05`. -/
private theorem tail_entropy_margin :
    Real.log 2 + (1 / 100 : ℝ) + binEntropy (1 / 10) - 2 * binEntropy (1 / 4) ≤ -(1 / 20 : ℝ) := by
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  -- `12 / 11 < log 3` from `e ^ 12 < 3 ^ 11`.
  have hlog3_gt : (12 / 11 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hpow : (Real.exp 1) ^ 12 < (3 : ℝ) ^ 11 := by
      have h1 : (2.7182818286 : ℝ) ^ 12 < (3 : ℝ) ^ 11 := by norm_num
      have h2 : (Real.exp 1) ^ 12 < (2.7182818286 : ℝ) ^ 12 :=
        pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
      linarith
    have hexp : (Real.exp (12 / 11 : ℝ)) ^ 11 = (Real.exp 1) ^ 12 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    exact (pow_lt_pow_iff_left₀ (a := Real.exp (12 / 11 : ℝ)) (b := (3 : ℝ)) (n := 11)
      (Real.exp_pos _).le (by norm_num) (by norm_num)).mp (hexp.symm ▸ hpow)
  -- `log 5 < 13 / 8` from `5 ^ 8 < e ^ 13`.
  have hlog5_lt : Real.log 5 < 13 / 8 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hpow : (5 : ℝ) ^ 8 < (Real.exp 1) ^ 13 := by
      have h1 : (5 : ℝ) ^ 8 < (2.7182818283 : ℝ) ^ 13 := by norm_num
      have h2 : (2.7182818283 : ℝ) ^ 13 < (Real.exp 1) ^ 13 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      linarith
    have hexp : (Real.exp (13 / 8 : ℝ)) ^ 8 = (Real.exp 1) ^ 13 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    exact (pow_lt_pow_iff_left₀ (a := (5 : ℝ)) (b := Real.exp (13 / 8 : ℝ)) (n := 8)
      (by norm_num) (Real.exp_pos _).le (by norm_num)).mp (hexp ▸ hpow)
  have h10 : binEntropy (1 / 10) = Real.log 2 + Real.log 5 - (9 / 5 : ℝ) * Real.log 3 := by
    unfold binEntropy
    rw [show (1 - (1 / 10 : ℝ)) = 9 / 10 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one, show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.log_pow, show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h4 : binEntropy (1 / 4) = 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    unfold binEntropy
    rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    ring
  rw [h10, h4]
  linarith

/-- Middle-range bound (`0.1 < k / (2m) < 0.9`) for `padded_ratio_le`. -/
private theorem padded_ratio_mid {m k : ℕ} (hm : 0 < m) (hlo : 2 * m < 10 * k)
    (hhi : 10 * k < 9 * (2 * m)) (p : ℝ) :
    (2 : ℝ) ^ (2 * m) * Real.exp (p * (2 * (k : ℝ) - ((2 * m : ℕ) : ℝ))) * ((2 * m).choose k : ℝ) ≤
      100 * Real.exp (p ^ 2 * ((2 * m : ℕ) : ℝ)) * ((2 * (2 * m)).choose (k + m) : ℝ) := by
  set N : ℕ := 2 * m
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2m : (N : ℝ) = 2 * (m : ℝ) := by simp [N]
  have hk0 : 0 < k := by omega
  have hkn : k < N := by omega
  have hkm_pos : 0 < k + m := by omega
  have hkm_lt : k + m < 2 * N := by omega
  set x : ℝ := (k : ℝ) / (N : ℝ)
  have hratio2N : ((k + m : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) = x / 2 + 1 / 4 := by
    dsimp only [x]; push_cast; rw [hN2m]
    field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne']
    ring
  have hconst_low : (1 / 4 : ℝ) ≤ Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hs : (9 / 4 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    have he2 : (Real.exp 1) ^ 2 ≤ 9 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    exact (by norm_num : (1 / 4 : ℝ) = (9 / 4 : ℝ) / 9).le.trans
      (div_le_div₀ (by positivity) hs (by positivity) he2)
  have hconst_up : Real.exp 1 / (2 * Real.pi) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three, Real.exp_one_lt_d9]
  have hlow := stirling_binEntropy_le_choose hkm_pos hkm_lt
  rw [hratio2N] at hlow
  have hlow_simp :
      (1 / 4 : ℝ) *
          Real.sqrt (((2 * N : ℕ) : ℝ) / (((k + m : ℕ) : ℝ) * ((2 * N - (k + m) : ℕ) : ℝ))) *
          Real.exp (((2 * N : ℕ) : ℝ) * binEntropy (x / 2 + 1 / 4)) ≤
        ((2 * N).choose (k + m) : ℝ) :=
    (by gcongr : _ ≤ _).trans hlow
  have hup_simp :
      (N.choose k : ℝ) ≤
        (1 / 2 : ℝ) * Real.sqrt ((N : ℝ) / ((k : ℝ) * ((N - k : ℕ) : ℝ))) *
          Real.exp ((N : ℝ) * binEntropy x) :=
    (choose_le_stirling_binEntropy hk0 hkn).trans (by gcongr)
  have hsqrt_ratio :
      Real.sqrt ((N : ℝ) / ((k : ℝ) * ((N - k : ℕ) : ℝ))) ≤
        4 * Real.sqrt (((2 * N : ℕ) : ℝ) / (((k + m : ℕ) : ℝ) * ((2 * N - (k + m) : ℕ) : ℝ))) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hcast1 : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
    have hcast2 : ((2 * N - (k + m) : ℕ) : ℝ) = 2 * (N : ℝ) - ((k : ℝ) + (m : ℝ)) := by
      rw [Nat.cast_sub hkm_lt.le]; push_cast; rfl
    rw [hcast1, hcast2]; push_cast
    have hk_lo : (N : ℝ) / 10 < (k : ℝ) := by
      have : (N : ℝ) < 10 * (k : ℝ) := by exact_mod_cast hlo
      linarith
    have hk_hi : (k : ℝ) < 9 * (N : ℝ) / 10 := by
      have : 10 * (k : ℝ) < 9 * (N : ℝ) := by exact_mod_cast hhi
      linarith
    have hprod_lo : (9 / 100 : ℝ) * (N : ℝ) ^ 2 < (k : ℝ) * ((N : ℝ) - (k : ℝ)) := by nlinarith
    have hprod_hi : ((k : ℝ) + (m : ℝ)) * (2 * (N : ℝ) - ((k : ℝ) + (m : ℝ))) ≤ (N : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) + (m : ℝ) - (N : ℝ))]
    have hden1 : 0 < (k : ℝ) * ((N : ℝ) - (k : ℝ)) := by nlinarith
    have hden2 : 0 < ((k : ℝ) + (m : ℝ)) * (2 * (N : ℝ) - ((k : ℝ) + (m : ℝ))) := by
      have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
      nlinarith
    rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
    nlinarith [hprod_lo, hprod_hi, hN_real]
  have hexp_mid :
      Real.log 2 + p * (2 * x - 1) + binEntropy x - 2 * binEntropy (x / 2 + 1 / 4) ≤ p ^ 2 := by
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := (div_le_one hN_real).mpr (by exact_mod_cast hkn.le)
    have hF := binEntropy_diff_le_neg_sq (u := x - 1 / 2) (by linarith) (by linarith)
    rw [show x - 1 / 2 + 1 / 2 = x by ring,
      show (x - 1 / 2) / 2 + 1 / 2 = x / 2 + 1 / 4 by ring] at hF
    nlinarith [sq_nonneg (x - 1 / 2 - p)]
  have hexp_mul :
      Real.exp ((N : ℝ) * Real.log 2) * Real.exp (p * (2 * (k : ℝ) - (N : ℝ))) *
          Real.exp ((N : ℝ) * binEntropy x) ≤
        Real.exp (p ^ 2 * (N : ℝ)) *
          Real.exp (((2 * N : ℕ) : ℝ) * binEntropy (x / 2 + 1 / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hkx : (k : ℝ) = (N : ℝ) * x := (mul_div_cancel₀ _ hN_real.ne').symm
    rw [hkx]; push_cast; nlinarith
  have h2pow : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  rw [h2pow]
  calc
    Real.exp ((N : ℝ) * Real.log 2) * Real.exp (p * (2 * (k : ℝ) - (N : ℝ))) * (N.choose k : ℝ)
        ≤ Real.exp ((N : ℝ) * Real.log 2) * Real.exp (p * (2 * (k : ℝ) - (N : ℝ))) *
            ((1 / 2 : ℝ) * Real.sqrt ((N : ℝ) / ((k : ℝ) * ((N - k : ℕ) : ℝ))) *
              Real.exp ((N : ℝ) * binEntropy x)) :=
          mul_le_mul_of_nonneg_left hup_simp (by positivity)
    _ = (1 / 2 : ℝ) * Real.sqrt ((N : ℝ) / ((k : ℝ) * ((N - k : ℕ) : ℝ))) *
          (Real.exp ((N : ℝ) * Real.log 2) * Real.exp (p * (2 * (k : ℝ) - (N : ℝ))) *
            Real.exp ((N : ℝ) * binEntropy x)) := by ring
    _ ≤ (1 / 2 : ℝ) *
          (4 * Real.sqrt (((2 * N : ℕ) : ℝ) /
            (((k + m : ℕ) : ℝ) * ((2 * N - (k + m) : ℕ) : ℝ)))) *
          (Real.exp (p ^ 2 * (N : ℝ)) *
            Real.exp (((2 * N : ℕ) : ℝ) * binEntropy (x / 2 + 1 / 4))) := by gcongr
    _ = 8 * Real.exp (p ^ 2 * (N : ℝ)) *
          ((1 / 4 : ℝ) *
            Real.sqrt (((2 * N : ℕ) : ℝ) /
              (((k + m : ℕ) : ℝ) * ((2 * N - (k + m) : ℕ) : ℝ))) *
            Real.exp (((2 * N : ℕ) : ℝ) * binEntropy (x / 2 + 1 / 4))) := by ring
    _ ≤ 100 * Real.exp (p ^ 2 * (N : ℝ)) * ((2 * N).choose (k + m) : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hlow_simp
            (by positivity : (0 : ℝ) ≤ 8 * Real.exp (p ^ 2 * (N : ℝ)))
          have h2 : 8 * Real.exp (p ^ 2 * (N : ℝ)) * ((2 * N).choose (k + m) : ℝ) ≤
              100 * Real.exp (p ^ 2 * (N : ℝ)) * ((2 * N).choose (k + m) : ℝ) := by
            have hpos : 0 ≤ Real.exp (p ^ 2 * (N : ℝ)) * ((2 * N).choose (k + m) : ℝ) := by
              positivity
            linarith
          exact h1.trans h2

/-- Tail-range bound (`k ≤ 0.1 N` or `k ≥ 0.9 N`) for `padded_ratio_le`. -/
private theorem padded_ratio_tail {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2 * m)
    (htail_nat : 10 * k ≤ 2 * m ∨ 9 * (2 * m) ≤ 10 * k) {p : ℝ}
    (hp : p ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100)) :
    (2 : ℝ) ^ (2 * m) * Real.exp (p * (2 * (k : ℝ) - ((2 * m : ℕ) : ℝ))) * ((2 * m).choose k : ℝ) ≤
      100 * Real.exp (p ^ 2 * ((2 * m : ℕ) : ℝ)) * ((2 * (2 * m)).choose (k + m) : ℝ) := by
  set N : ℕ := 2 * m
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN2m : (N : ℝ) = 2 * (m : ℝ) := by simp [N]
  have hkm_pos : 0 < k + m := by omega
  have hkm_lt : k + m < 2 * N := by omega
  set x : ℝ := (k : ℝ) / (N : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hN_real).mpr (by exact_mod_cast hk)
  have hratio2N : ((k + m : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) = x / 2 + 1 / 4 := by
    dsimp only [x]; push_cast; rw [hN2m]
    field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne']
    ring
  have hconst_low : (1 / 4 : ℝ) ≤ Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hs : (9 / 4 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    have he2 : (Real.exp 1) ^ 2 ≤ 9 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    exact (by norm_num : (1 / 4 : ℝ) = (9 / 4 : ℝ) / 9).le.trans
      (div_le_div₀ (by positivity) hs (by positivity) he2)
  have htail : binEntropy x ≤ binEntropy (1 / 10) := by
    rcases htail_nat with hlo | hhi
    · have hxlo : x ≤ 1 / 10 := by
        rw [div_le_div_iff₀ hN_real (by norm_num)]
        have : 10 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlo
        linarith
      exact binEntropy_mono_Icc_half hx0 hxlo (by norm_num)
    · have hxhi : 1 - x ≤ 1 / 10 := by
        have : (9 / 10 : ℝ) ≤ x := by
          rw [div_le_div_iff₀ (by norm_num) hN_real]
          have : 9 * (N : ℝ) ≤ 10 * (k : ℝ) := by exact_mod_cast hhi
          linarith
        linarith
      rw [← binEntropy_one_sub x]
      exact binEntropy_mono_Icc_half (by linarith) hxhi (by norm_num)
  have hlow_ent : binEntropy (1 / 4) ≤ binEntropy (x / 2 + 1 / 4) := by
    by_cases hx_half : x ≤ 1 / 2
    · exact binEntropy_mono_Icc_half (by norm_num) (by linarith) (by linarith)
    · rw [← binEntropy_one_sub (x / 2 + 1 / 4)]
      exact binEntropy_mono_Icc_half (by norm_num) (by linarith) (by linarith)
  have hsqrt_low :
      (1 / Real.sqrt (N : ℝ)) ≤
        Real.sqrt (((2 * N : ℕ) : ℝ) / (((k + m : ℕ) : ℝ) * ((2 * N - (k + m) : ℕ) : ℝ))) := by
    rw [one_div, ← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    have hcast2 : ((2 * N - (k + m) : ℕ) : ℝ) = 2 * (N : ℝ) - ((k : ℝ) + (m : ℝ)) := by
      rw [Nat.cast_sub hkm_lt.le]; push_cast; rfl
    rw [hcast2]; push_cast
    have hden2 : 0 < ((k : ℝ) + (m : ℝ)) * (2 * (N : ℝ) - ((k : ℝ) + (m : ℝ))) := by
      have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      nlinarith
    rw [inv_eq_one_div, div_le_div_iff₀ hN_real hden2]
    nlinarith [sq_nonneg ((k : ℝ) + (m : ℝ) - (N : ℝ))]
  have hlow := stirling_binEntropy_le_choose hkm_pos hkm_lt
  rw [hratio2N] at hlow
  have hchoose_low :
      (1 / (4 * Real.sqrt (N : ℝ))) * Real.exp (2 * (N : ℝ) * binEntropy (1 / 4)) ≤
        ((2 * N).choose (k + m) : ℝ) := by
    calc
      (1 / (4 * Real.sqrt (N : ℝ))) * Real.exp (2 * (N : ℝ) * binEntropy (1 / 4))
          = (1 / 4 : ℝ) * (1 / Real.sqrt (N : ℝ)) *
              Real.exp (((2 * N : ℕ) : ℝ) * binEntropy (1 / 4)) := by push_cast; ring
      _ ≤ (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2) *
            Real.sqrt (((2 * N : ℕ) : ℝ) /
              (((k + m : ℕ) : ℝ) * ((2 * N - (k + m) : ℕ) : ℝ))) *
            Real.exp (((2 * N : ℕ) : ℝ) * binEntropy (x / 2 + 1 / 4)) := by gcongr
      _ ≤ ((2 * N).choose (k + m) : ℝ) := hlow
  have hchoose_up : (N.choose k : ℝ) ≤ Real.exp ((N : ℝ) * binEntropy (1 / 10)) :=
    (choose_le_exp_binEntropy hN_pos hk).trans (Real.exp_le_exp.mpr (by gcongr))
  have hp_abs : p * (2 * (k : ℝ) - (N : ℝ)) ≤ (1 / 100 : ℝ) * (N : ℝ) := by
    have habs : |2 * (k : ℝ) - (N : ℝ)| ≤ (N : ℝ) := by
      have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hpabs : |p| ≤ 1 / 100 := abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
    calc
      p * (2 * (k : ℝ) - (N : ℝ)) ≤ |p * (2 * (k : ℝ) - (N : ℝ))| := le_abs_self _
      _ = |p| * |2 * (k : ℝ) - (N : ℝ)| := abs_mul _ _
      _ ≤ (1 / 100 : ℝ) * (N : ℝ) := mul_le_mul hpabs habs (abs_nonneg _) (by norm_num)
  have hsqrt_exp : 4 * Real.sqrt (N : ℝ) * Real.exp (-(N : ℝ) / 20) ≤ 100 := by
    have h1 : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hN_real.le)
    have h2 : (N : ℝ) / 20 ≤ Real.exp ((N : ℝ) / 20) := by
      linarith [Real.add_one_le_exp ((N : ℝ) / 20)]
    have h3 : (N : ℝ) * Real.exp (-(N : ℝ) / 20) ≤ 20 := by
      rw [show -(N : ℝ) / 20 = -((N : ℝ) / 20) by ring, Real.exp_neg]
      have h := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (Real.exp_pos ((N : ℝ) / 20)).le)
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h
      linarith
    calc
      4 * Real.sqrt (N : ℝ) * Real.exp (-(N : ℝ) / 20)
          ≤ 4 * ((N : ℝ) * Real.exp (-(N : ℝ) / 20)) := by nlinarith [Real.exp_pos (-(N : ℝ) / 20)]
      _ ≤ 100 := by linarith
  have hexp_tail :
      Real.exp ((N : ℝ) * Real.log 2) * Real.exp (p * (2 * (k : ℝ) - (N : ℝ))) *
          Real.exp ((N : ℝ) * binEntropy (1 / 10)) ≤
        Real.exp (-(N : ℝ) / 20) * Real.exp (2 * (N : ℝ) * binEntropy (1 / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [tail_entropy_margin])
  have h2pow : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  rw [h2pow]
  calc
    Real.exp ((N : ℝ) * Real.log 2) * Real.exp (p * (2 * (k : ℝ) - (N : ℝ))) * (N.choose k : ℝ)
        ≤ Real.exp ((N : ℝ) * Real.log 2) * Real.exp (p * (2 * (k : ℝ) - (N : ℝ))) *
            Real.exp ((N : ℝ) * binEntropy (1 / 10)) :=
          mul_le_mul_of_nonneg_left hchoose_up (by positivity)
    _ ≤ Real.exp (-(N : ℝ) / 20) * Real.exp (2 * (N : ℝ) * binEntropy (1 / 4)) := hexp_tail
    _ = (4 * Real.sqrt (N : ℝ) * Real.exp (-(N : ℝ) / 20)) *
          ((1 / (4 * Real.sqrt (N : ℝ))) * Real.exp (2 * (N : ℝ) * binEntropy (1 / 4))) := by
          have hs0 : Real.sqrt (N : ℝ) ≠ 0 := by positivity
          field_simp [hs0]
    _ ≤ 100 * ((2 * N).choose (k + m) : ℝ) :=
          mul_le_mul hsqrt_exp hchoose_low (by positivity) (by norm_num)
    _ ≤ 100 * Real.exp (p ^ 2 * (N : ℝ)) * ((2 * N).choose (k + m) : ℝ) := by
          have : (100 : ℝ) ≤ 100 * Real.exp (p ^ 2 * (N : ℝ)) := by
            linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ p ^ 2 * (N : ℝ))]
          gcongr

/-- Core combinatorial ratio bound used in Fact `fact:techbound`: for any even `N = 2 * m`
(`m ≥ 1`), `k ∈ {0, …, N}`, and `p ∈ [-0.01, 0.01]`,
`2^N * (1 + p)^k * (1 - p)^(N - k) * C(N, k) / C(2N, k + m) ≤ 100 * exp (p² * N)`. -/
theorem padded_ratio_le {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2 * m) {p : ℝ}
    (hp : p ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100)) :
    ((1 + p) / 2) ^ k * ((1 - p) / 2) ^ (2 * m - k) * ((2 * m).choose k : ℝ) ≤
      100 * Real.exp (p ^ 2 * (2 * m : ℝ)) *
        ((1 / 2 : ℝ) ^ (4 * m) * ((4 * m).choose (k + m) : ℝ)) := by
  set N : ℕ := 2 * m
  have hp1 : 0 ≤ 1 + p := by linarith [hp.1]
  have hp2 : 0 ≤ 1 - p := by linarith [hp.2]
  have h4m_eq : 4 * m = 2 * N := by omega
  have hN2m : (N : ℝ) = 2 * (m : ℝ) := by simp [N]
  have hexp_p : (1 + p) ^ k * (1 - p) ^ (N - k) ≤ Real.exp (p * (2 * (k : ℝ) - (N : ℝ))) := by
    have h1 : (1 + p) ^ k ≤ (Real.exp p) ^ k :=
      pow_le_pow_left₀ hp1 (by linarith [Real.add_one_le_exp p]) k
    have h2 : (1 - p) ^ (N - k) ≤ (Real.exp (-p)) ^ (N - k) :=
      pow_le_pow_left₀ hp2 (by linarith [Real.add_one_le_exp (-p)]) (N - k)
    calc
      (1 + p) ^ k * (1 - p) ^ (N - k)
          ≤ (Real.exp p) ^ k * (Real.exp (-p)) ^ (N - k) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Real.exp (p * (2 * (k : ℝ) - (N : ℝ))) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hk]
            congr 1; ring
  have hR :
      (2 : ℝ) ^ N * Real.exp (p * (2 * (k : ℝ) - (N : ℝ))) * (N.choose k : ℝ) ≤
        100 * Real.exp (p ^ 2 * (N : ℝ)) * ((2 * N).choose (k + m) : ℝ) := by
    by_cases hmid : N < 10 * k ∧ 10 * k < 9 * N
    · exact padded_ratio_mid hm hmid.1 hmid.2 p
    · exact padded_ratio_tail hm hk (by omega) hp
  have hpow2 :
      ((1 + p) / 2) ^ k * ((1 - p) / 2) ^ (N - k) =
        (1 / 2 : ℝ) ^ (2 * N) * ((2 : ℝ) ^ N * ((1 + p) ^ k * (1 - p) ^ (N - k))) := by
    have h1 : (1 / 2 : ℝ) ^ (2 * N) * (2 : ℝ) ^ N = (1 / 2 : ℝ) ^ N := by
      rw [two_mul, pow_add, mul_assoc, ← mul_pow]; norm_num
    rw [← mul_assoc, h1, div_pow, div_pow, ← mul_div_mul_comm, ← pow_add, Nat.add_sub_of_le hk,
      one_div, inv_pow, div_eq_inv_mul]
  rw [h4m_eq, hpow2, ← hN2m]
  calc
    (1 / 2 : ℝ) ^ (2 * N) * ((2 : ℝ) ^ N * ((1 + p) ^ k * (1 - p) ^ (N - k))) * (N.choose k : ℝ)
        ≤ (1 / 2 : ℝ) ^ (2 * N) *
            ((2 : ℝ) ^ N * Real.exp (p * (2 * (k : ℝ) - (N : ℝ))) * (N.choose k : ℝ)) := by
          have h := mul_le_mul_of_nonneg_left hexp_p (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)
          have h' := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (N.choose k : ℝ))
          have h'' := mul_le_mul_of_nonneg_left h'
            (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * N))
          linarith
    _ ≤ (1 / 2 : ℝ) ^ (2 * N) *
          (100 * Real.exp (p ^ 2 * (N : ℝ)) * ((2 * N).choose (k + m) : ℝ)) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
    _ = 100 * Real.exp (p ^ 2 * (N : ℝ)) *
          ((1 / 2 : ℝ) ^ (2 * N) * ((2 * N).choose (k + m) : ℝ)) := by ring

/-- **Fact `fact:techbound`** (`commcomp-v7.tex:397-402, 577-628`): for any even `N = 2 * m`
(`m ≥ 1`), fixed orthogonal `x'', y'' ∈ {±1}^N` with `⟨x'', y''⟩ = 0`, any `Δ ∈ ℝ`, and any
`p ∈ [-0.01, 0.01]`,
`Pr_{(x', y') ~ ξ'_p}[⟨x', y'⟩ = Δ] ≤ 100 * exp (p² * N) * Pr_{(x', y') ~ ξ_0^{2N}}[⟨x', y'⟩ =
  Δ]`. -/
theorem xiPaddedDist_inner_prob_le {m : ℕ} (hm : 0 < m) {p : ℝ}
    (hp : p ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100))
    {x'' y'' : BitString (2 * m)} (hxy'' : pmInner x'' y'' = 0) (Δ : ℝ) :
    ∑ xy' : BitString (2 * (2 * m)) × BitString (2 * (2 * m)) with pmInner xy'.1 xy'.2 = Δ,
        (xiPaddedDist p ⟨by linarith [hp.1], by linarith [hp.2]⟩ x'' y'' xy').toReal ≤
      100 * Real.exp (p ^ 2 * (2 * m : ℝ)) *
        ∑ xy' : BitString (2 * (2 * m)) × BitString (2 * (2 * m)) with pmInner xy'.1 xy'.2 = Δ,
          (xiDist (2 * (2 * m)) 0 ⟨by norm_num, by norm_num⟩ xy').toReal := by
  classical
  have hp' : p ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rw [xiPaddedDist_inner_prob_eq hp' hxy'' Δ]
  by_cases hex : ∃ k : ℕ, k ≤ 2 * m ∧ 2 * (k : ℝ) - (2 * m : ℝ) = Δ
  · obtain ⟨k, hk, hΔ⟩ := hex
    have hfilt1 :
        (Finset.univ.filter fun xy : BitString (2 * m) × BitString (2 * m) =>
            pmInner xy.1 xy.2 = Δ) =
          (Finset.univ.filter fun xy : BitString (2 * m) × BitString (2 * m) =>
            agreeCount xy.1 xy.2 = k) := by
      ext xy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        pmInner_eq_two_mul_agreeCount_sub, ← hΔ]
      push_cast
      constructor
      · intro h
        have : (agreeCount xy.1 xy.2 : ℝ) = (k : ℝ) := by linarith
        exact_mod_cast this
      · intro h
        rw [h]
    have hfilt2 :
        (Finset.univ.filter fun xy' : BitString (2 * (2 * m)) × BitString (2 * (2 * m)) =>
            pmInner xy'.1 xy'.2 = Δ) =
          (Finset.univ.filter fun xy' : BitString (2 * (2 * m)) × BitString (2 * (2 * m)) =>
            agreeCount xy'.1 xy'.2 = k + m) := by
      ext xy'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        pmInner_eq_two_mul_agreeCount_sub, ← hΔ]
      push_cast
      constructor
      · intro h
        have : (agreeCount xy'.1 xy'.2 : ℝ) = ((k + m : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · intro h
        rw [h]
        push_cast
        ring
    rw [hfilt1, hfilt2, xiDist_agreeCount_prob hp' k,
      xiDist_agreeCount_prob ⟨by norm_num, by norm_num⟩ (k + m)]
    have h0 :
        ((1 + (0 : ℝ)) / 2) ^ (k + m) * ((1 - (0 : ℝ)) / 2) ^ (2 * (2 * m) - (k + m)) *
            ((2 * (2 * m)).choose (k + m) : ℝ) =
          (1 / 2 : ℝ) ^ (4 * m) * ((4 * m).choose (k + m) : ℝ) := by
      have hkm : k + m ≤ 4 * m := by omega
      have h4 : 2 * (2 * m) = 4 * m := by omega
      rw [h4]
      simp only [add_zero, sub_zero, ← pow_add, Nat.add_sub_of_le hkm]
    rw [h0]
    exact padded_ratio_le hm hk hp
  · -- No valid `k`, so LHS is `0` while RHS is `≥ 0`.
    have hzero :
        ∑ xy : BitString (2 * m) × BitString (2 * m) with pmInner xy.1 xy.2 = Δ,
            (xiDist (2 * m) p hp' xy).toReal = 0 := by
      refine Finset.sum_eq_zero fun xy hxy => ?_
      exfalso
      apply hex
      refine ⟨agreeCount xy.1 xy.2, ?_, ?_⟩
      · unfold agreeCount
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (2 * m)))
          (fun i => xy.1 i = xy.2 i)
      · rw [← (Finset.mem_filter.mp hxy).2, pmInner_eq_two_mul_agreeCount_sub]
        push_cast
        rfl
    rw [hzero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

/-- Any two pairs of length-`M` bit strings with the same `agreeCount` are related by a shared
permutation `σ` and shared XOR mask `u`. -/
private theorem exists_perm_xor_eq {M : ℕ} {a b a' b' : BitString M}
    (h : agreeCount a b = agreeCount a' b') :
    ∃ (σ : Equiv.Perm (Fin M)) (u : BitString M),
      xorBitString u (permBitString σ a) = a' ∧
      xorBitString u (permBitString σ b) = b' := by
  let S : Finset (Fin M) := Finset.univ.filter fun i => a i = b i
  let S' : Finset (Fin M) := Finset.univ.filter fun i => a' i = b' i
  have hS : S.card = S'.card := h
  have hSc : Sᶜ.card = S'ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hS]
  obtain ⟨e₁⟩ := Fintype.card_eq.mp (by simpa only [Fintype.card_coe] using hS.symm :
    Fintype.card S' = Fintype.card S)
  obtain ⟨e₂⟩ := Fintype.card_eq.mp (by simpa only [Fintype.card_coe] using hSc.symm :
    Fintype.card (S'ᶜ : Finset (Fin M)) = Fintype.card (Sᶜ : Finset (Fin M)))
  let σ : Equiv.Perm (Fin M) :=
    { toFun := fun i =>
        if hi : i ∈ S' then (e₁ ⟨i, hi⟩).1 else (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).1
      invFun := fun j =>
        if hj : j ∈ S then (e₁.symm ⟨j, hj⟩).1 else (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
      left_inv := fun i => by
        by_cases hi : i ∈ S'
        · have h1 : (e₁ ⟨i, hi⟩).1 ∈ S := (e₁ ⟨i, hi⟩).2
          simp [hi, h1]
        · have h2 : (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ S :=
            Finset.mem_compl.mp (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).2
          simp [hi, h2]
      right_inv := fun j => by
        by_cases hj : j ∈ S
        · have h1 : (e₁.symm ⟨j, hj⟩).1 ∈ S' := (e₁.symm ⟨j, hj⟩).2
          simp [hj, h1]
        · have h2 : (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ S' :=
            Finset.mem_compl.mp (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
          simp [hj, h2] }
  have hσ_mem (i : Fin M) : σ i ∈ S ↔ i ∈ S' := by
    by_cases hi : i ∈ S'
    · simp only [σ, Equiv.coe_fn_mk, hi, dite_true, iff_true]
      exact (e₁ ⟨i, hi⟩).2
    · simp only [σ, Equiv.coe_fn_mk, hi, dite_false, iff_false]
      exact Finset.mem_compl.mp (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).2
  refine ⟨σ, fun i => xor (a (σ i)) (a' i), ?_, ?_⟩
  · funext i
    simp only [xorBitString, permBitString]
    cases a (σ i) <;> cases a' i <;> decide
  · funext i
    simp only [xorBitString, permBitString]
    have hiff : a (σ i) = b (σ i) ↔ a' i = b' i := by
      simpa [S, S'] using hσ_mem i
    cases ha : a (σ i) <;> cases hb : b (σ i) <;> cases ha' : a' i <;> cases hb' : b' i <;>
      simp_all

/-- `xiPaddedSignedDist` is invariant under simultaneous coordinate permutations and XOR masks,
hence takes the same probability mass on any two pairs with the same inner product. -/
theorem xiPaddedSignedDist_eq_of_pmInner_eq {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (x'' y'' : BitString N) {a b a' b' : BitString (2 * N)}
    (h : pmInner a b = pmInner a' b') :
    xiPaddedSignedDist p hp x'' y'' (a, b) = xiPaddedSignedDist p hp x'' y'' (a', b') := by
  have hag : agreeCount a b = agreeCount a' b' := by
    rw [pmInner_eq_two_mul_agreeCount_sub, pmInner_eq_two_mul_agreeCount_sub] at h
    have : (agreeCount a b : ℝ) = (agreeCount a' b' : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨τ, v, hta, htb⟩ := exists_perm_xor_eq hag
  -- Show `(xiPaddedSignedDist ...).map T = xiPaddedSignedDist ...` for `T(x, y) = (v ⊕ τ x, v ⊕ τ
  -- y)`.
  let T : BitString (2 * N) × BitString (2 * N) → BitString (2 * N) × BitString (2 * N) :=
    fun xy => (xorBitString v (permBitString τ xy.1), xorBitString v (permBitString τ xy.2))
  have hT_inv :
      xiPaddedSignedDist p hp x'' y'' = (xiPaddedSignedDist p hp x'' y'').map T := by
    unfold xiPaddedSignedDist xiPaddedDist
    rw [PMF.bind_bind, PMF.map_bind]
    congr 1
    funext xy
    rw [PMF.map_bind]
    -- Re-index the uniform permutation `σ ↦ σ * τ` and uniform mask `u ↦ v ⊕ (u ∘ τ)`.
    have hperm_eq :
        (PMF.uniformOfFintype (Equiv.Perm (Fin (2 * N)))).bind
            (fun σ => (PMF.uniformOfFintype (BitString (2 * N))).map fun u =>
              (xorBitString u (permBitString σ (concatBitString xy.1 x'')),
                xorBitString u (permBitString σ (concatBitString xy.2 y'')))) =
          ((PMF.uniformOfFintype (Equiv.Perm (Fin (2 * N)))).map
            (fun σ => (permBitString σ (concatBitString xy.1 x''),
              permBitString σ (concatBitString xy.2 y'')))).bind
            (fun ab => ((PMF.uniformOfFintype (BitString (2 * N))).map fun u =>
              (xorBitString u ab.1, xorBitString u ab.2)).map T) := by
      rw [PMF.bind_map]
      ext pq
      simp only [PMF.bind_apply, PMF.map_comp, PMF.map_apply, PMF.uniformOfFintype_apply,
        Function.comp_apply]
      rw [tsum_fintype, tsum_fintype]
      let eσ : Equiv.Perm (Fin (2 * N)) ≃ Equiv.Perm (Fin (2 * N)) := Equiv.mulRight τ
      rw [← Equiv.sum_comp eσ]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      rw [tsum_fintype, tsum_fintype]
      let eu : BitString (2 * N) ≃ BitString (2 * N) :=
        { toFun := fun u => xorBitString v (permBitString τ u)
          invFun := fun w => permBitString τ.symm (xorBitString v w)
          left_inv := fun u => by
            funext i
            simp only [permBitString, xorBitString, Equiv.apply_symm_apply]
            cases v (τ.symm i) <;> cases u i <;> decide
          right_inv := fun w => by
            funext i
            simp only [permBitString, xorBitString, Equiv.symm_apply_apply]
            cases v i <;> cases w i <;> decide }
      rw [← Equiv.sum_comp eu]
      refine Finset.sum_congr rfl fun u _ => ?_
      have heq_pair :
          (xorBitString (eu u) (permBitString (eσ σ) (concatBitString xy.1 x'')),
            xorBitString (eu u) (permBitString (eσ σ) (concatBitString xy.2 y''))) =
          T (xorBitString u (permBitString σ (concatBitString xy.1 x'')),
            xorBitString u (permBitString σ (concatBitString xy.2 y''))) := by
        ext i <;> simp [T, eu, eσ, xorBitString, permBitString, Equiv.Perm.mul_apply]
      rw [heq_pair]
    rw [PMF.bind_map]
    exact hperm_eq
  -- Evaluate `hT_inv` at `(a', b')` using bijectivity of `T` and `T (a, b) = (a', b')`.
  have hTab : T (a, b) = (a', b') := Prod.ext hta htb
  have hTinj : Function.Injective T := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
    have hx : xorBitString v (permBitString τ x₁) = xorBitString v (permBitString τ x₂) :=
      congrArg Prod.fst heq
    have hy : xorBitString v (permBitString τ y₁) = xorBitString v (permBitString τ y₂) :=
      congrArg Prod.snd heq
    ext i
    · have h := congrFun hx (τ.symm i)
      simp only [xorBitString, permBitString, Equiv.apply_symm_apply] at h
      cases hv : v (τ.symm i) <;> cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
    · have h := congrFun hy (τ.symm i)
      simp only [xorBitString, permBitString, Equiv.apply_symm_apply] at h
      cases hv : v (τ.symm i) <;> cases hy1 : y₁ i <;> cases hy2 : y₂ i <;> simp_all
  conv_rhs => rw [hT_inv]
  rw [PMF.map_apply, tsum_eq_single (a, b)]
  · simp [hTab]
  · intro xy hne
    simp [show (a', b') ≠ T xy from fun heq => hne (hTinj (hTab.trans heq).symm)]

/-- **Pointwise likelihood-ratio bound for `xiPaddedSignedDist`**: for all even `N = 2 * m`
(`m ≥ 1`), `p ∈ [-0.01, 0.01]`, orthogonal `x'', y''`, and every pair `(a, b) ∈ {±1}^{2N}²`,
`(xiPaddedSignedDist p x'' y'' (a, b)).toReal` is at most
`100 * exp (p² * N) * (xiDist (2N) 0 (a, b)).toReal`. -/
theorem xiPaddedSignedDist_le_uniform {m : ℕ} (hm : 0 < m) {p : ℝ}
    (hp : p ∈ Set.Icc (-1 / 100 : ℝ) (1 / 100))
    {x'' y'' : BitString (2 * m)} (hxy'' : pmInner x'' y'' = 0)
    (ab : BitString (2 * (2 * m)) × BitString (2 * (2 * m))) :
    (xiPaddedSignedDist p ⟨by linarith [hp.1], by linarith [hp.2]⟩ x'' y'' ab).toReal ≤
      100 * Real.exp (p ^ 2 * (2 * m : ℝ)) *
        (xiDist (2 * (2 * m)) 0 ⟨by norm_num, by norm_num⟩ ab).toReal := by
  classical
  have hp' : p ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  set Δ : ℝ := pmInner ab.1 ab.2
  set S : Finset (BitString (2 * (2 * m)) × BitString (2 * (2 * m))) :=
    Finset.univ.filter fun xy' => pmInner xy'.1 xy'.2 = Δ
  have hab : ab ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨ab, hab⟩
  have hsum1 :
      ∑ xy' ∈ S, (xiPaddedSignedDist p hp' x'' y'' xy').toReal =
        (S.card : ℝ) * (xiPaddedSignedDist p hp' x'' y'' ab).toReal := by
    have hconst (xy' : BitString (2 * (2 * m)) × BitString (2 * (2 * m))) (hxy' : xy' ∈ S) :
        (xiPaddedSignedDist p hp' x'' y'' xy').toReal =
          (xiPaddedSignedDist p hp' x'' y'' ab).toReal := by
      congr 1
      exact xiPaddedSignedDist_eq_of_pmInner_eq hp' x'' y'' (Finset.mem_filter.mp hxy').2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hsum2 :
      ∑ xy' ∈ S, (xiDist (2 * (2 * m)) 0 ⟨by norm_num, by norm_num⟩ xy').toReal =
        (S.card : ℝ) * (xiDist (2 * (2 * m)) 0 ⟨by norm_num, by norm_num⟩ ab).toReal := by
    have hconst (xy' : BitString (2 * (2 * m)) × BitString (2 * (2 * m))) (_ : xy' ∈ S) :
        (xiDist (2 * (2 * m)) 0 ⟨by norm_num, by norm_num⟩ xy').toReal =
          (xiDist (2 * (2 * m)) 0 ⟨by norm_num, by norm_num⟩ ab).toReal := by
      simp [xiDist_zero_eq_uniform]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hbound :
      ∑ xy' ∈ S, (xiPaddedSignedDist p hp' x'' y'' xy').toReal ≤
        100 * Real.exp (p ^ 2 * (2 * m : ℝ)) *
          ∑ xy' ∈ S, (xiDist (2 * (2 * m)) 0 ⟨by norm_num, by norm_num⟩ xy').toReal := by
    rw [xiPaddedSignedDist_inner_prob_eq hp' hxy'' Δ,
      ← xiPaddedDist_inner_prob_eq hp' hxy'' Δ]
    exact xiPaddedDist_inner_prob_le hm hp hxy'' Δ
  rw [hsum1, hsum2] at hbound
  have hbound' :
      (S.card : ℝ) * (xiPaddedSignedDist p hp' x'' y'' ab).toReal ≤
        (S.card : ℝ) * (100 * Real.exp (p ^ 2 * (2 * m : ℝ)) *
          (xiDist (2 * (2 * m)) 0 ⟨by norm_num, by norm_num⟩ ab).toReal) := by
    linarith
  exact le_of_mul_le_mul_left hbound' hScard_pos

end Papers.arxiv_1612_06546
