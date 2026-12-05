module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Rojas Mena, "$\tau$-Norm-Perfect and
   $\tau$-Perfect Eisenstein Integers for $\tau=\omega+2$ and $2$", arXiv:1608.00157 (v1),
   https://arxiv.org/abs/1608.00157v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_00157.Sigma

/-!
# Norm Inequalities for Complex Geometric Series and $\sigma(\eta)$

Section 3 norm inequalities from `Perfect.ltx` (`arXiv:1608.00157v1`) used throughout the
classification of $\tau$-norm-perfect Eisenstein integers.

## Main declarations

- `lemma_main_inequality`: McDaniel–Smallbone lower bounds on
  `Complex.normSq (∑ i ∈ Finset.range (k + 1), z ^ i)` for `1 ≤ k` and `5 / 4 ≤ z.re`.
- `three_halves_le_toComplex_re_of_prime`, `two_le_toComplex_re_of_prime_ne`: lower bounds on
  the real part of first-sextant primes.
- `eisensteinNorm_sigma_prime_pow_gt`, `eisensteinNorm_sigma_prime_pow_ge_of_im_le`,
  `corollary_to_main_inequality`: lower bounds on $N(\sigma(\pi^k)) / N(\pi^k)$ for primes $\pi$.
- `eisensteinNorm_le_eisensteinNorm_sigma`, `sigma_ne_zero_of_ne_zero`,
  `eisensteinNorm_div_ge_one`: $N(\sigma(\eta)) \ge N(\eta)$ for all $\eta \neq 0$ with equality
  if and only if $\eta$ is a unit.

## Source correspondence

- `Perfect.ltx` (`arXiv:1608.00157v1`), Section 3:
  - Lemma 3.2: `lemma_main_inequality`.
  - Corollary 3.3: `corollary_to_main_inequality` and its cleared-denominator integer forms
    `eisensteinNorm_sigma_prime_pow_gt` and `eisensteinNorm_sigma_prime_pow_ge_of_im_le`.
  - Corollary 3.4 (Eq. (3.12)): `eisensteinNorm_div_ge_one` and
    `eisensteinNorm_le_eisensteinNorm_sigma` (with explicit `η ≠ 0`, tacit in the source).

## Formalization notes

None in the statements formalized here; intermediate display Eq. (3.7) in the proof of Lemma 3.2
contains minor typographical slips (`r^2 - x + 1` for `r^2 - 2x + 1` and `r^{-2(k+1)}` for
`r^{-2(k-1)}`), bypassed by proving the `k ≥ 3` bound algebraically via the complex norm without
trigonometric identities.
-/

public section

namespace Papers.arxiv_1608_00157

open Complex PaperLib
open scoped EisensteinInt

/-! ### Complex Geometric-Series Norm Inequalities -/

private lemma normSq_one_add (z : ℂ) :
    Complex.normSq (1 + z) = Complex.normSq z + 2 * z.re + 1 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, zero_add]
  ring

private lemma normSq_one_add_add_sq (z : ℂ) :
    Complex.normSq (1 + z + z ^ 2) =
      Complex.normSq z * (Complex.normSq z + 2 * z.re + 1) +
        (2 * z.re + 1 + 2 * (z.re ^ 2 - z.im ^ 2)) := by
  simp only [Complex.normSq_apply, sq, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, zero_add]
  ring

private lemma normSq_sub_one (w : ℂ) :
    Complex.normSq (w - 1) = Complex.normSq w - 2 * w.re + 1 := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, sub_zero]
  ring

private lemma normSq_pow_eq (z : ℂ) (n : ℕ) :
    Complex.normSq (z ^ n) = (Complex.normSq z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Complex.normSq_mul, ih, pow_succ]

private lemma main_inequality_ge_three {z : ℂ} {k : ℕ} (hk : 3 ≤ k) (hx : (5 / 4 : ℝ) ≤ z.re) :
    Complex.normSq (∑ i ∈ Finset.range (k + 1), z ^ i) >
      Complex.normSq (z ^ (k - 1)) * (Complex.normSq z + 2 * z.re - 1) ∧
    (|z.im| ≤ z.re - 1 →
      Complex.normSq (∑ i ∈ Finset.range (k + 1), z ^ i) >
        Complex.normSq (z ^ (k - 1)) * (Complex.normSq z + 2 * z.re + 1)) := by
  set S : ℂ := ∑ i ∈ Finset.range (k + 1), z ^ i
  have hgeom : S * (z - 1) = z ^ (k + 1) - 1 := geom_sum_mul z (k + 1)
  have hnorm_eq :
      Complex.normSq S * Complex.normSq (z - 1) = Complex.normSq (z ^ (k + 1) - 1) := by
    rw [← Complex.normSq_mul, hgeom]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hx
    linarith
  have hz1_pos : 0 < Complex.normSq (z - 1) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    have hre1 : (1 / 4 : ℝ) ≤ z.re - 1 := by linarith
    nlinarith [sq_nonneg z.im]
  have hzk_pos : 0 < Complex.normSq (z ^ (k - 1)) :=
    Complex.normSq_pos.mpr (pow_ne_zero (k - 1) hz_ne)
  have hnorm_ge_one : 1 ≤ ‖z‖ := by
    have hre_le : z.re ≤ ‖z‖ := Complex.re_le_norm z
    linarith
  have hpow_le : ‖z‖ ^ (k + 1) ≤ ‖z‖ ^ (2 * (k - 1)) := by
    refine pow_le_pow_right₀ hnorm_ge_one (by omega)
  have hre_bound : (z ^ (k + 1)).re ≤ Complex.normSq (z ^ (k - 1)) := by
    calc (z ^ (k + 1)).re
      _ ≤ ‖z ^ (k + 1)‖ := Complex.re_le_norm _
      _ = ‖z‖ ^ (k + 1) := norm_pow z (k + 1)
      _ ≤ ‖z‖ ^ (2 * (k - 1)) := hpow_le
      _ = (‖z‖ ^ 2) ^ (k - 1) := by rw [← pow_mul, mul_comm]
      _ = (Complex.normSq z) ^ (k - 1) := by rw [Complex.normSq_eq_norm_sq]
      _ = Complex.normSq (z ^ (k - 1)) := (normSq_pow_eq z (k - 1)).symm
  have hkp1_eq : k + 1 = (k - 1) + 2 := by omega
  have hnsq_kp1 :
      Complex.normSq (z ^ (k + 1)) = Complex.normSq (z ^ (k - 1)) * (Complex.normSq z) ^ 2 := by
    rw [hkp1_eq, pow_add, Complex.normSq_mul, normSq_pow_eq, normSq_pow_eq]
  have hmul_gt :
      Complex.normSq (z ^ (k - 1)) * ((Complex.normSq z) ^ 2 - 2) <
        Complex.normSq S * Complex.normSq (z - 1) := by
    rw [hnorm_eq, normSq_sub_one, hnsq_kp1]
    linarith
  have hsub1_eq : Complex.normSq (z - 1) = Complex.normSq z - 2 * z.re + 1 := normSq_sub_one z
  refine ⟨?_, ?_⟩
  · have hpoly :
        (Complex.normSq z + 2 * z.re - 1) * Complex.normSq (z - 1) =
          (Complex.normSq z) ^ 2 - (2 * z.re - 1) ^ 2 := by
      rw [hsub1_eq]; ring
    have h2x1 : (2 : ℝ) < (2 * z.re - 1) ^ 2 := by nlinarith
    have hprod_lt :
        Complex.normSq (z ^ (k - 1)) * (Complex.normSq z + 2 * z.re - 1) *
            Complex.normSq (z - 1) <
          Complex.normSq S * Complex.normSq (z - 1) := by
      calc Complex.normSq (z ^ (k - 1)) * (Complex.normSq z + 2 * z.re - 1) *
            Complex.normSq (z - 1)
        _ = Complex.normSq (z ^ (k - 1)) * ((Complex.normSq z) ^ 2 - (2 * z.re - 1) ^ 2) := by
          rw [mul_assoc, hpoly]
        _ < Complex.normSq (z ^ (k - 1)) * ((Complex.normSq z) ^ 2 - 2) := by
          nlinarith
        _ < Complex.normSq S * Complex.normSq (z - 1) := hmul_gt
    exact lt_of_mul_lt_mul_right hprod_lt hz1_pos.le
  · intro hy
    have hysq : z.im ^ 2 ≤ (z.re - 1) ^ 2 := by
      rw [← sq_abs z.im]
      nlinarith [abs_nonneg z.im]
    have hpoly :
        (Complex.normSq z + 2 * z.re + 1) * Complex.normSq (z - 1) =
          (Complex.normSq z) ^ 2 - 2 * (z.re ^ 2 - z.im ^ 2) + 1 := by
      rw [hsub1_eq, Complex.normSq_apply]
      ring
    have hle_two :
        (Complex.normSq z + 2 * z.re + 1) * Complex.normSq (z - 1) ≤
          (Complex.normSq z) ^ 2 - 2 := by
      rw [hpoly]
      linarith
    have hprod_lt :
        Complex.normSq (z ^ (k - 1)) * (Complex.normSq z + 2 * z.re + 1) *
            Complex.normSq (z - 1) <
          Complex.normSq S * Complex.normSq (z - 1) := by
      calc Complex.normSq (z ^ (k - 1)) * (Complex.normSq z + 2 * z.re + 1) *
            Complex.normSq (z - 1)
        _ = Complex.normSq (z ^ (k - 1)) *
            ((Complex.normSq z + 2 * z.re + 1) * Complex.normSq (z - 1)) := by ring
        _ ≤ Complex.normSq (z ^ (k - 1)) * ((Complex.normSq z) ^ 2 - 2) := by
          nlinarith
        _ < Complex.normSq S * Complex.normSq (z - 1) := hmul_gt
    exact lt_of_mul_lt_mul_right hprod_lt hz1_pos.le

/-- Lemma 3.2 (McDaniel–Smallbone complex geometric-series norm inequality): for `z : ℂ` with
`5 / 4 ≤ z.re` and `1 ≤ k`, the squared norm of `∑ i ∈ Finset.range (k + 1), z ^ i` exceeds
`Complex.normSq (z ^ (k - 1)) * (Complex.normSq z + 2 * z.re - 1)`; moreover, when
`|z.im| ≤ z.re - 1`, it is at least
`Complex.normSq (z ^ (k - 1)) * (Complex.normSq z + 2 * z.re + 1)` with equality iff `k = 1`. -/
theorem lemma_main_inequality {z : ℂ} {k : ℕ} (hk : 1 ≤ k) (hx : (5 / 4 : ℝ) ≤ z.re) :
    Complex.normSq (∑ i ∈ Finset.range (k + 1), z ^ i) >
      Complex.normSq (z ^ (k - 1)) * (Complex.normSq z + 2 * z.re - 1) ∧
    (|z.im| ≤ z.re - 1 →
      Complex.normSq (∑ i ∈ Finset.range (k + 1), z ^ i) ≥
        Complex.normSq (z ^ (k - 1)) * (Complex.normSq z + 2 * z.re + 1) ∧
      (Complex.normSq (∑ i ∈ Finset.range (k + 1), z ^ i) =
        Complex.normSq (z ^ (k - 1)) * (Complex.normSq z + 2 * z.re + 1) ↔ k = 1)) := by
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      pow_zero, pow_one, Nat.sub_self, Complex.normSq_one, one_mul, normSq_one_add]
    refine ⟨by linarith, fun _ ↦ ⟨le_rfl, by simp⟩⟩
  · have hsum : (∑ i ∈ Finset.range (2 + 1), z ^ i) = 1 + z + z ^ 2 := by
      simp [Finset.sum_range_succ]
    rw [hsum, show (2 - 1 : ℕ) = 1 by rfl, pow_one, normSq_one_add_add_sq]
    have hdiff :
        Complex.normSq z * (Complex.normSq z + 2 * z.re + 1) +
            (2 * z.re + 1 + 2 * (z.re ^ 2 - z.im ^ 2)) -
          Complex.normSq z * (Complex.normSq z + 2 * z.re - 1) =
          4 * z.re ^ 2 + 2 * z.re + 1 := by
      rw [Complex.normSq_apply]
      ring
    refine ⟨by nlinarith, fun hy ↦ ?_⟩
    have hysq : z.im ^ 2 ≤ (z.re - 1) ^ 2 := by
      rw [← sq_abs z.im]
      nlinarith [abs_nonneg z.im]
    have hstrict :
        Complex.normSq z * (Complex.normSq z + 2 * z.re + 1) <
          Complex.normSq z * (Complex.normSq z + 2 * z.re + 1) +
            (2 * z.re + 1 + 2 * (z.re ^ 2 - z.im ^ 2)) := by
      nlinarith
    exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne', fun h21 ↦ by omega⟩⟩
  · obtain ⟨hgt1, hgt2⟩ := main_inequality_ge_three hk3 hx
    refine ⟨hgt1, fun hy ↦ ?_⟩
    have hstrict := hgt2 hy
    exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne', fun hk1 ↦ by omega⟩⟩

/-! ### Real-Part Lower Bounds for First-Sextant Primes -/

private lemma two_le_re_of_prime_inFirstSextant {π : EisensteinInt} (hπ : Prime π)
    (hπ1 : InFirstSextant π) : 2 ≤ π.re := by
  have hc := (inFirstSextant_iff_coords π).mp hπ1
  by_contra hlt
  have hre1 : π.re = 1 := by omega
  have him0 : π.im = 0 := by omega
  have h1 : π = 1 := QuadraticAlgebra.ext hre1 him0
  exact hπ.not_isUnit (h1 ▸ isUnit_one)

/-- Every first-sextant Eisenstein prime has complex real part at least `3 / 2`. -/
theorem three_halves_le_toComplex_re_of_prime {π : EisensteinInt} (hπ : Prime π)
    (hπ1 : InFirstSextant π) : (3 / 2 : ℝ) ≤ (EisensteinInt.toComplex π).re := by
  have hc := (inFirstSextant_iff_coords π).mp hπ1
  have hre2 := two_le_re_of_prime_inFirstSextant hπ hπ1
  have hre_r : (2 : ℝ) ≤ (π.re : ℝ) := by exact_mod_cast hre2
  have him_le : (π.im : ℝ) ≤ (π.re : ℝ) - 1 := by
    have : π.im ≤ π.re - 1 := by omega
    exact_mod_cast this
  rw [EisensteinInt.toComplex_re]
  linarith

/-- Every first-sextant Eisenstein prime other than `ω + 2` has complex real part
at least `2`. -/
theorem two_le_toComplex_re_of_prime_ne {π : EisensteinInt} (hπ : Prime π)
    (hπ1 : InFirstSextant π) (hne : π ≠ QuadraticAlgebra.omega + 2) :
    (2 : ℝ) ≤ (EisensteinInt.toComplex π).re := by
  have hc := (inFirstSextant_iff_coords π).mp hπ1
  have hre2 := two_le_re_of_prime_inFirstSextant hπ hπ1
  rw [EisensteinInt.toComplex_re]
  rcases show π.re = 2 ∨ 3 ≤ π.re by omega with h2 | h3
  · rcases show π.im = 0 ∨ π.im = 1 by omega with him0 | him1
    · rw [h2, him0]
      norm_num
    · exfalso
      apply hne
      have hω : (QuadraticAlgebra.omega + 2 : EisensteinInt) = ⟨2, 1⟩ := by ext <;> decide
      rw [hω]
      exact QuadraticAlgebra.ext h2 him1
  · have hre_r : (3 : ℝ) ≤ (π.re : ℝ) := by exact_mod_cast h3
    have him_le : (π.im : ℝ) ≤ (π.re : ℝ) - 1 := by
      have : π.im ≤ π.re - 1 := by omega
      exact_mod_cast this
    linarith

/-! ### Prime-Power and General Sum-of-Divisors Norm Bounds -/

private lemma eisensteinNorm_pow (z : EisensteinInt) (k : ℕ) :
    EisensteinInt.eisensteinNorm (z ^ k) = (EisensteinInt.eisensteinNorm z) ^ k := by
  induction k with
  | zero => simp [EisensteinInt.eisensteinNorm_one]
  | succ k ih => rw [pow_succ, norm_mul_complete, ih, pow_succ]

private lemma eisensteinNorm_pos_of_ne_zero {η : EisensteinInt} (hη : η ≠ 0) :
    0 < EisensteinInt.eisensteinNorm η := by
  have hnn := EisensteinInt.eisensteinNorm_nonneg η
  have hne : EisensteinInt.eisensteinNorm η ≠ 0 :=
    mt (EisensteinInt.eisensteinNorm_eq_zero_iff η).mp hη
  omega

private lemma normSq_toComplex_sigma_prime_pow {π : EisensteinInt} (hπ : Prime π) (k : ℕ) :
    Complex.normSq
        (∑ i ∈ Finset.range (k + 1), (EisensteinInt.toComplex (primaryAssoc π)) ^ i) =
      (EisensteinInt.eisensteinNorm (sigma (π ^ k)) : ℝ) := by
  have hsum :
      (∑ i ∈ Finset.range (k + 1), (EisensteinInt.toComplex (primaryAssoc π)) ^ i) =
        EisensteinInt.toComplex (sigma (π ^ k)) := by
    rw [sigma_prime_pow hπ k, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow]
  rw [hsum, EisensteinInt.normSq_toComplex]

private lemma normSq_toComplex_primaryAssoc_pow (π : EisensteinInt) (m : ℕ) :
    Complex.normSq ((EisensteinInt.toComplex (primaryAssoc π)) ^ m) =
      (EisensteinInt.eisensteinNorm (π ^ m) : ℝ) := by
  rw [normSq_pow_eq, EisensteinInt.normSq_toComplex, eisensteinNorm_primaryAssoc,
    ← Int.cast_pow, ← eisensteinNorm_pow]

private lemma two_mul_toComplex_re (η : EisensteinInt) :
    2 * (EisensteinInt.toComplex η).re = ((2 * η.re - η.im : ℤ) : ℝ) := by
  rw [EisensteinInt.toComplex_re]
  push_cast
  ring

private lemma prime_primaryAssoc_inFirstSextant {π : EisensteinInt} (hπ : Prime π) :
    Prime (primaryAssoc π) ∧ InFirstSextant (primaryAssoc π) := by
  rw [primaryAssoc_prime hπ]
  exact ⟨prime_firstSextantAssoc hπ, inFirstSextant_firstSextantAssoc hπ.ne_zero⟩

/-- Cleared-denominator integer form of the prime-power norm inequality for `σ`. -/
theorem eisensteinNorm_sigma_prime_pow_gt {π : EisensteinInt} (hπ : Prime π) {k : ℕ}
    (hk : 1 ≤ k) :
    EisensteinInt.eisensteinNorm (π ^ (k - 1)) *
        (EisensteinInt.eisensteinNorm π + 2 * (primaryAssoc π).re - (primaryAssoc π).im - 1) <
      EisensteinInt.eisensteinNorm (sigma (π ^ k)) := by
  obtain ⟨hp_prim, hp_first⟩ := prime_primaryAssoc_inFirstSextant hπ
  have hx32 := three_halves_le_toComplex_re_of_prime hp_prim hp_first
  have hmain := (lemma_main_inequality hk (by linarith : (5 / 4 : ℝ) ≤
    (EisensteinInt.toComplex (primaryAssoc π)).re)).1
  rw [normSq_toComplex_sigma_prime_pow hπ k, normSq_toComplex_primaryAssoc_pow π (k - 1),
    EisensteinInt.normSq_toComplex, eisensteinNorm_primaryAssoc,
    two_mul_toComplex_re (primaryAssoc π)] at hmain
  have hfactor :
      ((EisensteinInt.eisensteinNorm (π ^ (k - 1)) *
          (EisensteinInt.eisensteinNorm π +
            2 * (primaryAssoc π).re - (primaryAssoc π).im - 1) : ℤ) : ℝ) =
        (EisensteinInt.eisensteinNorm (π ^ (k - 1)) : ℝ) *
          ((EisensteinInt.eisensteinNorm π : ℝ) +
            ((2 * (primaryAssoc π).re - (primaryAssoc π).im : ℤ) : ℝ) - 1) := by
    push_cast
    ring
  rw [← hfactor] at hmain
  exact Int.cast_lt.mp hmain

/-- Cleared-denominator integer form of the conditional prime-power norm inequality for `σ` when
`Im(π^*) ≤ Re(π^*) - 1`, with equality if and only if `k = 1`. -/
theorem eisensteinNorm_sigma_prime_pow_ge_of_im_le {π : EisensteinInt} (hπ : Prime π) {k : ℕ}
    (hk : 1 ≤ k)
    (him : (EisensteinInt.toComplex (primaryAssoc π)).im ≤
      (EisensteinInt.toComplex (primaryAssoc π)).re - 1) :
    EisensteinInt.eisensteinNorm (π ^ (k - 1)) *
        (EisensteinInt.eisensteinNorm π + 2 * (primaryAssoc π).re - (primaryAssoc π).im + 1) ≤
      EisensteinInt.eisensteinNorm (sigma (π ^ k)) ∧
    (EisensteinInt.eisensteinNorm (sigma (π ^ k)) =
      EisensteinInt.eisensteinNorm (π ^ (k - 1)) *
        (EisensteinInt.eisensteinNorm π + 2 * (primaryAssoc π).re - (primaryAssoc π).im + 1) ↔
      k = 1) := by
  obtain ⟨hp_prim, hp_first⟩ := prime_primaryAssoc_inFirstSextant hπ
  have hx32 := three_halves_le_toComplex_re_of_prime hp_prim hp_first
  have hc := (inFirstSextant_iff_coords (primaryAssoc π)).mp hp_first
  have him_nn : 0 ≤ (EisensteinInt.toComplex (primaryAssoc π)).im := by
    rw [EisensteinInt.toComplex_im]
    have : (0 : ℝ) ≤ (primaryAssoc π).im := by exact_mod_cast hc.1
    positivity
  have habs : |(EisensteinInt.toComplex (primaryAssoc π)).im| ≤
      (EisensteinInt.toComplex (primaryAssoc π)).re - 1 := by
    rwa [abs_of_nonneg him_nn]
  have hmain := (lemma_main_inequality hk (by linarith : (5 / 4 : ℝ) ≤
    (EisensteinInt.toComplex (primaryAssoc π)).re)).2 habs
  rw [normSq_toComplex_sigma_prime_pow hπ k, normSq_toComplex_primaryAssoc_pow π (k - 1),
    EisensteinInt.normSq_toComplex, eisensteinNorm_primaryAssoc,
    two_mul_toComplex_re (primaryAssoc π)] at hmain
  have hfactor :
      ((EisensteinInt.eisensteinNorm (π ^ (k - 1)) *
          (EisensteinInt.eisensteinNorm π +
            2 * (primaryAssoc π).re - (primaryAssoc π).im + 1) : ℤ) : ℝ) =
        (EisensteinInt.eisensteinNorm (π ^ (k - 1)) : ℝ) *
          ((EisensteinInt.eisensteinNorm π : ℝ) +
            ((2 * (primaryAssoc π).re - (primaryAssoc π).im : ℤ) : ℝ) + 1) := by
    push_cast
    ring
  rw [← hfactor] at hmain
  exact ⟨Int.cast_le.mp hmain.1, (Int.cast_inj (α := ℝ)).symm.trans hmain.2⟩

/-- Corollary 3.3: ratio lower bounds on $N(\sigma(\pi^k)) / N(\pi^k)$ for any Eisenstein prime
$\pi$ and `1 ≤ k`. -/
theorem corollary_to_main_inequality {π : EisensteinInt} (hπ : Prime π) {k : ℕ} (hk : 1 ≤ k) :
    let x := (EisensteinInt.toComplex (primaryAssoc π)).re
    let y := (EisensteinInt.toComplex (primaryAssoc π)).im
    (EisensteinInt.eisensteinNorm (sigma (π ^ k)) : ℝ) /
        (EisensteinInt.eisensteinNorm (π ^ k) : ℝ) >
      ((EisensteinInt.eisensteinNorm π : ℝ) + 2 * x - 1) /
        (EisensteinInt.eisensteinNorm π : ℝ) ∧
    (y ≤ x - 1 →
      (EisensteinInt.eisensteinNorm (sigma (π ^ k)) : ℝ) /
          (EisensteinInt.eisensteinNorm (π ^ k) : ℝ) ≥
        ((EisensteinInt.eisensteinNorm π : ℝ) + 2 * x + 1) /
          (EisensteinInt.eisensteinNorm π : ℝ) ∧
      ((EisensteinInt.eisensteinNorm (sigma (π ^ k)) : ℝ) /
          (EisensteinInt.eisensteinNorm (π ^ k) : ℝ) =
        ((EisensteinInt.eisensteinNorm π : ℝ) + 2 * x + 1) /
          (EisensteinInt.eisensteinNorm π : ℝ) ↔ k = 1)) := by
  dsimp only
  have hπ_pos : (0 : ℝ) < EisensteinInt.eisensteinNorm π := by
    exact_mod_cast eisensteinNorm_pos_of_ne_zero hπ.ne_zero
  have hπk_pos : (0 : ℝ) < EisensteinInt.eisensteinNorm (π ^ k) := by
    exact_mod_cast eisensteinNorm_pos_of_ne_zero (pow_ne_zero k hπ.ne_zero)
  have hpow_split :
      (EisensteinInt.eisensteinNorm (π ^ k) : ℝ) =
        (EisensteinInt.eisensteinNorm (π ^ (k - 1)) : ℝ) *
          (EisensteinInt.eisensteinNorm π : ℝ) := by
    have hmul : π ^ k = π ^ (k - 1) * π := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hmul, norm_mul_complete, Int.cast_mul]
  have h2x : 2 * (EisensteinInt.toComplex (primaryAssoc π)).re =
      ((2 * (primaryAssoc π).re - (primaryAssoc π).im : ℤ) : ℝ) :=
    two_mul_toComplex_re (primaryAssoc π)
  refine ⟨?_, ?_⟩
  · have hgt :
        (EisensteinInt.eisensteinNorm (π ^ (k - 1)) : ℝ) *
          ((EisensteinInt.eisensteinNorm π : ℝ) +
            2 * (EisensteinInt.toComplex (primaryAssoc π)).re - 1) <
          (EisensteinInt.eisensteinNorm (sigma (π ^ k)) : ℝ) := by
      have hgt_int :
          ((EisensteinInt.eisensteinNorm (π ^ (k - 1)) *
              (EisensteinInt.eisensteinNorm π +
                2 * (primaryAssoc π).re - (primaryAssoc π).im - 1) : ℤ) : ℝ) <
            (EisensteinInt.eisensteinNorm (sigma (π ^ k)) : ℝ) := by
        exact_mod_cast eisensteinNorm_sigma_prime_pow_gt hπ hk
      have hfac :
          (EisensteinInt.eisensteinNorm (π ^ (k - 1)) : ℝ) *
            ((EisensteinInt.eisensteinNorm π : ℝ) +
              2 * (EisensteinInt.toComplex (primaryAssoc π)).re - 1) =
            ((EisensteinInt.eisensteinNorm (π ^ (k - 1)) *
              (EisensteinInt.eisensteinNorm π +
                2 * (primaryAssoc π).re - (primaryAssoc π).im - 1) : ℤ) : ℝ) := by
        rw [h2x]
        push_cast
        ring
      rwa [hfac]
    rw [gt_iff_lt, div_lt_div_iff₀ hπ_pos hπk_pos, hpow_split]
    nlinarith
  · intro him
    obtain ⟨hle_int, heq_iff_int⟩ := eisensteinNorm_sigma_prime_pow_ge_of_im_le hπ hk him
    have hle :
        (EisensteinInt.eisensteinNorm (π ^ (k - 1)) : ℝ) *
          ((EisensteinInt.eisensteinNorm π : ℝ) +
            2 * (EisensteinInt.toComplex (primaryAssoc π)).re + 1) ≤
          (EisensteinInt.eisensteinNorm (sigma (π ^ k)) : ℝ) := by
      have hle_real :
          ((EisensteinInt.eisensteinNorm (π ^ (k - 1)) *
              (EisensteinInt.eisensteinNorm π +
                2 * (primaryAssoc π).re - (primaryAssoc π).im + 1) : ℤ) : ℝ) ≤
            (EisensteinInt.eisensteinNorm (sigma (π ^ k)) : ℝ) := by
        exact_mod_cast hle_int
      have hfac :
          (EisensteinInt.eisensteinNorm (π ^ (k - 1)) : ℝ) *
            ((EisensteinInt.eisensteinNorm π : ℝ) +
              2 * (EisensteinInt.toComplex (primaryAssoc π)).re + 1) =
            ((EisensteinInt.eisensteinNorm (π ^ (k - 1)) *
              (EisensteinInt.eisensteinNorm π +
                2 * (primaryAssoc π).re - (primaryAssoc π).im + 1) : ℤ) : ℝ) := by
        rw [h2x]
        push_cast
        ring
      rwa [hfac]
    refine ⟨?_, ?_⟩
    · rw [ge_iff_le, div_le_div_iff₀ hπ_pos hπk_pos, hpow_split]
      nlinarith
    · rw [div_eq_div_iff hπk_pos.ne' hπ_pos.ne', hpow_split]
      have hfactor :
          ((EisensteinInt.eisensteinNorm π : ℝ) +
              2 * (EisensteinInt.toComplex (primaryAssoc π)).re + 1) *
            ((EisensteinInt.eisensteinNorm (π ^ (k - 1)) : ℝ) *
              (EisensteinInt.eisensteinNorm π : ℝ)) =
            ((EisensteinInt.eisensteinNorm (π ^ (k - 1)) *
              (EisensteinInt.eisensteinNorm π +
                2 * (primaryAssoc π).re - (primaryAssoc π).im + 1) : ℤ) : ℝ) *
              (EisensteinInt.eisensteinNorm π : ℝ) := by
        rw [h2x]
        push_cast
        ring
      rw [hfactor, mul_eq_mul_right_iff, or_iff_left hπ_pos.ne', Int.cast_inj]
      exact heq_iff_int

/-- For any nonzero `η : EisensteinInt`, `N(η) ≤ N(σ(η))`, with equality if and only if `η` is
a unit. -/
theorem eisensteinNorm_le_eisensteinNorm_sigma {η : EisensteinInt} (hη : η ≠ 0) :
    EisensteinInt.eisensteinNorm η ≤ EisensteinInt.eisensteinNorm (sigma η) ∧
      (EisensteinInt.eisensteinNorm (sigma η) = EisensteinInt.eisensteinNorm η ↔ IsUnit η) := by
  suffices h : ∀ (n : ℕ) (η : EisensteinInt), η ≠ 0 →
      (EisensteinInt.eisensteinNorm η).natAbs = n →
      EisensteinInt.eisensteinNorm η ≤ EisensteinInt.eisensteinNorm (sigma η) ∧
        (¬ IsUnit η →
          EisensteinInt.eisensteinNorm η < EisensteinInt.eisensteinNorm (sigma η)) by
    obtain ⟨hle, hlt⟩ := h _ η hη rfl
    refine ⟨hle, ⟨fun heq ↦ ?_, fun hu ↦ ?_⟩⟩
    · by_contra hnu
      exact absurd heq (hlt hnu).ne'
    · rw [sigma_unit hu, EisensteinInt.eisensteinNorm_one,
        (isUnit_iff_norm_eq_one η).mp hu]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro η hη hn
    by_cases hu : IsUnit η
    · rw [sigma_unit hu, EisensteinInt.eisensteinNorm_one, (isUnit_iff_norm_eq_one η).mp hu]
      exact ⟨le_rfl, fun hnu ↦ absurd hu hnu⟩
    · obtain ⟨π, hπ, _, hdvd⟩ := exists_prime_factor_of_nonunit hη hu
      obtain ⟨a, ν, ha, _, hcop, rfl⟩ := exists_pow_mul_not_dvd_of_dvd hπ hη hdvd
      have hπa0 : π ^ a ≠ 0 := pow_ne_zero a hπ.ne_zero
      have hν0 : ν ≠ 0 := right_ne_zero_of_mul hη
      have hπ_norm1 : 1 < (EisensteinInt.eisensteinNorm π).natAbs := by
        have hne1 : EisensteinInt.eisensteinNorm π ≠ 1 :=
          mt (isUnit_iff_norm_eq_one π).mpr hπ.not_isUnit
        have hpos := eisensteinNorm_pos_of_ne_zero hπ.ne_zero
        omega
      have hπa_norm1 : 1 < (EisensteinInt.eisensteinNorm (π ^ a)).natAbs := by
        rw [eisensteinNorm_pow, Int.natAbs_pow]
        exact one_lt_pow₀ hπ_norm1 (by omega)
      have hν_pos_nat : 0 < (EisensteinInt.eisensteinNorm ν).natAbs := by
        have hpos := eisensteinNorm_pos_of_ne_zero hν0
        omega
      have hlt_n : (EisensteinInt.eisensteinNorm ν).natAbs < n := by
        rw [← hn, norm_mul_complete, Int.natAbs_mul]
        exact lt_mul_of_one_lt_left hν_pos_nat hπa_norm1
      have hν_le := (ih _ hlt_n ν hν0 rfl).1
      have hν_pos : 0 < EisensteinInt.eisensteinNorm ν := eisensteinNorm_pos_of_ne_zero hν0
      have hπa_pos : 0 < EisensteinInt.eisensteinNorm (π ^ a) :=
        eisensteinNorm_pos_of_ne_zero hπa0
      obtain ⟨hp_prim, hp_first⟩ := prime_primaryAssoc_inFirstSextant hπ
      have hc_π := (inFirstSextant_iff_coords (primaryAssoc π)).mp hp_first
      have hre2_π := two_le_re_of_prime_inFirstSextant hp_prim hp_first
      have hx_int : 3 ≤ 2 * (primaryAssoc π).re - (primaryAssoc π).im := by omega
      have hπ_gt :
          EisensteinInt.eisensteinNorm π <
            EisensteinInt.eisensteinNorm π + 2 * (primaryAssoc π).re -
              (primaryAssoc π).im - 1 := by omega
      have hπ_am1_pos : 0 < EisensteinInt.eisensteinNorm (π ^ (a - 1)) :=
        eisensteinNorm_pos_of_ne_zero (pow_ne_zero (a - 1) hπ.ne_zero)
      have hπa_lt :
          EisensteinInt.eisensteinNorm (π ^ a) <
            EisensteinInt.eisensteinNorm (sigma (π ^ a)) := by
        have hsplit : π ^ a = π ^ (a - 1) * π := by rw [← pow_succ, Nat.sub_add_cancel ha]
        calc EisensteinInt.eisensteinNorm (π ^ a)
          _ = EisensteinInt.eisensteinNorm (π ^ (a - 1)) * EisensteinInt.eisensteinNorm π := by
            rw [hsplit, norm_mul_complete]
          _ < EisensteinInt.eisensteinNorm (π ^ (a - 1)) *
              (EisensteinInt.eisensteinNorm π + 2 * (primaryAssoc π).re -
                (primaryAssoc π).im - 1) := by nlinarith
          _ < EisensteinInt.eisensteinNorm (sigma (π ^ a)) :=
            eisensteinNorm_sigma_prime_pow_gt hπ ha
      have hstrict :
          EisensteinInt.eisensteinNorm (π ^ a * ν) <
            EisensteinInt.eisensteinNorm (sigma (π ^ a * ν)) := by
        rw [sigma_mul_of_coprime hcop, norm_mul_complete, norm_mul_complete]
        nlinarith
      exact ⟨hstrict.le, fun _ ↦ hstrict⟩

/-- For any nonzero `η : EisensteinInt`, `sigma η ≠ 0`. -/
theorem sigma_ne_zero_of_ne_zero {η : EisensteinInt} (hη : η ≠ 0) : sigma η ≠ 0 := by
  have hle := (eisensteinNorm_le_eisensteinNorm_sigma hη).1
  have hpos := eisensteinNorm_pos_of_ne_zero hη
  intro h0
  rw [h0, EisensteinInt.eisensteinNorm_zero] at hle
  omega

/-- Corollary 3.4 (Eq. (3.12)): for any nonzero `η : EisensteinInt`, `1 ≤ N(σ(η)) / N(η)` with
equality if and only if `η` is a unit. -/
theorem eisensteinNorm_div_ge_one {η : EisensteinInt} (hη : η ≠ 0) :
    1 ≤ (EisensteinInt.eisensteinNorm (sigma η) : ℝ) / (EisensteinInt.eisensteinNorm η : ℝ) ∧
      ((EisensteinInt.eisensteinNorm (sigma η) : ℝ) /
        (EisensteinInt.eisensteinNorm η : ℝ) = 1 ↔ IsUnit η) := by
  have hpos : (0 : ℝ) < EisensteinInt.eisensteinNorm η := by
    exact_mod_cast eisensteinNorm_pos_of_ne_zero hη
  obtain ⟨hle, heq_iff⟩ := eisensteinNorm_le_eisensteinNorm_sigma hη
  have hle_r :
      (EisensteinInt.eisensteinNorm η : ℝ) ≤ (EisensteinInt.eisensteinNorm (sigma η) : ℝ) := by
    exact_mod_cast hle
  refine ⟨(one_le_div hpos).mpr hle_r, ?_⟩
  rw [div_eq_one_iff_eq hpos.ne', Int.cast_inj]
  exact heq_iff

end Papers.arxiv_1608_00157
