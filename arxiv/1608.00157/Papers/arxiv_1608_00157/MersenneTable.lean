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
public import PaperLib.NumberTheory.ExplicitPrimeBounds.Pocklington

/-!
# $\tau$-Mersenne Table and Euclid Analogue for $\tau = \omega + 2$

Section 3 periodicity, Table 1 evaluations, norm bounds, sextant identities, Lemma 3.1 (analogue
of Euclid's lemma), and the $p = 11$ and $p = 193$ prime witnesses for $\tau = \omega + 2$ from
`Perfect.ltx` (`arXiv:1608.00157v1`).

## Main declarations

- `tauOmega`: the fixed first-sextant prime $\tau = \omega + 2$ (`tauOmega_pow_twelve`,
  `star_tauOmega_eq_mul`).
- `tauMersenne_tauOmega_eq_neg_omega_mul`, `tauMersenne_tauOmega_toComplex_mod_twelve`,
  `tauMersenneNorm_tauOmega_mod_twelve`: all 12 periodic rows of Table 1 (`M_k` in $\mathbb{C}$
  and $A_k = N(M_k)$ in $\mathbb{Z}$) for $k \ge 1$.
- `tauMersenneNorm_tauOmega_gt_three_pow`, `tauMersenneNorm_tauOmega_lt_three_pow`,
  `one_lt_tauMersenneNorm_tauOmega`: comparison of $A_k$ with $3^k = N(\tau^k)$ and $1$.
- `not_tauOmega_dvd_tauMersenne`, `isRelPrime_tauOmega_pow_tauMersenne` (and `star` versions):
  coprimality of $\tau^m$ with $M_k$ and $\overline{M_k}$.
- `tauMersenne_tauOmega_inSextant_five`, `star_tauMersenne_tauOmega_inSextant_one`: sextant and
  primary-associate identities for prime $M_p$ when $p \equiv \pm 1 \pmod{12}$.
- `euclid_analogue_tauNormPerfect`: Lemma 3.1 (analogue of Euclid's lemma).
- `prime_tauMersenne_tauOmega_eleven`, `isTauNormPerfect_tauOmega_eleven`: certified primality of
  $M_{11}$ ($N(M_{11}) = 176419$) via `Nat.PocklingtonCert` and the resulting
  $(\omega + 2)$-norm-perfect number $\tau^{10} \overline{M_{11}}$.
- `tauMersenneNorm_tauOmega_193`, `prime_tauMersenne_tauOmega_193`, `isTauPerfect_tauOmega_193`,
  `isTauNormPerfect_tauOmega_193`: norm evaluation $N(M_{193}) = 1 + 3^{193} - 3^{97}$, certified
  primality of $M_{193}$ via `Nat.PocklingtonCert`, and the resulting $(\omega + 2)$-perfect and
  $(\omega + 2)$-norm-perfect witness $\tau^{192} M_{193}$.

## Source correspondence

- `Perfect.ltx` (`arXiv:1608.00157v1`), Section 3 (Table 1, Lemma 3.1) plus the $p = 11$ and
  $p = 193$ positive witnesses from the Section 2 inline examples (with $\tau = \omega + 2$).

## Formalization notes

None in this module (see `Sigma.lean` for the $\tau = \omega + 3$ misprint in the Section 2 inline
examples).
-/

public section

namespace Papers.arxiv_1608_00157

open PaperLib
open scoped EisensteinInt

/-! ### Basic Arithmetic of $\tau = \omega + 2$ -/

/-- The fixed Eisenstein prime $\tau = \omega + 2$ studied in Section 3 (`Perfect.ltx`). -/
def tauOmega : EisensteinInt := QuadraticAlgebra.omega + 2

/-- Definitional unfolding of `tauOmega`. -/
theorem tauOmega_def : tauOmega = QuadraticAlgebra.omega + 2 := by
  unfold tauOmega; rfl

/-- Coordinate representation of `tauOmega`. -/
theorem tauOmega_mk : tauOmega = ⟨2, 1⟩ := by
  rw [tauOmega_def]
  ext <;> decide

/-- Real coordinate of `tauOmega`. -/
@[simp, grind =] theorem tauOmega_re : tauOmega.re = 2 := by
  rw [tauOmega_mk]

/-- Imaginary coordinate of `tauOmega`. -/
@[simp, grind =] theorem tauOmega_im : tauOmega.im = 1 := by
  rw [tauOmega_mk]

/-- `tauOmega` is nonzero. -/
theorem tauOmega_ne_zero : tauOmega ≠ 0 := by
  rw [tauOmega_mk]
  decide

/-- The Eisenstein norm of $\tau = \omega + 2$ is $3$. -/
@[simp] theorem eisensteinNorm_tauOmega :
    EisensteinInt.eisensteinNorm tauOmega = 3 := by
  rw [EisensteinInt.eisensteinNorm_def, tauOmega_re, tauOmega_im]
  norm_num

/-- Norm of any power `z ^ k` in `EisensteinInt`. -/
theorem eisensteinNorm_pow (z : EisensteinInt) (k : ℕ) :
    EisensteinInt.eisensteinNorm (z ^ k) = EisensteinInt.eisensteinNorm z ^ k := by
  induction k with
  | zero => simp [EisensteinInt.eisensteinNorm_one]
  | succ k ih => rw [pow_succ, norm_mul_complete, ih, pow_succ]

/-- The Eisenstein norm of $\tau^k$ is $3^k$. -/
@[simp] theorem eisensteinNorm_tauOmega_pow (k : ℕ) :
    EisensteinInt.eisensteinNorm (tauOmega ^ k) = 3 ^ k := by
  rw [eisensteinNorm_pow, eisensteinNorm_tauOmega]

/-- $\tau = \omega + 2$ is prime in `EisensteinInt`. -/
theorem prime_tauOmega : Prime tauOmega :=
  prime_of_norm_natPrime Nat.prime_three eisensteinNorm_tauOmega

/-- $\tau = \omega + 2$ lies in the first sextant. -/
theorem inFirstSextant_tauOmega : InFirstSextant tauOmega := by
  rw [inFirstSextant_iff_coords, tauOmega_re, tauOmega_im]
  omega

/-- $\tau - 1 = 1 + \omega$. -/
theorem tauOmega_sub_one : tauOmega - 1 = 1 + QuadraticAlgebra.omega := by
  rw [tauOmega_mk]
  ext <;> decide

/-- $(\tau - 1)(-\omega) = 1$. -/
theorem tauOmega_sub_one_mul_neg_omega :
    (tauOmega - 1) * (-QuadraticAlgebra.omega) = 1 := by
  rw [tauOmega_mk]
  ext <;> decide

/-- $(-\omega)(\tau - 1) = 1$. -/
theorem neg_omega_mul_tauOmega_sub_one :
    (-QuadraticAlgebra.omega) * (tauOmega - 1) = 1 := by
  rw [mul_comm, tauOmega_sub_one_mul_neg_omega]

/-- $\tau - 1$ is a unit in `EisensteinInt`. -/
theorem isUnit_tauOmega_sub_one : IsUnit (tauOmega - 1) :=
  ⟨⟨tauOmega - 1, -QuadraticAlgebra.omega, tauOmega_sub_one_mul_neg_omega,
    neg_omega_mul_tauOmega_sub_one⟩, rfl⟩

/-- Periodicity identity $\tau^{12} = 3^6$ in `EisensteinInt`. -/
theorem tauOmega_pow_twelve : tauOmega ^ 12 = (3 ^ 6 : EisensteinInt) := by
  rw [tauOmega_mk]
  ext <;> decide

/-- Conjugation relation $\overline{\tau} = -\omega \tau$. -/
theorem star_tauOmega_eq_mul : star tauOmega = -QuadraticAlgebra.omega * tauOmega := by
  rw [tauOmega_mk]
  ext <;> decide

/-- $\overline{\tau} - 1 = -\omega$. -/
theorem star_tauOmega_sub_one :
    star tauOmega - 1 = -(QuadraticAlgebra.omega : EisensteinInt) := by
  rw [tauOmega_mk]
  ext <;> decide

/-- Periodicity identity $\overline{\tau}^{12} = 3^6$ in `EisensteinInt`. -/
theorem star_tauOmega_pow_twelve : (star tauOmega) ^ 12 = (3 ^ 6 : EisensteinInt) := by
  rw [tauOmega_mk]
  ext <;> decide

/-! ### Periodicity Modulo 12 and Table 1 -/

/-- Explicit formula $M_k = -\omega(\tau^k - 1)$ for $k \ge 1$. -/
theorem tauMersenne_tauOmega_eq_neg_omega_mul {k : ℕ} (hk : 1 ≤ k) :
    tauMersenne tauOmega k = -QuadraticAlgebra.omega * (tauOmega ^ k - 1) := by
  have hmul := tauMersenne_mul_sub_one prime_tauOmega inFirstSextant_tauOmega hk
  have h := congrArg (· * (-QuadraticAlgebra.omega)) hmul
  rw [mul_assoc, tauOmega_sub_one_mul_neg_omega, mul_one, mul_comm] at h
  exact h

private lemma tauOmega_pow_mod_twelve (k : ℕ) :
    tauOmega ^ k =
      (((3 : ℤ) ^ (6 * (k / 12)) : ℤ) : EisensteinInt) * tauOmega ^ (k % 12) := by
  conv_lhs => rw [← Nat.div_add_mod k 12]
  rw [pow_add, pow_mul, tauOmega_pow_twelve]
  have hpow : (3 ^ 6 : EisensteinInt) ^ (k / 12) =
      (((3 : ℤ) ^ (6 * (k / 12)) : ℤ) : EisensteinInt) := by
    rw [Int.cast_pow, Int.cast_ofNat, ← pow_mul, mul_comm 6 (k / 12)]
  rw [hpow]

private lemma star_tauOmega_pow_mod_twelve (k : ℕ) :
    (star tauOmega) ^ k =
      (((3 : ℤ) ^ (6 * (k / 12)) : ℤ) : EisensteinInt) * (star tauOmega) ^ (k % 12) := by
  conv_lhs => rw [← Nat.div_add_mod k 12]
  rw [pow_add, pow_mul, star_tauOmega_pow_twelve]
  have hpow : (3 ^ 6 : EisensteinInt) ^ (k / 12) =
      (((3 : ℤ) ^ (6 * (k / 12)) : ℤ) : EisensteinInt) := by
    rw [Int.cast_pow, Int.cast_ofNat, ← pow_mul, mul_comm 6 (k / 12)]
  rw [hpow]

private lemma neg_omega_mul_tauOmega_pow_cases :
    (-QuadraticAlgebra.omega * tauOmega ^ 0 = ⟨0, -1⟩) ∧
    (-QuadraticAlgebra.omega * tauOmega ^ 1 = ⟨1, -1⟩) ∧
    (-QuadraticAlgebra.omega * tauOmega ^ 2 = ⟨3, 0⟩) ∧
    (-QuadraticAlgebra.omega * tauOmega ^ 3 = ⟨6, 3⟩) ∧
    (-QuadraticAlgebra.omega * tauOmega ^ 4 = ⟨9, 9⟩) ∧
    (-QuadraticAlgebra.omega * tauOmega ^ 5 = ⟨9, 18⟩) ∧
    (-QuadraticAlgebra.omega * tauOmega ^ 6 = ⟨0, 27⟩) ∧
    (-QuadraticAlgebra.omega * tauOmega ^ 7 = ⟨-27, 27⟩) ∧
    (-QuadraticAlgebra.omega * tauOmega ^ 8 = ⟨-81, 0⟩) ∧
    (-QuadraticAlgebra.omega * tauOmega ^ 9 = ⟨-162, -81⟩) ∧
    (-QuadraticAlgebra.omega * tauOmega ^ 10 = ⟨-243, -243⟩) ∧
    (-QuadraticAlgebra.omega * tauOmega ^ 11 = ⟨-243, -486⟩) := by
  rw [tauOmega_mk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> decide

private lemma intCast_mul_mk (c a b : ℤ) :
    (c : EisensteinInt) * ⟨a, b⟩ = ⟨c * a, c * b⟩ := by
  ext <;> simp

private lemma mk_sub_one (a b : ℤ) :
    (⟨a, b⟩ : EisensteinInt) - 1 = ⟨a - 1, b⟩ := by
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private lemma intCast_mul_mk_add_omega (c a b : ℤ) :
    (c : EisensteinInt) * ⟨a, b⟩ + QuadraticAlgebra.omega = ⟨c * a, c * b + 1⟩ := by
  ext <;> simp

private lemma tauMersenne_tauOmega_coords {k : ℕ} (hk : 1 ≤ k) :
    let c : ℤ := (3 : ℤ) ^ (6 * (k / 12))
    (k % 12 = 0 → tauMersenne tauOmega k = ⟨0, -c + 1⟩) ∧
    (k % 12 = 1 → tauMersenne tauOmega k = ⟨c, -c + 1⟩) ∧
    (k % 12 = 2 → tauMersenne tauOmega k = ⟨3 * c, 1⟩) ∧
    (k % 12 = 3 → tauMersenne tauOmega k = ⟨6 * c, 3 * c + 1⟩) ∧
    (k % 12 = 4 → tauMersenne tauOmega k = ⟨9 * c, 9 * c + 1⟩) ∧
    (k % 12 = 5 → tauMersenne tauOmega k = ⟨9 * c, 18 * c + 1⟩) ∧
    (k % 12 = 6 → tauMersenne tauOmega k = ⟨0, 27 * c + 1⟩) ∧
    (k % 12 = 7 → tauMersenne tauOmega k = ⟨-27 * c, 27 * c + 1⟩) ∧
    (k % 12 = 8 → tauMersenne tauOmega k = ⟨-81 * c, 1⟩) ∧
    (k % 12 = 9 → tauMersenne tauOmega k = ⟨-162 * c, -81 * c + 1⟩) ∧
    (k % 12 = 10 → tauMersenne tauOmega k = ⟨-243 * c, -243 * c + 1⟩) ∧
    (k % 12 = 11 → tauMersenne tauOmega k = ⟨-243 * c, -486 * c + 1⟩) := by
  intro c
  have hbase : tauMersenne tauOmega k =
      (c : EisensteinInt) * (-QuadraticAlgebra.omega * tauOmega ^ (k % 12)) +
        QuadraticAlgebra.omega := by
    rw [tauMersenne_tauOmega_eq_neg_omega_mul hk, tauOmega_pow_mod_twelve k]
    dsimp only [c]
    ring
  rcases neg_omega_mul_tauOmega_pow_cases with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_,
    fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩ <;>
  · rw [hbase, hm]
    first | rw [h0] | rw [h1] | rw [h2] | rw [h3] | rw [h4] | rw [h5] |
          rw [h6] | rw [h7] | rw [h8] | rw [h9] | rw [h10] | rw [h11]
    rw [intCast_mul_mk_add_omega]
    ext <;> ring

/-- Table 1 (Section 3, `Perfect.ltx`): complex coordinate formulas for
`EisensteinInt.toComplex (tauMersenne tauOmega k)` across all 12 residue classes modulo 12 for
$k \ge 1$. -/
theorem tauMersenne_tauOmega_toComplex_mod_twelve {k : ℕ} (hk : 1 ≤ k) :
    (k % 12 = 0 → EisensteinInt.toComplex (tauMersenne tauOmega k) =
      (1 / 2 : ℂ) * ((-1 + (3 : ℝ) ^ (k / 2) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * Complex.I *
          ((Real.sqrt 3 - Real.sqrt 3 * (3 : ℝ) ^ (k / 2) : ℝ) : ℂ)) ∧
    (k % 12 = 1 → EisensteinInt.toComplex (tauMersenne tauOmega k) =
      (1 / 2 : ℂ) * ((-1 + (3 : ℝ) ^ ((1 + k) / 2) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * Complex.I *
          ((Real.sqrt 3 - Real.sqrt 3 * (3 : ℝ) ^ (k / 2) : ℝ) : ℂ)) ∧
    (k % 12 = 2 → EisensteinInt.toComplex (tauMersenne tauOmega k) =
      (1 / 2 : ℂ) * ((-1 + 2 * (3 : ℝ) ^ (k / 2) : ℝ) : ℂ) +
        Complex.I * (Real.sqrt 3 : ℂ) / 2) ∧
    (k % 12 = 3 → EisensteinInt.toComplex (tauMersenne tauOmega k) =
      (1 / 2 : ℂ) * ((-1 + (3 : ℝ) ^ ((1 + k) / 2) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * Complex.I *
          ((Real.sqrt 3 + Real.sqrt 3 * (3 : ℝ) ^ (k / 2) : ℝ) : ℂ)) ∧
    (k % 12 = 4 → EisensteinInt.toComplex (tauMersenne tauOmega k) =
      (1 / 2 : ℂ) * ((-1 + (3 : ℝ) ^ (k / 2) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * Complex.I *
          ((Real.sqrt 3 + Real.sqrt 3 * (3 : ℝ) ^ (k / 2) : ℝ) : ℂ)) ∧
    (k % 12 = 5 → EisensteinInt.toComplex (tauMersenne tauOmega k) =
      -(1 / 2 : ℂ) +
        (1 / 2 : ℂ) * Complex.I *
          ((Real.sqrt 3 + 2 * Real.sqrt 3 * (3 : ℝ) ^ (k / 2) : ℝ) : ℂ)) ∧
    (k % 12 = 6 → EisensteinInt.toComplex (tauMersenne tauOmega k) =
      (1 / 2 : ℂ) * ((-1 - (3 : ℝ) ^ (k / 2) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * Complex.I *
          ((Real.sqrt 3 + Real.sqrt 3 * (3 : ℝ) ^ (k / 2) : ℝ) : ℂ)) ∧
    (k % 12 = 7 → EisensteinInt.toComplex (tauMersenne tauOmega k) =
      (1 / 2 : ℂ) * ((-1 - (3 : ℝ) ^ ((1 + k) / 2) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * Complex.I *
          ((Real.sqrt 3 + Real.sqrt 3 * (3 : ℝ) ^ (k / 2) : ℝ) : ℂ)) ∧
    (k % 12 = 8 → EisensteinInt.toComplex (tauMersenne tauOmega k) =
      (1 / 2 : ℂ) * ((-1 - 2 * (3 : ℝ) ^ (k / 2) : ℝ) : ℂ) +
        Complex.I * (Real.sqrt 3 : ℂ) / 2) ∧
    (k % 12 = 9 → EisensteinInt.toComplex (tauMersenne tauOmega k) =
      (1 / 2 : ℂ) * ((-1 - (3 : ℝ) ^ ((1 + k) / 2) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * Complex.I *
          ((Real.sqrt 3 - Real.sqrt 3 * (3 : ℝ) ^ (k / 2) : ℝ) : ℂ)) ∧
    (k % 12 = 10 → EisensteinInt.toComplex (tauMersenne tauOmega k) =
      (1 / 2 : ℂ) * ((-1 - (3 : ℝ) ^ (k / 2) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * Complex.I *
          ((Real.sqrt 3 - Real.sqrt 3 * (3 : ℝ) ^ (k / 2) : ℝ) : ℂ)) ∧
    (k % 12 = 11 → EisensteinInt.toComplex (tauMersenne tauOmega k) =
      -(1 / 2 : ℂ) +
        (1 / 2 : ℂ) * Complex.I *
          ((Real.sqrt 3 - 2 * Real.sqrt 3 * (3 : ℝ) ^ (k / 2) : ℝ) : ℂ)) := by
  have hmk := tauMersenne_tauOmega_coords hk
  set q : ℕ := k / 12
  have hh : ∀ r : ℕ, k % 12 = r →
      (3 : ℝ) ^ (k / 2) = (3 : ℝ) ^ (r / 2) * (3 : ℝ) ^ (6 * q) := fun r hr ↦ by
    rw [show k / 2 = r / 2 + 6 * q by omega, pow_add]
  have hs : ∀ r : ℕ, k % 12 = r →
      (3 : ℝ) ^ ((1 + k) / 2) = (3 : ℝ) ^ ((1 + r) / 2) * (3 : ℝ) ^ (6 * q) := fun r hr ↦ by
    rw [show (1 + k) / 2 = (1 + r) / 2 + 6 * q by omega, pow_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm; rw [hmk.1 hm]; apply Complex.ext <;>
      (simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv, hh 0 hm]; ring)
  · intro hm; rw [hmk.2.1 hm]; apply Complex.ext <;>
      (simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv, hh 1 hm, hs 1 hm]; ring)
  · intro hm; rw [hmk.2.2.1 hm]; apply Complex.ext
    · simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv, hh 2 hm]; ring
    · simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv]
  · intro hm; rw [hmk.2.2.2.1 hm]; apply Complex.ext <;>
      (simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv, hh 3 hm, hs 3 hm]; ring)
  · intro hm; rw [hmk.2.2.2.2.1 hm]; apply Complex.ext <;>
      (simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv, hh 4 hm]; ring)
  · intro hm; rw [hmk.2.2.2.2.2.1 hm]; apply Complex.ext <;>
      (simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv, hh 5 hm]; ring)
  · intro hm; rw [hmk.2.2.2.2.2.2.1 hm]; apply Complex.ext <;>
      (simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv, hh 6 hm]; ring)
  · intro hm; rw [hmk.2.2.2.2.2.2.2.1 hm]; apply Complex.ext <;>
      (simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv, hh 7 hm, hs 7 hm]; ring)
  · intro hm; rw [hmk.2.2.2.2.2.2.2.2.1 hm]; apply Complex.ext
    · simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv, hh 8 hm]; ring
    · simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv]
  · intro hm; rw [hmk.2.2.2.2.2.2.2.2.2.1 hm]; apply Complex.ext <;>
      (simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv, hh 9 hm, hs 9 hm]; ring)
  · intro hm; rw [hmk.2.2.2.2.2.2.2.2.2.2.1 hm]; apply Complex.ext <;>
      (simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv, hh 10 hm]; ring)
  · intro hm; rw [hmk.2.2.2.2.2.2.2.2.2.2.2 hm]; apply Complex.ext <;>
      (simp [-EisensteinInt.toComplex_mk, -Complex.ofReal_pow, -Complex.ofReal_mul,
        -Complex.ofReal_add, -Complex.ofReal_sub, div_eq_mul_inv, hh 11 hm]; ring)

/-- Table 1 (Section 3, `Perfect.ltx`): exact norm column $A_k = N(M_k)$ across all 12 residue
classes modulo 12 for $k \ge 1$. -/
theorem tauMersenneNorm_tauOmega_mod_twelve {k : ℕ} (hk : 1 ≤ k) :
    (k % 12 = 0 → tauMersenneNorm tauOmega k = 1 - 2 * (3 : ℤ) ^ (k / 2) + (3 : ℤ) ^ k) ∧
    (k % 12 = 1 →
      tauMersenneNorm tauOmega k = 1 + (3 : ℤ) ^ k - (3 : ℤ) ^ ((1 + k) / 2)) ∧
    (k % 12 = 2 → tauMersenneNorm tauOmega k = 1 - (3 : ℤ) ^ (k / 2) + (3 : ℤ) ^ k) ∧
    (k % 12 = 3 → tauMersenneNorm tauOmega k = 1 + (3 : ℤ) ^ k) ∧
    (k % 12 = 4 → tauMersenneNorm tauOmega k = 1 + (3 : ℤ) ^ (k / 2) + (3 : ℤ) ^ k) ∧
    (k % 12 = 5 →
      tauMersenneNorm tauOmega k = 1 + (3 : ℤ) ^ k + (3 : ℤ) ^ ((1 + k) / 2)) ∧
    (k % 12 = 6 → tauMersenneNorm tauOmega k = 1 + 2 * (3 : ℤ) ^ (k / 2) + (3 : ℤ) ^ k) ∧
    (k % 12 = 7 →
      tauMersenneNorm tauOmega k = 1 + (3 : ℤ) ^ k + (3 : ℤ) ^ ((1 + k) / 2)) ∧
    (k % 12 = 8 → tauMersenneNorm tauOmega k = 1 + (3 : ℤ) ^ (k / 2) + (3 : ℤ) ^ k) ∧
    (k % 12 = 9 → tauMersenneNorm tauOmega k = 1 + (3 : ℤ) ^ k) ∧
    (k % 12 = 10 → tauMersenneNorm tauOmega k = 1 - (3 : ℤ) ^ (k / 2) + (3 : ℤ) ^ k) ∧
    (k % 12 = 11 →
      tauMersenneNorm tauOmega k = 1 + (3 : ℤ) ^ k - (3 : ℤ) ^ ((1 + k) / 2)) := by
  have hmk := tauMersenne_tauOmega_coords hk
  set q : ℕ := k / 12
  have hk_pow : ∀ r : ℕ, k % 12 = r →
      (3 : ℤ) ^ k = (3 : ℤ) ^ r * ((3 : ℤ) ^ (6 * q)) ^ 2 := fun r hr ↦ by
    rw [show k = r + 2 * (6 * q) by omega, pow_add, mul_comm 2 (6 * q), pow_mul]
  have hh : ∀ r : ℕ, k % 12 = r →
      (3 : ℤ) ^ (k / 2) = (3 : ℤ) ^ (r / 2) * (3 : ℤ) ^ (6 * q) := fun r hr ↦ by
    rw [show k / 2 = r / 2 + 6 * q by omega, pow_add]
  have hs : ∀ r : ℕ, k % 12 = r →
      (3 : ℤ) ^ ((1 + k) / 2) = (3 : ℤ) ^ ((1 + r) / 2) * (3 : ℤ) ^ (6 * q) := fun r hr ↦ by
    rw [show (1 + k) / 2 = (1 + r) / 2 + 6 * q by omega, pow_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm; rw [tauMersenneNorm_def, hmk.1 hm, EisensteinInt.eisensteinNorm_def,
      hk_pow 0 hm, hh 0 hm]; norm_num [q]; ring
  · intro hm; rw [tauMersenneNorm_def, hmk.2.1 hm, EisensteinInt.eisensteinNorm_def,
      hk_pow 1 hm, hs 1 hm]; norm_num [q]; ring
  · intro hm; rw [tauMersenneNorm_def, hmk.2.2.1 hm, EisensteinInt.eisensteinNorm_def,
      hk_pow 2 hm, hh 2 hm]; norm_num [q]; ring
  · intro hm; rw [tauMersenneNorm_def, hmk.2.2.2.1 hm, EisensteinInt.eisensteinNorm_def,
      hk_pow 3 hm]; norm_num [q]; ring
  · intro hm; rw [tauMersenneNorm_def, hmk.2.2.2.2.1 hm, EisensteinInt.eisensteinNorm_def,
      hk_pow 4 hm, hh 4 hm]; norm_num [q]; ring
  · intro hm; rw [tauMersenneNorm_def, hmk.2.2.2.2.2.1 hm, EisensteinInt.eisensteinNorm_def,
      hk_pow 5 hm, hs 5 hm]; norm_num [q]; ring
  · intro hm; rw [tauMersenneNorm_def, hmk.2.2.2.2.2.2.1 hm, EisensteinInt.eisensteinNorm_def,
      hk_pow 6 hm, hh 6 hm]; norm_num [q]; ring
  · intro hm; rw [tauMersenneNorm_def, hmk.2.2.2.2.2.2.2.1 hm, EisensteinInt.eisensteinNorm_def,
      hk_pow 7 hm, hs 7 hm]; norm_num [q]; ring
  · intro hm; rw [tauMersenneNorm_def, hmk.2.2.2.2.2.2.2.2.1 hm, EisensteinInt.eisensteinNorm_def,
      hk_pow 8 hm, hh 8 hm]; norm_num [q]; ring
  · intro hm; rw [tauMersenneNorm_def, hmk.2.2.2.2.2.2.2.2.2.1 hm,
      EisensteinInt.eisensteinNorm_def, hk_pow 9 hm]; norm_num [q]; ring
  · intro hm; rw [tauMersenneNorm_def, hmk.2.2.2.2.2.2.2.2.2.2.1 hm,
      EisensteinInt.eisensteinNorm_def, hk_pow 10 hm, hh 10 hm]; norm_num [q]; ring
  · intro hm; rw [tauMersenneNorm_def, hmk.2.2.2.2.2.2.2.2.2.2.2 hm,
      EisensteinInt.eisensteinNorm_def, hk_pow 11 hm, hs 11 hm]; norm_num [q]; ring

/-! ### Norm Bounds and Coprimality -/

/-- For $k \equiv 3, 4, 5, 6, 7, 8, 9 \pmod{12}$, $A_k > 3^k = N(\tau^k)$. -/
theorem tauMersenneNorm_tauOmega_gt_three_pow {k : ℕ} (hk : 1 ≤ k)
    (hmod : k % 12 ∈ ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ)) :
    (3 : ℤ) ^ k < tauMersenneNorm tauOmega k := by
  have htab := tauMersenneNorm_tauOmega_mod_twelve hk
  have hp1 : (0 : ℤ) < (3 : ℤ) ^ (k / 2) := by positivity
  have hp2 : (0 : ℤ) < (3 : ℤ) ^ ((1 + k) / 2) := by positivity
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmod
  rcases hmod with h | h | h | h | h | h | h
  · rw [htab.2.2.2.1 h]; omega
  · rw [htab.2.2.2.2.1 h]; omega
  · rw [htab.2.2.2.2.2.1 h]; omega
  · rw [htab.2.2.2.2.2.2.1 h]; omega
  · rw [htab.2.2.2.2.2.2.2.1 h]; omega
  · rw [htab.2.2.2.2.2.2.2.2.1 h]; omega
  · rw [htab.2.2.2.2.2.2.2.2.2.1 h]; omega

/-- For $k \ge 2$ and $k \equiv 0, 1, 2, 10, 11 \pmod{12}$, $A_k < 3^k = N(\tau^k)$. -/
theorem tauMersenneNorm_tauOmega_lt_three_pow {k : ℕ} (hk : 2 ≤ k)
    (hmod : k % 12 = 0 ∨ k % 12 = 1 ∨ k % 12 = 2 ∨ k % 12 = 10 ∨ k % 12 = 11) :
    tauMersenneNorm tauOmega k < (3 : ℤ) ^ k := by
  have hk1 : 1 ≤ k := by omega
  have htab := tauMersenneNorm_tauOmega_mod_twelve hk1
  have hhalf_pos : 1 ≤ k / 2 := by omega
  have hsucc_pos : 1 ≤ (1 + k) / 2 := by omega
  have h3_half : (3 : ℤ) ≤ (3 : ℤ) ^ (k / 2) := by
    calc (3 : ℤ) = (3 : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (3 : ℤ) ^ (k / 2) := pow_le_pow_right₀ (by norm_num) hhalf_pos
  have h3_succ : (3 : ℤ) ≤ (3 : ℤ) ^ ((1 + k) / 2) := by
    calc (3 : ℤ) = (3 : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (3 : ℤ) ^ ((1 + k) / 2) := pow_le_pow_right₀ (by norm_num) hsucc_pos
  rcases hmod with h | h | h | h | h
  · rw [htab.1 h]; omega
  · rw [htab.2.1 h]; omega
  · rw [htab.2.2.1 h]; omega
  · rw [htab.2.2.2.2.2.2.2.2.2.2.1 h]; omega
  · rw [htab.2.2.2.2.2.2.2.2.2.2.2 h]; omega

/-- For $k \ge 2$, $1 < A_k = N(M_k)$ (so $M_k$ is not a unit). -/
theorem one_lt_tauMersenneNorm_tauOmega {k : ℕ} (hk : 2 ≤ k) :
    1 < tauMersenneNorm tauOmega k := by
  have hk1 : 1 ≤ k := by omega
  have htab := tauMersenneNorm_tauOmega_mod_twelve hk1
  have hsucc_lt : (3 : ℤ) ^ ((1 + k) / 2) < (3 : ℤ) ^ k :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have h2_half_lt : 2 * (3 : ℤ) ^ (k / 2) < (3 : ℤ) ^ k := by
    have hle : (3 : ℤ) ^ (k / 2 + 1) ≤ (3 : ℤ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos : (0 : ℤ) < (3 : ℤ) ^ (k / 2) := by positivity
    rw [pow_succ'] at hle
    omega
  have hhalf_lt : (3 : ℤ) ^ (k / 2) < (3 : ℤ) ^ k := by
    have hpos : (0 : ℤ) < (3 : ℤ) ^ (k / 2) := by positivity
    omega
  have hpow_pos : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
  have hp_half : (0 : ℤ) < (3 : ℤ) ^ (k / 2) := by positivity
  have hp_succ : (0 : ℤ) < (3 : ℤ) ^ ((1 + k) / 2) := by positivity
  have hlt12 : k % 12 < 12 := Nat.mod_lt k (by decide)
  rcases (show k % 12 = 0 ∨ k % 12 = 1 ∨ k % 12 = 2 ∨ k % 12 = 3 ∨
      k % 12 = 4 ∨ k % 12 = 5 ∨ k % 12 = 6 ∨ k % 12 = 7 ∨
      k % 12 = 8 ∨ k % 12 = 9 ∨ k % 12 = 10 ∨ k % 12 = 11 by omega) with
    hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
  · rw [htab.1 hm]; omega
  · rw [htab.2.1 hm]; omega
  · rw [htab.2.2.1 hm]; omega
  · rw [htab.2.2.2.1 hm]; omega
  · rw [htab.2.2.2.2.1 hm]; omega
  · rw [htab.2.2.2.2.2.1 hm]; omega
  · rw [htab.2.2.2.2.2.2.1 hm]; omega
  · rw [htab.2.2.2.2.2.2.2.1 hm]; omega
  · rw [htab.2.2.2.2.2.2.2.2.1 hm]; omega
  · rw [htab.2.2.2.2.2.2.2.2.2.1 hm]; omega
  · rw [htab.2.2.2.2.2.2.2.2.2.2.1 hm]; omega
  · rw [htab.2.2.2.2.2.2.2.2.2.2.2 hm]; omega

/-- $\tau = \omega + 2$ never divides $M_k$. -/
theorem not_tauOmega_dvd_tauMersenne (k : ℕ) :
    ¬ tauOmega ∣ tauMersenne tauOmega k := by
  cases k with
  | zero =>
    rw [tauMersenne_zero]
    exact fun h ↦ prime_tauOmega.not_isUnit (isUnit_of_dvd_one h)
  | succ k =>
    intro hdvd
    have hmul : tauMersenne tauOmega (k + 1) * (tauOmega - 1) = tauOmega ^ (k + 1) - 1 :=
      tauMersenne_mul_sub_one prime_tauOmega inFirstSextant_tauOmega (Nat.succ_pos k)
    have hsub : tauOmega ∣ tauOmega ^ (k + 1) - 1 := hmul ▸ dvd_mul_of_dvd_left hdvd _
    have hpow : tauOmega ∣ tauOmega ^ (k + 1) := dvd_pow_self tauOmega (Nat.succ_ne_zero k)
    have h1 : tauOmega ∣ 1 := by
      have := dvd_sub hpow hsub
      simpa using this
    exact prime_tauOmega.not_isUnit (isUnit_of_dvd_one h1)

/-- $\tau = \omega + 2$ divides $\overline{z}$ if and only if $\tau$ divides $z$. -/
theorem tauOmega_dvd_star_iff (z : EisensteinInt) :
    tauOmega ∣ star z ↔ tauOmega ∣ z := by
  have aux : ∀ w : EisensteinInt, tauOmega ∣ star w → tauOmega ∣ w := by
    rintro w ⟨u, hu⟩
    have h := congrArg star hu
    rw [star_star, star_mul, star_tauOmega_eq_mul] at h
    exact ⟨-QuadraticAlgebra.omega * star u, by rw [h]; ring⟩
  exact ⟨aux z, fun h ↦ aux (star z) (by simpa using h)⟩

/-- $\tau = \omega + 2$ never divides $\overline{M_k}$. -/
theorem not_tauOmega_dvd_star_tauMersenne (k : ℕ) :
    ¬ tauOmega ∣ star (tauMersenne tauOmega k) :=
  mt (tauOmega_dvd_star_iff _).mp (not_tauOmega_dvd_tauMersenne k)

/-- For all $m, k \in \mathbb{N}$, $\tau^m$ and $M_k$ are relatively prime. -/
theorem isRelPrime_tauOmega_pow_tauMersenne (m k : ℕ) :
    IsRelPrime (tauOmega ^ m) (tauMersenne tauOmega k) :=
  isRelPrime_prime_pow_left prime_tauOmega (not_tauOmega_dvd_tauMersenne k) m

/-- For all $m, k \in \mathbb{N}$, $\tau^m$ and $\overline{M_k}$ are relatively prime. -/
theorem isRelPrime_tauOmega_pow_star_tauMersenne (m k : ℕ) :
    IsRelPrime (tauOmega ^ m) (star (tauMersenne tauOmega k)) :=
  isRelPrime_prime_pow_left prime_tauOmega (not_tauOmega_dvd_star_tauMersenne k) m

/-! ### Sextant Identities and Analogue of Euclid's Lemma -/

/-- Any index `p` with prime `tauMersenne tauOmega p` satisfies `2 ≤ p`. -/
theorem two_le_of_prime_tauMersenne {p : ℕ} (hp : Prime (tauMersenne tauOmega p)) : 2 ≤ p := by
  by_contra hlt
  have hp_le : p = 0 ∨ p = 1 := by omega
  rcases hp_le with rfl | rfl
  · rw [tauMersenne_zero] at hp; exact hp.not_isUnit isUnit_one
  · rw [tauMersenne_one] at hp; exact hp.not_isUnit isUnit_one

/-- For $p \equiv 1 \pmod{12}$ with $M_p$ prime, $M_p$ lies in the sixth sextant (`InSextant 5`)
and $M_p^* = \tau^p - 1$. -/
theorem tauMersenne_tauOmega_inSextant_five {p : ℕ} (hp : Prime (tauMersenne tauOmega p))
    (hmod : p % 12 = 1) :
    InSextant 5 (tauMersenne tauOmega p) ∧
      primaryAssoc (tauMersenne tauOmega p) = tauOmega ^ p - 1 := by
  have hp2 : 2 ≤ p := two_le_of_prime_tauMersenne hp
  have hq_pos : 1 ≤ p / 12 := by omega
  have hpow1 : tauOmega ^ p - 1 =
      ⟨2 * (3 : ℤ) ^ (6 * (p / 12)) - 1, (3 : ℤ) ^ (6 * (p / 12))⟩ := by
    rw [tauOmega_pow_mod_twelve p, hmod, pow_one, tauOmega_mk, intCast_mul_mk, mk_sub_one]
    ext <;> ring
  have h3_gt : 1 < (3 : ℤ) ^ (6 * (p / 12)) := by
    have h6 : 1 ≤ 6 * (p / 12) := by omega
    calc (1 : ℤ) < 3 := by norm_num
      _ = (3 : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (3 : ℤ) ^ (6 * (p / 12)) := pow_le_pow_right₀ (by norm_num) h6
  have hfirst : InFirstSextant (tauOmega ^ p - 1) := by
    rw [inFirstSextant_iff_coords, hpow1]
    dsimp only
    omega
  have hneg5 : (-QuadraticAlgebra.omega : EisensteinInt) ^ 5 = tauOmega - 1 := by
    rw [tauOmega_sub_one]
    ext <;> decide
  have hmul : (-QuadraticAlgebra.omega : EisensteinInt) ^ 5 * tauMersenne tauOmega p =
      tauOmega ^ p - 1 := by
    rw [hneg5, mul_comm]
    exact tauMersenne_mul_sub_one prime_tauOmega inFirstSextant_tauOmega (by omega)
  have hass : Associated (tauMersenne tauOmega p) (tauOmega ^ p - 1) :=
    ⟨isUnit_tauOmega_sub_one.unit, by rw [← hmul, hneg5, mul_comm]; rfl⟩
  refine ⟨?_, ?_⟩
  · rw [inSextant_iff_inFirstSextant_mul]
    change InFirstSextant ((-QuadraticAlgebra.omega : EisensteinInt) ^ 5 * tauMersenne tauOmega p)
    rw [hmul]
    exact hfirst
  · rw [primaryAssoc_prime hp]
    exact firstSextantAssoc_eq_of_associated hass hfirst

/-- For $p \equiv 11 \pmod{12}$ with $M_p$ prime, $\overline{M_p}$ lies in the second sextant
(`InSextant 1`) and $\overline{M_p}^* = \overline{\tau}^p - 1$. -/
theorem star_tauMersenne_tauOmega_inSextant_one {p : ℕ} (hp : Prime (tauMersenne tauOmega p))
    (hmod : p % 12 = 11) :
    InSextant 1 (star (tauMersenne tauOmega p)) ∧
      primaryAssoc (star (tauMersenne tauOmega p)) = (star tauOmega) ^ p - 1 := by
  have hst11 : (star tauOmega) ^ 11 = ⟨486, 243⟩ := by
    rw [tauOmega_mk]
    ext <;> decide
  have hpow11 : (star tauOmega) ^ p - 1 =
      ⟨486 * (3 : ℤ) ^ (6 * (p / 12)) - 1, 243 * (3 : ℤ) ^ (6 * (p / 12))⟩ := by
    rw [star_tauOmega_pow_mod_twelve p, hmod, hst11, intCast_mul_mk, mk_sub_one]
    ext <;> ring
  have hpos : 1 ≤ (3 : ℤ) ^ (6 * (p / 12)) := one_le_pow₀ (by norm_num)
  have hfirst : InFirstSextant ((star tauOmega) ^ p - 1) := by
    rw [inFirstSextant_iff_coords, hpow11]
    dsimp only
    omega
  have hmul : (-QuadraticAlgebra.omega : EisensteinInt) ^ 1 *
      star (tauMersenne tauOmega p) = (star tauOmega) ^ p - 1 := by
    have hbase := congrArg star
      (tauMersenne_mul_sub_one prime_tauOmega inFirstSextant_tauOmega (by omega : 1 ≤ p))
    simp only [star_mul, star_sub, star_one, star_pow] at hbase
    rw [star_tauOmega_sub_one, mul_comm] at hbase
    rw [pow_one, mul_comm, hbase]
  have hu_neg : IsUnit (-QuadraticAlgebra.omega : EisensteinInt) :=
    (eisenstein_units_six _).mpr (by simp)
  have hass : Associated (star (tauMersenne tauOmega p)) ((star tauOmega) ^ p - 1) :=
    ⟨hu_neg.unit, by rw [← hmul, pow_one, mul_comm]; rfl⟩
  have hstar_prime : Prime (star (tauMersenne tauOmega p)) := prime_star_iff.mpr hp
  refine ⟨?_, ?_⟩
  · rw [inSextant_iff_inFirstSextant_mul]
    change InFirstSextant
      ((-QuadraticAlgebra.omega : EisensteinInt) ^ 1 * star (tauMersenne tauOmega p))
    rw [hmul]
    exact hfirst
  · rw [primaryAssoc_prime hstar_prime]
    exact firstSextantAssoc_eq_of_associated hass hfirst

/-- If $p \equiv 1 \pmod{12}$ and $M_p$ is prime, then $\tau^{p-1} M_p$ is $\tau$-perfect. -/
theorem isTauPerfect_tauOmega_of_prime_mod_one {p : ℕ}
    (hp : Prime (tauMersenne tauOmega p)) (hmod : p % 12 = 1) :
    IsTauPerfect tauOmega (tauOmega ^ (p - 1) * tauMersenne tauOmega p) := by
  have hp2 : 2 ≤ p := two_le_of_prime_tauMersenne hp
  have hne : tauOmega ^ (p - 1) * tauMersenne tauOmega p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ tauOmega_ne_zero) hp.ne_zero
  rw [isTauPerfect_iff]
  refine ⟨hne, ?_⟩
  have hcop := isRelPrime_tauOmega_pow_tauMersenne (p - 1) p
  have hpow : tauOmega ^ p = tauOmega * tauOmega ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one]
  rw [sigma_mul_of_coprime hcop,
    ← tauMersenne_def, sigma_prime hp, (tauMersenne_tauOmega_inSextant_five hp hmod).2,
    add_sub_cancel, hpow]
  ring

/-- Lemma 3.1 (Analogue of Euclid's Lemma, Section 3): if $M_p$ is prime and $\varepsilon$ is a
unit, then $\varepsilon \tau^{p-1} M_p$ is $\tau$-norm-perfect for $p \equiv 1 \pmod{12}$, and
$\varepsilon \tau^{p-1} \overline{M_p}$ is $\tau$-norm-perfect for $p \equiv 11 \pmod{12}$. -/
theorem euclid_analogue_tauNormPerfect {p : ℕ} {ε : EisensteinInt}
    (hp : Prime (tauMersenne tauOmega p)) (hε : IsUnit ε) :
    (p % 12 = 1 →
      IsTauNormPerfect tauOmega (ε * tauOmega ^ (p - 1) * tauMersenne tauOmega p)) ∧
    (p % 12 = 11 →
      IsTauNormPerfect tauOmega (ε * tauOmega ^ (p - 1) * star (tauMersenne tauOmega p))) := by
  refine ⟨fun hmod ↦ ?_, fun hmod ↦ ?_⟩
  · rw [mul_assoc]
    exact isTauNormPerfect_unit_mul hε
      (isTauPerfect_tauOmega_of_prime_mod_one hp hmod).isTauNormPerfect
  · rw [mul_assoc]
    refine isTauNormPerfect_unit_mul hε ?_
    rw [isTauNormPerfect_iff]
    refine ⟨mul_ne_zero (pow_ne_zero _ tauOmega_ne_zero) (prime_star_iff.mpr hp).ne_zero, ?_⟩
    have hstar_prime : Prime (star (tauMersenne tauOmega p)) := prime_star_iff.mpr hp
    have hcop := isRelPrime_tauOmega_pow_star_tauMersenne (p - 1) p
    rw [sigma_mul_of_coprime hcop,
      ← tauMersenne_def, sigma_prime hstar_prime,
      (star_tauMersenne_tauOmega_inSextant_one hp hmod).2, add_sub_cancel,
      norm_mul_complete, norm_mul_complete, norm_mul_complete, eisensteinNorm_pow,
      EisensteinInt.eisensteinNorm_star, eisensteinNorm_tauOmega,
      eisensteinNorm_tauOmega_pow, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ p), EisensteinInt.eisensteinNorm_star, mul_comm]

/-! ### Certified $p = 11$ and $p = 193$ Witnesses -/

/-- Explicit coordinates of $M_{11} = -243 - 485\omega$. -/
theorem tauMersenne_tauOmega_eleven :
    tauMersenne tauOmega 11 = ⟨-243, -485⟩ := by
  have h := (tauMersenne_tauOmega_coords (k := 11) (by decide)).2.2.2.2.2.2.2.2.2.2.2 rfl
  simpa using h

/-- Norm evaluation $A_{11} = N(M_{11}) = 176419$. -/
theorem tauMersenneNorm_tauOmega_eleven :
    tauMersenneNorm tauOmega 11 = 176419 := by
  rw [tauMersenneNorm_def, tauMersenne_tauOmega_eleven, EisensteinInt.eisensteinNorm_def]
  decide

/-- The $\tau$-Mersenne number $M_{11}$ is prime in `EisensteinInt` (certifying $176419$ prime via
`Nat.PocklingtonCert`). -/
theorem prime_tauMersenne_tauOmega_eleven :
    Prime (tauMersenne tauOmega 11) :=
  prime_of_norm_natPrime
    (Nat.prime_of_checkPocklingtonCert (c := .step 176419 729 [(3, 6, 2, .small 3)]) rfl)
    (by rw [← tauMersenneNorm_def, tauMersenneNorm_tauOmega_eleven]; rfl)

/-- Positive witness: $\tau^{10} \overline{M_{11}}$ is $(\omega + 2)$-norm-perfect. -/
theorem isTauNormPerfect_tauOmega_eleven :
    IsTauNormPerfect tauOmega (tauOmega ^ 10 * star (tauMersenne tauOmega 11)) := by
  have h := (euclid_analogue_tauNormPerfect prime_tauMersenne_tauOmega_eleven isUnit_one).2 rfl
  simpa using h

private def step256Mod (m acc d : ℕ) : ℕ :=
  ((acc ^ 16 % m) ^ 16 * 2 ^ d) % m

private lemma step256Mod_eq (m acc d : ℕ) :
    step256Mod m (2 ^ acc % m) d = 2 ^ (256 * acc + d) % m := by
  rw [step256Mod, ← Nat.pow_mod (2 ^ acc) 16 m, Nat.mul_mod,
    ← Nat.pow_mod ((2 ^ acc) ^ 16) 16 m, ← Nat.mul_mod, ← pow_mul, ← pow_mul, ← pow_add]
  congr 2
  ring

private lemma foldl_step256Mod (m : ℕ) (ds : List ℕ) (acc : ℕ) :
    List.foldl (step256Mod m) (2 ^ acc % m) ds =
      2 ^ (List.foldl (fun a d ↦ 256 * a + d) acc ds) % m := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons, step256Mod_eq]
    exact ih (256 * acc + d)

private lemma pow_two_mod_of_foldl {m e : ℕ} {ds : List ℕ}
    (h1 : 2 ^ 0 % m = 1)
    (he : List.foldl (fun a d ↦ 256 * a + d) 0 ds = e) :
    2 ^ e % m = List.foldl (step256Mod m) 1 ds := by
  rw [← he, ← foldl_step256Mod, h1]

private def f3Mod (m x : ℕ) : ℕ := x ^ 3 % m
private def f9Mod (m x : ℕ) : ℕ := f3Mod m (f3Mod m x)
private def f81Mod (m x : ℕ) : ℕ := f9Mod m (f9Mod m x)
private def f3Pow8Mod (m x : ℕ) : ℕ := f81Mod m (f81Mod m x)
private def f3Pow16Mod (m x : ℕ) : ℕ := f3Pow8Mod m (f3Pow8Mod m x)
private def f3Pow96Mod (m x : ℕ) : ℕ :=
  f3Pow16Mod m (f3Pow16Mod m (f3Pow16Mod m (f3Pow16Mod m (f3Pow16Mod m (f3Pow16Mod m x)))))

private lemma f3Mod_eq (m x : ℕ) : f3Mod m x = x ^ 3 % m := rfl

private lemma f9Mod_eq (m x : ℕ) : f9Mod m x = x ^ (3 ^ 2) % m := by
  rw [f9Mod, f3Mod_eq, f3Mod_eq, ← Nat.pow_mod (x ^ 3) 3 m, ← pow_mul]
  rfl

private lemma f81Mod_eq (m x : ℕ) : f81Mod m x = x ^ (3 ^ 4) % m := by
  rw [f81Mod, f9Mod_eq, f9Mod_eq, ← Nat.pow_mod (x ^ (3 ^ 2)) (3 ^ 2) m, ← pow_mul, ← pow_add]

private lemma f3Pow8Mod_eq (m x : ℕ) : f3Pow8Mod m x = x ^ (3 ^ 8) % m := by
  rw [f3Pow8Mod, f81Mod_eq, f81Mod_eq, ← Nat.pow_mod (x ^ (3 ^ 4)) (3 ^ 4) m,
    ← pow_mul, ← pow_add]

private lemma f3Pow16Mod_eq (m x : ℕ) : f3Pow16Mod m x = x ^ (3 ^ 16) % m := by
  rw [f3Pow16Mod, f3Pow8Mod_eq, f3Pow8Mod_eq, ← Nat.pow_mod (x ^ (3 ^ 8)) (3 ^ 8) m,
    ← pow_mul, ← pow_add]

private lemma f3Pow96Mod_eq (m x : ℕ) : f3Pow96Mod m x = x ^ (3 ^ 96) % m := by
  rw [f3Pow96Mod, f3Pow16Mod_eq, f3Pow16Mod_eq, f3Pow16Mod_eq, f3Pow16Mod_eq,
    f3Pow16Mod_eq, f3Pow16Mod_eq,
    ← Nat.pow_mod (x ^ (3 ^ 16)) (3 ^ 16) m,
    ← Nat.pow_mod ((x ^ (3 ^ 16)) ^ (3 ^ 16)) (3 ^ 16) m,
    ← Nat.pow_mod (((x ^ (3 ^ 16)) ^ (3 ^ 16)) ^ (3 ^ 16)) (3 ^ 16) m,
    ← Nat.pow_mod ((((x ^ (3 ^ 16)) ^ (3 ^ 16)) ^ (3 ^ 16)) ^ (3 ^ 16)) (3 ^ 16) m,
    ← Nat.pow_mod (((((x ^ (3 ^ 16)) ^ (3 ^ 16)) ^ (3 ^ 16)) ^ (3 ^ 16)) ^ (3 ^ 16)) (3 ^ 16) m,
    ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]

private def N193 : ℕ :=
  121451298068529844233553416568714964256622520627182860903192521227772811792540859581853676161

private lemma hr0_193 :
    2 ^ (3 ^ 96 - 1) % N193 =
      38392248925238675464513955109849888010519852953067463446768185231984217953761852092527875415
    := by
  have hE : List.foldl (fun a d ↦ 256 * a + d) 0
      ([1, 29, 80, 11, 250, 244, 10, 197, 4, 73] ++
        [129, 121, 141, 181, 251, 57, 242, 193, 123, 128]) = 3 ^ 96 - 1 := by
    decide
  have h1 : 2 ^ 0 % N193 = 1 := by decide
  have hfold1 : List.foldl (step256Mod N193) 1 [1, 29, 80, 11, 250, 244, 10, 197, 4, 73] =
      26906788976538126879388711411026359184867000276239846262416428043089159214764017520576811049
      := by
    decide
  have hfold2 : List.foldl (step256Mod N193)
      26906788976538126879388711411026359184867000276239846262416428043089159214764017520576811049
      [129, 121, 141, 181, 251, 57, 242, 193, 123, 128] =
      38392248925238675464513955109849888010519852953067463446768185231984217953761852092527875415
      := by
    decide
  rw [pow_two_mod_of_foldl h1 hE, List.foldl_append, hfold1, hfold2]

private lemma fastPowMod_mul_three_pow_96 {m d e r0 r1 : ℕ}
    (hd : d = e * 3 ^ 96) (hr0 : 2 ^ e % m = r0) (hr1 : f3Pow96Mod m r0 = r1) :
    Nat.fastPowMod 2 d m = r1 := by
  rw [Nat.fastPowMod_eq_pow_mod, hd, pow_mul, Nat.pow_mod (2 ^ e) (3 ^ 96) m, hr0,
    ← f3Pow96Mod_eq, hr1]

private lemma fastPowMod_three_mul {m d k r1 r2 : ℕ}
    (hd : d = k * 3) (hr1 : Nat.fastPowMod 2 k m = r1) (hr2 : f3Mod m r1 = r2) :
    Nat.fastPowMod 2 d m = r2 := by
  rw [Nat.fastPowMod_eq_pow_mod, hd, pow_mul, Nat.pow_mod (2 ^ k) 3 m,
    ← Nat.fastPowMod_eq_pow_mod 2 k m, hr1, ← f3Mod_eq, hr2]

private lemma hpow1_193 :
    Nat.fastPowMod 2 ((N193 - 1) / 3) N193 =
      19088056323407827075424486287615602692670648961 := by
  have hdiv : (N193 - 1) / 3 = (3 ^ 96 - 1) * 3 ^ 96 := by decide
  have hs1 : f3Pow16Mod N193
      38392248925238675464513955109849888010519852953067463446768185231984217953761852092527875415
      =
      26303319232423952833235031467047626982879688388661523513099513468896837920064846371227860904
      := by
    decide
  have hs2 : f3Pow16Mod N193
      26303319232423952833235031467047626982879688388661523513099513468896837920064846371227860904
      =
      7950466548413844702275202243536111120007671300270843776483229605844892088319498993222186389
      := by
    decide
  have hs3 : f3Pow16Mod N193
      7950466548413844702275202243536111120007671300270843776483229605844892088319498993222186389
      =
      33492418414782807238333627431436311394826590298922090227090474913221233955234841546411868960
      := by
    decide
  have hs4 : f3Pow16Mod N193
      33492418414782807238333627431436311394826590298922090227090474913221233955234841546411868960
      =
      64744829899559670547401924953348351361236307584344100538922214282794128279388811575154441920
      := by
    decide
  have hs5 : f3Pow16Mod N193
      64744829899559670547401924953348351361236307584344100538922214282794128279388811575154441920
      =
      111126968119826313706956795430771083127030500226278521288534455062510356021325094985781680648
      := by
    decide
  have hs6 : f3Pow16Mod N193
      111126968119826313706956795430771083127030500226278521288534455062510356021325094985781680648
      = 19088056323407827075424486287615602692670648961 := by
    decide
  refine fastPowMod_mul_three_pow_96 hdiv hr0_193 ?_
  unfold f3Pow96Mod
  rw [hs1, hs2, hs3, hs4, hs5, hs6]

private lemma hpow2_193 :
    Nat.fastPowMod 2 (N193 - 1) N193 =
      f3Mod N193 19088056323407827075424486287615602692670648961 := by
  have hsub : N193 - 1 = ((N193 - 1) / 3) * 3 := by decide
  exact fastPowMod_three_mul hsub hpow1_193 rfl

private lemma checkPocklingtonCert_193 :
    Nat.checkPocklingtonCert
      (.step (1 + 3 ^ 193 - 3 ^ 97) (3 ^ 97) [(3, 97, 2, .small 3)]) = true := by
  have hN : 1 + 3 ^ 193 - 3 ^ 97 = N193 := by decide
  rw [hN, Nat.checkPocklingtonCert_step, Nat.checkPocklingtonWitnesses_cons,
    Nat.checkPocklingtonWitnesses_nil]
  dsimp only
  rw [hpow2_193, hpow1_193]
  decide

/-- Norm evaluation $A_{193} = N(M_{193}) = 1 + 3^{193} - 3^{97}$. -/
theorem tauMersenneNorm_tauOmega_193 :
    tauMersenneNorm tauOmega 193 = 1 + (3 : ℤ) ^ 193 - (3 : ℤ) ^ 97 := by
  have h := (tauMersenneNorm_tauOmega_mod_twelve (k := 193) (by decide)).2.1 rfl
  norm_num at h ⊢
  exact h

/-- The $\tau$-Mersenne number $M_{193}$ is prime in `EisensteinInt` (certifying
$1 + 3^{193} - 3^{97}$ prime via `Nat.PocklingtonCert`). -/
theorem prime_tauMersenne_tauOmega_193 :
    Prime (tauMersenne tauOmega 193) := by
  refine prime_of_norm_natPrime
    (Nat.prime_of_checkPocklingtonCert
      (c := .step (1 + 3 ^ 193 - 3 ^ 97) (3 ^ 97) [(3, 97, 2, .small 3)])
      checkPocklingtonCert_193) ?_
  rw [← tauMersenneNorm_def, tauMersenneNorm_tauOmega_193]
  norm_num

/-- Positive witness: $\tau^{192} M_{193}$ is $(\omega + 2)$-perfect. -/
theorem isTauPerfect_tauOmega_193 :
    IsTauPerfect tauOmega (tauOmega ^ 192 * tauMersenne tauOmega 193) := by
  have h := isTauPerfect_tauOmega_of_prime_mod_one prime_tauMersenne_tauOmega_193 rfl
  simpa using h

/-- Positive witness: $\tau^{192} M_{193}$ is $(\omega + 2)$-norm-perfect. -/
theorem isTauNormPerfect_tauOmega_193 :
    IsTauNormPerfect tauOmega (tauOmega ^ 192 * tauMersenne tauOmega 193) :=
  isTauPerfect_tauOmega_193.isTauNormPerfect

end Papers.arxiv_1608_00157
