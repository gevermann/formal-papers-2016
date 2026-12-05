module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Rojas Mena, "$\tau$-Norm-Perfect and
   $\tau$-Perfect Eisenstein Integers for $\tau=\omega+2$ and $2$", arXiv:1608.00157 (v1),
   https://arxiv.org/abs/1608.00157v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.Eisenstein.Basic
public import PaperLib.NumberTheory.Prime.Mersenne.EuclidEuler
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Background on Eisenstein Integers and Sextants

Section 1 and early Section 2 preliminaries from `Perfect.ltx` (`arXiv:1608.00157v1`):

1. Classical Euclid–Euler theorem (`euclid_euler_even_perfect`) via
   `Nat.even_and_perfect_iff_exists_isMersennePrimeExponent`.
2. Multiplicativity of the norm, six units, rational prime splitting in `EisensteinInt`, and
   associate/conjugate preservation of primality.
3. The six angular sextants partitioning `EisensteinInt \ {0}` and the unique first-sextant
   associate `firstSextantAssoc`.

## Main declarations

- `euclid_euler_even_perfect`: Euclid–Euler characterization of even rational perfect numbers.
- `rational_prime_three`, `rational_prime_mod_three_eq_one_splits`,
  `rational_prime_mod_three_eq_two_inert`: rational prime decomposition in `EisensteinInt`.
- `toComplex_omega_eq_exp`: complex exponential form $\omega = e^{2\pi i / 3}$.
- `InSextant`, `InFirstSextant`, `inFirstSextant_iff_coords`, `existsUnique_inSextant_associated`,
  `inSextant_witness`, `exists_inSextant`, `firstSextantAssoc`.

## Source correspondence

- `Perfect.ltx` (`arXiv:1608.00157v1`):
  - Section 1 (Theorem 1.1, Euclid–Euler Theorem): `euclid_euler_even_perfect`.
  - Section 2 (Definitions 2.1–2.11; Remarks 2.3, 2.8, 2.12; Propositions 2.4, 2.5, 2.9, 2.10;
    Corollary 2.6): norm multiplicativity, unit classification, rational prime splitting,
    sextants, and first-sextant associates.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_1608_00157

open Complex PaperLib
open scoped EisensteinInt

/-! ### Section 1: Classical Euclid–Euler Theorem -/

/-- Classical Euclid–Euler theorem: a positive natural number `n` is even and $2$-perfect if and
only if `n = 2 ^ (p - 1) * (2 ^ p - 1)` for some Mersenne prime exponent `p`. -/
theorem euclid_euler_even_perfect {n : ℕ} :
    Even n ∧ n.Perfect ↔ ∃ p : ℕ, (2 ^ p - 1).Prime ∧ n = 2 ^ (p - 1) * (2 ^ p - 1) := by
  rw [Nat.even_and_perfect_iff_exists_isMersennePrimeExponent]
  exact ⟨fun ⟨p, hp, hn⟩ ↦ ⟨p, hp.mersenne_prime, hn⟩,
    fun ⟨p, hp, hn⟩ ↦ ⟨p, Nat.isMersennePrimeExponent_iff_pow_sub_one_prime.mpr hp, hn⟩⟩

/-! ### Section 2: Norm, Units, and Prime Classification in `EisensteinInt` -/

/-- Complete multiplicativity of the Eisenstein norm. -/
theorem norm_mul_complete (α β : EisensteinInt) :
    EisensteinInt.eisensteinNorm (α * β) =
      EisensteinInt.eisensteinNorm α * EisensteinInt.eisensteinNorm β :=
  EisensteinInt.eisensteinNorm_mul α β

/-- The units of `EisensteinInt` are $\pm 1, \pm\omega, \pm(1 + \omega)$. -/
theorem eisenstein_units_six (ε : EisensteinInt) :
    IsUnit ε ↔
      ε ∈ ({1, -1, QuadraticAlgebra.omega, -QuadraticAlgebra.omega,
        1 + QuadraticAlgebra.omega, -(1 + QuadraticAlgebra.omega)} : Finset EisensteinInt) :=
  EisensteinInt.isUnit_iff_mem_six_roots ε

/-- An Eisenstein integer is a unit if and only if its norm equals $1$. -/
theorem isUnit_iff_norm_eq_one (ε : EisensteinInt) :
    IsUnit ε ↔ EisensteinInt.eisensteinNorm ε = 1 :=
  EisensteinInt.isUnit_iff_eisensteinNorm_eq_one ε

/-- If the norm of an Eisenstein integer is a rational prime, then it is prime in
`EisensteinInt`. -/
theorem prime_of_norm_natPrime {η : EisensteinInt} {p : ℕ} (hp : p.Prime)
    (hη : EisensteinInt.eisensteinNorm η = p) : Prime η :=
  EisensteinInt.prime_of_eisensteinNorm_eq_prime hp hη

/-- Conjugation preserves primality in `EisensteinInt`. -/
theorem prime_star_iff {π : EisensteinInt} : Prime (star π) ↔ Prime π := by
  have aux : ∀ ρ : EisensteinInt, Prime ρ → Prime (star ρ) := by
    intro ρ hρ
    have hnu : ¬ IsUnit (star ρ) := by
      rintro ⟨u, hu⟩
      refine hρ.not_isUnit ⟨⟨star (u : EisensteinInt),
        star ((u⁻¹ : EisensteinIntˣ) : EisensteinInt), ?_, ?_⟩, ?_⟩
      · rw [← star_mul, Units.inv_mul, star_one]
      · rw [← star_mul, Units.mul_inv, star_one]
      · simpa using congrArg star hu
    refine ⟨star_ne_zero.mpr hρ.ne_zero, hnu, fun a b hab ↦ ?_⟩
    have hmul : ρ ∣ star a * star b := by
      rcases hab with ⟨c, hc⟩
      refine ⟨star c, ?_⟩
      have := congrArg star hc
      simpa [star_mul, mul_comm] using this
    rcases hρ.dvd_or_dvd hmul with ⟨u, hu⟩ | ⟨u, hu⟩
    · left; exact ⟨star u, by simpa [star_mul, mul_comm] using congrArg star hu⟩
    · right; exact ⟨star u, by simpa [star_mul, mul_comm] using congrArg star hu⟩
  exact ⟨fun h ↦ by simpa using aux (star π) h, aux π⟩

/-- Unit multiples of a prime are prime. -/
theorem prime_unit_mul {ε π : EisensteinInt} (hε : IsUnit ε) (hπ : Prime π) :
    Prime (ε * π) :=
  ((associated_unit_mul_left π ε hε).symm.prime_iff).mp hπ

/-- Rational prime splitting (`p = 3`): $1 - \omega$ is prime and $3 = -\omega^2(1 - \omega)^2$. -/
theorem rational_prime_three :
    Prime (1 - (QuadraticAlgebra.omega : EisensteinInt)) ∧
      (3 : EisensteinInt) =
        -(QuadraticAlgebra.omega : EisensteinInt) ^ 2 *
          (1 - (QuadraticAlgebra.omega : EisensteinInt)) ^ 2 := by
  refine ⟨?_, ?_⟩
  · refine prime_of_norm_natPrime Nat.prime_three ?_
    simp [EisensteinInt.eisensteinNorm_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · ext <;> decide

private lemma not_associated_star_of_prime_norm {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    {π : EisensteinInt} (hπ : EisensteinInt.eisensteinNorm π = p) : ¬ Associated π (star π) := by
  rintro ⟨u, hu⟩
  have hu_mem : (u : EisensteinInt) ∈
      ({1, -1, QuadraticAlgebra.omega, -QuadraticAlgebra.omega,
        1 + QuadraticAlgebra.omega, -(1 + QuadraticAlgebra.omega)} : Finset EisensteinInt) :=
    (eisenstein_units_six u).mp u.isUnit
  have hp_sq : ∀ t : ℤ, (p : ℤ) ≠ t ^ 2 := fun t hpt ↦
    hp.not_isSquare ⟨t.natAbs, by zify; rw [← sq, sq_abs]; exact hpt⟩
  have hp_3sq : ∀ t : ℤ, (p : ℤ) ≠ 3 * t ^ 2 := fun t hpt ↦ by
    have := congrArg (· % 3) hpt
    omega
  have hnorm_eq : (p : ℤ) = π.re ^ 2 - π.re * π.im + π.im ^ 2 := by
    rw [← hπ, EisensteinInt.eisensteinNorm_def]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with hu1 | hu1 | hu1 | hu1 | hu1 | hu1
  · have him : π.im = 0 := by
      have := congrArg QuadraticAlgebra.im hu
      simp [hu1] at this; omega
    exact hp_sq π.re (by rw [hnorm_eq, him]; ring)
  · have hre : -π.re = π.re - π.im := by
      have := congrArg QuadraticAlgebra.re hu
      simp only [hu1, mul_neg, mul_one, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_star] at this
      omega
    have him : π.im = 2 * π.re := by omega
    exact hp_3sq π.re (by rw [hnorm_eq, him]; ring)
  · have him : π.re - π.im = -π.im := by
      have := congrArg QuadraticAlgebra.im hu
      simp [hu1] at this; omega
    have hre : π.re = 0 := by omega
    exact hp_sq π.im (by rw [hnorm_eq, hre]; ring)
  · have him : -(π.re - π.im) = -π.im := by
      have := congrArg QuadraticAlgebra.im hu
      simp [hu1] at this; omega
    have hre : π.re = 2 * π.im := by omega
    exact hp_3sq π.im (by rw [hnorm_eq, hre]; ring)
  · have him : π.re = -π.im := by
      have := congrArg QuadraticAlgebra.im hu
      simp only [hu1, mul_add, mul_one, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.im_star] at this
      omega
    exact hp_3sq π.im (by rw [hnorm_eq, him]; ring)
  · have him : -π.re = -π.im := by
      have := congrArg QuadraticAlgebra.im hu
      simp only [hu1, mul_neg, mul_add, mul_one, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        QuadraticAlgebra.im_star] at this
      omega
    have hreq : π.re = π.im := by omega
    exact hp_sq π.im (by rw [hnorm_eq, hreq]; ring)

/-- Rational prime splitting (`p ≡ 1 (mod 3)`): there exists a prime $\pi \in \mathbb{Z}[\omega]$
with $p = \pi \overline{\pi}$, and $\pi$ and $\overline{\pi}$ are non-associates. -/
theorem rational_prime_mod_three_eq_one_splits {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ π : EisensteinInt, Prime π ∧ (p : EisensteinInt) = π * star π ∧
      ¬ Associated π (star π) := by
  obtain ⟨π, hπ_norm, hπ_prime⟩ :=
    EisensteinInt.exists_eisensteinNorm_eq_prime_of_mod_three_eq_one hp hp3
  refine ⟨π, hπ_prime, ?_, not_associated_star_of_prime_norm hp hp3 hπ_norm⟩
  have hcast : ((EisensteinInt.eisensteinNorm π : ℤ) : EisensteinInt) = π * star π := by
    rw [EisensteinInt.eisensteinNorm_eq_norm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    simp
  rw [← hcast, hπ_norm, Int.cast_natCast]

/-- Rational prime splitting (`p ≡ 2 (mod 3)`): `p` remains prime in `EisensteinInt`. -/
theorem rational_prime_mod_three_eq_two_inert {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) :
    Prime (p : EisensteinInt) :=
  EisensteinInt.prime_of_mod_three_eq_two hp hp3

/-! ### The Six Sextants and First-Sextant Associates -/

/-- Sextant membership `InSextant k η` (`k : Fin 6`, $0$-indexed for sextants 1 through 6)
defined directly by `Complex.arg` of `EisensteinInt.toComplex η`. -/
def InSextant (k : Fin 6) (η : EisensteinInt) : Prop :=
  η ≠ 0 ∧
    let θ := (EisensteinInt.toComplex η).arg
    if k = 0 then 0 ≤ θ ∧ θ < Real.pi / 3
    else if k = 1 then Real.pi / 3 ≤ θ ∧ θ < 2 * Real.pi / 3
    else if k = 2 then 2 * Real.pi / 3 ≤ θ ∧ θ < Real.pi
    else if k = 3 then (-Real.pi < θ ∧ θ < -(2 * Real.pi / 3)) ∨ θ = Real.pi
    else if k = 4 then -(2 * Real.pi / 3) ≤ θ ∧ θ < -(Real.pi / 3)
    else -(Real.pi / 3) ≤ θ ∧ θ < 0

/-- Definitional formula for `InSextant`. -/
lemma inSextant_def (k : Fin 6) (η : EisensteinInt) :
    InSextant k η ↔
      η ≠ 0 ∧
        let θ := (EisensteinInt.toComplex η).arg
        if k = 0 then 0 ≤ θ ∧ θ < Real.pi / 3
        else if k = 1 then Real.pi / 3 ≤ θ ∧ θ < 2 * Real.pi / 3
        else if k = 2 then 2 * Real.pi / 3 ≤ θ ∧ θ < Real.pi
        else if k = 3 then (-Real.pi < θ ∧ θ < -(2 * Real.pi / 3)) ∨ θ = Real.pi
        else if k = 4 then -(2 * Real.pi / 3) ≤ θ ∧ θ < -(Real.pi / 3)
        else -(Real.pi / 3) ≤ θ ∧ θ < 0 := Iff.rfl

/-- Membership in the first sextant (`k = 0`). -/
def InFirstSextant (η : EisensteinInt) : Prop := InSextant 0 η

/-- Definitional characterization of `InFirstSextant`. -/
@[simp, grind =] lemma inFirstSextant_iff (η : EisensteinInt) :
    InFirstSextant η ↔
      η ≠ 0 ∧ 0 ≤ (EisensteinInt.toComplex η).arg ∧
        (EisensteinInt.toComplex η).arg < Real.pi / 3 := by
  simp [InFirstSextant, inSextant_def]

/-- Algebraic coordinate characterization of the first sextant: `0 ≤ η.im` and `η.im < η.re`. -/
theorem inFirstSextant_iff_coords (η : EisensteinInt) :
    InFirstSextant η ↔ 0 ≤ η.im ∧ η.im < η.re := by
  rw [inFirstSextant_iff]
  set z : ℂ := EisensteinInt.toComplex η
  have hz_ne : η ≠ 0 ↔ z ≠ 0 := by simp [z]
  have hre : z.re = (η.re : ℝ) - (η.im : ℝ) / 2 := EisensteinInt.toComplex_re η
  have him : z.im = (η.im : ℝ) * Real.sqrt 3 / 2 := EisensteinInt.toComplex_im η
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  rcases lt_trichotomy η.im 0 with hb_neg | hb_zero | hb_pos
  · constructor
    · rintro ⟨_, h0, _⟩
      have him_neg : z.im < 0 := by
        rw [him]
        have : (η.im : ℝ) < 0 := by exact_mod_cast hb_neg
        nlinarith
      exact absurd (Complex.arg_neg_iff.mpr him_neg) (not_lt.mpr h0)
    · rintro ⟨h0, _⟩; omega
  · have him_zero : z.im = 0 := by simp [him, hb_zero]
    rw [hb_zero]
    rcases lt_trichotomy η.re 0 with ha_neg | ha_zero | ha_pos
    · have hre_neg : z.re < 0 := by
        rw [hre, hb_zero]
        simp only [Int.cast_zero, zero_div, sub_zero]
        exact_mod_cast ha_neg
      have harg_pi : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him_zero⟩
      constructor
      · rintro ⟨_, _, hlt⟩; rw [harg_pi] at hlt; linarith [Real.pi_pos]
      · rintro ⟨_, hpos⟩; omega
    · have hη0 : η = 0 := QuadraticAlgebra.ext ha_zero hb_zero
      constructor
      · rintro ⟨hne, _⟩; exact absurd hη0 hne
      · rintro ⟨_, hpos⟩; omega
    · have hη_ne : η ≠ 0 := fun h0 ↦ by rw [h0] at ha_pos; simp at ha_pos
      have hre_pos : 0 < z.re := by
        rw [hre, hb_zero]
        simp only [Int.cast_zero, zero_div, sub_zero]
        exact_mod_cast ha_pos
      have harg_0 : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre_pos.le, him_zero⟩
      exact ⟨fun _ ↦ ⟨le_rfl, ha_pos⟩,
        fun _ ↦ ⟨hη_ne, by rw [harg_0], by rw [harg_0]; positivity⟩⟩
  · have him_pos : 0 < z.im := by
      rw [him]
      have : (0 : ℝ) < η.im := by exact_mod_cast hb_pos
      positivity
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0] at him_pos; simp at him_pos
    have hη_ne : η ≠ 0 := hz_ne.mpr hz0
    have harg_pos : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him_pos.le)
      (fun h0 ↦ by
        have := (Complex.arg_eq_zero_iff).mp h0.symm
        linarith)
    have harg_lt_pi : z.arg < Real.pi :=
      Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')
    have hdiff_eq : (2 * z.re) ^ 2 - ‖z‖ ^ 2 =
        3 * (η.re : ℝ) * ((η.re : ℝ) - (η.im : ℝ)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      linear_combination -((η.im : ℝ) ^ 2) * (1 / 4 : ℝ) * hsq3
    have hpi3 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hz_icc : z.arg ∈ Set.Icc 0 Real.pi := ⟨harg_pos.le, harg_lt_pi.le⟩
    constructor
    · rintro ⟨_, _, hlt⟩
      have hcos : Real.cos (Real.pi / 3) < Real.cos z.arg :=
        Real.strictAntiOn_cos hz_icc hpi3 hlt
      rw [Real.cos_pi_div_three, Complex.cos_arg hz0] at hcos
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have h2re : ‖z‖ < 2 * z.re := by
        rw [one_div, lt_div_iff₀ hnorm_pos] at hcos
        linarith
      have hre_pos : 0 < z.re := by linarith
      have hsq : ‖z‖ ^ 2 < (2 * z.re) ^ 2 := by nlinarith
      have ha_pos : (0 : ℝ) < η.re := by
        have : (0 : ℝ) < η.im := by exact_mod_cast hb_pos
        rw [hre] at hre_pos
        linarith
      have hdiff_pos : 0 < 3 * (η.re : ℝ) * ((η.re : ℝ) - (η.im : ℝ)) := by linarith
      have hba : (η.im : ℝ) < η.re := by nlinarith
      exact ⟨hb_pos.le, by exact_mod_cast hba⟩
    · rintro ⟨_, hba⟩
      refine ⟨hη_ne, harg_pos.le, ?_⟩
      have hb_r : (0 : ℝ) < η.im := by exact_mod_cast hb_pos
      have hba_r : (η.im : ℝ) < η.re := by exact_mod_cast hba
      have hre_pos : 0 < z.re := by rw [hre]; linarith
      have hdiff_pos : 0 < 3 * (η.re : ℝ) * ((η.re : ℝ) - (η.im : ℝ)) := by nlinarith
      have hsq : ‖z‖ ^ 2 < (2 * z.re) ^ 2 := by linarith
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have h2re : ‖z‖ < 2 * z.re := by nlinarith
      have hcos : Real.cos (Real.pi / 3) < Real.cos z.arg := by
        rw [Real.cos_pi_div_three, Complex.cos_arg hz0, one_div, lt_div_iff₀ hnorm_pos]
        linarith
      exact (Real.strictAntiOn_cos.lt_iff_gt hpi3 hz_icc).mp hcos

private lemma toComplex_neg_omega :
    EisensteinInt.toComplex (-QuadraticAlgebra.omega : EisensteinInt) =
      Complex.exp (↑(-(Real.pi / 3)) * Complex.I) := by
  rw [map_neg, EisensteinInt.toComplex_omega, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext
  · simp
  · simp

private lemma arg_mul_neg_omega {w : ℂ} (hw : w ≠ 0) :
    (EisensteinInt.toComplex (-QuadraticAlgebra.omega : EisensteinInt) * w).arg =
      if -(2 * Real.pi / 3) < w.arg then w.arg - Real.pi / 3
      else w.arg + 5 * Real.pi / 3 := by
  have hw_eq :
      EisensteinInt.toComplex (-QuadraticAlgebra.omega : EisensteinInt) * w =
        (‖w‖ : ℂ) * Complex.exp (↑(w.arg - Real.pi / 3) * Complex.I) := by
    rw [toComplex_neg_omega]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [← mul_assoc, mul_comm (Complex.exp _) (‖w‖ : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hw_eq, Complex.arg_real_mul _ (norm_pos_iff.mpr hw), Complex.arg_exp_mul_I]
  have hlo := Complex.neg_pi_lt_arg w
  have hhi := Complex.arg_le_pi w
  split_ifs with h
  · rw [toIocMod_eq_self]
    exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  · push Not at h
    have hper :
        toIocMod Real.two_pi_pos (-Real.pi) (w.arg - Real.pi / 3) =
          toIocMod Real.two_pi_pos (-Real.pi) (w.arg + 5 * Real.pi / 3) := by
      have hz := toIocMod_add_zsmul Real.two_pi_pos (-Real.pi) (w.arg - Real.pi / 3) 1
      have harg_eq : w.arg + 5 * Real.pi / 3 = w.arg - Real.pi / 3 + (1 : ℤ) • (2 * Real.pi) := by
        simp only [one_zsmul]; ring
      rw [harg_eq]
      exact hz.symm
    rw [hper, toIocMod_eq_self]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma inSextant_zero (η : EisensteinInt) :
    InSextant 0 η ↔
      η ≠ 0 ∧ 0 ≤ (EisensteinInt.toComplex η).arg ∧
        (EisensteinInt.toComplex η).arg < Real.pi / 3 := by
  simp [inSextant_def]

private lemma inSextant_one (η : EisensteinInt) :
    InSextant 1 η ↔
      η ≠ 0 ∧ Real.pi / 3 ≤ (EisensteinInt.toComplex η).arg ∧
        (EisensteinInt.toComplex η).arg < 2 * Real.pi / 3 := by
  simp [inSextant_def]

private lemma inSextant_two (η : EisensteinInt) :
    InSextant 2 η ↔
      η ≠ 0 ∧ 2 * Real.pi / 3 ≤ (EisensteinInt.toComplex η).arg ∧
        (EisensteinInt.toComplex η).arg < Real.pi := by
  simp [inSextant_def]

private lemma inSextant_three (η : EisensteinInt) :
    InSextant 3 η ↔
      η ≠ 0 ∧ ((-Real.pi < (EisensteinInt.toComplex η).arg ∧
        (EisensteinInt.toComplex η).arg < -(2 * Real.pi / 3)) ∨
        (EisensteinInt.toComplex η).arg = Real.pi) := by
  simp [inSextant_def]

private lemma inSextant_four (η : EisensteinInt) :
    InSextant 4 η ↔
      η ≠ 0 ∧ -(2 * Real.pi / 3) ≤ (EisensteinInt.toComplex η).arg ∧
        (EisensteinInt.toComplex η).arg < -(Real.pi / 3) := by
  simp [inSextant_def]

private lemma inSextant_five (η : EisensteinInt) :
    InSextant 5 η ↔
      η ≠ 0 ∧ -(Real.pi / 3) ≤ (EisensteinInt.toComplex η).arg ∧
        (EisensteinInt.toComplex η).arg < 0 := by
  simp [inSextant_def]

private lemma inSextant_succ_iff (k : Fin 5) (η : EisensteinInt) :
    InSextant k.succ η ↔ InSextant k.castSucc ((-QuadraticAlgebra.omega : EisensteinInt) * η) := by
  have hne : (-QuadraticAlgebra.omega : EisensteinInt) * η ≠ 0 ↔ η ≠ 0 := by
    refine ⟨fun h h0 ↦ h (by simp [h0]), fun h h0 ↦ ?_⟩
    have hmul : (1 + QuadraticAlgebra.omega : EisensteinInt) *
        ((-QuadraticAlgebra.omega : EisensteinInt) * η) = η := by
      rw [← mul_assoc]
      have h1 : (1 + QuadraticAlgebra.omega : EisensteinInt) * (-QuadraticAlgebra.omega) = 1 := by
        ext <;> decide
      rw [h1, one_mul]
    rw [h0, mul_zero] at hmul
    exact h hmul.symm
  by_cases hη : η = 0
  · subst hη
    simp [inSextant_def]
  · have hw0 : EisensteinInt.toComplex η ≠ 0 := by simp [hη]
    have harg := arg_mul_neg_omega hw0
    have hlo := Complex.neg_pi_lt_arg (EisensteinInt.toComplex η)
    have hhi := Complex.arg_le_pi (EisensteinInt.toComplex η)
    have hne' : (-QuadraticAlgebra.omega : EisensteinInt) * η ≠ 0 := hne.mpr hη
    fin_cases k
    · change InSextant 1 η ↔ InSextant 0 ((-QuadraticAlgebra.omega : EisensteinInt) * η)
      rw [inSextant_one, inSextant_zero, map_mul, harg]
      split_ifs with hlt <;>
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨hne', by linarith, by linarith⟩,
          fun ⟨_, h1, h2⟩ ↦ ⟨hη, by linarith, by linarith⟩⟩
    · change InSextant 2 η ↔ InSextant 1 ((-QuadraticAlgebra.omega : EisensteinInt) * η)
      rw [inSextant_two, inSextant_one, map_mul, harg]
      split_ifs with hlt <;>
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨hne', by linarith, by linarith⟩,
          fun ⟨_, h1, h2⟩ ↦ ⟨hη, by linarith, by linarith⟩⟩
    · change InSextant 3 η ↔ InSextant 2 ((-QuadraticAlgebra.omega : EisensteinInt) * η)
      rw [inSextant_three, inSextant_two, map_mul, harg]
      split_ifs with hlt
      · constructor
        · rintro ⟨_, ⟨h1, h2⟩ | hpi⟩ <;> [linarith; exact ⟨hne', by linarith, by linarith⟩]
        · rintro ⟨_, h1, h2⟩
          rcases eq_or_lt_of_le hhi with heq | hlt2
          · exact ⟨hη, Or.inr heq⟩
          · exfalso; linarith
      · constructor
        · rintro ⟨_, ⟨h1, h2⟩ | hpi⟩
          · exact ⟨hne', by linarith, by linarith⟩
          · exfalso; linarith
        · rintro ⟨_, h1, h2⟩
          exact ⟨hη, Or.inl ⟨by linarith, by linarith⟩⟩
    · change InSextant 4 η ↔ InSextant 3 ((-QuadraticAlgebra.omega : EisensteinInt) * η)
      rw [inSextant_four, inSextant_three, map_mul, harg]
      split_ifs with hlt
      · constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨hne', Or.inl ⟨by linarith, by linarith⟩⟩
        · rintro ⟨_, ⟨h1, h2⟩ | hpi⟩
          · exact ⟨hη, by linarith, by linarith⟩
          · exfalso; linarith [Real.pi_pos]
      · constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨hne', Or.inr (by linarith)⟩
        · rintro ⟨_, ⟨h1, h2⟩ | hpi⟩
          · exfalso; linarith [Real.pi_pos]
          · exact ⟨hη, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · change InSextant 5 η ↔ InSextant 4 ((-QuadraticAlgebra.omega : EisensteinInt) * η)
      rw [inSextant_five, inSextant_four, map_mul, harg]
      split_ifs with hlt <;>
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨hne', by linarith, by linarith⟩,
          fun ⟨_, h1, h2⟩ ↦ ⟨hη, by linarith, by linarith⟩⟩

/-- Rotation characterization: `η` lies in sextant `k` iff `(-ω) ^ k * η` lies in the first
sextant. -/
theorem inSextant_iff_inFirstSextant_mul (k : Fin 6) (η : EisensteinInt) :
    InSextant k η ↔ InFirstSextant ((-QuadraticAlgebra.omega : EisensteinInt) ^ (k : ℕ) * η) := by
  suffices h : ∀ (m : ℕ) (hm : m < 6) (z : EisensteinInt),
      InSextant ⟨m, hm⟩ z ↔
        InFirstSextant ((-QuadraticAlgebra.omega : EisensteinInt) ^ m * z) from
    h k.1 k.2 η
  intro m
  induction m with
  | zero => intro _ z; simp [InFirstSextant]
  | succ m ih =>
    intro hm z
    have hm5 : m < 5 := by omega
    have hm6 : m < 6 := by omega
    have hsuc : (⟨m + 1, hm⟩ : Fin 6) = (⟨m, hm5⟩ : Fin 5).succ := rfl
    have hcas : (⟨m, hm5⟩ : Fin 5).castSucc = (⟨m, hm6⟩ : Fin 6) := rfl
    rw [hsuc, inSextant_succ_iff, hcas, ih hm6 ((-QuadraticAlgebra.omega : EisensteinInt) * z),
      show (-QuadraticAlgebra.omega : EisensteinInt) ^ m *
        ((-QuadraticAlgebra.omega : EisensteinInt) * z) =
        (-QuadraticAlgebra.omega : EisensteinInt) ^ (m + 1) * z by rw [pow_succ]; ring]

private lemma six_units_eq_neg_omega_pow (ε : EisensteinInt) (hε : IsUnit ε) :
    ∃ j : Fin 6, ε = (-QuadraticAlgebra.omega : EisensteinInt) ^ (j : ℕ) := by
  rw [eisenstein_units_six] at hε
  simp only [Finset.mem_insert, Finset.mem_singleton] at hε
  rcases hε with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨3, by ext <;> decide⟩
  · exact ⟨4, by ext <;> decide⟩
  · exact ⟨1, by simp⟩
  · exact ⟨5, by ext <;> decide⟩
  · exact ⟨2, by ext <;> decide⟩

private lemma neg_omega_pow_six_eq_one :
    (-QuadraticAlgebra.omega : EisensteinInt) ^ 6 = 1 :=
  EisensteinInt.neg_omega_pow_six

private lemma isUnit_neg_omega : IsUnit (-QuadraticAlgebra.omega : EisensteinInt) :=
  (eisenstein_units_six _).mpr (by simp)

private lemma neg_omega_pow_two_eq :
    (-QuadraticAlgebra.omega : EisensteinInt) ^ 2 = -1 - QuadraticAlgebra.omega := by
  ext <;> decide

private lemma neg_omega_pow_four_eq :
    (-QuadraticAlgebra.omega : EisensteinInt) ^ 4 = QuadraticAlgebra.omega := by
  ext <;> decide

private lemma neg_omega_pow_five_eq :
    (-QuadraticAlgebra.omega : EisensteinInt) ^ 5 = 1 + QuadraticAlgebra.omega := by
  ext <;> decide

/-- Every nonzero Eisenstein integer has a unique associate in each sextant. -/
theorem existsUnique_inSextant_associated (k : Fin 6) {η : EisensteinInt} (hη : η ≠ 0) :
    ∃! ζ : EisensteinInt, Associated η ζ ∧ InSextant k ζ := by
  have halg : ∀ z : EisensteinInt, z ≠ 0 →
      (0 ≤ z.im ∧ z.im < z.re) ∨
      (0 < z.re ∧ z.re ≤ z.im) ∨
      (z.re ≤ 0 ∧ 0 < z.im) ∨
      (z.im ≤ 0 ∧ z.re < z.im) ∨
      (z.re < 0 ∧ z.im ≤ z.re) ∨
      (0 ≤ z.re ∧ z.im < 0) := by
    intro z hz
    have : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_contra! h
      exact hz (QuadraticAlgebra.ext h.1 h.2)
    omega
  have hex_first : ∀ z : EisensteinInt, z ≠ 0 →
      ∃ j : Fin 6, InFirstSextant ((-QuadraticAlgebra.omega : EisensteinInt) ^ (j : ℕ) * z) := by
    intro z hz
    rcases halg z hz with h0 | h1 | h2 | h3 | h4 | h5
    · exact ⟨0, (inFirstSextant_iff_coords _).mpr (by simpa using h0)⟩
    · refine ⟨1, (inFirstSextant_iff_coords _).mpr ?_⟩
      simp only [Fin.val_one, pow_one, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega]
      omega
    · refine ⟨2, (inFirstSextant_iff_coords _).mpr ?_⟩
      simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, neg_omega_pow_two_eq]
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.im_sub, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega]
      omega
    · refine ⟨3, (inFirstSextant_iff_coords _).mpr ?_⟩
      simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, EisensteinInt.neg_omega_pow_three,
        neg_one_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
      omega
    · refine ⟨4, (inFirstSextant_iff_coords _).mpr ?_⟩
      simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, neg_omega_pow_four_eq,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega]
      omega
    · refine ⟨5, (inFirstSextant_iff_coords _).mpr ?_⟩
      simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, neg_omega_pow_five_eq,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
      omega
  have hunique_first : ∀ z : EisensteinInt, InFirstSextant z →
      ∀ j : Fin 6, InFirstSextant ((-QuadraticAlgebra.omega : EisensteinInt) ^ (j : ℕ) * z) →
        j = 0 := by
    intro z hz j hj
    rw [inFirstSextant_iff_coords] at hz hj
    fin_cases j
    · rfl
    · simp only [pow_one, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega] at hj
      omega
    · simp only [neg_omega_pow_two_eq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] at hj
      omega
    · simp only [EisensteinInt.neg_omega_pow_three, neg_one_mul, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg] at hj
      omega
    · simp only [neg_omega_pow_four_eq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] at hj
      omega
    · simp only [neg_omega_pow_five_eq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] at hj
      omega
  obtain ⟨j, hj⟩ := hex_first η hη
  let m : ℕ := (6 - k.val % 6) + j.val
  have hm : InFirstSextant ((-QuadraticAlgebra.omega : EisensteinInt) ^ (k.val + m) * η) := by
    have hpow : (-QuadraticAlgebra.omega : EisensteinInt) ^ (k.val + m) =
        (-QuadraticAlgebra.omega : EisensteinInt) ^ j.val := by
      have hk6 : k.val < 6 := k.2
      rw [show k.val + m = 6 + j.val by omega, pow_add,
        neg_omega_pow_six_eq_one, one_mul]
    rw [hpow]
    exact hj
  let ζ : EisensteinInt := (-QuadraticAlgebra.omega : EisensteinInt) ^ m * η
  refine ⟨ζ, ⟨⟨(isUnit_neg_omega.pow m).unit, by simp [ζ, mul_comm]⟩, ?_⟩, ?_⟩
  · rw [inSextant_iff_inFirstSextant_mul]
    simpa [ζ, pow_add, mul_assoc] using hm
  · intro ζ' ⟨hass, hsex⟩
    have hζ'_first : InFirstSextant ((-QuadraticAlgebra.omega : EisensteinInt) ^ k.val * ζ') :=
      (inSextant_iff_inFirstSextant_mul k ζ').mp hsex
    have hζ_first : InFirstSextant ((-QuadraticAlgebra.omega : EisensteinInt) ^ k.val * ζ) := by
      simpa [ζ, pow_add, mul_assoc] using hm
    have hass2 : Associated ((-QuadraticAlgebra.omega : EisensteinInt) ^ k.val * ζ)
        ((-QuadraticAlgebra.omega : EisensteinInt) ^ k.val * ζ') :=
      Associated.mul_left _ ((associated_unit_mul_left η _ (isUnit_neg_omega.pow m)).trans hass)
    rcases hass2 with ⟨v, hv⟩
    obtain ⟨b, hb⟩ := six_units_eq_neg_omega_pow v.1 v.isUnit
    have hrel : (-QuadraticAlgebra.omega : EisensteinInt) ^ k.val * ζ' =
        (-QuadraticAlgebra.omega : EisensteinInt) ^ (b : ℕ) *
          ((-QuadraticAlgebra.omega : EisensteinInt) ^ k.val * ζ) := by
      rw [← hv, hb, mul_comm]
    rw [hrel] at hζ'_first
    have hb0 := hunique_first _ hζ_first b hζ'_first
    rw [hb0] at hrel
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul] at hrel
    exact mul_left_cancel₀ (isUnit_neg_omega.pow k.val).ne_zero hrel

/-- Explicit unit exponent placing a nonzero Eisenstein integer into the first sextant. -/
@[expose] def firstSextantUnitPow (z : EisensteinInt) : ℕ :=
  if 0 ≤ z.im ∧ z.im < z.re then 0
  else if 0 < z.re ∧ z.re ≤ z.im then 1
  else if z.re ≤ 0 ∧ 0 < z.im then 2
  else if z.im ≤ 0 ∧ z.re < z.im then 3
  else if z.re < 0 ∧ z.im ≤ z.re then 4
  else 5

/-- The unique first-sextant associate of `η` (or `0` if `η = 0`). -/
@[expose] def firstSextantAssoc (η : EisensteinInt) : EisensteinInt :=
  if η = 0 then 0
  else (-QuadraticAlgebra.omega : EisensteinInt) ^ firstSextantUnitPow η * η

/-- Definitional formula for `firstSextantAssoc`. -/
lemma firstSextantAssoc_def (η : EisensteinInt) :
    firstSextantAssoc η =
      if η = 0 then 0
      else (-QuadraticAlgebra.omega : EisensteinInt) ^ firstSextantUnitPow η * η := rfl

/-- The first-sextant associate of `0` is `0`. -/
@[simp] theorem firstSextantAssoc_zero : firstSextantAssoc 0 = 0 := by
  simp [firstSextantAssoc_def]

/-- `firstSextantAssoc η` is always an associate of `η`. -/
theorem firstSextantAssoc_associated (η : EisensteinInt) :
    Associated η (firstSextantAssoc η) := by
  by_cases hη : η = 0
  · subst hη; simp
  · rw [firstSextantAssoc_def, ite_eq_right_iff.mpr fun h ↦ absurd h hη]
    exact ⟨(isUnit_neg_omega.pow (firstSextantUnitPow η)).unit, by simp [mul_comm]⟩

/-- For nonzero `η`, `firstSextantAssoc η` lies in the first sextant. -/
theorem inFirstSextant_firstSextantAssoc {η : EisensteinInt} (hη : η ≠ 0) :
    InFirstSextant (firstSextantAssoc η) := by
  rw [firstSextantAssoc_def, ite_eq_right_iff.mpr fun h ↦ absurd h hη, inFirstSextant_iff_coords]
  unfold firstSextantUnitPow
  have hnz : η.re ≠ 0 ∨ η.im ≠ 0 := by
    by_contra! h; exact hη (QuadraticAlgebra.ext h.1 h.2)
  split_ifs with h0 h1 h2 h3 h4
  · simpa using h0
  · simp only [pow_one, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg,
      QuadraticAlgebra.im_neg, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    omega
  · rw [neg_omega_pow_two_eq]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega]
    omega
  · rw [EisensteinInt.neg_omega_pow_three]
    simp only [neg_one_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
    omega
  · rw [neg_omega_pow_four_eq]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega]
    omega
  · rw [neg_omega_pow_five_eq]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    omega

/-- Any first-sextant associate of `η` equals `firstSextantAssoc η`. -/
theorem firstSextantAssoc_eq_of_associated {η ζ : EisensteinInt} (hass : Associated η ζ)
    (hζ : InFirstSextant ζ) : firstSextantAssoc η = ζ := by
  have hη : η ≠ 0 := fun h0 ↦ by
    rw [h0] at hass
    exact hζ.1 (hass.symm.eq_zero_iff.mpr rfl)
  obtain ⟨_, _, huniq⟩ := existsUnique_inSextant_associated 0 hη
  exact (huniq (firstSextantAssoc η) ⟨firstSextantAssoc_associated η,
    inFirstSextant_firstSextantAssoc hη⟩).trans (huniq ζ ⟨hass, hζ⟩).symm

/-- `firstSextantAssoc` fixes elements already in the first sextant. -/
theorem firstSextantAssoc_of_inFirstSextant {η : EisensteinInt} (hη : InFirstSextant η) :
    firstSextantAssoc η = η :=
  firstSextantAssoc_eq_of_associated Associated.rfl hη

/-- Associated Eisenstein integers have identical first-sextant associates. -/
theorem firstSextantAssoc_congr {η₁ η₂ : EisensteinInt} (h : Associated η₁ η₂) :
    firstSextantAssoc η₁ = firstSextantAssoc η₂ := by
  by_cases h1 : η₁ = 0
  · subst h1
    have h2 : η₂ = 0 := h.symm.eq_zero_iff.mpr rfl
    subst h2; rfl
  · have h2 : η₂ ≠ 0 := fun h0 ↦ by
      rw [h0] at h
      exact h1 (h.eq_zero_iff.mpr rfl)
    exact firstSextantAssoc_eq_of_associated (h.trans (firstSextantAssoc_associated η₂))
      (inFirstSextant_firstSextantAssoc h2)

/-- `firstSextantAssoc η` is nonzero whenever `η ≠ 0`. -/
theorem firstSextantAssoc_ne_zero {η : EisensteinInt} (hη : η ≠ 0) :
    firstSextantAssoc η ≠ 0 :=
  (inFirstSextant_firstSextantAssoc hη).1

/-- `firstSextantAssoc` preserves primality. -/
theorem prime_firstSextantAssoc {π : EisensteinInt} (hπ : Prime π) :
    Prime (firstSextantAssoc π) :=
  (firstSextantAssoc_associated π).prime_iff.mp hπ

/-- Complex exponential form of $\omega$: $\omega = e^{2\pi i / 3}$. -/
theorem toComplex_omega_eq_exp :
    EisensteinInt.toComplex (QuadraticAlgebra.omega : EisensteinInt) =
      Complex.exp (2 * Real.pi * Complex.I / 3) := by
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ↑(Real.pi - Real.pi / 3) * Complex.I := by
    push_cast
    ring
  rw [EisensteinInt.toComplex_omega, harg, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  apply Complex.ext <;> simp

/-- The unit power $(1 + \omega)^k$ lies in sextant `k` for each `k : Fin 6`. -/
theorem inSextant_witness (k : Fin 6) :
    InSextant k ((1 + QuadraticAlgebra.omega : EisensteinInt) ^ (k : ℕ)) := by
  rw [inSextant_iff_inFirstSextant_mul]
  have hinv : (-QuadraticAlgebra.omega : EisensteinInt) * (1 + QuadraticAlgebra.omega) = 1 := by
    ext <;> decide
  have hmul : (-QuadraticAlgebra.omega : EisensteinInt) ^ (k : ℕ) *
      (1 + QuadraticAlgebra.omega : EisensteinInt) ^ (k : ℕ) = 1 := by
    rw [← mul_pow, hinv, one_pow]
  rw [hmul, inFirstSextant_iff_coords]
  simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Every one of the six sextants is inhabited by a nonzero Eisenstein integer. -/
theorem exists_inSextant (k : Fin 6) : ∃ η : EisensteinInt, InSextant k η :=
  ⟨(1 + QuadraticAlgebra.omega : EisensteinInt) ^ (k : ℕ), inSextant_witness k⟩

end Papers.arxiv_1608_00157
