module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Rojas Mena, "$\tau$-Norm-Perfect and
   $\tau$-Perfect Eisenstein Integers for $\tau=\omega+2$ and $2$", arXiv:1608.00157 (v1),
   https://arxiv.org/abs/1608.00157v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_00157.Inequalities
public import Papers.arxiv_1608_00157.MersenneTable

/-!
# Classification of $(\omega + 2)$-Norm-Perfect and $(\omega + 2)$-Perfect Numbers

Section 3 classification of $(\omega + 2)$-norm-perfect and $(\omega + 2)$-perfect Eisenstein
integers divisible by $\tau = \omega + 2$ from `Perfect.ltx` (`arXiv:1608.00157v1`).

## Main declarations

- `first_elimination_lemma`, `corollary_elimination`,
  `corollary_elimination_counterexample_of_dvd`: elimination of exponents
  $k \equiv 3, 4, 5, 6, 7, 8, 9 \pmod{12}$ when $\tau \nmid \mu$, and explicit counterexample when
  $\tau \mid \mu$.
- `mk_prime_of_tauNormPerfect`: primality of $M_k$ and $\overline{M_k}$ when
  $\tau^{k-1}\mu$ ($k \ge 2$, $\tau \nmid \mu$) is $\tau$-norm-perfect.
- `prime_of_prime_tauMersenne`: $M_k$ prime implies $k$ is a rational prime.
- `form_of_tauNormPerfect`: structural reduction to $\varepsilon \tau^{p-1} M_p^t \delta$
  ($p \equiv 1 \pmod{12}$) or $\varepsilon \tau^{p-1} \overline{M_p}^t \delta$
  ($p \equiv 11 \pmod{12}$).
- `euler_analogue_tauNormPerfect`: analogue of Euler's lemma ($t = 1$ and $\delta$ a unit).
- `euclid_euler_tauNormPerfect`: Euclid–Euler characterization of $\tau$-norm-perfect Eisenstein
  integers divisible by $\tau = \omega + 2$.
- `IsImprimitiveTauNormPerfect`, `isImprimitiveTauNormPerfect_iff_dvd_not_associated`,
  `no_imprimitive_tauNormPerfect`: nonexistence of imprimitive $\tau$-norm-perfect Eisenstein
  integers divisible by $\tau = \omega + 2$.
- `euclid_euler_tauPerfect`: Euclid–Euler characterization of $\tau$-perfect Eisenstein
  integers divisible by $\tau = \omega + 2$.
- `nonvacuity_tauNormPerfect`, `nonvacuity_tauPerfect`,
  `nonvacuity_no_imprimitive_tauNormPerfect`: non-vacuity witnesses for the main theorems.

## Source correspondence

- `Perfect.ltx` (`arXiv:1608.00157v1`), Section 3:
  - Lemma 3.5: `first_elimination_lemma`.
  - Corollary 3.6: `corollary_elimination`.
  - Lemma 3.7: `mk_prime_of_tauNormPerfect`.
  - Lemma 3.8: `prime_of_prime_tauMersenne`.
  - Lemma 3.9: `form_of_tauNormPerfect`.
  - Lemma 3.10 (Analogue of Euler's Lemma): `euler_analogue_tauNormPerfect`.
  - Theorem 3.11: `euclid_euler_tauNormPerfect`.
  - Corollary 3.12: `IsImprimitiveTauNormPerfect`, `no_imprimitive_tauNormPerfect`.
  - Corollary 3.13: `euclid_euler_tauPerfect`.

## Formalization notes

None in the statements formalized here; final displays Eqs. (3.26)–(3.27) in the proof of Lemma
3.9 print `= 3^p - 1` instead of `= (3^p + 1) / 3^p > 1`, and the `p ≡ -1 (mod 12)` argument in
Corollary 3.13 is completed against arbitrary unit factors `ε` via non-associativity of $M_p$ and
$\overline{M_p}$.
-/

public section

namespace Papers.arxiv_1608_00157

open PaperLib
open scoped EisensteinInt

/-! ### Common Helpers for $\tau = \omega + 2$ -/

private lemma eisensteinNorm_pos_of_ne_zero {η : EisensteinInt} (hη : η ≠ 0) :
    0 < EisensteinInt.eisensteinNorm η := by
  have hnn := EisensteinInt.eisensteinNorm_nonneg η
  have hne : EisensteinInt.eisensteinNorm η ≠ 0 :=
    mt (EisensteinInt.eisensteinNorm_eq_zero_iff η).mp hη
  omega

private lemma tauNormPerfect_pow_mul_norm_eq {k : ℕ} {μ : EisensteinInt} (hk : 1 ≤ k)
    (hndvd : ¬ tauOmega ∣ μ) (hnp : IsTauNormPerfect tauOmega (tauOmega ^ (k - 1) * μ)) :
    μ ≠ 0 ∧
      tauMersenneNorm tauOmega k * EisensteinInt.eisensteinNorm (sigma μ) =
        (3 : ℤ) ^ k * EisensteinInt.eisensteinNorm μ := by
  rw [isTauNormPerfect_iff] at hnp
  have hμ0 : μ ≠ 0 := right_ne_zero_of_mul hnp.1
  have hcop : IsRelPrime (tauOmega ^ (k - 1)) μ :=
    isRelPrime_prime_pow_left prime_tauOmega hndvd (k - 1)
  have hsig :
      sigma (tauOmega ^ (k - 1) * μ) = tauMersenne tauOmega k * sigma μ := by
    rw [sigma_mul_of_coprime hcop, ← tauMersenne_def]
  have hrhs : tauOmega * (tauOmega ^ (k - 1) * μ) = tauOmega ^ k * μ := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
  have hnorm := hnp.2
  rw [hsig, hrhs, norm_mul_complete, norm_mul_complete, ← tauMersenneNorm_def,
    eisensteinNorm_tauOmega_pow] at hnorm
  exact ⟨hμ0, hnorm⟩

private lemma not_tauOmega_dvd_of_dvd {a b : EisensteinInt} (hndvd : ¬ tauOmega ∣ b)
    (hdvd : a ∣ b) : ¬ tauOmega ∣ a :=
  fun h ↦ hndvd (h.trans hdvd)

private lemma dvd_star_iff_star_dvd (a b : EisensteinInt) : a ∣ star b ↔ star a ∣ b := by
  constructor <;> rintro ⟨c, hc⟩ <;> refine ⟨star c, ?_⟩ <;>
    have h := congrArg star hc <;> simpa [star_mul, mul_comm] using h

private lemma prime_not_dvd_tauOmega {ρ : EisensteinInt} (hρ : Prime ρ)
    (hndvd : ¬ tauOmega ∣ ρ) : ¬ ρ ∣ tauOmega := by
  intro hdvd
  exact hndvd (hρ.associated_of_dvd prime_tauOmega hdvd).symm.dvd

private lemma intCast_mul_mk (c a b : ℤ) :
    (c : EisensteinInt) * ⟨a, b⟩ = ⟨c * a, c * b⟩ := by
  ext <;> simp

private lemma mk_sub_one (a b : ℤ) : (⟨a, b⟩ : EisensteinInt) - 1 = ⟨a - 1, b⟩ := by
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private lemma intCast_mul_mk_add_omega (c a b : ℤ) :
    (c : EisensteinInt) * ⟨a, b⟩ + QuadraticAlgebra.omega = ⟨c * a, c * b + 1⟩ := by
  ext <;> simp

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

private lemma tauOmega_pow_sub_one_mod_one {p : ℕ} (hmod : p % 12 = 1) :
    tauOmega ^ p - 1 =
      ⟨2 * (3 : ℤ) ^ (6 * (p / 12)) - 1, (3 : ℤ) ^ (6 * (p / 12))⟩ := by
  rw [tauOmega_pow_mod_twelve p, hmod, pow_one, tauOmega_mk, intCast_mul_mk, mk_sub_one]
  ext <;> ring

private lemma star_tauOmega_pow_sub_one_mod_eleven {p : ℕ} (hmod : p % 12 = 11) :
    (star tauOmega) ^ p - 1 =
      ⟨486 * (3 : ℤ) ^ (6 * (p / 12)) - 1, 243 * (3 : ℤ) ^ (6 * (p / 12))⟩ := by
  have hst11 : (star tauOmega) ^ 11 = ⟨486, 243⟩ := by
    rw [tauOmega_mk]; ext <;> decide
  rw [star_tauOmega_pow_mod_twelve p, hmod, hst11, intCast_mul_mk, mk_sub_one]
  ext <;> ring

private lemma tauMersenne_tauOmega_two : tauMersenne tauOmega 2 = ⟨3, 1⟩ := by
  have h := tauMersenne_tauOmega_eq_neg_omega_mul (k := 2) (by decide)
  rw [h, tauOmega_mk]
  ext <;> decide

private lemma tauMersenne_tauOmega_mod_one {k : ℕ} (hk : 1 ≤ k) (hmod : k % 12 = 1) :
    tauMersenne tauOmega k = ⟨(3 : ℤ) ^ (6 * (k / 12)), -(3 : ℤ) ^ (6 * (k / 12)) + 1⟩ := by
  set c : ℤ := (3 : ℤ) ^ (6 * (k / 12))
  have hmul := tauMersenne_tauOmega_eq_neg_omega_mul hk
  rw [tauOmega_pow_mod_twelve k, hmod, pow_one] at hmul
  have h1 : -QuadraticAlgebra.omega * tauOmega = (⟨1, -1⟩ : EisensteinInt) := by
    rw [tauOmega_mk]; ext <;> decide
  have h2 : tauMersenne tauOmega k = (c : EisensteinInt) * ⟨1, -1⟩ + QuadraticAlgebra.omega := by
    rw [hmul]
    calc -QuadraticAlgebra.omega * ((c : EisensteinInt) * tauOmega - 1)
      _ = (c : EisensteinInt) * (-QuadraticAlgebra.omega * tauOmega) +
            QuadraticAlgebra.omega := by ring
      _ = (c : EisensteinInt) * ⟨1, -1⟩ + QuadraticAlgebra.omega := by rw [h1]
  rw [h2, intCast_mul_mk_add_omega]
  ext <;> ring

private lemma tauMersenne_tauOmega_mod_eleven {k : ℕ} (hk : 1 ≤ k) (hmod : k % 12 = 11) :
    tauMersenne tauOmega k =
      ⟨-243 * (3 : ℤ) ^ (6 * (k / 12)), -486 * (3 : ℤ) ^ (6 * (k / 12)) + 1⟩ := by
  set c : ℤ := (3 : ℤ) ^ (6 * (k / 12))
  have hmul := tauMersenne_tauOmega_eq_neg_omega_mul hk
  rw [tauOmega_pow_mod_twelve k, hmod] at hmul
  have h11 : -QuadraticAlgebra.omega * tauOmega ^ 11 = (⟨-243, -486⟩ : EisensteinInt) := by
    rw [tauOmega_mk]; ext <;> decide
  have h2 :
      tauMersenne tauOmega k = (c : EisensteinInt) * ⟨-243, -486⟩ + QuadraticAlgebra.omega := by
    rw [hmul]
    calc -QuadraticAlgebra.omega * ((c : EisensteinInt) * tauOmega ^ 11 - 1)
      _ = (c : EisensteinInt) * (-QuadraticAlgebra.omega * tauOmega ^ 11) +
            QuadraticAlgebra.omega := by ring
      _ = (c : EisensteinInt) * ⟨-243, -486⟩ + QuadraticAlgebra.omega := by rw [h11]
  rw [h2, intCast_mul_mk_add_omega]
  ext <;> ring

private lemma primaryAssoc_tauMersenne_mod_eleven {p : ℕ}
    (hp : Prime (tauMersenne tauOmega p)) (hmod : p % 12 = 11) :
    primaryAssoc (tauMersenne tauOmega p) =
      ⟨486 * (3 : ℤ) ^ (6 * (p / 12)) - 1, 243 * (3 : ℤ) ^ (6 * (p / 12)) - 1⟩ := by
  have hp2 := two_le_of_prime_tauMersenne hp
  set c : ℤ := (3 : ℤ) ^ (6 * (p / 12))
  have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
  have hm := tauMersenne_tauOmega_mod_eleven (by omega : 1 ≤ p) hmod
  have hmul :
      QuadraticAlgebra.omega * tauMersenne tauOmega p = ⟨486 * c - 1, 243 * c - 1⟩ := by
    rw [hm]
    ext <;> simp <;> ring
  have hω : IsUnit (QuadraticAlgebra.omega : EisensteinInt) :=
    (eisenstein_units_six _).mpr (by simp)
  have hfirst : InFirstSextant (⟨486 * c - 1, 243 * c - 1⟩ : EisensteinInt) := by
    rw [inFirstSextant_iff_coords]
    dsimp only
    omega
  have hprime_rhs : Prime (⟨486 * c - 1, 243 * c - 1⟩ : EisensteinInt) := by
    rw [← hmul]
    exact prime_unit_mul hω hp
  refine primaryAssoc_eq_of_isPrimary_associated
    (isPrimary_of_prime_inFirstSextant hprime_rhs hfirst) ?_
  exact ⟨hω.unit, by rw [← hmul, mul_comm]; rfl⟩

private lemma primaryAssoc_star_tauMersenne_mod_one {p : ℕ}
    (hp : Prime (tauMersenne tauOmega p)) (hmod : p % 12 = 1) :
    primaryAssoc (star (tauMersenne tauOmega p)) =
      ⟨2 * (3 : ℤ) ^ (6 * (p / 12)) - 1, (3 : ℤ) ^ (6 * (p / 12)) - 1⟩ := by
  have hp2 := two_le_of_prime_tauMersenne hp
  set c : ℤ := (3 : ℤ) ^ (6 * (p / 12))
  have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
  have hm := tauMersenne_tauOmega_mod_one (by omega : 1 ≤ p) hmod
  have hstar : star (tauMersenne tauOmega p) = ⟨2 * c - 1, c - 1⟩ := by
    rw [hm]
    ext <;> simp <;> ring
  have hfirst : InFirstSextant (star (tauMersenne tauOmega p)) := by
    rw [inFirstSextant_iff_coords, hstar]
    dsimp only
    omega
  rw [← hstar]
  exact primaryAssoc_eq_self (isPrimary_of_prime_inFirstSextant (prime_star_iff.mpr hp) hfirst)

private lemma toComplex_im_le_re_sub_one_of_coords {z : EisensteinInt} (hb0 : 0 ≤ z.im)
    (hle : 3 * z.im ≤ 2 * z.re - 2) :
    (EisensteinInt.toComplex z).im ≤ (EisensteinInt.toComplex z).re - 1 := by
  rw [EisensteinInt.toComplex_re, EisensteinInt.toComplex_im]
  have hsq : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hbr : (0 : ℝ) ≤ z.im := by exact_mod_cast hb0
  have hler : (3 : ℝ) * z.im ≤ 2 * z.re - 2 := by exact_mod_cast hle
  have hmul : (z.im : ℝ) * Real.sqrt 3 ≤ 2 * z.im := by nlinarith
  linarith

/-! ### Elimination Lemmas and Primality of $M_k$ -/

/-- Lemma 3.5 (first elimination lemma): if $k \equiv 3, 4, 5, 6, 7, 8, 9 \pmod{12}$ and
$\tau \nmid \mu$, then $\tau^{k-1} \mu$ is not $\tau$-norm-perfect for $\tau = \omega + 2$. -/
theorem first_elimination_lemma {k : ℕ} {μ : EisensteinInt}
    (hmod : k % 12 ∈ ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ)) (hndvd : ¬ tauOmega ∣ μ) :
    ¬ IsTauNormPerfect tauOmega (tauOmega ^ (k - 1) * μ) := by
  intro hnp
  have hk3 : 3 ≤ k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmod
    omega
  obtain ⟨hμ0, hnorm⟩ := tauNormPerfect_pow_mul_norm_eq (by omega) hndvd hnp
  have hAk := tauMersenneNorm_tauOmega_gt_three_pow (by omega) hmod
  have hμ_pos : 0 < EisensteinInt.eisensteinNorm μ := eisensteinNorm_pos_of_ne_zero hμ0
  have hμ_le := (eisensteinNorm_le_eisensteinNorm_sigma hμ0).1
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
  nlinarith

/-- Corollary 3.6 (elimination corollary): if $\tau \nmid \mu$ and $\tau^{k-1} \mu$ is
$\tau$-norm-perfect for $\tau = \omega + 2$, then $k \equiv 0, 1, 2, 10, 11 \pmod{12}$. -/
theorem corollary_elimination {k : ℕ} {μ : EisensteinInt}
    (hndvd : ¬ tauOmega ∣ μ) (hnp : IsTauNormPerfect tauOmega (tauOmega ^ (k - 1) * μ)) :
    k % 12 = 0 ∨ k % 12 = 1 ∨ k % 12 = 2 ∨ k % 12 = 10 ∨ k % 12 = 11 := by
  by_contra hcon
  have hlt : k % 12 < 12 := Nat.mod_lt k (by decide)
  have hmem : k % 12 ∈ ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact first_elimination_lemma hmem hndvd hnp

/-- Explicit witness (`k = 3`, `μ = τ^8 * conj(M₁₁)`) showing that the standing condition
$\tau \nmid \mu$ is necessary in Corollary 3.6 (`corollary_elimination`). -/
theorem corollary_elimination_counterexample_of_dvd :
    let μ : EisensteinInt := tauOmega ^ 8 * star (tauMersenne tauOmega 11)
    IsTauNormPerfect tauOmega (tauOmega ^ (3 - 1) * μ) ∧ 3 % 12 = 3 := by
  refine ⟨?_, rfl⟩
  have heq :
      tauOmega ^ (3 - 1) * (tauOmega ^ 8 * star (tauMersenne tauOmega 11)) =
        tauOmega ^ 10 * star (tauMersenne tauOmega 11) := by
    ring
  rw [heq]
  exact isTauNormPerfect_tauOmega_eleven

private lemma three_eq_neg_omega_mul_tauOmega_sq :
    (3 : EisensteinInt) = -QuadraticAlgebra.omega * tauOmega ^ 2 := by
  rw [tauOmega_mk]
  ext <;> decide

private lemma not_prime_dvd_three_of_dvd_tauMersenne {k : ℕ} {π : EisensteinInt}
    (hπ : Prime π) (hdvd : π ∣ tauMersenne tauOmega k) : ¬ π ∣ (3 : EisensteinInt) := by
  intro h3
  rw [three_eq_neg_omega_mul_tauOmega_sq] at h3
  have hω : IsUnit (-QuadraticAlgebra.omega : EisensteinInt) :=
    (eisenstein_units_six _).mpr (by simp)
  have hsq : π ∣ tauOmega ^ 2 := by
    rcases hπ.dvd_or_dvd h3 with h | h
    · exact absurd (isUnit_of_dvd_unit h hω) hπ.not_isUnit
    · exact h
  have hπτ : π ∣ tauOmega := hπ.dvd_of_dvd_pow hsq
  exact not_tauOmega_dvd_tauMersenne k
    ((hπ.associated_of_dvd prime_tauOmega hπτ).symm.dvd.trans hdvd)

private lemma dvd_or_star_dvd_mu_of_prime_dvd_mk {k : ℕ} {μ π : EisensteinInt} (hk : 1 ≤ k)
    (hndvd : ¬ tauOmega ∣ μ) (hnp : IsTauNormPerfect tauOmega (tauOmega ^ (k - 1) * μ))
    (hπ : Prime π) (hdvd : π ∣ tauMersenne tauOmega k) : π ∣ μ ∨ star π ∣ μ := by
  obtain ⟨_, hnorm⟩ := tauNormPerfect_pow_mul_norm_eq hk hndvd hnp
  have hπ_norm : (EisensteinInt.eisensteinNorm π : ℤ) ∣ tauMersenneNorm tauOmega k := by
    rcases hdvd with ⟨m, hm⟩
    rw [tauMersenneNorm_def, hm, norm_mul_complete]
    exact dvd_mul_right _ _
  have h3_dvd : (EisensteinInt.eisensteinNorm π : ℤ) ∣
      (3 : ℤ) ^ k * EisensteinInt.eisensteinNorm μ := by
    rw [← hnorm]
    exact dvd_mul_of_dvd_left hπ_norm _
  have hπ_cast : ((EisensteinInt.eisensteinNorm π : ℤ) : EisensteinInt) = π * star π := by
    rw [EisensteinInt.eisensteinNorm_eq_norm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    simp
  have hμ_cast : ((EisensteinInt.eisensteinNorm μ : ℤ) : EisensteinInt) = μ * star μ := by
    rw [EisensteinInt.eisensteinNorm_eq_norm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    simp
  have h_eis : π ∣ (3 : EisensteinInt) ^ k * (μ * star μ) := by
    rcases h3_dvd with ⟨c, hc⟩
    have hc' := congrArg (Int.cast : ℤ → EisensteinInt) hc
    push_cast at hc'
    rw [hπ_cast, hμ_cast] at hc'
    exact dvd_trans (dvd_mul_right π (star π)) ⟨(c : EisensteinInt), hc'⟩
  have hnot3 := not_prime_dvd_three_of_dvd_tauMersenne hπ hdvd
  rcases hπ.dvd_or_dvd h_eis with h3k | hμμ
  · exact absurd (hπ.dvd_of_dvd_pow h3k) hnot3
  · rcases hπ.dvd_or_dvd hμμ with h | h
    · exact Or.inl h
    · exact Or.inr ((dvd_star_iff_star_dvd π μ).mp h)

private lemma three_pow_sub_tauMersenneNorm_sq_lt {k : ℕ} (hk : 2 ≤ k)
    (hmod : k % 12 = 0 ∨ k % 12 = 1 ∨ k % 12 = 2 ∨ k % 12 = 10 ∨ k % 12 = 11) :
    ((3 : ℤ) ^ k - tauMersenneNorm tauOmega k) ^ 2 < 9 * tauMersenneNorm tauOmega k := by
  have htab := tauMersenneNorm_tauOmega_mod_twelve (by omega : 1 ≤ k)
  have heven : ∀ a : ℤ, a = 1 ∨ a = 2 → k % 2 = 0 →
      tauMersenneNorm tauOmega k = 1 - a * (3 : ℤ) ^ (k / 2) + (3 : ℤ) ^ k →
      ((3 : ℤ) ^ k - tauMersenneNorm tauOmega k) ^ 2 < 9 * tauMersenneNorm tauOmega k := by
    intro a ha _ hAk
    set t : ℤ := (3 : ℤ) ^ (k / 2)
    have ht : 3 ≤ t :=
      (pow_one (3 : ℤ)).symm ▸ pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ k / 2)
    have hpow : (3 : ℤ) ^ k = t ^ 2 := by
      rw [show k = 2 * (k / 2) by omega, mul_comm, pow_mul]
    rw [hAk, hpow]
    rcases ha with rfl | rfl <;> nlinarith
  have hodd : k % 2 = 1 →
      tauMersenneNorm tauOmega k = 1 + (3 : ℤ) ^ k - (3 : ℤ) ^ ((1 + k) / 2) →
      ((3 : ℤ) ^ k - tauMersenneNorm tauOmega k) ^ 2 < 9 * tauMersenneNorm tauOmega k := by
    intro _ hAk
    set t : ℤ := (3 : ℤ) ^ ((k - 1) / 2)
    have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
    have hpow : (3 : ℤ) ^ k = 3 * t ^ 2 := by
      rw [show k = 2 * ((k - 1) / 2) + 1 by omega, pow_succ', mul_comm 2, pow_mul]
    have hsucc : (3 : ℤ) ^ ((1 + k) / 2) = 3 * t := by
      rw [show (1 + k) / 2 = (k - 1) / 2 + 1 by omega, pow_succ']
    rw [hAk, hpow, hsucc]
    nlinarith
  rcases hmod with hm | hm | hm | hm | hm
  · exact heven 2 (Or.inr rfl) (by omega) (htab.1 hm)
  · exact hodd (by omega) (htab.2.1 hm)
  · exact heven 1 (Or.inl rfl) (by omega) (by simpa [one_mul] using htab.2.2.1 hm)
  · exact heven 1 (Or.inl rfl) (by omega)
      (by simpa [one_mul] using htab.2.2.2.2.2.2.2.2.2.2.1 hm)
  · exact hodd (by omega) (htab.2.2.2.2.2.2.2.2.2.2.2 hm)

private lemma tauMersenneNorm_lt_eisensteinNorm_sq_of_dvd {k : ℕ} {μ π : EisensteinInt}
    (hk : 2 ≤ k)
    (hmod : k % 12 = 0 ∨ k % 12 = 1 ∨ k % 12 = 2 ∨ k % 12 = 10 ∨ k % 12 = 11)
    (hndvd : ¬ tauOmega ∣ μ) (hnp : IsTauNormPerfect tauOmega (tauOmega ^ (k - 1) * μ))
    (hπ : Prime π) (hdvd : π ∣ tauMersenne tauOmega k) :
    tauMersenneNorm tauOmega k < EisensteinInt.eisensteinNorm π ^ 2 := by
  obtain ⟨hμ0, hnorm⟩ := tauNormPerfect_pow_mul_norm_eq (by omega) hndvd hnp
  have hdvd_alt := dvd_or_star_dvd_mu_of_prime_dvd_mk (by omega) hndvd hnp hπ hdvd
  have hpick : ∃ ρ : EisensteinInt,
      Prime ρ ∧ EisensteinInt.eisensteinNorm ρ = EisensteinInt.eisensteinNorm π ∧
        ρ ∣ μ ∧ ¬ tauOmega ∣ ρ := by
    rcases hdvd_alt with h1 | h2
    · refine ⟨π, hπ, rfl, h1, fun hτ ↦ not_tauOmega_dvd_tauMersenne k (hτ.trans hdvd)⟩
    · refine ⟨star π, prime_star_iff.mpr hπ, EisensteinInt.eisensteinNorm_star π, h2,
        fun hτ ↦ not_tauOmega_dvd_tauMersenne k (((tauOmega_dvd_star_iff π).mp hτ).trans hdvd)⟩
  obtain ⟨ρ, hρ, hρ_norm, hρ_dvd, hρ_ntau⟩ := hpick
  obtain ⟨a, ν, ha, _, hcop, hμ_eq⟩ := exists_pow_mul_not_dvd_of_dvd hρ hμ0 hρ_dvd
  have hν0 : ν ≠ 0 := right_ne_zero_of_mul (hμ_eq ▸ hμ0)
  have hρa0 : ρ ^ a ≠ 0 := pow_ne_zero a hρ.ne_zero
  have hp_prim : Prime (primaryAssoc ρ) := by
    rw [primaryAssoc_prime hρ]; exact prime_firstSextantAssoc hρ
  have hp_first : InFirstSextant (primaryAssoc ρ) := by
    rw [primaryAssoc_prime hρ]; exact inFirstSextant_firstSextantAssoc hρ.ne_zero
  have hp_ne_tau : primaryAssoc ρ ≠ QuadraticAlgebra.omega + 2 := by
    intro heq
    rw [← tauOmega_def] at heq
    exact hρ_ntau (heq ▸ (primaryAssoc_associated ρ).symm.dvd)
  have hre2 := two_le_toComplex_re_of_prime_ne hp_prim hp_first hp_ne_tau
  rw [EisensteinInt.toComplex_re] at hre2
  have hre_int : (4 : ℤ) ≤ 2 * (primaryAssoc ρ).re - (primaryAssoc ρ).im := by
    have hre_real :
        ((4 : ℤ) : ℝ) ≤ ((2 * (primaryAssoc ρ).re - (primaryAssoc ρ).im : ℤ) : ℝ) := by
      push_cast; linarith
    exact Int.cast_le.mp hre_real
  have hsig_gt :
      EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) * (EisensteinInt.eisensteinNorm ρ + 3) <
        EisensteinInt.eisensteinNorm (sigma (ρ ^ a)) := by
    have hraw := eisensteinNorm_sigma_prime_pow_gt hρ ha
    have hnn := eisensteinNorm_pos_of_ne_zero (pow_ne_zero (a - 1) hρ.ne_zero)
    nlinarith
  have hpow_split :
      EisensteinInt.eisensteinNorm (ρ ^ a) =
        EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) * EisensteinInt.eisensteinNorm ρ := by
    rw [show ρ ^ a = ρ ^ (a - 1) * ρ by rw [← pow_succ, Nat.sub_add_cancel ha], norm_mul_complete]
  have hAk_gt1 : 1 < tauMersenneNorm tauOmega k := one_lt_tauMersenneNorm_tauOmega hk
  have hν_pos : 0 < EisensteinInt.eisensteinNorm ν := eisensteinNorm_pos_of_ne_zero hν0
  have hν_le := (eisensteinNorm_le_eisensteinNorm_sigma hν0).1
  have hρ_am1_pos : 0 < EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) :=
    eisensteinNorm_pos_of_ne_zero (pow_ne_zero (a - 1) hρ.ne_zero)
  have h1 := mul_lt_mul_of_pos_right hsig_gt hν_pos
  have h2 := mul_le_mul_of_nonneg_left hν_le
    (eisensteinNorm_pos_of_ne_zero (sigma_ne_zero_of_ne_zero hρa0)).le
  have h3 :
      EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) * (EisensteinInt.eisensteinNorm ρ + 3) *
          EisensteinInt.eisensteinNorm ν <
        EisensteinInt.eisensteinNorm (sigma μ) := by
    rw [hμ_eq, sigma_mul_of_coprime hcop, norm_mul_complete]
    exact lt_of_lt_of_le h1 h2
  have h4 := mul_lt_mul_of_pos_left h3 (by omega : 0 < tauMersenneNorm tauOmega k)
  rw [← mul_assoc, hnorm, hμ_eq, norm_mul_complete, hpow_split] at h4
  have hpos_cancel :
      0 < EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) * EisensteinInt.eisensteinNorm ν :=
    mul_pos hρ_am1_pos hν_pos
  have hrearr :
      tauMersenneNorm tauOmega k * (EisensteinInt.eisensteinNorm ρ + 3) *
          (EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) * EisensteinInt.eisensteinNorm ν) <
        (3 : ℤ) ^ k * EisensteinInt.eisensteinNorm ρ *
          (EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) * EisensteinInt.eisensteinNorm ν) := by
    linarith
  have hlin :
      tauMersenneNorm tauOmega k * (EisensteinInt.eisensteinNorm π + 3) <
        (3 : ℤ) ^ k * EisensteinInt.eisensteinNorm π := by
    rw [← hρ_norm]
    exact lt_of_mul_lt_mul_right hrearr hpos_cancel.le
  have h3k_sub : 0 < (3 : ℤ) ^ k - tauMersenneNorm tauOmega k := by
    have hlt := tauMersenneNorm_tauOmega_lt_three_pow hk hmod
    omega
  have hπ_pos : 0 < EisensteinInt.eisensteinNorm π := eisensteinNorm_pos_of_ne_zero hπ.ne_zero
  have hmain_lin :
      3 * tauMersenneNorm tauOmega k <
        ((3 : ℤ) ^ k - tauMersenneNorm tauOmega k) * EisensteinInt.eisensteinNorm π := by
    linarith
  have hsq_step :
      9 * tauMersenneNorm tauOmega k ^ 2 <
        ((3 : ℤ) ^ k - tauMersenneNorm tauOmega k) ^ 2 *
          EisensteinInt.eisensteinNorm π ^ 2 := by
    have hsq := mul_self_lt_mul_self (by omega : 0 ≤ 3 * tauMersenneNorm tauOmega k) hmain_lin
    linarith
  have hsq_bd := three_pow_sub_tauMersenneNorm_sq_lt hk hmod
  have hmul_bd := mul_lt_mul_of_pos_right hsq_bd (sq_pos_of_pos hπ_pos)
  have hfin :
      9 * tauMersenneNorm tauOmega k * tauMersenneNorm tauOmega k <
        9 * tauMersenneNorm tauOmega k * EisensteinInt.eisensteinNorm π ^ 2 := by
    linarith
  exact lt_of_mul_lt_mul_left hfin (by omega : 0 ≤ 9 * tauMersenneNorm tauOmega k)

/-- Lemma 3.7 (primality of $M_k$ and $\overline{M_k}$): if $k \ge 2$, $\tau \nmid \mu$, and
$\tau^{k-1}\mu$ is $\tau$-norm-perfect for $\tau = \omega + 2$, then $M_k$ or $\overline{M_k}$
divides $\tau^{k-1}\mu$, and both $M_k$ and $\overline{M_k}$ are prime. -/
theorem mk_prime_of_tauNormPerfect {k : ℕ} {μ : EisensteinInt}
    (hk : 2 ≤ k) (hndvd : ¬ tauOmega ∣ μ)
    (hnp : IsTauNormPerfect tauOmega (tauOmega ^ (k - 1) * μ)) :
    (tauMersenne tauOmega k ∣ tauOmega ^ (k - 1) * μ ∨
        star (tauMersenne tauOmega k) ∣ tauOmega ^ (k - 1) * μ) ∧
      Prime (tauMersenne tauOmega k) ∧ Prime (star (tauMersenne tauOmega k)) := by
  have hmod := corollary_elimination hndvd hnp
  have hAk_gt1 : 1 < tauMersenneNorm tauOmega k := one_lt_tauMersenneNorm_tauOmega hk
  have hMk0 : tauMersenne tauOmega k ≠ 0 := by
    intro h0
    rw [tauMersenneNorm_def, h0, EisensteinInt.eisensteinNorm_zero] at hAk_gt1
    omega
  have hMk_nu : ¬ IsUnit (tauMersenne tauOmega k) := by
    rw [isUnit_iff_norm_eq_one, ← tauMersenneNorm_def]
    omega
  have hMk_prime : Prime (tauMersenne tauOmega k) := by
    by_contra hnp_mk
    obtain ⟨π₁, π₂, γ, hπ₁, hπ₂, hfac⟩ :=
      exists_two_prime_factors_of_not_prime hMk0 hMk_nu hnp_mk
    have hd1 : π₁ ∣ tauMersenne tauOmega k := ⟨π₂ * γ, by rw [hfac]; ring⟩
    have hd2 : π₂ ∣ tauMersenne tauOmega k := ⟨π₁ * γ, by rw [hfac]; ring⟩
    have hlt1 := tauMersenneNorm_lt_eisensteinNorm_sq_of_dvd hk hmod hndvd hnp hπ₁ hd1
    have hlt2 := tauMersenneNorm_lt_eisensteinNorm_sq_of_dvd hk hmod hndvd hnp hπ₂ hd2
    have hγ0 : γ ≠ 0 := fun h0 ↦ hMk0 (by rw [hfac, h0, mul_zero])
    have hγ_pos : 1 ≤ EisensteinInt.eisensteinNorm γ := eisensteinNorm_pos_of_ne_zero hγ0
    have hnorm_fac :
        tauMersenneNorm tauOmega k =
          EisensteinInt.eisensteinNorm π₁ * EisensteinInt.eisensteinNorm π₂ *
            EisensteinInt.eisensteinNorm γ := by
      rw [tauMersenneNorm_def, hfac, norm_mul_complete, norm_mul_complete]
    have h1_pos : 0 < EisensteinInt.eisensteinNorm π₁ := eisensteinNorm_pos_of_ne_zero hπ₁.ne_zero
    have h2_pos : 0 < EisensteinInt.eisensteinNorm π₂ := eisensteinNorm_pos_of_ne_zero hπ₂.ne_zero
    have hprod_le :
        EisensteinInt.eisensteinNorm π₁ * EisensteinInt.eisensteinNorm π₂ ≤
          tauMersenneNorm tauOmega k := by
      rw [hnorm_fac]
      nlinarith
    nlinarith
  have hdvd_alt :=
    dvd_or_star_dvd_mu_of_prime_dvd_mk (by omega) hndvd hnp hMk_prime dvd_rfl
  refine ⟨?_, hMk_prime, prime_star_iff.mpr hMk_prime⟩
  rcases hdvd_alt with h | h
  · exact Or.inl (dvd_mul_of_dvd_right h _)
  · exact Or.inr (dvd_mul_of_dvd_right h _)

private lemma norm_unit_sub_one_le_four {ε : EisensteinInt} (hε : IsUnit ε) :
    EisensteinInt.eisensteinNorm (ε - 1) ≤ 4 := by
  rw [eisenstein_units_six] at hε
  simp only [Finset.mem_insert, Finset.mem_singleton] at hε
  rcases hε with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [EisensteinInt.eisensteinNorm_def] <;> decide

/-- Lemma 3.8: if the $(\omega + 2)$-Mersenne number $M_k$ is prime in $\mathbb{Z}[\omega]$, then
$k$ is a rational prime. -/
theorem prime_of_prime_tauMersenne {k : ℕ} (hp : Prime (tauMersenne tauOmega k)) : k.Prime := by
  have hk2 : 2 ≤ k := two_le_of_prime_tauMersenne hp
  by_contra hnp
  obtain ⟨n, hn_dvd, hn2, hnk⟩ := Nat.not_prime_iff_exists_dvd_lt hk2 |>.mp hnp
  obtain ⟨m, hm_eq⟩ := hn_dvd
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm_le : m = 0 ∨ m = 1 := by omega
    rcases hm_le with rfl | rfl <;> omega
  let q : EisensteinInt := ∑ i ∈ Finset.range m, (tauOmega ^ n) ^ i
  have hmul_q : tauMersenne tauOmega k * (tauOmega - 1) =
      (tauMersenne tauOmega n * q) * (tauOmega - 1) := by
    have hgeom_k :=
      tauMersenne_mul_sub_one prime_tauOmega inFirstSextant_tauOmega (by omega : 1 ≤ k)
    have hgeom_n :=
      tauMersenne_mul_sub_one prime_tauOmega inFirstSextant_tauOmega (by omega : 1 ≤ n)
    have hgeom_q :
        q * (tauOmega ^ n - 1) = (tauOmega ^ n) ^ m - 1 := geom_sum_mul (tauOmega ^ n) m
    calc tauMersenne tauOmega k * (tauOmega - 1)
      _ = tauOmega ^ k - 1 := hgeom_k
      _ = (tauOmega ^ n) ^ m - 1 := by rw [hm_eq, pow_mul]
      _ = q * (tauOmega ^ n - 1) := hgeom_q.symm
      _ = q * (tauMersenne tauOmega n * (tauOmega - 1)) := by rw [hgeom_n]
      _ = (tauMersenne tauOmega n * q) * (tauOmega - 1) := by ring
  have hfac : tauMersenne tauOmega k = tauMersenne tauOmega n * q :=
    mul_right_cancel₀ isUnit_tauOmega_sub_one.ne_zero hmul_q
  rcases hp.irreducible.isUnit_or_isUnit hfac with hMn | hq_unit
  · have hAn : 1 < tauMersenneNorm tauOmega n := one_lt_tauMersenneNorm_tauOmega hn2
    rw [isUnit_iff_norm_eq_one, ← tauMersenneNorm_def] at hMn
    omega
  · have hq_eq : q * (tauOmega ^ n - 1) = tauOmega ^ (n * m) - 1 := by
      rw [pow_mul]
      exact geom_sum_mul (tauOmega ^ n) m
    have hdiff : tauOmega ^ n * (q - tauOmega ^ (n * m - n)) = q - 1 := by
      have hpow : tauOmega ^ n * tauOmega ^ (n * m - n) = tauOmega ^ (n * m) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_right n (by omega))]
      linear_combination hq_eq - hpow
    have hnorm_eq := congrArg EisensteinInt.eisensteinNorm hdiff
    rw [norm_mul_complete, eisensteinNorm_tauOmega_pow] at hnorm_eq
    have hnm_ge : 1 ≤ n * m - n := by
      have : 2 * n ≤ n * m := by nlinarith
      omega
    have hnz : q - tauOmega ^ (n * m - n) ≠ 0 := by
      intro h0
      have heq := sub_eq_zero.mp h0
      have hnorm_q := congrArg EisensteinInt.eisensteinNorm heq
      rw [(isUnit_iff_norm_eq_one q).mp hq_unit, eisensteinNorm_tauOmega_pow] at hnorm_q
      have hpow_gt : (1 : ℤ) < (3 : ℤ) ^ (n * m - n) := by
        calc (1 : ℤ) < 3 := by norm_num
          _ = (3 : ℤ) ^ 1 := (pow_one _).symm
          _ ≤ (3 : ℤ) ^ (n * m - n) := pow_le_pow_right₀ (by norm_num) hnm_ge
      omega
    have hpos_diff : 1 ≤ EisensteinInt.eisensteinNorm (q - tauOmega ^ (n * m - n)) :=
      eisensteinNorm_pos_of_ne_zero hnz
    have h3n : (9 : ℤ) ≤ (3 : ℤ) ^ n := by
      calc (9 : ℤ) = (3 : ℤ) ^ 2 := by norm_num
        _ ≤ (3 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) hn2
    have hle4 := norm_unit_sub_one_le_four hq_unit
    nlinarith

/-! ### Structural Reduction and Euler's Lemma Analogue -/

private lemma contradiction_of_sigma_prime_pow_ge_three_pow_succ {k t : ℕ}
    {ρ δ : EisensteinInt} (hk : 2 ≤ k) (ht : 1 ≤ t) (hρ : Prime ρ) (hδ0 : δ ≠ 0)
    (hndvd_τδ : ¬ tauOmega ∣ δ) (hndvd_τρ : ¬ tauOmega ∣ ρ) (hcop_ρδ : IsRelPrime (ρ ^ t) δ)
    (hρ_norm : EisensteinInt.eisensteinNorm ρ = tauMersenneNorm tauOmega k)
    (him : (EisensteinInt.toComplex (primaryAssoc ρ)).im ≤
      (EisensteinInt.toComplex (primaryAssoc ρ)).re - 1)
    (hadd :
      EisensteinInt.eisensteinNorm ρ + 2 * (primaryAssoc ρ).re - (primaryAssoc ρ).im + 1 =
        (3 : ℤ) ^ k + 1)
    (hnp : IsTauNormPerfect tauOmega (tauOmega ^ (k - 1) * (ρ ^ t * δ))) : False := by
  have hndvd_prod : ¬ tauOmega ∣ ρ ^ t * δ := by
    intro h
    rcases prime_tauOmega.dvd_or_dvd h with h1 | h2
    · exact hndvd_τρ (prime_tauOmega.dvd_of_dvd_pow h1)
    · exact hndvd_τδ h2
  obtain ⟨_, hnorm⟩ := tauNormPerfect_pow_mul_norm_eq (by omega) hndvd_prod hnp
  have hρt0 : ρ ^ t ≠ 0 := pow_ne_zero t hρ.ne_zero
  rw [sigma_mul_of_coprime hcop_ρδ, norm_mul_complete, norm_mul_complete] at hnorm
  have hge := (eisensteinNorm_sigma_prime_pow_ge_of_im_le hρ ht him).1
  rw [hadd] at hge
  have hpow_eq :
      tauMersenneNorm tauOmega k * EisensteinInt.eisensteinNorm (ρ ^ (t - 1)) =
        EisensteinInt.eisensteinNorm (ρ ^ t) := by
    rw [show ρ ^ t = ρ * ρ ^ (t - 1) by rw [← pow_succ', Nat.sub_add_cancel ht],
      norm_mul_complete, hρ_norm]
  have hAk_pos : 0 < tauMersenneNorm tauOmega k := by
    have hlt := one_lt_tauMersenneNorm_tauOmega hk; omega
  have hρ_am1_pos : 0 < EisensteinInt.eisensteinNorm (ρ ^ (t - 1)) :=
    eisensteinNorm_pos_of_ne_zero (pow_ne_zero (t - 1) hρ.ne_zero)
  have hδ_pos : 0 < EisensteinInt.eisensteinNorm δ := eisensteinNorm_pos_of_ne_zero hδ0
  have hδ_le := (eisensteinNorm_le_eisensteinNorm_sigma hδ0).1
  have hsig_pos : 0 < EisensteinInt.eisensteinNorm (sigma (ρ ^ t)) :=
    eisensteinNorm_pos_of_ne_zero (sigma_ne_zero_of_ne_zero hρt0)
  have h1 := mul_le_mul_of_nonneg_right hge hδ_pos.le
  have h2 := mul_le_mul_of_nonneg_left hδ_le hsig_pos.le
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hAk_pos.le
  rw [← mul_assoc, hnorm, ← hpow_eq] at h4
  set M : ℤ :=
    tauMersenneNorm tauOmega k * EisensteinInt.eisensteinNorm (ρ ^ (t - 1)) *
      EisensteinInt.eisensteinNorm δ
  have hM_pos : 0 < M := mul_pos (mul_pos hAk_pos hρ_am1_pos) hδ_pos
  have hM_ineq : M * ((3 : ℤ) ^ k + 1) ≤ M * (3 : ℤ) ^ k := by linarith
  have hlt := le_of_mul_le_mul_left hM_ineq hM_pos
  omega

private lemma eliminate_two_tauNormPerfect {t : ℕ} {ρ δ : EisensteinInt} (ht : 1 ≤ t)
    (hρ : Prime ρ) (hδ0 : δ ≠ 0) (hndvd_τδ : ¬ tauOmega ∣ δ) (hndvd_τρ : ¬ tauOmega ∣ ρ)
    (hcop_ρδ : IsRelPrime (ρ ^ t) δ) (hρ_norm : EisensteinInt.eisensteinNorm ρ = 7)
    (hre_int : 3 ≤ 2 * (primaryAssoc ρ).re - (primaryAssoc ρ).im - 1)
    (hnp : IsTauNormPerfect tauOmega (tauOmega ^ 1 * (ρ ^ t * δ))) : False := by
  have hndvd_prod : ¬ tauOmega ∣ ρ ^ t * δ := by
    intro h
    rcases prime_tauOmega.dvd_or_dvd h with h1 | h2
    · exact hndvd_τρ (prime_tauOmega.dvd_of_dvd_pow h1)
    · exact hndvd_τδ h2
  obtain ⟨_, hnorm⟩ := tauNormPerfect_pow_mul_norm_eq (k := 2) (by decide) hndvd_prod hnp
  have hρt0 : ρ ^ t ≠ 0 := pow_ne_zero t hρ.ne_zero
  rw [sigma_mul_of_coprime hcop_ρδ, norm_mul_complete, norm_mul_complete] at hnorm
  have hA2 : tauMersenneNorm tauOmega 2 = 7 := by
    rw [tauMersenneNorm_def, tauMersenne_tauOmega_two, EisensteinInt.eisensteinNorm_def]; decide
  have hgt := eisensteinNorm_sigma_prime_pow_gt hρ ht
  have hρ_am1_pos : 0 < EisensteinInt.eisensteinNorm (ρ ^ (t - 1)) :=
    eisensteinNorm_pos_of_ne_zero (pow_ne_zero (t - 1) hρ.ne_zero)
  have hgt10 :
      EisensteinInt.eisensteinNorm (ρ ^ (t - 1)) * 10 ≤
        EisensteinInt.eisensteinNorm (sigma (ρ ^ t)) := by
    nlinarith
  have hpow_eq :
      7 * EisensteinInt.eisensteinNorm (ρ ^ (t - 1)) = EisensteinInt.eisensteinNorm (ρ ^ t) := by
    rw [show ρ ^ t = ρ * ρ ^ (t - 1) by rw [← pow_succ', Nat.sub_add_cancel ht],
      norm_mul_complete, hρ_norm]
  have hδ_pos : 0 < EisensteinInt.eisensteinNorm δ := eisensteinNorm_pos_of_ne_zero hδ0
  have hδ_le := (eisensteinNorm_le_eisensteinNorm_sigma hδ0).1
  have hsig_pos : 0 < EisensteinInt.eisensteinNorm (sigma (ρ ^ t)) :=
    eisensteinNorm_pos_of_ne_zero (sigma_ne_zero_of_ne_zero hρt0)
  have h1 := mul_le_mul_of_nonneg_right hgt10 hδ_pos.le
  have h2 := mul_le_mul_of_nonneg_left hδ_le hsig_pos.le
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by decide : (0 : ℤ) ≤ 7)
  rw [← mul_assoc, ← hA2, hnorm, hA2, ← hpow_eq] at h3
  set M : ℤ := 7 * EisensteinInt.eisensteinNorm (ρ ^ (t - 1)) * EisensteinInt.eisensteinNorm δ
  have hM_pos : 0 < M := mul_pos (mul_pos (by decide) hρ_am1_pos) hδ_pos
  have hM_ineq : M * 10 ≤ M * 9 := by linarith
  have hlt := le_of_mul_le_mul_left hM_ineq hM_pos
  omega

private lemma prime_mod_twelve_cases {p : ℕ} (hp : p.Prime)
    (hmod : p % 12 = 0 ∨ p % 12 = 1 ∨ p % 12 = 2 ∨ p % 12 = 10 ∨ p % 12 = 11) :
    p = 2 ∨ p % 12 = 1 ∨ p % 12 = 11 := by
  rcases hmod with h | h | h | h | h
  · have h12 : 12 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).mp h12 with h1 | h12_eq
    · omega
    · subst h12_eq; exact absurd hp (by decide)
  · exact Or.inr (Or.inl h)
  · by_cases hp2 : p = 2
    · exact Or.inl hp2
    · have h2 : 2 ∣ p := by omega
      rcases (Nat.dvd_prime hp).mp h2 with h1 | hself <;> omega
  · have h2 : 2 ∣ p := by omega
    rcases (Nat.dvd_prime hp).mp h2 with h1 | hself <;> omega
  · exact Or.inr (Or.inr h)

private lemma form_of_tauNormPerfect_exact {k : ℕ} {μ : EisensteinInt}
    (hk : 2 ≤ k) (hndvd : ¬ tauOmega ∣ μ)
    (hnp : IsTauNormPerfect tauOmega (tauOmega ^ (k - 1) * μ)) :
    ∃ (p t : ℕ) (ε δ : EisensteinInt),
      p.Prime ∧ 1 ≤ t ∧ IsUnit ε ∧ ¬ tauOmega ∣ δ ∧ Prime (tauMersenne tauOmega p) ∧
        ((p % 12 = 1 ∧ IsRelPrime (tauMersenne tauOmega p) δ ∧
            tauOmega ^ (k - 1) * μ = ε * tauOmega ^ (p - 1) * tauMersenne tauOmega p ^ t * δ) ∨
          (p % 12 = 11 ∧ IsRelPrime (star (tauMersenne tauOmega p)) δ ∧
            tauOmega ^ (k - 1) * μ =
              ε * tauOmega ^ (p - 1) * star (tauMersenne tauOmega p) ^ t * δ)) := by
  have hmod_all := corollary_elimination hndvd hnp
  obtain ⟨hdvd_or, hMk_prime, hstarMk_prime⟩ := mk_prime_of_tauNormPerfect hk hndvd hnp
  have hk_prime : k.Prime := prime_of_prime_tauMersenne hMk_prime
  have hk_cases := prime_mod_twelve_cases hk_prime hmod_all
  have hμ0 : μ ≠ 0 := right_ne_zero_of_mul hnp.ne_zero
  have hdvd_mu : tauMersenne tauOmega k ∣ μ ∨ star (tauMersenne tauOmega k) ∣ μ := by
    rcases hdvd_or with h | h
    · left
      rcases hMk_prime.dvd_or_dvd h with hτ | hμ
      · exact absurd (hMk_prime.dvd_of_dvd_pow hτ)
          (prime_not_dvd_tauOmega hMk_prime (not_tauOmega_dvd_tauMersenne k))
      · exact hμ
    · right
      rcases hstarMk_prime.dvd_or_dvd h with hτ | hμ
      · exact absurd (hstarMk_prime.dvd_of_dvd_pow hτ)
          (prime_not_dvd_tauOmega hstarMk_prime (not_tauOmega_dvd_star_tauMersenne k))
      · exact hμ
  rcases hk_cases with rfl | hm1 | hm11
  · exfalso
    rcases hdvd_mu with h | h
    · obtain ⟨t, δ, ht, _, hcop, rfl⟩ := exists_pow_mul_not_dvd_of_dvd hMk_prime hμ0 h
      have hδ0 : δ ≠ 0 := right_ne_zero_of_mul hμ0
      have hM2_first : InFirstSextant (tauMersenne tauOmega 2) := by
        rw [inFirstSextant_iff_coords, tauMersenne_tauOmega_two]; decide
      have hprim : primaryAssoc (tauMersenne tauOmega 2) = ⟨3, 1⟩ := by
        rw [← tauMersenne_tauOmega_two]
        exact primaryAssoc_eq_self (isPrimary_of_prime_inFirstSextant hMk_prime hM2_first)
      have hre : 3 ≤ 2 * (primaryAssoc (tauMersenne tauOmega 2)).re -
          (primaryAssoc (tauMersenne tauOmega 2)).im - 1 := by
        rw [hprim]; decide
      have hnorm2 : EisensteinInt.eisensteinNorm (tauMersenne tauOmega 2) = 7 := by
        rw [tauMersenne_tauOmega_two, EisensteinInt.eisensteinNorm_def]; decide
      exact eliminate_two_tauNormPerfect ht hMk_prime hδ0
        (not_tauOmega_dvd_of_dvd hndvd (dvd_mul_left _ _))
        (not_tauOmega_dvd_tauMersenne 2) hcop hnorm2 hre hnp
    · obtain ⟨t, δ, ht, _, hcop, rfl⟩ :=
        exists_pow_mul_not_dvd_of_dvd hstarMk_prime hμ0 h
      have hδ0 : δ ≠ 0 := right_ne_zero_of_mul hμ0
      have hsM2_eq : star (tauMersenne tauOmega 2) = ⟨2, -1⟩ := by
        rw [tauMersenne_tauOmega_two]; ext <;> decide
      have hprim : primaryAssoc (star (tauMersenne tauOmega 2)) = ⟨3, 2⟩ := by
        have hu : IsUnit (1 + QuadraticAlgebra.omega : EisensteinInt) :=
          (eisenstein_units_six _).mpr (by simp)
        have hmul : (star (tauMersenne tauOmega 2)) * (1 + QuadraticAlgebra.omega) = ⟨3, 2⟩ := by
          rw [hsM2_eq]; ext <;> decide
        have hfirst : InFirstSextant (⟨3, 2⟩ : EisensteinInt) :=
          (inFirstSextant_iff_coords _).mpr (by decide)
        have hp32 : Prime (⟨3, 2⟩ : EisensteinInt) := by
          rw [← hmul, mul_comm]
          exact prime_unit_mul hu hstarMk_prime
        exact primaryAssoc_eq_of_isPrimary_associated
          (isPrimary_of_prime_inFirstSextant hp32 hfirst) ⟨hu.unit, hmul⟩
      have hre : 3 ≤ 2 * (primaryAssoc (star (tauMersenne tauOmega 2))).re -
          (primaryAssoc (star (tauMersenne tauOmega 2))).im - 1 := by
        rw [hprim]; decide
      have hnorm2 : EisensteinInt.eisensteinNorm (star (tauMersenne tauOmega 2)) = 7 := by
        rw [EisensteinInt.eisensteinNorm_star, tauMersenne_tauOmega_two,
          EisensteinInt.eisensteinNorm_def]
        decide
      exact eliminate_two_tauNormPerfect ht hstarMk_prime hδ0
        (not_tauOmega_dvd_of_dvd hndvd (dvd_mul_left _ _))
        (not_tauOmega_dvd_star_tauMersenne 2) hcop hnorm2 hre hnp
  · rcases hdvd_mu with h | h
    · obtain ⟨t, δ, ht, hndvd_Mp, hcop, rfl⟩ := exists_pow_mul_not_dvd_of_dvd hMk_prime hμ0 h
      refine ⟨k, t, 1, δ, hk_prime, ht, isUnit_one,
        not_tauOmega_dvd_of_dvd hndvd (dvd_mul_left _ _), hMk_prime,
        Or.inl ⟨hm1, ?_, by ring⟩⟩
      simpa using isRelPrime_prime_pow_left hMk_prime hndvd_Mp 1
    · exfalso
      obtain ⟨t, δ, ht, _, hcop, rfl⟩ := exists_pow_mul_not_dvd_of_dvd hstarMk_prime hμ0 h
      have hδ0 : δ ≠ 0 := right_ne_zero_of_mul hμ0
      have hprim := primaryAssoc_star_tauMersenne_mod_one hMk_prime hm1
      set c : ℤ := (3 : ℤ) ^ (6 * (k / 12))
      have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
      have him : (EisensteinInt.toComplex (primaryAssoc (star (tauMersenne tauOmega k)))).im ≤
          (EisensteinInt.toComplex (primaryAssoc (star (tauMersenne tauOmega k)))).re - 1 := by
        rw [hprim]
        exact toComplex_im_le_re_sub_one_of_coords (by dsimp only; omega) (by dsimp only; omega)
      have hAk : tauMersenneNorm tauOmega k =
          1 + (3 : ℤ) ^ k - (3 : ℤ) ^ ((1 + k) / 2) :=
        (tauMersenneNorm_tauOmega_mod_twelve (by omega : 1 ≤ k)).2.1 hm1
      have h3c : (3 : ℤ) ^ ((1 + k) / 2) = 3 * c := by
        rw [show (1 + k) / 2 = 6 * (k / 12) + 1 by omega, pow_succ']
      have hadd :
          EisensteinInt.eisensteinNorm (star (tauMersenne tauOmega k)) +
              2 * (primaryAssoc (star (tauMersenne tauOmega k))).re -
              (primaryAssoc (star (tauMersenne tauOmega k))).im + 1 =
            (3 : ℤ) ^ k + 1 := by
        rw [EisensteinInt.eisensteinNorm_star, ← tauMersenneNorm_def, hAk, h3c, hprim]
        dsimp only
        ring
      exact contradiction_of_sigma_prime_pow_ge_three_pow_succ hk ht hstarMk_prime hδ0
        (not_tauOmega_dvd_of_dvd hndvd (dvd_mul_left _ _))
        (not_tauOmega_dvd_star_tauMersenne k) hcop
        (by rw [EisensteinInt.eisensteinNorm_star, tauMersenneNorm_def]) him hadd hnp
  · rcases hdvd_mu with h | h
    · exfalso
      obtain ⟨t, δ, ht, _, hcop, rfl⟩ := exists_pow_mul_not_dvd_of_dvd hMk_prime hμ0 h
      have hδ0 : δ ≠ 0 := right_ne_zero_of_mul hμ0
      have hprim := primaryAssoc_tauMersenne_mod_eleven hMk_prime hm11
      set c : ℤ := (3 : ℤ) ^ (6 * (k / 12))
      have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
      have him : (EisensteinInt.toComplex (primaryAssoc (tauMersenne tauOmega k))).im ≤
          (EisensteinInt.toComplex (primaryAssoc (tauMersenne tauOmega k))).re - 1 := by
        rw [hprim]
        exact toComplex_im_le_re_sub_one_of_coords (by dsimp only; omega) (by dsimp only; omega)
      have hAk : tauMersenneNorm tauOmega k =
          1 + (3 : ℤ) ^ k - (3 : ℤ) ^ ((1 + k) / 2) :=
        (tauMersenneNorm_tauOmega_mod_twelve (by omega : 1 ≤ k)).2.2.2.2.2.2.2.2.2.2.2 hm11
      have h729c : (3 : ℤ) ^ ((1 + k) / 2) = 729 * c := by
        rw [show (1 + k) / 2 = 6 * (k / 12) + 6 by omega, pow_add]
        norm_num [c]
        ring
      have hadd :
          EisensteinInt.eisensteinNorm (tauMersenne tauOmega k) +
              2 * (primaryAssoc (tauMersenne tauOmega k)).re -
              (primaryAssoc (tauMersenne tauOmega k)).im + 1 =
            (3 : ℤ) ^ k + 1 := by
        rw [← tauMersenneNorm_def, hAk, h729c, hprim]
        dsimp only
        ring
      exact contradiction_of_sigma_prime_pow_ge_three_pow_succ hk ht hMk_prime hδ0
        (not_tauOmega_dvd_of_dvd hndvd (dvd_mul_left _ _))
        (not_tauOmega_dvd_tauMersenne k) hcop (tauMersenneNorm_def _ _).symm him hadd hnp
    · obtain ⟨t, δ, ht, hndvd_sMp, hcop, rfl⟩ :=
        exists_pow_mul_not_dvd_of_dvd hstarMk_prime hμ0 h
      refine ⟨k, t, 1, δ, hk_prime, ht, isUnit_one,
        not_tauOmega_dvd_of_dvd hndvd (dvd_mul_left _ _), hMk_prime,
        Or.inr ⟨hm11, ?_, by ring⟩⟩
      simpa using isRelPrime_prime_pow_left hstarMk_prime hndvd_sMp 1

/-- Lemma 3.9 (structural reduction): if $k \ge 2$ and $\tau^{k-1}\mu$ is $\tau$-norm-perfect for
$\tau = \omega + 2$, then for some prime $p$, $t \ge 1$, unit $\varepsilon$, and $\delta$ with
$\tau \nmid \delta$, $M_p$ is prime and $\tau^{k-1}\mu$ factors as
$\varepsilon \tau^{p-1} M_p^t \delta$ ($p \equiv 1 \pmod{12}$ with $(M_p, \delta) = 1$) or
$\varepsilon \tau^{p-1} \overline{M_p}^t \delta$ ($p \equiv 11 \pmod{12}$ with
$(\overline{M_p}, \delta) = 1$). -/
theorem form_of_tauNormPerfect {k : ℕ} {μ : EisensteinInt}
    (hk : 2 ≤ k) (hnp : IsTauNormPerfect tauOmega (tauOmega ^ (k - 1) * μ)) :
    ∃ (p t : ℕ) (ε δ : EisensteinInt),
      p.Prime ∧ 1 ≤ t ∧ IsUnit ε ∧ ¬ tauOmega ∣ δ ∧ Prime (tauMersenne tauOmega p) ∧
        ((p % 12 = 1 ∧ IsRelPrime (tauMersenne tauOmega p) δ ∧
            tauOmega ^ (k - 1) * μ = ε * tauOmega ^ (p - 1) * tauMersenne tauOmega p ^ t * δ) ∨
          (p % 12 = 11 ∧ IsRelPrime (star (tauMersenne tauOmega p)) δ ∧
            tauOmega ^ (k - 1) * μ =
              ε * tauOmega ^ (p - 1) * star (tauMersenne tauOmega p) ^ t * δ)) := by
  obtain ⟨m, μ', _, hndvd', _, hfac⟩ :=
    exists_pow_mul_not_dvd_of_dvd prime_tauOmega hnp.ne_zero
      (dvd_mul_of_dvd_left (dvd_pow_self tauOmega (by omega)) μ)
  have hnp' : IsTauNormPerfect tauOmega (tauOmega ^ ((m + 1) - 1) * μ') := by
    simpa [← hfac] using hnp
  obtain ⟨p, t, ε, δ, hp, ht, hε, hndvd_δ, hMp, hcases⟩ :=
    form_of_tauNormPerfect_exact (k := m + 1) (by omega) hndvd' hnp'
  refine ⟨p, t, ε, δ, hp, ht, hε, hndvd_δ, hMp, ?_⟩
  simpa [← hfac] using hcases

private lemma euler_analogue_collapse {p t : ℕ} {ε₁ ρ δ : EisensteinInt}
    (hp : 2 ≤ p) (ht : 1 ≤ t) (hε₁ : IsUnit ε₁) (hρ : Prime ρ) (hndvd_τδ : ¬ tauOmega ∣ δ)
    (hndvd_τρ : ¬ tauOmega ∣ ρ) (hcop_ρδ : IsRelPrime ρ δ)
    (hρ_norm : EisensteinInt.eisensteinNorm ρ = tauMersenneNorm tauOmega p)
    (him : (EisensteinInt.toComplex (primaryAssoc ρ)).im ≤
      (EisensteinInt.toComplex (primaryAssoc ρ)).re - 1)
    (hsig1 : EisensteinInt.eisensteinNorm (sigma ρ) = (3 : ℤ) ^ p)
    (hnp : IsTauNormPerfect tauOmega (ε₁ * tauOmega ^ (p - 1) * ρ ^ t * δ)) :
    t = 1 ∧ IsUnit δ := by
  have hη0 := hnp.ne_zero
  have hδ0 : δ ≠ 0 := right_ne_zero_of_mul hη0
  have hρt0 : ρ ^ t ≠ 0 := pow_ne_zero t hρ.ne_zero
  have hndvd_ρδ : ¬ ρ ∣ δ := fun h ↦ hρ.not_isUnit (hcop_ρδ dvd_rfl h)
  have hcop_ρtδ : IsRelPrime (ρ ^ t) δ := isRelPrime_prime_pow_left hρ hndvd_ρδ t
  have hndvd_τ_prod : ¬ tauOmega ∣ ρ ^ t * δ := by
    intro h
    rcases prime_tauOmega.dvd_or_dvd h with h1 | h2
    · exact hndvd_τρ (prime_tauOmega.dvd_of_dvd_pow h1)
    · exact hndvd_τδ h2
  have hcop_τ : IsRelPrime (tauOmega ^ (p - 1)) (ρ ^ t * δ) :=
    isRelPrime_prime_pow_left prime_tauOmega hndvd_τ_prod (p - 1)
  have hsig :
      sigma (ε₁ * tauOmega ^ (p - 1) * ρ ^ t * δ) =
        tauMersenne tauOmega p * sigma (ρ ^ t) * sigma δ := by
    rw [show ε₁ * tauOmega ^ (p - 1) * ρ ^ t * δ =
        ε₁ * (tauOmega ^ (p - 1) * (ρ ^ t * δ)) by ring,
      sigma_unit_mul hε₁, sigma_mul_of_coprime hcop_τ,
      sigma_mul_of_coprime hcop_ρtδ, ← tauMersenne_def, mul_assoc]
  have hrhs :
      tauOmega * (ε₁ * tauOmega ^ (p - 1) * ρ ^ t * δ) = ε₁ * (tauOmega ^ p * (ρ ^ t * δ)) := by
    rw [show tauOmega * (ε₁ * tauOmega ^ (p - 1) * ρ ^ t * δ) =
        ε₁ * (tauOmega * tauOmega ^ (p - 1) * (ρ ^ t * δ)) by ring,
      ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hnorm_eq := ((isTauNormPerfect_iff _ _).mp hnp).2
  rw [hsig, hrhs, norm_mul_complete, norm_mul_complete, norm_mul_complete,
    norm_mul_complete, norm_mul_complete, (isUnit_iff_norm_eq_one ε₁).mp hε₁, one_mul,
    ← tauMersenneNorm_def, eisensteinNorm_tauOmega_pow] at hnorm_eq
  have hge := eisensteinNorm_sigma_prime_pow_ge_of_im_le hρ ht him
  have hge1 := (eisensteinNorm_sigma_prime_pow_ge_of_im_le hρ (k := 1) le_rfl him).2.mpr rfl
  simp only [Nat.sub_self, pow_zero, EisensteinInt.eisensteinNorm_one, one_mul, pow_one] at hge1
  rw [hsig1] at hge1
  rw [← hge1] at hge
  have hpow_ρ :
      EisensteinInt.eisensteinNorm (ρ ^ t) =
        EisensteinInt.eisensteinNorm ρ * EisensteinInt.eisensteinNorm (ρ ^ (t - 1)) := by
    rw [show ρ ^ t = ρ * ρ ^ (t - 1) by rw [← pow_succ', Nat.sub_add_cancel ht],
      norm_mul_complete]
  rw [hpow_ρ, hρ_norm] at hnorm_eq
  have hAk_pos : 0 < tauMersenneNorm tauOmega p := by
    have hlt := one_lt_tauMersenneNorm_tauOmega hp; omega
  have hnorm_cancel :
      EisensteinInt.eisensteinNorm (sigma (ρ ^ t)) * EisensteinInt.eisensteinNorm (sigma δ) =
        EisensteinInt.eisensteinNorm (ρ ^ (t - 1)) * (3 : ℤ) ^ p *
          EisensteinInt.eisensteinNorm δ := by
    have hrearr :
        tauMersenneNorm tauOmega p *
            (EisensteinInt.eisensteinNorm (sigma (ρ ^ t)) *
              EisensteinInt.eisensteinNorm (sigma δ)) =
          tauMersenneNorm tauOmega p *
            (EisensteinInt.eisensteinNorm (ρ ^ (t - 1)) * (3 : ℤ) ^ p *
              EisensteinInt.eisensteinNorm δ) := by
      linarith
    exact mul_left_cancel₀ hAk_pos.ne' hrearr
  have hδ_pos : 0 < EisensteinInt.eisensteinNorm δ := eisensteinNorm_pos_of_ne_zero hδ0
  obtain ⟨hδ_le, hδ_iff⟩ := eisensteinNorm_le_eisensteinNorm_sigma hδ0
  have hsig_pos : 0 < EisensteinInt.eisensteinNorm (sigma (ρ ^ t)) :=
    eisensteinNorm_pos_of_ne_zero (sigma_ne_zero_of_ne_zero hρt0)
  have h1 := mul_le_mul_of_nonneg_right hge.1 hδ_pos.le
  have h2 := mul_le_mul_of_nonneg_left hδ_le hsig_pos.le
  have heq_δ : EisensteinInt.eisensteinNorm (sigma δ) = EisensteinInt.eisensteinNorm δ := by
    have heq :
        EisensteinInt.eisensteinNorm (sigma (ρ ^ t)) * EisensteinInt.eisensteinNorm δ =
          EisensteinInt.eisensteinNorm (sigma (ρ ^ t)) *
            EisensteinInt.eisensteinNorm (sigma δ) := by
      linarith
    exact (mul_left_cancel₀ hsig_pos.ne' heq).symm
  have heq_ρ :
      EisensteinInt.eisensteinNorm (sigma (ρ ^ t)) =
        EisensteinInt.eisensteinNorm (ρ ^ (t - 1)) * (3 : ℤ) ^ p := by
    have heq :
        EisensteinInt.eisensteinNorm (ρ ^ (t - 1)) * (3 : ℤ) ^ p *
            EisensteinInt.eisensteinNorm δ =
          EisensteinInt.eisensteinNorm (sigma (ρ ^ t)) * EisensteinInt.eisensteinNorm δ := by
      linarith
    exact (mul_right_cancel₀ hδ_pos.ne' heq).symm
  exact ⟨hge.2.mp heq_ρ, hδ_iff.mp heq_δ⟩

private lemma euler_analogue_tauNormPerfect_exact {k : ℕ} {μ : EisensteinInt}
    (hk : 2 ≤ k) (hndvd : ¬ tauOmega ∣ μ)
    (hnp : IsTauNormPerfect tauOmega (tauOmega ^ (k - 1) * μ)) :
    ∃ (p : ℕ) (ε : EisensteinInt),
      p.Prime ∧ IsUnit ε ∧ Prime (tauMersenne tauOmega p) ∧
        ((p % 12 = 1 ∧ tauOmega ^ (k - 1) * μ = ε * tauOmega ^ (p - 1) * tauMersenne tauOmega p) ∨
          (p % 12 = 11 ∧
            tauOmega ^ (k - 1) * μ =
              ε * tauOmega ^ (p - 1) * star (tauMersenne tauOmega p))) := by
  obtain ⟨p, t, ε₁, δ, hp, ht, hε₁, hndvd_δ, hMp, hcases⟩ :=
    form_of_tauNormPerfect_exact hk hndvd hnp
  have hp2 := two_le_of_prime_tauMersenne hMp
  rcases hcases with ⟨hm1, hcop, hη⟩ | ⟨hm11, hcop, hη⟩
  · have hprim := (tauMersenne_tauOmega_inSextant_five hMp hm1).2
    have hpow1 := tauOmega_pow_sub_one_mod_one hm1
    have hq_pos : 1 ≤ p / 12 := by omega
    have h3_ge : (4 : ℤ) ≤ (3 : ℤ) ^ (6 * (p / 12)) := by
      calc (4 : ℤ) ≤ 729 := by norm_num
        _ = (3 : ℤ) ^ 6 := by norm_num
        _ ≤ (3 : ℤ) ^ (6 * (p / 12)) := pow_le_pow_right₀ (by norm_num) (by omega)
    have him : (EisensteinInt.toComplex (primaryAssoc (tauMersenne tauOmega p))).im ≤
        (EisensteinInt.toComplex (primaryAssoc (tauMersenne tauOmega p))).re - 1 := by
      rw [hprim, hpow1]
      exact toComplex_im_le_re_sub_one_of_coords (by dsimp only; omega) (by dsimp only; omega)
    have hsig1 : EisensteinInt.eisensteinNorm (sigma (tauMersenne tauOmega p)) = (3 : ℤ) ^ p := by
      rw [sigma_prime hMp, hprim, add_sub_cancel, eisensteinNorm_tauOmega_pow]
    have hnp' :
        IsTauNormPerfect tauOmega (ε₁ * tauOmega ^ (p - 1) * tauMersenne tauOmega p ^ t * δ) :=
      hη ▸ hnp
    obtain ⟨ht1, hδu⟩ := euler_analogue_collapse hp2 ht hε₁ hMp hndvd_δ
      (not_tauOmega_dvd_tauMersenne p) hcop (tauMersenneNorm_def _ _).symm him hsig1 hnp'
    subst ht1
    refine ⟨p, ε₁ * δ, hp, hε₁.mul hδu, hMp, Or.inl ⟨hm1, ?_⟩⟩
    rw [hη, pow_one]
    ring
  · have hprim := (star_tauMersenne_tauOmega_inSextant_one hMp hm11).2
    have hpow11 := star_tauOmega_pow_sub_one_mod_eleven hm11
    have hc : 1 ≤ (3 : ℤ) ^ (6 * (p / 12)) := one_le_pow₀ (by norm_num)
    have him : (EisensteinInt.toComplex (primaryAssoc (star (tauMersenne tauOmega p)))).im ≤
        (EisensteinInt.toComplex (primaryAssoc (star (tauMersenne tauOmega p)))).re - 1 := by
      rw [hprim, hpow11]
      exact toComplex_im_le_re_sub_one_of_coords (by dsimp only; omega) (by dsimp only; omega)
    have hstar_prime : Prime (star (tauMersenne tauOmega p)) := prime_star_iff.mpr hMp
    have hsig1 :
        EisensteinInt.eisensteinNorm (sigma (star (tauMersenne tauOmega p))) = (3 : ℤ) ^ p := by
      rw [sigma_prime hstar_prime, hprim, add_sub_cancel, eisensteinNorm_pow,
        EisensteinInt.eisensteinNorm_star, eisensteinNorm_tauOmega]
    have hnp' : IsTauNormPerfect tauOmega
        (ε₁ * tauOmega ^ (p - 1) * star (tauMersenne tauOmega p) ^ t * δ) := hη ▸ hnp
    obtain ⟨ht1, hδu⟩ := euler_analogue_collapse hp2 ht hε₁ hstar_prime hndvd_δ
      (not_tauOmega_dvd_star_tauMersenne p) hcop
      (by rw [EisensteinInt.eisensteinNorm_star, tauMersenneNorm_def]) him hsig1 hnp'
    subst ht1
    refine ⟨p, ε₁ * δ, hp, hε₁.mul hδu, hMp, Or.inr ⟨hm11, ?_⟩⟩
    rw [hη, pow_one]
    ring

/-- Lemma 3.10 (Analogue of Euler's Lemma, Section 3): if $k \ge 2$ and $\tau^{k-1}\mu$ is
$\tau$-norm-perfect for $\tau = \omega + 2$, then for some prime $p$, $M_p$ prime, and unit
$\varepsilon$, either $\tau^{k-1}\mu = \varepsilon \tau^{p-1} M_p$ with $p \equiv 1 \pmod{12}$
or $\tau^{k-1}\mu = \varepsilon \tau^{p-1} \overline{M_p}$ with $p \equiv 11 \pmod{12}$. -/
theorem euler_analogue_tauNormPerfect {k : ℕ} {μ : EisensteinInt}
    (hk : 2 ≤ k) (hnp : IsTauNormPerfect tauOmega (tauOmega ^ (k - 1) * μ)) :
    ∃ (p : ℕ) (ε : EisensteinInt),
      p.Prime ∧ IsUnit ε ∧ Prime (tauMersenne tauOmega p) ∧
        ((p % 12 = 1 ∧ tauOmega ^ (k - 1) * μ = ε * tauOmega ^ (p - 1) * tauMersenne tauOmega p) ∨
          (p % 12 = 11 ∧
            tauOmega ^ (k - 1) * μ =
              ε * tauOmega ^ (p - 1) * star (tauMersenne tauOmega p))) := by
  obtain ⟨m, μ', _, hndvd', _, hfac⟩ :=
    exists_pow_mul_not_dvd_of_dvd prime_tauOmega hnp.ne_zero
      (dvd_mul_of_dvd_left (dvd_pow_self tauOmega (by omega)) μ)
  have hnp' : IsTauNormPerfect tauOmega (tauOmega ^ ((m + 1) - 1) * μ') := by
    simpa [← hfac] using hnp
  obtain ⟨p, ε, hp, hε, hMp, hcases⟩ :=
    euler_analogue_tauNormPerfect_exact (k := m + 1) (by omega) hndvd' hnp'
  refine ⟨p, ε, hp, hε, hMp, ?_⟩
  simpa [← hfac] using hcases

/-! ### Euclid–Euler Theorems and Imprimitive Nonexistence -/

/-- Theorem 3.11 (Euclid–Euler theorem for $(\omega + 2)$-norm-perfect Eisenstein integers):
$\eta$ is $\tau$-norm-perfect and divisible by $\tau = \omega + 2$ if and only if
$\eta = \varepsilon \tau^{p-1} M_p$ ($p \equiv 1 \pmod{12}$) or
$\eta = \varepsilon \tau^{p-1} \overline{M_p}$ ($p \equiv 11 \pmod{12}$) for some unit
$\varepsilon$ and $\tau$-Mersenne prime $M_p$. -/
theorem euclid_euler_tauNormPerfect {η : EisensteinInt} :
    IsTauNormPerfect tauOmega η ∧ tauOmega ∣ η ↔
      ∃ (p : ℕ) (ε : EisensteinInt),
        Prime (tauMersenne tauOmega p) ∧ IsUnit ε ∧
          ((p % 12 = 1 ∧ η = ε * tauOmega ^ (p - 1) * tauMersenne tauOmega p) ∨
            (p % 12 = 11 ∧ η = ε * tauOmega ^ (p - 1) * star (tauMersenne tauOmega p))) := by
  constructor
  · rintro ⟨hnp, ⟨μ, rfl⟩⟩
    have hnp' : IsTauNormPerfect tauOmega (tauOmega ^ (2 - 1) * μ) := by
      simpa using hnp
    obtain ⟨p, ε, _, hε, hMp, hcases⟩ := euler_analogue_tauNormPerfect (k := 2) le_rfl hnp'
    refine ⟨p, ε, hMp, hε, ?_⟩
    simpa using hcases
  · rintro ⟨p, ε, hMp, hε, ⟨hm1, rfl⟩ | ⟨hm11, rfl⟩⟩
    · have hp2 := two_le_of_prime_tauMersenne hMp
      refine ⟨(euclid_analogue_tauNormPerfect hMp hε).1 hm1, ?_⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self tauOmega (by omega)) _) _
    · have hp2 := two_le_of_prime_tauMersenne hMp
      refine ⟨(euclid_analogue_tauNormPerfect hMp hε).2 hm11, ?_⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self tauOmega (by omega)) _) _

/-- Predicate expressing that $\eta$ is an imprimitive $\tau$-norm-perfect number: $\eta$ is
$\tau$-norm-perfect and factors as $\eta = \alpha \delta$ where $\delta$ is also
$\tau$-norm-perfect and $\alpha$ is a non-unit. -/
def IsImprimitiveTauNormPerfect (τ η : EisensteinInt) : Prop :=
  IsTauNormPerfect τ η ∧
    ∃ δ α : EisensteinInt, IsTauNormPerfect τ δ ∧ ¬ IsUnit α ∧ η = α * δ

/-- Unfolding characterization of `IsImprimitiveTauNormPerfect`. -/
@[simp, grind =] theorem isImprimitiveTauNormPerfect_iff (τ η : EisensteinInt) :
    IsImprimitiveTauNormPerfect τ η ↔
      IsTauNormPerfect τ η ∧
        ∃ δ α : EisensteinInt, IsTauNormPerfect τ δ ∧ ¬ IsUnit α ∧ η = α * δ :=
  Iff.rfl

/-- Characterization of `IsImprimitiveTauNormPerfect` in terms of a non-associate
$\tau$-norm-perfect divisor $\delta \mid \eta$. -/
theorem isImprimitiveTauNormPerfect_iff_dvd_not_associated (τ η : EisensteinInt) :
    IsImprimitiveTauNormPerfect τ η ↔
      IsTauNormPerfect τ η ∧
        ∃ δ : EisensteinInt, IsTauNormPerfect τ δ ∧ δ ∣ η ∧ ¬ Associated δ η := by
  constructor
  · rintro ⟨hη, δ, α, hδ, hα_nu, hfac⟩
    refine ⟨hη, δ, hδ, ⟨α, by rw [hfac, mul_comm]⟩, ?_⟩
    rintro ⟨u, hu⟩
    have hmul : δ * (u : EisensteinInt) = δ * α := by rw [hu, hfac, mul_comm]
    have hua : (u : EisensteinInt) = α := mul_left_cancel₀ hδ.ne_zero hmul
    exact hα_nu (hua ▸ u.isUnit)
  · rintro ⟨hη, δ, hδ, ⟨α, hfac⟩, hna⟩
    refine ⟨hη, δ, α, hδ, ?_, by rw [hfac, mul_comm]⟩
    intro hα_u
    exact hna ⟨hα_u.unit, hfac.symm⟩

private lemma dvd_of_dvd_tauOmega_mul {a b : EisensteinInt}
    (hndvd : ¬ tauOmega ∣ a) (hdvd : a ∣ tauOmega * b) : a ∣ b := by
  rcases hdvd with ⟨c, hc⟩
  have hτ : tauOmega ∣ a * c := ⟨b, by rw [hc, mul_comm]⟩
  rcases prime_tauOmega.dvd_or_dvd hτ with h1 | ⟨c', hc'⟩
  · exact absurd h1 hndvd
  · refine ⟨c', mul_left_cancel₀ tauOmega_ne_zero ?_⟩
    rw [hc, hc']
    ring

private lemma dvd_of_dvd_tauOmega_pow_mul {m : ℕ} {a b : EisensteinInt}
    (hndvd : ¬ tauOmega ∣ a) (hdvd : a ∣ tauOmega ^ m * b) : a ∣ b := by
  induction m with
  | zero => simpa using hdvd
  | succ m ih =>
    apply ih
    apply dvd_of_dvd_tauOmega_mul hndvd
    simpa [pow_succ', mul_assoc] using hdvd

private lemma three_pow_sub_one_lt_tauMersenneNorm {p : ℕ} (hp : 3 ≤ p)
    (hmod : p % 12 = 1 ∨ p % 12 = 11) :
    (3 : ℤ) ^ (p - 1) < tauMersenneNorm tauOmega p := by
  have htab := tauMersenneNorm_tauOmega_mod_twelve (by omega : 1 ≤ p)
  have hAk : tauMersenneNorm tauOmega p = 1 + (3 : ℤ) ^ p - (3 : ℤ) ^ ((1 + p) / 2) := by
    rcases hmod with hm | hm
    · exact htab.2.1 hm
    · exact htab.2.2.2.2.2.2.2.2.2.2.2 hm
  have hle : (3 : ℤ) ^ ((1 + p) / 2) ≤ (3 : ℤ) ^ (p - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3p : (3 : ℤ) ^ p = 3 * (3 : ℤ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  have hpow_nn : (0 : ℤ) ≤ (3 : ℤ) ^ (p - 1) := by positivity
  rw [hAk, h3p]
  linarith

private lemma extract_euclid_euler_factor {η ε : EisensteinInt} {p : ℕ}
    (hMp : Prime (tauMersenne tauOmega p))
    (hcases :
      (p % 12 = 1 ∧ η = ε * tauOmega ^ (p - 1) * tauMersenne tauOmega p) ∨
        (p % 12 = 11 ∧ η = ε * tauOmega ^ (p - 1) * star (tauMersenne tauOmega p))) :
    ∃ ρ : EisensteinInt,
      Prime ρ ∧ ¬ tauOmega ∣ ρ ∧
        EisensteinInt.eisensteinNorm ρ = tauMersenneNorm tauOmega p ∧
        EisensteinInt.eisensteinNorm (sigma ρ) = (3 : ℤ) ^ p ∧
        η = ε * tauOmega ^ (p - 1) * ρ := by
  rcases hcases with ⟨hm1, h⟩ | ⟨hm11, h⟩
  · refine ⟨tauMersenne tauOmega p, hMp, not_tauOmega_dvd_tauMersenne p,
      (tauMersenneNorm_def _ _).symm, ?_, h⟩
    rw [sigma_prime hMp, (tauMersenne_tauOmega_inSextant_five hMp hm1).2, add_sub_cancel,
      eisensteinNorm_tauOmega_pow]
  · have hstar_prime : Prime (star (tauMersenne tauOmega p)) := prime_star_iff.mpr hMp
    refine ⟨star (tauMersenne tauOmega p), hstar_prime, not_tauOmega_dvd_star_tauMersenne p,
      by rw [EisensteinInt.eisensteinNorm_star, tauMersenneNorm_def], ?_, h⟩
    rw [sigma_prime hstar_prime, (star_tauMersenne_tauOmega_inSextant_one hMp hm11).2,
      add_sub_cancel, eisensteinNorm_pow, EisensteinInt.eisensteinNorm_star,
      eisensteinNorm_tauOmega]

/-- Corollary 3.12 (imprimitive nonexistence): there are no imprimitive $(\omega + 2)$-norm-perfect
Eisenstein integers divisible by $\tau = \omega + 2$. -/
theorem no_imprimitive_tauNormPerfect {η : EisensteinInt} (hdvd : tauOmega ∣ η) :
    ¬ IsImprimitiveTauNormPerfect tauOmega η := by
  intro himp
  rw [isImprimitiveTauNormPerfect_iff] at himp
  obtain ⟨hnp, δ, α, hδ, hα_nu, hη_fac⟩ := himp
  obtain ⟨p, ε, hMp, hε, hcases⟩ := euclid_euler_tauNormPerfect.mp ⟨hnp, hdvd⟩
  have hp2 := two_le_of_prime_tauMersenne hMp
  have hp_cases : p % 12 = 1 ∨ p % 12 = 11 := by
    rcases hcases with ⟨hm, _⟩ | ⟨hm, _⟩ <;> [exact Or.inl hm; exact Or.inr hm]
  have hlt_Ap := three_pow_sub_one_lt_tauMersenneNorm (by omega) hp_cases
  obtain ⟨ρp, hρp, _, hρp_norm, hsig_ρp, hη_eq⟩ := extract_euclid_euler_factor hMp hcases
  have hnorm_η :
      EisensteinInt.eisensteinNorm η = (3 : ℤ) ^ (p - 1) * tauMersenneNorm tauOmega p := by
    rw [hη_eq, norm_mul_complete, norm_mul_complete, (isUnit_iff_norm_eq_one ε).mp hε, one_mul,
      eisensteinNorm_tauOmega_pow, hρp_norm]
  by_cases hτδ : tauOmega ∣ δ
  · obtain ⟨q, ε', hMq, hε', hqcases⟩ := euclid_euler_tauNormPerfect.mp ⟨hδ, hτδ⟩
    have hq2 := two_le_of_prime_tauMersenne hMq
    have hq_cases : q % 12 = 1 ∨ q % 12 = 11 := by
      rcases hqcases with ⟨hm, _⟩ | ⟨hm, _⟩ <;> [exact Or.inl hm; exact Or.inr hm]
    have hlt_Aq := three_pow_sub_one_lt_tauMersenneNorm (by omega) hq_cases
    have hAp_lt_3p : tauMersenneNorm tauOmega p < (3 : ℤ) ^ p :=
      tauMersenneNorm_tauOmega_lt_three_pow hp2 (by omega)
    have hAq_lt_3q : tauMersenneNorm tauOmega q < (3 : ℤ) ^ q :=
      tauMersenneNorm_tauOmega_lt_three_pow hq2 (by omega)
    obtain ⟨ρq, hρq, hndvd_ρq, hρq_norm, _, hδ_eq⟩ := extract_euclid_euler_factor hMq hqcases
    have hρq_dvd_η : ρq ∣ η := by
      rw [hη_fac, hδ_eq]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rw [hη_eq] at hρq_dvd_η
    have hρq_dvd_ρp : ρq ∣ ρp := by
      rcases hρq.dvd_or_dvd hρq_dvd_η with h1 | h2
      · rcases hρq.dvd_or_dvd h1 with hε_dvd | hpow_dvd
        · exact absurd (isUnit_of_dvd_unit hε_dvd hε) hρq.not_isUnit
        · exact absurd (hρq.dvd_of_dvd_pow hpow_dvd) (prime_not_dvd_tauOmega hρq hndvd_ρq)
      · exact h2
    have hass : Associated ρq ρp := hρq.associated_of_dvd hρp hρq_dvd_ρp
    have hAq_eq_Ap : tauMersenneNorm tauOmega q = tauMersenneNorm tauOmega p := by
      rw [← hρq_norm, ← hρp_norm]
      rcases hass with ⟨u, hu⟩
      rw [← hu, norm_mul_complete, (isUnit_iff_norm_eq_one u).mp u.isUnit, mul_one]
    have hqp : q = p := by
      rcases lt_trichotomy q p with hlt | heq | hgt
      · have hpow : (3 : ℤ) ^ q ≤ (3 : ℤ) ^ (p - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      · exact heq
      · have hpow : (3 : ℤ) ^ p ≤ (3 : ℤ) ^ (q - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        omega
    rw [hqp] at hδ_eq hρq_norm
    have hnorm_δ :
        EisensteinInt.eisensteinNorm δ = (3 : ℤ) ^ (p - 1) * tauMersenneNorm tauOmega p := by
      rw [hδ_eq, norm_mul_complete, norm_mul_complete, (isUnit_iff_norm_eq_one ε').mp hε',
        one_mul, eisensteinNorm_tauOmega_pow, hρq_norm]
    have hmul_norm :
        (3 : ℤ) ^ (p - 1) * tauMersenneNorm tauOmega p =
          EisensteinInt.eisensteinNorm α * ((3 : ℤ) ^ (p - 1) * tauMersenneNorm tauOmega p) := by
      conv_lhs => rw [← hnorm_η, hη_fac, norm_mul_complete, hnorm_δ]
    have hprod_pos : 0 < (3 : ℤ) ^ (p - 1) * tauMersenneNorm tauOmega p := by
      have hAk_pos : 0 < tauMersenneNorm tauOmega p := by
        have hlt := one_lt_tauMersenneNorm_tauOmega hp2; omega
      positivity
    have hα_norm : EisensteinInt.eisensteinNorm α = 1 := by nlinarith
    exact hα_nu ((isUnit_iff_norm_eq_one α).mpr hα_norm)
  · have hδ_dvd_η : δ ∣ η := ⟨α, by rw [hη_fac, mul_comm]⟩
    rw [hη_eq] at hδ_dvd_η
    have hδ_dvd_pow : δ ∣ tauOmega ^ (p - 1) * ρp := by
      rcases hδ_dvd_η with ⟨c, hc⟩
      rcases hε with ⟨u, rfl⟩
      refine ⟨((u⁻¹ : EisensteinIntˣ) : EisensteinInt) * c, ?_⟩
      have hmul_inv : ((u⁻¹ : EisensteinIntˣ) : EisensteinInt) * (u : EisensteinInt) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc tauOmega ^ (p - 1) * ρp
        _ = (((u⁻¹ : EisensteinIntˣ) : EisensteinInt) * (u : EisensteinInt)) *
              (tauOmega ^ (p - 1) * ρp) := by rw [hmul_inv, one_mul]
        _ = ((u⁻¹ : EisensteinIntˣ) : EisensteinInt) *
              ((u : EisensteinInt) * tauOmega ^ (p - 1) * ρp) := by ring
        _ = ((u⁻¹ : EisensteinIntˣ) : EisensteinInt) * (δ * c) := by rw [hc]
        _ = δ * (((u⁻¹ : EisensteinIntˣ) : EisensteinInt) * c) := by ring
    have hδ_dvd_ρp : δ ∣ ρp := dvd_of_dvd_tauOmega_pow_mul hτδ hδ_dvd_pow
    rcases hδ_dvd_ρp with ⟨c, hc⟩
    rcases hρp.irreducible.isUnit_or_isUnit hc with hδ_u | hc_u
    · have hnorm_δ := ((isTauNormPerfect_iff _ _).mp hδ).2
      rw [sigma_unit hδ_u, EisensteinInt.eisensteinNorm_one, norm_mul_complete,
        eisensteinNorm_tauOmega, (isUnit_iff_norm_eq_one δ).mp hδ_u, mul_one] at hnorm_δ
      omega
    · have hass : Associated δ ρp := ⟨hc_u.unit, hc.symm⟩
      have hnorm_δ := ((isTauNormPerfect_iff _ _).mp hδ).2
      have h3p : (3 : ℤ) ^ p = 3 * (3 : ℤ) ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      rw [sigma_congr hass, hsig_ρp, norm_mul_complete, eisensteinNorm_tauOmega,
        (by rcases hass with ⟨u, hu⟩; rw [← hu, norm_mul_complete,
          (isUnit_iff_norm_eq_one u).mp u.isUnit, mul_one] :
          EisensteinInt.eisensteinNorm δ = EisensteinInt.eisensteinNorm ρp),
        hρp_norm, h3p] at hnorm_δ
      omega

/-- Corollary 3.13 (Euclid–Euler theorem for $(\omega + 2)$-perfect Eisenstein integers): $\eta$
is $\tau$-perfect and divisible by $\tau = \omega + 2$ if and only if $\eta = \tau^{p-1} M_p$ for
a $\tau$-Mersenne prime $M_p$ with $p \equiv 1 \pmod{12}$. -/
theorem euclid_euler_tauPerfect {η : EisensteinInt} :
    IsTauPerfect tauOmega η ∧ tauOmega ∣ η ↔
      ∃ p : ℕ, Prime (tauMersenne tauOmega p) ∧ p % 12 = 1 ∧
        η = tauOmega ^ (p - 1) * tauMersenne tauOmega p := by
  constructor
  · rintro ⟨hperf, hdvd⟩
    obtain ⟨p, ε, hMp, hε, hcases⟩ :=
      euclid_euler_tauNormPerfect.mp ⟨hperf.isTauNormPerfect, hdvd⟩
    have hp2 := two_le_of_prime_tauMersenne hMp
    rcases hcases with ⟨hm1, rfl⟩ | ⟨hm11, rfl⟩
    · have hsig := ((isTauPerfect_iff _ _).mp hperf).2
      rw [mul_assoc ε, sigma_unit_mul hε,
        ((isTauPerfect_iff _ _).mp (isTauPerfect_tauOmega_of_prime_mod_one hMp hm1)).2] at hsig
      have hnz : tauOmega * (tauOmega ^ (p - 1) * tauMersenne tauOmega p) ≠ 0 :=
        mul_ne_zero tauOmega_ne_zero (mul_ne_zero (pow_ne_zero _ tauOmega_ne_zero) hMp.ne_zero)
      have hrearr :
          1 * (tauOmega * (tauOmega ^ (p - 1) * tauMersenne tauOmega p)) =
            ε * (tauOmega * (tauOmega ^ (p - 1) * tauMersenne tauOmega p)) := by
        calc 1 * (tauOmega * (tauOmega ^ (p - 1) * tauMersenne tauOmega p))
          _ = tauOmega * (tauOmega ^ (p - 1) * tauMersenne tauOmega p) := one_mul _
          _ = tauOmega * (ε * (tauOmega ^ (p - 1) * tauMersenne tauOmega p)) := hsig
          _ = ε * (tauOmega * (tauOmega ^ (p - 1) * tauMersenne tauOmega p)) := by ring
      have hε1 : ε = 1 := (mul_right_cancel₀ hnz hrearr).symm
      exact ⟨p, hMp, hm1, by rw [hε1, one_mul]⟩
    · exfalso
      have hstar_prime : Prime (star (tauMersenne tauOmega p)) := prime_star_iff.mpr hMp
      have hcop := isRelPrime_tauOmega_pow_star_tauMersenne (p - 1) p
      have hsig := ((isTauPerfect_iff _ _).mp hperf).2
      rw [mul_assoc ε, sigma_unit_mul hε,
        sigma_mul_of_coprime hcop,
        ← tauMersenne_def, sigma_prime hstar_prime,
        (star_tauMersenne_tauOmega_inSextant_one hMp hm11).2, add_sub_cancel,
        star_tauOmega_eq_mul, mul_pow] at hsig
      have hrearr :
          ((-QuadraticAlgebra.omega : EisensteinInt) ^ p * tauMersenne tauOmega p) *
              tauOmega ^ p =
            (ε * star (tauMersenne tauOmega p)) * tauOmega ^ p := by
        have hpow : tauOmega * (ε * (tauOmega ^ (p - 1) * star (tauMersenne tauOmega p))) =
            (ε * star (tauMersenne tauOmega p)) * tauOmega ^ p := by
          rw [show tauOmega * (ε * (tauOmega ^ (p - 1) * star (tauMersenne tauOmega p))) =
              (ε * star (tauMersenne tauOmega p)) * (tauOmega * tauOmega ^ (p - 1)) by ring,
            ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
        rw [← hpow, ← hsig]
        ring
      have hmul_eq :
          (-QuadraticAlgebra.omega : EisensteinInt) ^ p * tauMersenne tauOmega p =
            ε * star (tauMersenne tauOmega p) :=
        mul_right_cancel₀ (pow_ne_zero p tauOmega_ne_zero) hrearr
      have hω_pow : IsUnit ((-QuadraticAlgebra.omega : EisensteinInt) ^ p) :=
        ((eisenstein_units_six _).mpr (by simp)).pow p
      have hass : Associated (tauMersenne tauOmega p) (star (tauMersenne tauOmega p)) := by
        have h1 := associated_unit_mul_left (tauMersenne tauOmega p) _ hω_pow
        rw [hmul_eq] at h1
        exact h1.symm.trans (associated_unit_mul_left (star (tauMersenne tauOmega p)) _ hε)
      have hprim_eq := primaryAssoc_congr hass
      rw [primaryAssoc_tauMersenne_mod_eleven hMp hm11,
        (star_tauMersenne_tauOmega_inSextant_one hMp hm11).2,
        star_tauOmega_pow_sub_one_mod_eleven hm11] at hprim_eq
      have him_eq := congrArg QuadraticAlgebra.im hprim_eq
      dsimp only at him_eq
      omega
  · rintro ⟨p, hp, hm1, rfl⟩
    have hp2 := two_le_of_prime_tauMersenne hp
    exact ⟨isTauPerfect_tauOmega_of_prime_mod_one hp hm1,
      dvd_mul_of_dvd_left (dvd_pow_self tauOmega (by omega)) _⟩

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `euclid_euler_tauNormPerfect`: $\tau^{10}\overline{M_{11}}$ is
$(\omega + 2)$-norm-perfect and divisible by $\tau = \omega + 2$. -/
theorem nonvacuity_tauNormPerfect :
    ∃ η : EisensteinInt, IsTauNormPerfect tauOmega η ∧ tauOmega ∣ η :=
  ⟨tauOmega ^ 10 * star (tauMersenne tauOmega 11), isTauNormPerfect_tauOmega_eleven,
    dvd_mul_of_dvd_left (dvd_pow_self tauOmega (by decide)) _⟩

/-- Non-vacuity witness for `euclid_euler_tauPerfect`: $\tau^{192} M_{193}$ is
$(\omega + 2)$-perfect and divisible by $\tau = \omega + 2$. -/
theorem nonvacuity_tauPerfect :
    ∃ η : EisensteinInt, IsTauPerfect tauOmega η ∧ tauOmega ∣ η :=
  ⟨tauOmega ^ 192 * tauMersenne tauOmega 193, isTauPerfect_tauOmega_193,
    dvd_mul_of_dvd_left (dvd_pow_self tauOmega (by decide)) _⟩

/-- Non-vacuity witness for `no_imprimitive_tauNormPerfect`: $\tau^{10}\overline{M_{11}}$
satisfies `IsTauNormPerfect tauOmega η`, `tauOmega ∣ η`, and
`¬ IsImprimitiveTauNormPerfect tauOmega η`. -/
theorem nonvacuity_no_imprimitive_tauNormPerfect :
    ∃ η : EisensteinInt,
      IsTauNormPerfect tauOmega η ∧ tauOmega ∣ η ∧ ¬ IsImprimitiveTauNormPerfect tauOmega η :=
  have hdvd : tauOmega ∣ tauOmega ^ 10 * star (tauMersenne tauOmega 11) :=
    dvd_mul_of_dvd_left (dvd_pow_self tauOmega (by decide)) _
  ⟨tauOmega ^ 10 * star (tauMersenne tauOmega 11), isTauNormPerfect_tauOmega_eleven, hdvd,
    no_imprimitive_tauNormPerfect hdvd⟩

end Papers.arxiv_1608_00157
