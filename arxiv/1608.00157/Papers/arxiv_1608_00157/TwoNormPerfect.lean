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
# Nonexistence of $2$-Norm-Perfect Eisenstein Integers Divisible by $2$

Section 4 of `Perfect.ltx` (`arXiv:1608.00157v1`): proving that there are no $2$-norm-perfect
(and hence no $2$-perfect) Eisenstein integers divisible by $2$.

## Main declarations

- `sigma_two_pow_prime_of_twoNormPerfect`: if $k \ge 2$ and $2^{k-1}\mu$ is $2$-norm-perfect,
  then $\sigma(2^{k-1}) = 2^k - 1$ is prime in `EisensteinInt`.
- `no_twoNormPerfect_dvd_two`: no Eisenstein integer divisible by $2$ is $2$-norm-perfect.
- `no_twoPerfect_dvd_two`: no Eisenstein integer divisible by $2$ is $2$-perfect.
- `nonvacuity_dvd_two`: non-vacuity witness (`η = 2`) showing `(2 : EisensteinInt) ∣ η` and
  `¬ IsTauNormPerfect 2 η`.

## Source correspondence

- `Perfect.ltx` (`arXiv:1608.00157v1`), Section 4:
  - Lemma 4.1 (`sigma_two_pow_prime_of_twoNormPerfect`), with the $k = 2$ case established directly
    (since $\sigma(2) = 3 = -\omega^2(1 - \omega)^2$ is composite and has first-sextant prime
    factor $\tau = \omega + 2$ with $\mathrm{Re}(\tau) = 3/2 < 2$) via $3 \mid N(\mu)$ and
    $27 A_m > 16 \cdot 3^m$ for all $m \ge 2$, and $(\omega + 2) \mid \sigma(2^{k-1})$ ruled out
    for $k \ge 3$ via $2(2^k - 1)^2 \ge 3(2^{k+1} - 1)$.
  - Theorem 4.2 (`no_twoNormPerfect_dvd_two`) and its immediate corollary
    (`no_twoPerfect_dvd_two`).

## Formalization notes

- In Lemma 4.1 (`arXiv:1608.00157v1`), the source proof applies $\mathrm{Re}(\pi) \ge 2$ and
  $2(2^k - 1)^2 < 3(2^{k+1} - 1)$ without excluding $k = 2$ (where $\sigma(2) = 3$ is not prime
  and has $\mathrm{Re}(\omega + 2) = 3/2$). Lemma 4.1 holds at $k = 2$ vacuously because no
  multiple of $2$ is $2$-norm-perfect; we prove the exact-power case ($2 \nmid \mu$) first, deduce
  `no_twoNormPerfect_dvd_two`, and obtain `sigma_two_pow_prime_of_twoNormPerfect` in full
  generality.
-/

public section

namespace Papers.arxiv_1608_00157

open PaperLib
open scoped EisensteinInt

/-! ### Basic Norm and Divisibility Helpers -/

private lemma prime_two_eisenstein : Prime (2 : EisensteinInt) :=
  rational_prime_mod_three_eq_two_inert Nat.prime_two rfl

private lemma eisensteinNorm_cast_eq_mul_star (z : EisensteinInt) :
    ((EisensteinInt.eisensteinNorm z : ℤ) : EisensteinInt) = z * star z := by
  rw [EisensteinInt.eisensteinNorm_eq_norm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  simp

private lemma eisensteinNorm_pos {η : EisensteinInt} (hη : η ≠ 0) :
    0 < EisensteinInt.eisensteinNorm η := by
  have hnn := EisensteinInt.eisensteinNorm_nonneg η
  have hnz : EisensteinInt.eisensteinNorm η ≠ 0 :=
    mt (EisensteinInt.eisensteinNorm_eq_zero_iff η).mp hη
  omega

private lemma associated_star {a b : EisensteinInt} (h : Associated a b) :
    Associated (star a) (star b) := by
  rcases h with ⟨u, hu⟩
  refine ⟨⟨star (u : EisensteinInt), star ((u⁻¹ : EisensteinIntˣ) : EisensteinInt),
    ?_, ?_⟩, ?_⟩
  · rw [← star_mul, Units.inv_mul, star_one]
  · rw [← star_mul, Units.mul_inv, star_one]
  · simpa [star_mul, mul_comm] using congrArg star hu

private lemma eisensteinNorm_two : EisensteinInt.eisensteinNorm (2 : EisensteinInt) = 4 := by
  rw [show (2 : EisensteinInt) = ((2 : ℕ) : EisensteinInt) by norm_num,
    EisensteinInt.eisensteinNorm_natCast]
  norm_num

private lemma sigma_two_pow_mul_eq {k : ℕ} {μ : EisensteinInt} (hk : 1 ≤ k)
    (hμ : ¬ (2 : EisensteinInt) ∣ μ) :
    sigma ((2 : EisensteinInt) ^ (k - 1) * μ) = ((2 ^ k - 1 : ℕ) : EisensteinInt) * sigma μ := by
  have hcop := isRelPrime_prime_pow_left prime_two_eisenstein hμ (k - 1)
  have hsig2 : sigma ((2 : EisensteinInt) ^ (k - 1)) = ((2 ^ k - 1 : ℕ) : EisensteinInt) := by
    rw [← tauMersenne_def, tauMersenne_two hk]
  rw [sigma_mul_of_coprime hcop, hsig2]

private lemma two_mul_two_pow_sub_one_mul {k : ℕ} (hk : 1 ≤ k) (μ : EisensteinInt) :
    (2 : EisensteinInt) * ((2 : EisensteinInt) ^ (k - 1) * μ) = (2 : EisensteinInt) ^ k * μ := by
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]

private lemma twoNormPerfect_norm_eq {k : ℕ} {μ : EisensteinInt} (hk : 1 ≤ k)
    (hμ : ¬ (2 : EisensteinInt) ∣ μ)
    (hnp : IsTauNormPerfect 2 ((2 : EisensteinInt) ^ (k - 1) * μ)) :
    ((2 : ℤ) ^ k - 1) ^ 2 * EisensteinInt.eisensteinNorm (sigma μ) =
      ((2 : ℤ) ^ k) ^ 2 * EisensteinInt.eisensteinNorm μ := by
  have hsig_eq := sigma_two_pow_mul_eq hk hμ
  have hmul2 := two_mul_two_pow_sub_one_mul hk μ
  have hnorm_lhs : EisensteinInt.eisensteinNorm (sigma ((2 : EisensteinInt) ^ (k - 1) * μ)) =
      ((2 : ℤ) ^ k - 1) ^ 2 * EisensteinInt.eisensteinNorm (sigma μ) := by
    rw [hsig_eq, norm_mul_complete, EisensteinInt.eisensteinNorm_natCast,
      Int.ofNat_sub Nat.one_le_two_pow]
    push_cast
    rfl
  have hnorm_rhs :
      EisensteinInt.eisensteinNorm ((2 : EisensteinInt) * ((2 : EisensteinInt) ^ (k - 1) * μ)) =
        ((2 : ℤ) ^ k) ^ 2 * EisensteinInt.eisensteinNorm μ := by
    rw [hmul2, norm_mul_complete, eisensteinNorm_pow, eisensteinNorm_two,
      show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]
  rw [← hnorm_lhs, ← hnorm_rhs]
  exact ((isTauNormPerfect_iff _ _).mp hnp).2

/-! ### Ruling Out `k = 2` via Table 1 Lower Bounds on $A_m$ -/

private lemma twentySeven_mul_tauMersenneNorm_gt {m : ℕ} (hm : 2 ≤ m) :
    16 * (3 : ℤ) ^ m < 27 * tauMersenneNorm tauOmega m := by
  have hm1 : 1 ≤ m := by omega
  by_cases hmid : m % 12 ∈ ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ)
  · have hgt := tauMersenneNorm_tauOmega_gt_three_pow hm1 hmid
    have hpow_pos : (0 : ℤ) < (3 : ℤ) ^ m := by positivity
    omega
  · rcases tauMersenneNorm_tauOmega_mod_twelve hm1 with
      ⟨h0, h1, h2, _, _, _, _, _, _, _, h10, h11⟩
    have hm_lt : m % 12 < 12 := Nat.mod_lt m (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmid
    have h_odd : (1 + m) / 2 + 1 ≤ m →
        tauMersenneNorm tauOmega m = 1 + (3 : ℤ) ^ m - (3 : ℤ) ^ ((1 + m) / 2) →
        16 * (3 : ℤ) ^ m < 27 * tauMersenneNorm tauOmega m := by
      intro hexp hA
      have hle : (3 : ℤ) ^ ((1 + m) / 2 + 1) ≤ (3 : ℤ) ^ m :=
        pow_le_pow_right₀ (by norm_num) hexp
      rw [pow_succ] at hle
      have hp : (0 : ℤ) < (3 : ℤ) ^ ((1 + m) / 2) := by positivity
      rw [hA]
      omega
    have h_even : m / 2 + 1 ≤ m →
        tauMersenneNorm tauOmega m = 1 - (3 : ℤ) ^ (m / 2) + (3 : ℤ) ^ m →
        16 * (3 : ℤ) ^ m < 27 * tauMersenneNorm tauOmega m := by
      intro hexp hA
      have hle : (3 : ℤ) ^ (m / 2 + 1) ≤ (3 : ℤ) ^ m :=
        pow_le_pow_right₀ (by norm_num) hexp
      rw [pow_succ] at hle
      have hp : (0 : ℤ) < (3 : ℤ) ^ (m / 2) := by positivity
      rw [hA]
      omega
    rcases show m % 12 = 0 ∨ m % 12 = 1 ∨ m % 12 = 11 ∨ m % 12 = 2 ∨ m % 12 = 10 by omega with
      h | h | h | h | h
    · have hle : (3 : ℤ) ^ (m / 2 + 2) ≤ (3 : ℤ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_add] at hle
      have hp : (0 : ℤ) < (3 : ℤ) ^ (m / 2) := by positivity
      rw [h0 h]
      omega
    · exact h_odd (by omega) (h1 h)
    · exact h_odd (by omega) (h11 h)
    · exact h_even (by omega) (h2 h)
    · exact h_even (by omega) (h10 h)

private lemma not_twoNormPerfect_two_mul {μ : EisensteinInt}
    (hμ : ¬ (2 : EisensteinInt) ∣ μ) (hnp : IsTauNormPerfect 2 ((2 : EisensteinInt) * μ)) :
    False := by
  have hnp' : IsTauNormPerfect 2 ((2 : EisensteinInt) ^ (2 - 1) * μ) := by simpa using hnp
  have hnorm := twoNormPerfect_norm_eq (by decide : 1 ≤ 2) hμ hnp'
  norm_num at hnorm
  have h3_dvd_norm : (3 : ℤ) ∣ EisensteinInt.eisensteinNorm μ := by
    have hrem : EisensteinInt.eisensteinNorm μ % 3 = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hrem
  have htau_dvd_μ : tauOmega ∣ μ := by
    obtain ⟨m, hm⟩ := h3_dvd_norm
    have h3_eq : (3 : EisensteinInt) = tauOmega * star tauOmega := by
      have hcast := eisensteinNorm_cast_eq_mul_star tauOmega
      rw [eisensteinNorm_tauOmega] at hcast
      exact_mod_cast hcast
    have h3_dvd_mul : (3 : EisensteinInt) ∣ μ * star μ := by
      rw [← eisensteinNorm_cast_eq_mul_star]
      refine ⟨(m : EisensteinInt), ?_⟩
      exact_mod_cast hm
    have htau_dvd_mul : tauOmega ∣ μ * star μ :=
      dvd_trans ⟨star tauOmega, h3_eq⟩ h3_dvd_mul
    rcases prime_tauOmega.dvd_or_dvd htau_dvd_mul with h | h
    · exact h
    · exact (tauOmega_dvd_star_iff μ).mp h
  have hμ0 : μ ≠ 0 := right_ne_zero_of_mul hnp.ne_zero
  obtain ⟨a, ν, ha, _, hcop_τ, hμ_eq⟩ :=
    exists_pow_mul_not_dvd_of_dvd prime_tauOmega hμ0 htau_dvd_μ
  have hν0 : ν ≠ 0 := fun h0 ↦ hμ0 (by rw [hμ_eq, h0, mul_zero])
  have hsig_a : sigma (tauOmega ^ a) = tauMersenne tauOmega (a + 1) := by
    rw [tauMersenne_def, Nat.add_sub_cancel]
  have hsig_μ : sigma μ = tauMersenne tauOmega (a + 1) * sigma ν := by
    rw [hμ_eq, sigma_mul_of_coprime hcop_τ, hsig_a]
  have hnorm_sig_μ : EisensteinInt.eisensteinNorm (sigma μ) =
      tauMersenneNorm tauOmega (a + 1) * EisensteinInt.eisensteinNorm (sigma ν) := by
    rw [hsig_μ, norm_mul_complete, tauMersenneNorm_def]
  have hnorm_μ : EisensteinInt.eisensteinNorm μ =
      (3 : ℤ) ^ a * EisensteinInt.eisensteinNorm ν := by
    rw [hμ_eq, norm_mul_complete, eisensteinNorm_tauOmega_pow]
  rw [hnorm_sig_μ, hnorm_μ] at hnorm
  have hν_pos : 0 < EisensteinInt.eisensteinNorm ν := eisensteinNorm_pos hν0
  have hν_le : EisensteinInt.eisensteinNorm ν ≤ EisensteinInt.eisensteinNorm (sigma ν) :=
    (eisensteinNorm_le_eisensteinNorm_sigma hν0).1
  have hAm_pos : 0 < tauMersenneNorm tauOmega (a + 1) := by
    have h1 := one_lt_tauMersenneNorm_tauOmega (by omega : 2 ≤ a + 1)
    omega
  have hmul_le : 9 * tauMersenneNorm tauOmega (a + 1) * EisensteinInt.eisensteinNorm ν ≤
      16 * (3 : ℤ) ^ a * EisensteinInt.eisensteinNorm ν := by
    nlinarith
  have hle_a : 9 * tauMersenneNorm tauOmega (a + 1) ≤ 16 * (3 : ℤ) ^ a :=
    le_of_mul_le_mul_right hmul_le hν_pos
  have hgt := twentySeven_mul_tauMersenneNorm_gt (by omega : 2 ≤ a + 1)
  rw [pow_succ'] at hgt
  omega

/-! ### Prime-Factor Lower Bounds for $k \ge 3$ -/

private lemma dvd_or_star_dvd_of_dvd_sigma_two_pow {k : ℕ} {μ π : EisensteinInt}
    (hk : 1 ≤ k) (hμ : ¬ (2 : EisensteinInt) ∣ μ)
    (hnp : IsTauNormPerfect 2 ((2 : EisensteinInt) ^ (k - 1) * μ))
    (hπ : Prime π) (hdvdM : π ∣ ((2 ^ k - 1 : ℕ) : EisensteinInt)) :
    π ∣ μ ∨ star π ∣ μ := by
  have h2_ndvd_M : ¬ (2 : EisensteinInt) ∣ ((2 ^ k - 1 : ℕ) : EisensteinInt) := by
    rintro ⟨c, hc⟩
    have hn := congrArg EisensteinInt.eisensteinNorm hc
    rw [norm_mul_complete, EisensteinInt.eisensteinNorm_natCast, eisensteinNorm_two] at hn
    have h2_dvd_sq : 2 ∣ (2 ^ k - 1) ^ 2 := by
      rw [← Int.natCast_dvd_natCast]
      exact ⟨2 * EisensteinInt.eisensteinNorm c, by push_cast at hn ⊢; linarith⟩
    have h2_dvd_sub : 2 ∣ 2 ^ k - 1 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd_sq
    have h2_dvd_pow : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have h1 : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
    have h2_dvd_one : 2 ∣ 1 := (Nat.dvd_add_right h2_dvd_sub).mp (h1 ▸ h2_dvd_pow)
    omega
  have hπ_ndvd_2 : ¬ π ∣ (2 : EisensteinInt) := by
    intro h
    have hass : Associated π 2 := hπ.associated_of_dvd prime_two_eisenstein h
    exact h2_ndvd_M (hass.symm.dvd.trans hdvdM)
  have hsig_eq := sigma_two_pow_mul_eq hk hμ
  have hmul2 := two_mul_two_pow_sub_one_mul hk μ
  have hπ_dvd_lhs : π ∣ (sigma ((2 : EisensteinInt) ^ (k - 1) * μ)) *
      star (sigma ((2 : EisensteinInt) ^ (k - 1) * μ)) := by
    rw [hsig_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvdM _) _
  have hcast_eq :
      (sigma ((2 : EisensteinInt) ^ (k - 1) * μ)) *
          star (sigma ((2 : EisensteinInt) ^ (k - 1) * μ)) =
        (2 : EisensteinInt) ^ (2 * k) * (μ * star μ) := by
    rw [← eisensteinNorm_cast_eq_mul_star, ((isTauNormPerfect_iff _ _).mp hnp).2,
      eisensteinNorm_cast_eq_mul_star, hmul2, star_mul, star_pow]
    have hstar2 : star (2 : EisensteinInt) = 2 := by decide
    rw [hstar2, two_mul, pow_add]
    ring
  rw [hcast_eq] at hπ_dvd_lhs
  have hπ_dvd_μ_mul : π ∣ μ * star μ := by
    rcases hπ.dvd_or_dvd hπ_dvd_lhs with h | h
    · exact absurd (hπ.dvd_of_dvd_pow h) hπ_ndvd_2
    · exact h
  rcases hπ.dvd_or_dvd hπ_dvd_μ_mul with h | h
  · exact Or.inl h
  · right
    rcases h with ⟨c, hc⟩
    refine ⟨star c, ?_⟩
    have hc' := congrArg star hc
    simpa [star_mul, mul_comm] using hc'

private lemma primaryAssoc_star_ne_tauOmega {π : EisensteinInt}
    (hπ1 : InFirstSextant π) (hπ_ne : π ≠ tauOmega) :
    primaryAssoc (star π) ≠ tauOmega := by
  intro heq
  have hass1 : Associated (star π) tauOmega := heq ▸ primaryAssoc_associated (star π)
  have hass2 : Associated π (star tauOmega) := by
    simpa using associated_star hass1
  have hass3 : Associated (star tauOmega) tauOmega := by
    have hmul : star tauOmega * (1 + QuadraticAlgebra.omega) = tauOmega := by
      rw [star_tauOmega_eq_mul]
      have h1 : (-QuadraticAlgebra.omega : EisensteinInt) * (1 + QuadraticAlgebra.omega) = 1 := by
        ext <;> decide
      rw [mul_right_comm, h1, one_mul]
    exact ⟨⟨1 + QuadraticAlgebra.omega, -QuadraticAlgebra.omega,
      by ext <;> decide, by ext <;> decide⟩, hmul⟩
  have hass_π : Associated π tauOmega := hass2.trans hass3
  have hfs := firstSextantAssoc_eq_of_associated hass_π inFirstSextant_tauOmega
  rw [firstSextantAssoc_of_inFirstSextant hπ1] at hfs
  exact hπ_ne hfs

private lemma int_le_two_re_sub_im {η : EisensteinInt} {d : ℤ}
    (h : (d : ℝ) ≤ 2 * (EisensteinInt.toComplex η).re) : d ≤ 2 * η.re - η.im := by
  rw [EisensteinInt.toComplex_re] at h
  have hreal : (d : ℝ) ≤ ((2 * η.re - η.im : ℤ) : ℝ) := by
    push_cast
    linarith
  exact Int.cast_le.mp hreal

private lemma linear_norm_bound_of_dvd_mu {k : ℕ} {μ ρ : EisensteinInt}
    (hk : 2 ≤ k) (hμ : ¬ (2 : EisensteinInt) ∣ μ)
    (hnp : IsTauNormPerfect 2 ((2 : EisensteinInt) ^ (k - 1) * μ))
    (hρ : Prime ρ) (hρ_dvd : ρ ∣ μ)
    {c : ℤ} (hc : c ≤ 2 * (primaryAssoc ρ).re - (primaryAssoc ρ).im) :
    (c - 1) * ((2 : ℤ) ^ k - 1) ^ 2 <
      ((2 : ℤ) ^ (k + 1) - 1) * EisensteinInt.eisensteinNorm ρ := by
  have hk1 : 1 ≤ k := by omega
  have hnorm := twoNormPerfect_norm_eq hk1 hμ hnp
  have hμ0 : μ ≠ 0 := right_ne_zero_of_mul hnp.ne_zero
  obtain ⟨a, ν, ha, _, hcop_ρ, hμ_eq⟩ := exists_pow_mul_not_dvd_of_dvd hρ hμ0 hρ_dvd
  have hν0 : ν ≠ 0 := fun h0 ↦ hμ0 (by rw [hμ_eq, h0, mul_zero])
  have hsig_μ : sigma μ = sigma (ρ ^ a) * sigma ν := by
    rw [hμ_eq, sigma_mul_of_coprime hcop_ρ]
  have hnorm_sig_μ : EisensteinInt.eisensteinNorm (sigma μ) =
      EisensteinInt.eisensteinNorm (sigma (ρ ^ a)) * EisensteinInt.eisensteinNorm (sigma ν) := by
    rw [hsig_μ, norm_mul_complete]
  have hnorm_μ : EisensteinInt.eisensteinNorm μ =
      EisensteinInt.eisensteinNorm (ρ ^ a) * EisensteinInt.eisensteinNorm ν := by
    rw [hμ_eq, norm_mul_complete]
  rw [hnorm_sig_μ, hnorm_μ] at hnorm
  have hν_pos : 0 < EisensteinInt.eisensteinNorm ν := eisensteinNorm_pos hν0
  have hν_le : EisensteinInt.eisensteinNorm ν ≤ EisensteinInt.eisensteinNorm (sigma ν) :=
    (eisensteinNorm_le_eisensteinNorm_sigma hν0).1
  have hcoeff_nn : 0 ≤ ((2 : ℤ) ^ k - 1) ^ 2 * EisensteinInt.eisensteinNorm (sigma (ρ ^ a)) :=
    mul_nonneg (sq_nonneg _) (EisensteinInt.eisensteinNorm_nonneg _)
  have hmul_le : ((2 : ℤ) ^ k - 1) ^ 2 * EisensteinInt.eisensteinNorm (sigma (ρ ^ a)) *
      EisensteinInt.eisensteinNorm ν ≤
      ((2 : ℤ) ^ k) ^ 2 * EisensteinInt.eisensteinNorm (ρ ^ a) *
        EisensteinInt.eisensteinNorm ν := by
    have h1 := mul_le_mul_of_nonneg_left hν_le hcoeff_nn
    linarith
  have hle_pow : ((2 : ℤ) ^ k - 1) ^ 2 * EisensteinInt.eisensteinNorm (sigma (ρ ^ a)) ≤
      ((2 : ℤ) ^ k) ^ 2 * EisensteinInt.eisensteinNorm (ρ ^ a) :=
    le_of_mul_le_mul_right hmul_le hν_pos
  have hgt_sig := eisensteinNorm_sigma_prime_pow_gt hρ ha
  have hρ_am1_pos : 0 < EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) :=
    eisensteinNorm_pos (pow_ne_zero (a - 1) hρ.ne_zero)
  have hc_lt : EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) *
      (EisensteinInt.eisensteinNorm ρ + c - 1) <
      EisensteinInt.eisensteinNorm (sigma (ρ ^ a)) := by
    have h1 : EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) *
        (EisensteinInt.eisensteinNorm ρ + c - 1) ≤
        EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) *
          (EisensteinInt.eisensteinNorm ρ + 2 * (primaryAssoc ρ).re -
            (primaryAssoc ρ).im - 1) := by
      nlinarith
    exact lt_of_le_of_lt h1 hgt_sig
  have hpow2_ge : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
    calc (2 : ℤ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1
  have hM_pos : 0 < ((2 : ℤ) ^ k - 1) ^ 2 := by nlinarith
  have hstrict : ((2 : ℤ) ^ k - 1) ^ 2 *
      (EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) *
        (EisensteinInt.eisensteinNorm ρ + c - 1)) <
      ((2 : ℤ) ^ k) ^ 2 * EisensteinInt.eisensteinNorm (ρ ^ a) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hc_lt hM_pos) hle_pow
  have hpow_split : EisensteinInt.eisensteinNorm (ρ ^ a) =
      EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) * EisensteinInt.eisensteinNorm ρ := by
    have hmul : ρ ^ a = ρ ^ (a - 1) * ρ := by rw [← pow_succ, Nat.sub_add_cancel ha]
    rw [hmul, norm_mul_complete]
  rw [hpow_split] at hstrict
  have hstrict' : EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) *
      (((2 : ℤ) ^ k - 1) ^ 2 * (EisensteinInt.eisensteinNorm ρ + c - 1)) <
      EisensteinInt.eisensteinNorm (ρ ^ (a - 1)) *
        (((2 : ℤ) ^ k) ^ 2 * EisensteinInt.eisensteinNorm ρ) := by
    linarith
  have hcleared := lt_of_mul_lt_mul_left hstrict' hρ_am1_pos.le
  have hdiff : ((2 : ℤ) ^ (k + 1) - 1) * EisensteinInt.eisensteinNorm ρ =
      ((2 : ℤ) ^ k) ^ 2 * EisensteinInt.eisensteinNorm ρ -
        ((2 : ℤ) ^ k - 1) ^ 2 * EisensteinInt.eisensteinNorm ρ := by
    rw [pow_succ']
    ring
  have hlin : (c - 1) * ((2 : ℤ) ^ k - 1) ^ 2 =
      ((2 : ℤ) ^ k - 1) ^ 2 * (EisensteinInt.eisensteinNorm ρ + c - 1) -
        ((2 : ℤ) ^ k - 1) ^ 2 * EisensteinInt.eisensteinNorm ρ := by
    ring
  linarith

private lemma two_pow_sub_one_lt_eisensteinNorm_of_dvd {k : ℕ} {μ π : EisensteinInt}
    (hk : 3 ≤ k) (hμ : ¬ (2 : EisensteinInt) ∣ μ)
    (hnp : IsTauNormPerfect 2 ((2 : EisensteinInt) ^ (k - 1) * μ))
    (hπ : Prime π) (hπ1 : InFirstSextant π)
    (hdvdM : π ∣ ((2 ^ k - 1 : ℕ) : EisensteinInt)) :
    (2 : ℤ) ^ k - 1 < EisensteinInt.eisensteinNorm π := by
  have hcase : ∀ ρ : EisensteinInt, Prime ρ →
      EisensteinInt.eisensteinNorm ρ = EisensteinInt.eisensteinNorm π →
      (π ≠ tauOmega → primaryAssoc ρ ≠ tauOmega) → ρ ∣ μ →
      (2 : ℤ) ^ k - 1 < EisensteinInt.eisensteinNorm π := by
    intro ρ hρ hρ_norm hρ_ne hρ_dvd
    have hp_prim : Prime (primaryAssoc ρ) := by
      rw [primaryAssoc_prime hρ]
      exact prime_firstSextantAssoc hρ
    have hp_first : InFirstSextant (primaryAssoc ρ) := by
      rw [primaryAssoc_prime hρ]
      exact inFirstSextant_firstSextantAssoc hρ.ne_zero
    have hre32 := three_halves_le_toComplex_re_of_prime hp_prim hp_first
    have hc3 : 3 ≤ 2 * (primaryAssoc ρ).re - (primaryAssoc ρ).im :=
      int_le_two_re_sub_im (d := 3) (by push_cast; linarith)
    have hbound3 := linear_norm_bound_of_dvd_mu (by omega) hμ hnp hρ hρ_dvd hc3
    rw [hρ_norm] at hbound3
    have hpow8 : (8 : ℤ) ≤ (2 : ℤ) ^ k := by
      calc (8 : ℤ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h2kp1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := pow_succ' 2 k
    have hπ_ne_tau : π ≠ tauOmega := by
      intro hEq
      rw [hEq, eisensteinNorm_tauOmega, h2kp1] at hbound3
      nlinarith
    have hpa_ne : primaryAssoc ρ ≠ QuadraticAlgebra.omega + 2 := by
      rw [← tauOmega_def]
      exact hρ_ne hπ_ne_tau
    have hre2 := two_le_toComplex_re_of_prime_ne hp_prim hp_first hpa_ne
    have hc4 : 4 ≤ 2 * (primaryAssoc ρ).re - (primaryAssoc ρ).im :=
      int_le_two_re_sub_im (η := primaryAssoc ρ) (d := 4) (by push_cast; linarith)
    have hbound4 := linear_norm_bound_of_dvd_mu (by omega) hμ hnp hρ hρ_dvd hc4
    rw [hρ_norm, h2kp1] at hbound4
    by_contra hle
    have hπ_le : EisensteinInt.eisensteinNorm π ≤ (2 : ℤ) ^ k - 1 := by omega
    have hden_pos : 0 < 2 * (2 : ℤ) ^ k - 1 := by omega
    have hprod_le : (2 * (2 : ℤ) ^ k - 1) * EisensteinInt.eisensteinNorm π ≤
        (2 * (2 : ℤ) ^ k - 1) * ((2 : ℤ) ^ k - 1) :=
      mul_le_mul_of_nonneg_left hπ_le hden_pos.le
    nlinarith
  rcases dvd_or_star_dvd_of_dvd_sigma_two_pow (by omega) hμ hnp hπ hdvdM with h | h
  · refine hcase π hπ rfl (fun hne ↦ ?_) h
    rw [primaryAssoc_prime hπ, firstSextantAssoc_of_inFirstSextant hπ1]
    exact hne
  · exact hcase (star π) (prime_star_iff.mpr hπ) (EisensteinInt.eisensteinNorm_star π)
      (primaryAssoc_star_ne_tauOmega hπ1) h

/-! ### Main Results of Section 4 -/

private lemma sigma_two_pow_prime_of_twoNormPerfect_exact {k : ℕ} {μ : EisensteinInt}
    (hk : 2 ≤ k) (hμ : ¬ (2 : EisensteinInt) ∣ μ)
    (hnp : IsTauNormPerfect 2 ((2 : EisensteinInt) ^ (k - 1) * μ)) :
    Prime (sigma ((2 : EisensteinInt) ^ (k - 1))) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact absurd (by simpa using hnp) (not_twoNormPerfect_two_mul hμ)
  · rw [← tauMersenne_def, tauMersenne_two (by omega)]
    set M : EisensteinInt := ((2 ^ k - 1 : ℕ) : EisensteinInt)
    have hk2 : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
    have hpow8 : (8 : ℤ) ≤ (2 : ℤ) ^ k := by exact_mod_cast hk2
    have hM_norm : EisensteinInt.eisensteinNorm M = ((2 : ℤ) ^ k - 1) ^ 2 := by
      rw [EisensteinInt.eisensteinNorm_natCast, Int.ofNat_sub Nat.one_le_two_pow]
      push_cast
      rfl
    have hM0 : M ≠ 0 := by
      intro h0
      rw [h0, EisensteinInt.eisensteinNorm_zero] at hM_norm
      nlinarith
    have hMnu : ¬ IsUnit M := by
      rw [isUnit_iff_norm_eq_one, hM_norm]
      nlinarith
    by_contra hnp_M
    obtain ⟨π₁, π₂, γ, hπ₁, hπ₂, hfac⟩ := exists_two_prime_factors_of_not_prime hM0 hMnu hnp_M
    let q₁ := firstSextantAssoc π₁
    let q₂ := firstSextantAssoc π₂
    have hq₁_p : Prime q₁ := prime_firstSextantAssoc hπ₁
    have hq₂_p : Prime q₂ := prime_firstSextantAssoc hπ₂
    have hq₁_1 : InFirstSextant q₁ := inFirstSextant_firstSextantAssoc hπ₁.ne_zero
    have hq₂_1 : InFirstSextant q₂ := inFirstSextant_firstSextantAssoc hπ₂.ne_zero
    have hq₁_dvd : q₁ ∣ M :=
      (firstSextantAssoc_associated π₁).symm.dvd.trans ⟨π₂ * γ, by rw [hfac]; ring⟩
    have hq₂_dvd : q₂ ∣ M :=
      (firstSextantAssoc_associated π₂).symm.dvd.trans ⟨π₁ * γ, by rw [hfac]; ring⟩
    have h1 := two_pow_sub_one_lt_eisensteinNorm_of_dvd hk3 hμ hnp hq₁_p hq₁_1 hq₁_dvd
    have h2 := two_pow_sub_one_lt_eisensteinNorm_of_dvd hk3 hμ hnp hq₂_p hq₂_1 hq₂_dvd
    have hγ0 : γ ≠ 0 := fun h0 ↦ hM0 (by rw [hfac, h0, mul_zero])
    have hγ_pos : 1 ≤ EisensteinInt.eisensteinNorm γ := eisensteinNorm_pos hγ0
    have hq_norm : ∀ π : EisensteinInt,
        EisensteinInt.eisensteinNorm (firstSextantAssoc π) = EisensteinInt.eisensteinNorm π := by
      intro π
      rcases firstSextantAssoc_associated π with ⟨u, hu⟩
      rw [← hu, norm_mul_complete, (isUnit_iff_norm_eq_one u).mp u.isUnit, mul_one]
    have hnorm_fac : EisensteinInt.eisensteinNorm M =
        EisensteinInt.eisensteinNorm q₁ * EisensteinInt.eisensteinNorm q₂ *
          EisensteinInt.eisensteinNorm γ := by
      rw [hfac, norm_mul_complete, norm_mul_complete]
      dsimp only [q₁, q₂]
      rw [hq_norm π₁, hq_norm π₂]
    have hq₁_nn : 0 ≤ EisensteinInt.eisensteinNorm q₁ := EisensteinInt.eisensteinNorm_nonneg q₁
    have hq₂_nn : 0 ≤ EisensteinInt.eisensteinNorm q₂ := EisensteinInt.eisensteinNorm_nonneg q₂
    have hprod_le : EisensteinInt.eisensteinNorm q₁ * EisensteinInt.eisensteinNorm q₂ ≤
        EisensteinInt.eisensteinNorm q₁ * EisensteinInt.eisensteinNorm q₂ *
          EisensteinInt.eisensteinNorm γ :=
      le_mul_of_one_le_right (mul_nonneg hq₁_nn hq₂_nn) hγ_pos
    rw [hM_norm] at hnorm_fac
    nlinarith

private lemma two_pow_sub_one_mod_three_ne_two {k : ℕ} : (2 ^ k - 1) % 3 ≠ 2 := by
  have hpow : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
    induction k with
    | zero => decide
    | succ k ih => rcases ih with h | h <;> simp [pow_succ', Nat.mul_mod, h]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rcases hpow with h | h <;> omega

private lemma not_prime_natCast_of_mod_three_ne_two {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n % 3 ≠ 2) :
    ¬ Prime (n : EisensteinInt) := by
  intro hp_eis
  have hp_nat : n.Prime := by
    by_contra hnp
    let p := n.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_lt : p < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq ↦
      hnp (heq ▸ hp_prime)
    let q := n / p
    have hmul : n = p * q := (Nat.mul_div_cancel' hp_dvd).symm
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    have hq_ge2 : 2 ≤ q := by
      have : 1 < q := by nlinarith
      omega
    have hcast : (n : EisensteinInt) = (p : EisensteinInt) * (q : EisensteinInt) := by
      exact_mod_cast hmul
    rcases (EisensteinInt.irreducible_iff_prime.mpr hp_eis).isUnit_or_isUnit hcast with hu | hu
    · rw [isUnit_iff_norm_eq_one, EisensteinInt.eisensteinNorm_natCast] at hu
      nlinarith
    · rw [isUnit_iff_norm_eq_one, EisensteinInt.eisensteinNorm_natCast] at hu
      nlinarith
  rcases show n % 3 = 0 ∨ n % 3 = 1 by omega with h0 | h1
  · have hdvd3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero h0
    have hn3_eq : n = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_nat).mp hdvd3).symm
    subst hn3_eq
    have h3 := rational_prime_three.2
    have hfac : (3 : EisensteinInt) =
        (-(QuadraticAlgebra.omega : EisensteinInt) ^ 2 *
          (1 - (QuadraticAlgebra.omega : EisensteinInt))) *
          (1 - (QuadraticAlgebra.omega : EisensteinInt)) := by
      rw [h3]
      ring
    rcases (EisensteinInt.irreducible_iff_prime.mpr hp_eis).isUnit_or_isUnit hfac with hu | hu
    · exact rational_prime_three.1.not_isUnit (isUnit_of_mul_isUnit_right hu)
    · exact rational_prime_three.1.not_isUnit hu
  · obtain ⟨π, hπ, hsplit, _⟩ := rational_prime_mod_three_eq_one_splits hp_nat h1
    rcases (EisensteinInt.irreducible_iff_prime.mpr hp_eis).isUnit_or_isUnit hsplit with hu | hu
    · exact hπ.not_isUnit hu
    · exact (prime_star_iff.mpr hπ).not_isUnit hu

/-- Theorem 4.2: there are no $2$-norm-perfect Eisenstein integers divisible by $2$. -/
theorem no_twoNormPerfect_dvd_two {η : EisensteinInt} (hdvd : (2 : EisensteinInt) ∣ η) :
    ¬ IsTauNormPerfect 2 η := by
  intro hnp
  have hη0 : η ≠ 0 := hnp.ne_zero
  obtain ⟨m, μ, hm, hμ, _, rfl⟩ :=
    exists_pow_mul_not_dvd_of_dvd prime_two_eisenstein hη0 hdvd
  let k : ℕ := m + 1
  have hk : 2 ≤ k := by omega
  have hnp' : IsTauNormPerfect 2 ((2 : EisensteinInt) ^ (k - 1) * μ) := by
    simpa [k] using hnp
  have hprime := sigma_two_pow_prime_of_twoNormPerfect_exact hk hμ hnp'
  rw [← tauMersenne_def, tauMersenne_two (by omega)] at hprime
  have hn2 : 2 ≤ 2 ^ k - 1 := by
    have hpow4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  exact not_prime_natCast_of_mod_three_ne_two hn2 two_pow_sub_one_mod_three_ne_two hprime

/-- Lemma 4.1: if $k \ge 2$ and $\eta = 2^{k-1}\mu$ is $2$-norm-perfect, then
$\sigma(2^{k-1}) = 2^k - 1$ is prime in `EisensteinInt`. -/
theorem sigma_two_pow_prime_of_twoNormPerfect {k : ℕ} {μ : EisensteinInt}
    (hk : 2 ≤ k) (hnp : IsTauNormPerfect 2 ((2 : EisensteinInt) ^ (k - 1) * μ)) :
    Prime (sigma ((2 : EisensteinInt) ^ (k - 1))) := by
  by_cases hμ : (2 : EisensteinInt) ∣ μ
  · exact absurd hnp (no_twoNormPerfect_dvd_two (dvd_mul_of_dvd_right hμ _))
  · exact sigma_two_pow_prime_of_twoNormPerfect_exact hk hμ hnp

/-- Corollary to Theorem 4.2: there are no $2$-perfect Eisenstein integers divisible by $2$. -/
theorem no_twoPerfect_dvd_two {η : EisensteinInt} (hdvd : (2 : EisensteinInt) ∣ η) :
    ¬ IsTauPerfect 2 η :=
  fun h ↦ no_twoNormPerfect_dvd_two hdvd h.isTauNormPerfect

/-- Non-vacuity witness showing that the divisibility hypothesis of `no_twoNormPerfect_dvd_two`
is inhabited (by `η = 2`). -/
theorem nonvacuity_dvd_two :
    ∃ η : EisensteinInt, (2 : EisensteinInt) ∣ η ∧ ¬ IsTauNormPerfect 2 η :=
  ⟨2, dvd_rfl, no_twoNormPerfect_dvd_two dvd_rfl⟩

end Papers.arxiv_1608_00157
