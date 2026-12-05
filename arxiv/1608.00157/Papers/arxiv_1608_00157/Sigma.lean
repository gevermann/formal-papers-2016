module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Rojas Mena, "$\tau$-Norm-Perfect and
   $\tau$-Perfect Eisenstein Integers for $\tau=\omega+2$ and $2$", arXiv:1608.00157 (v1),
   https://arxiv.org/abs/1608.00157v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_00157.Primary

/-!
# Spira's Complex Sum-of-Divisors Function and $\tau$-Perfect Numbers

Section 2 definitions and results on Spira's complex sum-of-divisors function $\sigma$,
$\tau$-Mersenne numbers, and $\tau$-perfect / $\tau$-norm-perfect Eisenstein integers from
`Perfect.ltx` (`arXiv:1608.00157v1`).

## Main declarations

- `sigma`: Spira's complex sum-of-divisors function $\sigma(\eta) = \sum_{\delta^* \mid \eta}
  \delta^*$ (totalized to `0` at `η = 0`).
- `sigma_mul_of_coprime`: multiplicativity of `sigma` on coprime Eisenstein integers.
- `sigma_prime_pow`, `sigma_prime`, `sigma_unit`, `sigma_unit_mul`: evaluation on prime powers and
  invariance under unit multiplication.
- `tauMersenne`, `tauMersenneNorm`, `tauMersenne_mul_primaryAssoc_sub_one`,
  `tauMersenne_mul_sub_one`, `tauMersenne_two`: $\tau$-Mersenne numbers $M_k = \sigma(\tau^{k-1})$
  and $A_k = N(M_k)$.
- `IsTauPerfect`, `IsTauNormPerfect`: $\tau$-perfect and $\tau$-norm-perfect predicates (with
  `η ≠ 0`, mirroring `Nat.Perfect`).
- `remark_230_counterexample_three`, `sigma_nat_eq_sum_divisors_of_prime_mod_three_eq_two`,
  `sigma_nat_eq_sum_divisors_iff`: counterexample to Remark 2.15 at `n = 3` and sharp iff
  characterization for positive rational integers.
- `example_264_omega_plus_three_counterexample`: counterexample to the misprinted
  $\tau = \omega + 3$ claim in the Section 2 inline examples (`p = 11`).

## Source correspondence

- `Perfect.ltx` (`arXiv:1608.00157v1`), Section 2 (Definitions 2.14, 2.17, 2.19; Remarks 2.15,
  2.18, 2.20; Proposition 2.16; Section 2 inline examples).

## Formalization notes

- Remark 2.15 claims that for any $n \in \mathbb{Z}$, $\sigma(n)$ equals the rational
  sum-of-divisors; this fails at $n = 3$ (formalized in `remark_230_counterexample_three`) and
  holds for positive $n$ if and only if all rational prime factors of $n$ are $\equiv 2 \pmod 3$
  (`sigma_nat_eq_sum_divisors_of_prime_mod_three_eq_two`, `sigma_nat_eq_sum_divisors_iff`).
- The Section 2 inline examples write $\tau = \omega + 3$ instead of $\tau = \omega + 2$ for the
  listed $\tau$-perfect and $\tau$-norm-perfect primes
  (`example_264_omega_plus_three_counterexample`).
-/

public section

namespace Papers.arxiv_1608_00157

open scoped EisensteinInt

/-! ### Spira's Sum-of-Divisors Function $\sigma$ -/

/-- Spira's complex sum-of-divisors function $\sigma(\eta) = \sum_{\delta^* \mid \eta} \delta^*$,
totalized to `0` when $\eta = 0$ (since $0$ has infinitely many primary divisors). -/
noncomputable def sigma (η : EisensteinInt) : EisensteinInt :=
  if η = 0 then 0 else ∑ δ ∈ primaryDivisors η, δ

@[simp] theorem sigma_zero : sigma 0 = 0 := by
  simp [sigma]

theorem sigma_eq_sum_primaryDivisors {η : EisensteinInt} (hη : η ≠ 0) :
    sigma η = ∑ δ ∈ primaryDivisors η, δ := by
  unfold sigma
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hη

theorem primaryDivisors_congr {a b : EisensteinInt} (h : Associated a b) :
    primaryDivisors a = primaryDivisors b := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 0 := h.symm.eq_zero_iff.mpr rfl
    subst hb; rfl
  · have hb : b ≠ 0 := fun h0 ↦ by
      rw [h0] at h
      exact ha (h.eq_zero_iff.mpr rfl)
    ext δ
    rw [mem_primaryDivisors ha, mem_primaryDivisors hb]
    exact ⟨fun ⟨hδ, hd⟩ ↦ ⟨hδ, hd.trans h.dvd⟩, fun ⟨hδ, hd⟩ ↦ ⟨hδ, hd.trans h.symm.dvd⟩⟩

theorem sigma_congr {a b : EisensteinInt} (h : Associated a b) : sigma a = sigma b := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 0 := h.symm.eq_zero_iff.mpr rfl
    subst hb; rfl
  · have hb : b ≠ 0 := fun h0 ↦ by
      rw [h0] at h
      exact ha (h.eq_zero_iff.mpr rfl)
    rw [sigma_eq_sum_primaryDivisors ha, sigma_eq_sum_primaryDivisors hb, primaryDivisors_congr h]

theorem sigma_unit_mul {ε η : EisensteinInt} (hε : IsUnit ε) : sigma (ε * η) = sigma η :=
  sigma_congr (associated_unit_mul_left η ε hε)

theorem sigma_mul_unit {ε η : EisensteinInt} (hε : IsUnit ε) : sigma (η * ε) = sigma η := by
  rw [mul_comm]; exact sigma_unit_mul hε

theorem sigma_primaryAssoc (η : EisensteinInt) : sigma (primaryAssoc η) = sigma η :=
  sigma_congr (primaryAssoc_associated η).symm

theorem primaryDivisors_unit {ε : EisensteinInt} (hε : IsUnit ε) : primaryDivisors ε = {1} := by
  ext δ
  rw [mem_primaryDivisors hε.ne_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨hδ, hd⟩
    exact hδ.isUnit_iff.mp (isUnit_of_dvd_unit hd hε)
  · rintro rfl
    exact ⟨isPrimary_one, one_dvd ε⟩

theorem primaryDivisors_one : primaryDivisors 1 = {1} :=
  primaryDivisors_unit isUnit_one

theorem sigma_unit {ε : EisensteinInt} (hε : IsUnit ε) : sigma ε = 1 := by
  rw [sigma_eq_sum_primaryDivisors hε.ne_zero, primaryDivisors_unit hε, Finset.sum_singleton]

@[simp] theorem sigma_one : sigma 1 = 1 := sigma_unit isUnit_one

private lemma disjoint_primaryFactors_of_isRelPrime {η₁ η₂ : EisensteinInt}
    (h1 : η₁ ≠ 0) (h2 : η₂ ≠ 0) (hcop : IsRelPrime η₁ η₂) :
    ∀ π : EisensteinInt, π ∈ primaryFactors η₁ → π ∉ primaryFactors η₂ := by
  intro π hπ1 hπ2
  have hπp : Prime π := (primaryFactors_mem_prime_inFirstSextant hπ1).1
  have hdvd1 : π ∣ η₁ := by
    refine dvd_trans (Multiset.dvd_prod hπ1) ?_
    rw [primaryFactors_prod h1]
    exact (primaryAssoc_associated η₁).symm.dvd
  have hdvd2 : π ∣ η₂ := by
    refine dvd_trans (Multiset.dvd_prod hπ2) ?_
    rw [primaryFactors_prod h2]
    exact (primaryAssoc_associated η₂).symm.dvd
  exact hπp.not_isUnit (hcop hdvd1 hdvd2)

/-- Multiplicativity of Spira's complex sum-of-divisors function $\sigma$. -/
theorem sigma_mul_of_coprime {η₁ η₂ : EisensteinInt} (hcop : IsRelPrime η₁ η₂) :
    sigma (η₁ * η₂) = sigma η₁ * sigma η₂ := by
  by_cases h1 : η₁ = 0
  · subst h1; simp
  · by_cases h2 : η₂ = 0
    · subst h2; simp
    · classical
      have h12 : η₁ * η₂ ≠ 0 := mul_ne_zero h1 h2
      rw [sigma_eq_sum_primaryDivisors h12, sigma_eq_sum_primaryDivisors h1,
        sigma_eq_sum_primaryDivisors h2, Finset.sum_mul_sum, ← Finset.sum_product']
      have hdisj := disjoint_primaryFactors_of_isRelPrime h1 h2 hcop
      symm
      refine Finset.sum_bij (s := primaryDivisors η₁ ×ˢ primaryDivisors η₂)
        (t := primaryDivisors (η₁ * η₂)) (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨δ₁, δ₂⟩ hp
        rw [Finset.mem_product, mem_primaryDivisors h1, mem_primaryDivisors h2] at hp
        rw [mem_primaryDivisors h12]
        exact ⟨isPrimary_mul hp.1.1 hp.2.1, mul_dvd_mul hp.1.2 hp.2.2⟩
      · rintro ⟨δ₁, δ₂⟩ hp ⟨δ₁', δ₂'⟩ hp' heq
        rw [Finset.mem_product, mem_primaryDivisors h1, mem_primaryDivisors h2] at hp hp'
        have hp1 : primaryFactors δ₁ ≤ primaryFactors η₁ := by
          rcases hp.1.2 with ⟨c, hc⟩
          have hc0 : c ≠ 0 := fun h0 ↦ h1 (by rw [hc, h0, mul_zero])
          rw [hc, primaryFactors_mul hp.1.1.ne_zero hc0]
          exact Multiset.le_add_right _ _
        have hp1' : primaryFactors δ₁' ≤ primaryFactors η₁ := by
          rcases hp'.1.2 with ⟨c, hc⟩
          have hc0 : c ≠ 0 := fun h0 ↦ h1 (by rw [hc, h0, mul_zero])
          rw [hc, primaryFactors_mul hp'.1.1.ne_zero hc0]
          exact Multiset.le_add_right _ _
        have hp2 : primaryFactors δ₂ ≤ primaryFactors η₂ := by
          rcases hp.2.2 with ⟨c, hc⟩
          have hc0 : c ≠ 0 := fun h0 ↦ h2 (by rw [hc, h0, mul_zero])
          rw [hc, primaryFactors_mul hp.2.1.ne_zero hc0]
          exact Multiset.le_add_right _ _
        have hp2' : primaryFactors δ₂' ≤ primaryFactors η₂ := by
          rcases hp'.2.2 with ⟨c, hc⟩
          have hc0 : c ≠ 0 := fun h0 ↦ h2 (by rw [hc, h0, mul_zero])
          rw [hc, primaryFactors_mul hp'.2.1.ne_zero hc0]
          exact Multiset.le_add_right _ _
        have hfac_eq :
            primaryFactors δ₁ + primaryFactors δ₂ =
              primaryFactors δ₁' + primaryFactors δ₂' := by
          rw [← primaryFactors_mul hp.1.1.ne_zero hp.2.1.ne_zero, heq,
            primaryFactors_mul hp'.1.1.ne_zero hp'.2.1.ne_zero]
        have hf1 : primaryFactors δ₁ = primaryFactors δ₁' := by
          ext π
          have hcnt := congrArg (Multiset.count π) hfac_eq
          simp only [Multiset.count_add] at hcnt
          by_cases hmem : π ∈ primaryFactors η₁
          · have hnot2 : π ∉ primaryFactors η₂ := hdisj π hmem
            have hc2 : (primaryFactors δ₂).count π = 0 :=
              Multiset.count_eq_zero.mpr fun hx ↦ hnot2 (Multiset.mem_of_le hp2 hx)
            have hc2' : (primaryFactors δ₂').count π = 0 :=
              Multiset.count_eq_zero.mpr fun hx ↦ hnot2 (Multiset.mem_of_le hp2' hx)
            omega
          · have hc1 : (primaryFactors δ₁).count π = 0 :=
              Multiset.count_eq_zero.mpr fun hx ↦ hmem (Multiset.mem_of_le hp1 hx)
            have hc1' : (primaryFactors δ₁').count π = 0 :=
              Multiset.count_eq_zero.mpr fun hx ↦ hmem (Multiset.mem_of_le hp1' hx)
            omega
        have hδ1 : δ₁ = δ₁' := by
          have hpr := congrArg Multiset.prod hf1
          rwa [primaryFactors_prod hp.1.1.ne_zero, primaryFactors_prod hp'.1.1.ne_zero,
            primaryAssoc_eq_self hp.1.1, primaryAssoc_eq_self hp'.1.1] at hpr
        have hδ2 : δ₂ = δ₂' := mul_left_cancel₀ hp.1.1.ne_zero (by simpa [hδ1] using heq)
        exact Prod.ext hδ1 hδ2
      · intro δ hδ
        rw [mem_primaryDivisors h12] at hδ
        rcases hδ.2 with ⟨γ, hγ⟩
        have hγ0 : γ ≠ 0 := fun h0 ↦ h12 (by rw [hγ, h0, mul_zero])
        have hs_le : primaryFactors δ ≤ primaryFactors η₁ + primaryFactors η₂ := by
          rw [← primaryFactors_mul h1 h2, hγ, primaryFactors_mul hδ.1.ne_zero hγ0]
          exact Multiset.le_add_right _ _
        let s₁ := (primaryFactors δ).filter (· ∈ primaryFactors η₁)
        let s₂ := (primaryFactors δ).filter (· ∈ primaryFactors η₂)
        have hs1_le : s₁ ≤ primaryFactors η₁ := by
          rw [Multiset.le_iff_count]
          intro π
          by_cases hmem : π ∈ primaryFactors η₁
          · have hnot2 : π ∉ primaryFactors η₂ := hdisj π hmem
            have hc := Multiset.le_iff_count.mp hs_le π
            simp only [Multiset.count_add, Multiset.count_eq_zero.mpr hnot2, add_zero] at hc
            simpa [s₁, hmem] using hc
          · simp [s₁, hmem]
        have hs2_le : s₂ ≤ primaryFactors η₂ := by
          rw [Multiset.le_iff_count]
          intro π
          by_cases hmem : π ∈ primaryFactors η₂
          · have hnot1 : π ∉ primaryFactors η₁ := fun hm1 ↦ hdisj π hm1 hmem
            have hc := Multiset.le_iff_count.mp hs_le π
            simp only [Multiset.count_add, Multiset.count_eq_zero.mpr hnot1, zero_add] at hc
            simpa [s₂, hmem] using hc
          · simp [s₂, hmem]
        have hs_split : s₁ + s₂ = primaryFactors δ := by
          ext π
          simp only [s₁, s₂, Multiset.count_add, Multiset.count_filter]
          by_cases hm1 : π ∈ primaryFactors η₁
          · have hnot2 : π ∉ primaryFactors η₂ := hdisj π hm1
            simp [hm1, hnot2]
          · by_cases hm2 : π ∈ primaryFactors η₂
            · simp [hm1, hm2]
            · have hc := Multiset.le_iff_count.mp hs_le π
              simp only [Multiset.count_add, Multiset.count_eq_zero.mpr hm1,
                Multiset.count_eq_zero.mpr hm2, add_zero, Nat.le_zero] at hc
              simp [hm1, hm2, hc]
        have hs1_is : IsPrimary s₁.prod := by
          refine isPrimary_multiset_prod ?_
          intro π hπ
          exact primaryFactors_mem_prime_inFirstSextant (Multiset.mem_of_le hs1_le hπ)
        have hs2_is : IsPrimary s₂.prod := by
          refine isPrimary_multiset_prod ?_
          intro π hπ
          exact primaryFactors_mem_prime_inFirstSextant (Multiset.mem_of_le hs2_le hπ)
        have hd1 : s₁.prod ∈ primaryDivisors η₁ := by
          rw [mem_primaryDivisors h1]
          refine ⟨hs1_is, dvd_trans (Multiset.prod_dvd_prod_of_le hs1_le) ?_⟩
          rw [primaryFactors_prod h1]
          exact (primaryAssoc_associated η₁).symm.dvd
        have hd2 : s₂.prod ∈ primaryDivisors η₂ := by
          rw [mem_primaryDivisors h2]
          refine ⟨hs2_is, dvd_trans (Multiset.prod_dvd_prod_of_le hs2_le) ?_⟩
          rw [primaryFactors_prod h2]
          exact (primaryAssoc_associated η₂).symm.dvd
        refine ⟨(s₁.prod, s₂.prod), Finset.mem_product.mpr ⟨hd1, hd2⟩, ?_⟩
        rw [← Multiset.prod_add, hs_split, primaryFactors_prod hδ.1.ne_zero,
          primaryAssoc_eq_self hδ.1]

/-- Formula for $\sigma(\pi^k)$ on prime powers. -/
theorem sigma_prime_pow {π : EisensteinInt} (hπ : Prime π) (k : ℕ) :
    sigma (π ^ k) = ∑ i ∈ Finset.range (k + 1), (primaryAssoc π) ^ i := by
  have hpk : π ^ k ≠ 0 := pow_ne_zero k hπ.ne_zero
  have hπs : Prime (primaryAssoc π) := by
    rw [primaryAssoc_prime hπ]; exact prime_firstSextantAssoc hπ
  have hπs_norm : 1 < (EisensteinInt.eisensteinNorm (primaryAssoc π)).natAbs := by
    have hne1 : EisensteinInt.eisensteinNorm (primaryAssoc π) ≠ 1 :=
      mt (isUnit_iff_norm_eq_one _).mpr hπs.not_isUnit
    have hne0 : EisensteinInt.eisensteinNorm (primaryAssoc π) ≠ 0 :=
      mt (EisensteinInt.eisensteinNorm_eq_zero_iff _).mp hπs.ne_zero
    have hnn := EisensteinInt.eisensteinNorm_nonneg (primaryAssoc π)
    omega
  rw [sigma_eq_sum_primaryDivisors hpk]
  symm
  refine Finset.sum_bij (s := Finset.range (k + 1)) (t := primaryDivisors (π ^ k))
    (fun i _ ↦ (primaryAssoc π) ^ i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [mem_primaryDivisors hpk]
    have his : IsPrimary ((primaryAssoc π) ^ i) :=
      isPrimary_pow (primaryAssoc_isPrimary hπ.ne_zero) i
    refine ⟨his, dvd_trans (pow_dvd_pow (primaryAssoc π) hi) ?_⟩
    rw [← primaryAssoc_pow]
    exact (primaryAssoc_associated (π ^ k)).symm.dvd
  · intro i _ j _ hij
    have hn := congrArg (fun z : EisensteinInt ↦ (EisensteinInt.eisensteinNorm z).natAbs) hij
    have hpow_norm : ∀ m : ℕ,
        (EisensteinInt.eisensteinNorm ((primaryAssoc π) ^ m)).natAbs =
          (EisensteinInt.eisensteinNorm (primaryAssoc π)).natAbs ^ m := by
      intro m
      induction m with
      | zero => simp [EisensteinInt.eisensteinNorm_one]
      | succ m ih => rw [pow_succ, norm_mul_complete, Int.natAbs_mul, ih, pow_succ]
    rw [hpow_norm i, hpow_norm j] at hn
    exact Nat.pow_right_injective hπs_norm hn
  · intro δ hδ
    rw [mem_primaryDivisors hpk] at hδ
    rcases hδ.2 with ⟨γ, hγ⟩
    have hγ0 : γ ≠ 0 := fun h0 ↦ hpk (by rw [hγ, h0, mul_zero])
    have hs_le : primaryFactors δ ≤ Multiset.replicate k (primaryAssoc π) := by
      have hrep : primaryFactors (π ^ k) = Multiset.replicate k (primaryAssoc π) := by
        rw [primaryFactors_pow hπ.ne_zero k, primaryFactors_prime hπ, Multiset.nsmul_singleton]
      rw [← hrep, hγ, primaryFactors_mul hδ.1.ne_zero hγ0]
      exact Multiset.le_add_right _ _
    obtain ⟨i, hik, hi_eq⟩ := Multiset.le_replicate_iff.mp hs_le
    refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hik), ?_⟩
    have hprod := congrArg Multiset.prod hi_eq
    rw [primaryFactors_prod hδ.1.ne_zero, primaryAssoc_eq_self hδ.1, Multiset.prod_replicate]
      at hprod
    exact hprod.symm

theorem sigma_prime {π : EisensteinInt} (hπ : Prime π) :
    sigma π = 1 + primaryAssoc π := by
  simpa [Finset.sum_range_succ] using sigma_prime_pow hπ 1

/-! ### $\tau$-Mersenne Numbers and $\tau$-Perfect / $\tau$-Norm-Perfect Integers -/

/-- The $\tau$-Mersenne number $M_k = \sigma(\tau^{k-1})$. -/
noncomputable def tauMersenne (τ : EisensteinInt) (k : ℕ) : EisensteinInt :=
  sigma (τ ^ (k - 1))

/-- The norm $A_k = N(M_k)$ of the $\tau$-Mersenne number. -/
noncomputable def tauMersenneNorm (τ : EisensteinInt) (k : ℕ) : ℤ :=
  EisensteinInt.eisensteinNorm (tauMersenne τ k)

/-- Definitional unfolding of `tauMersenne`. -/
lemma tauMersenne_def (τ : EisensteinInt) (k : ℕ) :
    tauMersenne τ k = sigma (τ ^ (k - 1)) := by
  unfold tauMersenne; rfl

/-- `tauMersenne τ 0 = 1`. -/
@[simp] theorem tauMersenne_zero (τ : EisensteinInt) : tauMersenne τ 0 = 1 := by
  simp [tauMersenne_def]

/-- `tauMersenne τ 1 = 1`. -/
@[simp] theorem tauMersenne_one (τ : EisensteinInt) : tauMersenne τ 1 = 1 := by
  simp [tauMersenne_def]

/-- Definitional unfolding of `tauMersenneNorm`. -/
lemma tauMersenneNorm_def (τ : EisensteinInt) (k : ℕ) :
    tauMersenneNorm τ k = EisensteinInt.eisensteinNorm (tauMersenne τ k) := by
  unfold tauMersenneNorm; rfl

/-- The norm $A_k = N(M_k)$ is always nonnegative. -/
theorem tauMersenneNorm_nonneg (τ : EisensteinInt) (k : ℕ) : 0 ≤ tauMersenneNorm τ k :=
  EisensteinInt.eisensteinNorm_nonneg _

/-- General geometric series identity $(\tau^* - 1) M_k = (\tau^*)^k - 1$ for any prime $\tau$
and $k \ge 1$. -/
theorem tauMersenne_mul_primaryAssoc_sub_one {τ : EisensteinInt} (hτ : Prime τ) {k : ℕ}
    (hk : 1 ≤ k) : tauMersenne τ k * (primaryAssoc τ - 1) = (primaryAssoc τ) ^ k - 1 := by
  unfold tauMersenne
  rw [sigma_prime_pow hτ (k - 1), Nat.sub_add_cancel hk]
  exact geom_sum_mul (primaryAssoc τ) k

/-- Geometric series identity $(\tau - 1) M_k = \tau^k - 1$ for a first-sextant prime $\tau$ and
$k \ge 1$. -/
theorem tauMersenne_mul_sub_one {τ : EisensteinInt} (hτ : Prime τ) (hτ1 : InFirstSextant τ)
    {k : ℕ} (hk : 1 ≤ k) : tauMersenne τ k * (τ - 1) = τ ^ k - 1 := by
  unfold tauMersenne
  rw [sigma_prime_pow hτ (k - 1), primaryAssoc_prime hτ, firstSextantAssoc_of_inFirstSextant hτ1,
    Nat.sub_add_cancel hk]
  exact geom_sum_mul τ k

/-- Remark 2.18: when $\tau = 2$, $M_p = 2^p - 1$. -/
theorem tauMersenne_two {p : ℕ} (hp : 1 ≤ p) :
    tauMersenne 2 p = ((2 ^ p - 1 : ℕ) : EisensteinInt) := by
  have h2p : Prime (2 : EisensteinInt) := rational_prime_mod_three_eq_two_inert Nat.prime_two rfl
  have h2_1 : InFirstSextant (2 : EisensteinInt) :=
    (inFirstSextant_iff_coords _).mpr (by decide)
  have hmul := tauMersenne_mul_sub_one h2p h2_1 hp
  have hsub : ((2 : EisensteinInt) - 1) = 1 := by norm_num
  rw [hsub, mul_one] at hmul
  rw [hmul, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]
  norm_num

/-- Predicate stating that $\eta \neq 0$ is $\tau$-perfect: $\sigma(\eta) = \tau \eta$. -/
def IsTauPerfect (τ η : EisensteinInt) : Prop :=
  η ≠ 0 ∧ sigma η = τ * η

/-- Unfolding characterization of `IsTauPerfect`. -/
@[simp, grind =] theorem isTauPerfect_iff (τ η : EisensteinInt) :
    IsTauPerfect τ η ↔ η ≠ 0 ∧ sigma η = τ * η := Iff.rfl

/-- Any $\tau$-perfect number is nonzero. -/
theorem IsTauPerfect.ne_zero {τ η : EisensteinInt} (h : IsTauPerfect τ η) : η ≠ 0 := h.1

/-- Predicate stating that $\eta \neq 0$ is $\tau$-norm-perfect:
$N(\sigma(\eta)) = N(\tau \eta)$. -/
def IsTauNormPerfect (τ η : EisensteinInt) : Prop :=
  η ≠ 0 ∧ EisensteinInt.eisensteinNorm (sigma η) = EisensteinInt.eisensteinNorm (τ * η)

/-- Unfolding characterization of `IsTauNormPerfect`. -/
@[simp, grind =] theorem isTauNormPerfect_iff (τ η : EisensteinInt) :
    IsTauNormPerfect τ η ↔
      η ≠ 0 ∧ EisensteinInt.eisensteinNorm (sigma η) = EisensteinInt.eisensteinNorm (τ * η) :=
  Iff.rfl

/-- Any $\tau$-norm-perfect number is nonzero. -/
theorem IsTauNormPerfect.ne_zero {τ η : EisensteinInt} (h : IsTauNormPerfect τ η) : η ≠ 0 := h.1

/-- Remark 2.20: Every $\tau$-perfect number is $\tau$-norm-perfect. -/
theorem IsTauPerfect.isTauNormPerfect {τ η : EisensteinInt} (h : IsTauPerfect τ η) :
    IsTauNormPerfect τ η :=
  ⟨h.1, congrArg EisensteinInt.eisensteinNorm h.2⟩

/-- Unit multiples on the left of $\tau$-norm-perfect numbers remain $\tau$-norm-perfect. -/
theorem isTauNormPerfect_unit_mul {τ ε η : EisensteinInt} (hε : IsUnit ε)
    (h : IsTauNormPerfect τ η) : IsTauNormPerfect τ (ε * η) := by
  refine ⟨mul_ne_zero hε.ne_zero h.1, ?_⟩
  rw [sigma_unit_mul hε, h.2, mul_left_comm τ ε η, norm_mul_complete ε,
    (isUnit_iff_norm_eq_one ε).mp hε, one_mul]

/-- Unit multiples on the right of $\tau$-norm-perfect numbers remain $\tau$-norm-perfect. -/
theorem isTauNormPerfect_mul_unit {τ η ε : EisensteinInt} (hε : IsUnit ε)
    (h : IsTauNormPerfect τ η) : IsTauNormPerfect τ (η * ε) := by
  rw [mul_comm]
  exact isTauNormPerfect_unit_mul hε h

/-! ### Remark 2.15 and Section 2 Inline Example Counterexamples and Repairs -/

/-- Counterexample to Remark 2.15 at $n = 3$: `sigma (3 : EisensteinInt) = 6 + 4ω`, whereas
the rational sum-of-divisors of $3$ is $1 + 3 = 4$. -/
theorem remark_230_counterexample_three :
    sigma (3 : EisensteinInt) = ⟨6, 4⟩ ∧
      sigma (3 : EisensteinInt) ≠ ((∑ d ∈ (3 : ℕ).divisors, d : ℕ) : EisensteinInt) := by
  have hτ : Prime (1 - (QuadraticAlgebra.omega : EisensteinInt)) := rational_prime_three.1
  have hu : IsUnit (-(QuadraticAlgebra.omega : EisensteinInt) ^ 2) :=
    ((eisenstein_units_six _).mpr (by
      have h : -(QuadraticAlgebra.omega : EisensteinInt) ^ 2 = 1 + QuadraticAlgebra.omega := by
        ext <;> decide
      simp [h]))
  have hass : firstSextantAssoc (1 - (QuadraticAlgebra.omega : EisensteinInt)) =
      QuadraticAlgebra.omega + 2 := by
    refine firstSextantAssoc_eq_of_associated ⟨⟨1 + QuadraticAlgebra.omega,
      -QuadraticAlgebra.omega, by ext <;> decide, by ext <;> decide⟩, by ext <;> decide⟩ ?_
    rw [inFirstSextant_iff_coords]
    have hre : (QuadraticAlgebra.omega + 2 : EisensteinInt).re = 2 := by decide
    have him : (QuadraticAlgebra.omega + 2 : EisensteinInt).im = 1 := by decide
    omega
  have h3 : (3 : EisensteinInt) =
      -(QuadraticAlgebra.omega : EisensteinInt) ^ 2 *
        (1 - (QuadraticAlgebra.omega : EisensteinInt)) ^ 2 := rational_prime_three.2
  have hsig : sigma (3 : EisensteinInt) = ⟨6, 4⟩ := by
    rw [h3, sigma_unit_mul hu, sigma_prime_pow hτ 2, primaryAssoc_prime hτ, hass,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ext <;> decide
  refine ⟨hsig, ?_⟩
  rw [hsig]
  decide

/-- Sharp repair of Remark 2.15: for positive $n \in \mathbb{N}$ whose rational prime
factors are all $\equiv 2 \pmod 3$, $\sigma(n)$ equals the rational sum-of-divisors of $n$. -/
theorem sigma_nat_eq_sum_divisors_of_prime_mod_three_eq_two {n : ℕ} (hn : 0 < n)
    (hp : ∀ p ∈ n.primeFactors, p % 3 = 2) :
    sigma (n : EisensteinInt) = ((∑ d ∈ n.divisors, d : ℕ) : EisensteinInt) := by
  suffices h : ∀ (m : ℕ), 0 < m → (∀ p ∈ m.primeFactors, p % 3 = 2) →
      sigma (m : EisensteinInt) = ((∑ d ∈ m.divisors, d : ℕ) : EisensteinInt) from
    h n hn hp
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hpm
    rcases Nat.eq_or_lt_of_le hm with rfl | hm1
    · simp
    · let p := m.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_mem : p ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, Nat.minFac_dvd m, by omega⟩
      have hp3 : p % 3 = 2 := hpm p hp_mem
      have hpe : Prime (p : EisensteinInt) := rational_prime_mod_three_eq_two_inert hp_prime hp3
      have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp_prime.pos
      have hp_first : InFirstSextant (p : EisensteinInt) := by
        rw [inFirstSextant_iff_coords]
        have hre : (p : EisensteinInt).re = p := by simp
        have him : (p : EisensteinInt).im = 0 := by simp
        omega
      let k := m.factorization p
      let r := m / p ^ k
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hm hpk_dvd) (pow_pos hp_prime.pos k)
      have hcop : Nat.Coprime (p ^ k) r :=
        (Nat.coprime_ordCompl hp_prime hm.ne').pow_left k
      have hm_eq : m = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
      have hr_lt : r < m := by
        have hk_pos : 0 < k := hp_prime.factorization_pos_of_dvd hm.ne' (Nat.minFac_dvd m)
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp_prime.one_lt hk_pos.ne'
        calc r = 1 * r := (one_mul r).symm
          _ < p ^ k * r := Nat.mul_lt_mul_of_pos_right hpk_gt1 hr_pos
          _ = m := hm_eq.symm
      have hpr : ∀ q ∈ r.primeFactors, q % 3 = 2 := by
        intro q hq
        refine hpm q ?_
        have hqr := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpk_dvd) hm.ne' hq
        exact hqr
      have ihr := ih r hr_lt hr_pos hpr
      have hcop_e : IsRelPrime ((p : EisensteinInt) ^ k) (r : EisensteinInt) := by
        have hc : IsCoprime ((p ^ k : ℕ) : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
        have hc2 := hc.map (Int.castRingHom EisensteinInt)
        simpa using hc2.isRelPrime
      have hsig_pk : sigma ((p : EisensteinInt) ^ k) =
          ((∑ d ∈ (p ^ k).divisors, d : ℕ) : EisensteinInt) := by
        rw [sigma_prime_pow hpe k, primaryAssoc_prime hpe,
          firstSextantAssoc_of_inFirstSextant hp_first, Nat.divisors_prime_pow hp_prime,
          Finset.sum_map]
        simp
      have hmul_div : ∑ d ∈ m.divisors, d = (∑ d ∈ (p ^ k).divisors, d) * ∑ d ∈ r.divisors, d := by
        conv_lhs => rw [hm_eq]
        exact hcop.sum_divisors_mul
      conv_lhs => rw [hm_eq, Nat.cast_mul, Nat.cast_pow]
      rw [sigma_mul_of_coprime hcop_e, hsig_pk, ihr, ← Nat.cast_mul, ← hmul_div]

private lemma four_mul_eisensteinNorm (z : EisensteinInt) :
    4 * EisensteinInt.eisensteinNorm z = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by
  rw [EisensteinInt.eisensteinNorm_def]
  ring

private lemma sq_two_re_sub_im_le_four_mul_norm (z : EisensteinInt) :
    (2 * z.re - z.im) ^ 2 ≤ 4 * EisensteinInt.eisensteinNorm z := by
  have h := four_mul_eisensteinNorm z
  nlinarith [sq_nonneg z.im]

private lemma eisensteinNorm_sub_one (z : EisensteinInt) :
    EisensteinInt.eisensteinNorm (z - 1) =
      EisensteinInt.eisensteinNorm z - (2 * z.re - z.im) + 1 := by
  simp only [EisensteinInt.eisensteinNorm_def, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  ring

private lemma eisensteinNorm_pow (z : EisensteinInt) (m : ℕ) :
    EisensteinInt.eisensteinNorm (z ^ m) = (EisensteinInt.eisensteinNorm z) ^ m := by
  induction m with
  | zero => simp [EisensteinInt.eisensteinNorm_one]
  | succ m ih => rw [pow_succ, norm_mul_complete, ih, pow_succ]

private lemma eisensteinNorm_star (z : EisensteinInt) :
    EisensteinInt.eisensteinNorm (star z) = EisensteinInt.eisensteinNorm z := by
  simp only [EisensteinInt.eisensteinNorm_def, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

private lemma eisensteinNorm_natCast (m : ℕ) :
    EisensteinInt.eisensteinNorm (m : EisensteinInt) = (m : ℤ) ^ 2 := by
  simp only [EisensteinInt.eisensteinNorm_def, QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast]
  ring

private lemma sum_divisors_prime_pow_mul_sub_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((∑ d ∈ (p ^ k).divisors, d : ℕ) : ℤ) * ((p : ℤ) - 1) = (p : ℤ) ^ (k + 1) - 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.cast_sum, Nat.cast_pow]
  exact geom_sum_mul (p : ℤ) (k + 1)

private lemma norm_sigma_three_pow_gt {k : ℕ} (hk : 1 ≤ k) :
    ((∑ d ∈ (3 ^ k).divisors, d : ℕ) : ℤ) ^ 2 <
      EisensteinInt.eisensteinNorm (sigma ((3 : EisensteinInt) ^ k)) := by
  let τ : EisensteinInt := QuadraticAlgebra.omega + 2
  have hτ_prime : Prime τ :=
    prime_of_norm_natPrime Nat.prime_three (by rw [EisensteinInt.eisensteinNorm_def]; decide)
  have hτ_first : InFirstSextant τ := (inFirstSextant_iff_coords _).mpr (by decide)
  have hτ_norm : EisensteinInt.eisensteinNorm τ = 3 := by
    rw [EisensteinInt.eisensteinNorm_def]; decide
  have hτ_sub1_norm : EisensteinInt.eisensteinNorm (τ - 1) = 1 := by
    rw [EisensteinInt.eisensteinNorm_def]; decide
  have hu : IsUnit (-QuadraticAlgebra.omega : EisensteinInt) :=
    (eisenstein_units_six _).mpr (by simp)
  have h3_eq : (3 : EisensteinInt) = -QuadraticAlgebra.omega * τ ^ 2 := by
    ext <;> decide
  have hsig_eq : sigma ((3 : EisensteinInt) ^ k) = tauMersenne τ (2 * k + 1) := by
    rw [h3_eq, mul_pow, ← pow_mul, sigma_unit_mul (hu.pow k), tauMersenne_def,
      Nat.add_sub_cancel]
  have hmul_sub : tauMersenne τ (2 * k + 1) * (τ - 1) = τ ^ (2 * k + 1) - 1 :=
    tauMersenne_mul_sub_one hτ_prime hτ_first (by omega)
  let z : EisensteinInt := τ ^ (2 * k + 1)
  have hz_norm : EisensteinInt.eisensteinNorm z = (3 : ℤ) ^ (2 * k + 1) := by
    rw [eisensteinNorm_pow, hτ_norm]
  have hnorm_sig :
      EisensteinInt.eisensteinNorm (sigma ((3 : EisensteinInt) ^ k)) =
        (3 : ℤ) ^ (2 * k + 1) - (2 * z.re - z.im) + 1 := by
    have hn := congrArg EisensteinInt.eisensteinNorm hmul_sub
    rw [norm_mul_complete, hτ_sub1_norm, mul_one, ← hsig_eq] at hn
    rw [hn, eisensteinNorm_sub_one, hz_norm]
  have htrace_sq : (2 * z.re - z.im) ^ 2 ≤ 4 * (3 : ℤ) ^ (2 * k + 1) := by
    rw [← hz_norm]
    exact sq_two_re_sub_im_le_four_mul_norm z
  have hpow_ge : 3 * (3 : ℤ) ^ (k + 1) ≤ (3 : ℤ) ^ (2 * k + 1) := by
    have hk_eq : 2 * k + 1 = (k - 1) + 1 + (k + 1) := by omega
    have hpow1 : (3 : ℤ) ^ 1 ≤ (3 : ℤ) ^ ((k - 1) + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc 3 * (3 : ℤ) ^ (k + 1) = (3 : ℤ) ^ 1 * (3 : ℤ) ^ (k + 1) := by ring
      _ ≤ (3 : ℤ) ^ ((k - 1) + 1) * (3 : ℤ) ^ (k + 1) := by gcongr
      _ = (3 : ℤ) ^ (2 * k + 1) := by rw [← pow_add, ← hk_eq]
  have hpow_sq : ((3 : ℤ) ^ (k + 1)) ^ 2 = 3 * (3 : ℤ) ^ (2 * k + 1) := by
    have hk_eq : (k + 1) + (k + 1) = 1 + (2 * k + 1) := by omega
    calc ((3 : ℤ) ^ (k + 1)) ^ 2 = (3 : ℤ) ^ ((k + 1) + (k + 1)) := by ring
      _ = (3 : ℤ) ^ (1 + (2 * k + 1)) := by rw [hk_eq]
      _ = 3 * (3 : ℤ) ^ (2 * k + 1) := by rw [pow_add, pow_one]
  have hpow_pos : (0 : ℤ) < (3 : ℤ) ^ (k + 1) := pow_pos (by norm_num) _
  let A : ℤ := (3 : ℤ) ^ (2 * k + 1) + 2 * (3 : ℤ) ^ (k + 1) + 3
  have hA_gt : 5 * (3 : ℤ) ^ (k + 1) < A := by dsimp [A]; omega
  have htrace_lt : 4 * (2 * z.re - z.im) < A := by
    have h1 : (4 * (2 * z.re - z.im)) ^ 2 ≤ 64 * (3 : ℤ) ^ (2 * k + 1) := by nlinarith
    have h2 : 75 * (3 : ℤ) ^ (2 * k + 1) < A ^ 2 := by nlinarith
    nlinarith
  have hsum_eq : 2 * ((∑ d ∈ (3 ^ k).divisors, d : ℕ) : ℤ) = (3 : ℤ) ^ (k + 1) - 1 := by
    have hs := sum_divisors_prime_pow_mul_sub_one Nat.prime_three k
    simp only [Nat.cast_ofNat] at hs
    linarith
  have h4_lt :
      ((3 : ℤ) ^ (k + 1) - 1) ^ 2 <
        4 * EisensteinInt.eisensteinNorm (sigma ((3 : EisensteinInt) ^ k)) := by
    rw [hnorm_sig]
    dsimp [A] at htrace_lt
    nlinarith
  nlinarith

private lemma sum_divisors_lt_norm_sigma_prime_pow_of_mod_one {p k : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) (hk : 1 ≤ k) {ρ : EisensteinInt} (hρ_prime : Prime ρ)
    (hρ_norm : EisensteinInt.eisensteinNorm ρ = p) :
    ((∑ d ∈ (p ^ k).divisors, d : ℕ) : ℤ) < EisensteinInt.eisensteinNorm (sigma (ρ ^ k)) := by
  have hp4 : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
  have hp_ge7 : 7 ≤ p := by
    have := hp.two_le
    omega
  let w : EisensteinInt := primaryAssoc ρ
  have hw_prime : Prime w := by
    dsimp only [w]
    rw [primaryAssoc_prime hρ_prime]; exact prime_firstSextantAssoc hρ_prime
  have hw_first : InFirstSextant w := by
    dsimp only [w]
    rw [primaryAssoc_prime hρ_prime]; exact inFirstSextant_firstSextantAssoc hρ_prime.ne_zero
  have hw_norm : EisensteinInt.eisensteinNorm w = p := by
    rw [eisensteinNorm_primaryAssoc, hρ_norm]
  have hw_coords := (inFirstSextant_iff_coords w).mp hw_first
  have hw_re_ge3 : 3 ≤ w.re := by
    have hn_def : w.re ^ 2 - w.re * w.im + w.im ^ 2 = (p : ℤ) := by
      rw [← EisensteinInt.eisensteinNorm_def, hw_norm]
    have hre_sq : (7 : ℤ) ≤ w.re ^ 2 := by nlinarith
    nlinarith
  have hw_sub1_le : EisensteinInt.eisensteinNorm (w - 1) ≤ (p : ℤ) - 3 := by
    rw [eisensteinNorm_sub_one, hw_norm]
    omega
  have hw_sub1_pos : 0 < EisensteinInt.eisensteinNorm (w - 1) := by
    have hne : w - 1 ≠ 0 := sub_ne_zero.mpr fun h1 ↦ hw_prime.not_isUnit (h1 ▸ isUnit_one)
    have hnn := EisensteinInt.eisensteinNorm_nonneg (w - 1)
    have hnz := mt (EisensteinInt.eisensteinNorm_eq_zero_iff (w - 1)).mp hne
    omega
  have hmul_sub : sigma (ρ ^ k) * (w - 1) = w ^ (k + 1) - 1 := by
    have hm := tauMersenne_mul_primaryAssoc_sub_one hρ_prime (by omega : 1 ≤ k + 1)
    simpa [tauMersenne_def, w] using hm
  let z : EisensteinInt := w ^ (k + 1)
  have hz_norm : EisensteinInt.eisensteinNorm z = (p : ℤ) ^ (k + 1) := by
    rw [eisensteinNorm_pow, hw_norm]
  have hnorm_mul :
      EisensteinInt.eisensteinNorm (sigma (ρ ^ k)) * EisensteinInt.eisensteinNorm (w - 1) =
        (p : ℤ) ^ (k + 1) - (2 * z.re - z.im) + 1 := by
    have hn := congrArg EisensteinInt.eisensteinNorm hmul_sub
    rw [norm_mul_complete, eisensteinNorm_sub_one (w ^ (k + 1)), hz_norm] at hn
    exact hn
  have htrace_sq : (2 * z.re - z.im) ^ 2 ≤ 4 * (p : ℤ) ^ (k + 1) := by
    rw [← hz_norm]
    exact sq_two_re_sub_im_le_four_mul_norm z
  have hp_z : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_ge7
  have hpk_ge : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ (k + 1) :=
    pow_le_pow_right₀ (by omega) (by omega)
  have hpk_pos : (0 : ℤ) < (p : ℤ) ^ (k + 1) := pow_pos (by omega) _
  let B : ℤ := 2 * (p : ℤ) ^ (k + 1) + 2 * (p : ℤ) - 4
  have hB_gt : 2 * (p : ℤ) ^ (k + 1) < B := by dsimp [B]; omega
  have htrace_bound : ((p : ℤ) - 1) * (2 * z.re - z.im) < B := by
    have h1 : (((p : ℤ) - 1) * (2 * z.re - z.im)) ^ 2 ≤
        4 * ((p : ℤ) - 1) ^ 2 * (p : ℤ) ^ (k + 1) := by
      calc (((p : ℤ) - 1) * (2 * z.re - z.im)) ^ 2 =
            ((p : ℤ) - 1) ^ 2 * (2 * z.re - z.im) ^ 2 := by ring
        _ ≤ ((p : ℤ) - 1) ^ 2 * (4 * (p : ℤ) ^ (k + 1)) := by gcongr
        _ = 4 * ((p : ℤ) - 1) ^ 2 * (p : ℤ) ^ (k + 1) := by ring
    have h2 : ((p : ℤ) - 1) ^ 2 < (p : ℤ) ^ (k + 1) := by nlinarith
    have h3 : 4 * ((p : ℤ) - 1) ^ 2 * (p : ℤ) ^ (k + 1) < 4 * ((p : ℤ) ^ (k + 1)) ^ 2 := by
      nlinarith
    have h4 : 4 * ((p : ℤ) ^ (k + 1)) ^ 2 < B ^ 2 := by nlinarith
    nlinarith
  let S : ℤ := ((∑ d ∈ (p ^ k).divisors, d : ℕ) : ℤ)
  have hS_eq : S * ((p : ℤ) - 1) = (p : ℤ) ^ (k + 1) - 1 :=
    sum_divisors_prime_pow_mul_sub_one hp k
  have hcleared :
      S * ((p : ℤ) - 1) * EisensteinInt.eisensteinNorm (w - 1) <
        EisensteinInt.eisensteinNorm (sigma (ρ ^ k)) * ((p : ℤ) - 1) *
          EisensteinInt.eisensteinNorm (w - 1) := by
    rw [hS_eq, mul_right_comm, hnorm_mul]
    have hle1 :
        ((p : ℤ) ^ (k + 1) - 1) * EisensteinInt.eisensteinNorm (w - 1) ≤
          ((p : ℤ) ^ (k + 1) - 1) * ((p : ℤ) - 3) :=
      mul_le_mul_of_nonneg_left hw_sub1_le (by omega)
    dsimp [B] at htrace_bound
    nlinarith
  have hstep1 : S * ((p : ℤ) - 1) <
      EisensteinInt.eisensteinNorm (sigma (ρ ^ k)) * ((p : ℤ) - 1) :=
    lt_of_mul_lt_mul_right hcleared (le_of_lt hw_sub1_pos)
  exact lt_of_mul_lt_mul_right hstep1 (by omega : (0 : ℤ) ≤ (p : ℤ) - 1)

private lemma norm_sigma_prime_pow_mod_one_gt {p k : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hk : 1 ≤ k) :
    ((∑ d ∈ (p ^ k).divisors, d : ℕ) : ℤ) ^ 2 <
      EisensteinInt.eisensteinNorm (sigma ((p : EisensteinInt) ^ k)) := by
  obtain ⟨π, hπ_prime, hp_eq, hπ_nass⟩ := rational_prime_mod_three_eq_one_splits hp hp3
  have hπ_norm : EisensteinInt.eisensteinNorm π = p := by
    have hn := congrArg EisensteinInt.eisensteinNorm hp_eq
    rw [eisensteinNorm_natCast, norm_mul_complete, eisensteinNorm_star] at hn
    have hnn := EisensteinInt.eisensteinNorm_nonneg π
    have hp0 : (0 : ℤ) ≤ p := Nat.cast_nonneg p
    nlinarith
  have hstar_norm : EisensteinInt.eisensteinNorm (star π) = p := by
    rw [eisensteinNorm_star, hπ_norm]
  have hcop : IsRelPrime (π ^ k) ((star π) ^ k) :=
    isRelPrime_prime_pow_of_not_associated hπ_prime (prime_star_iff.mpr hπ_prime) hπ_nass k k
  have hnorm_split :
      EisensteinInt.eisensteinNorm (sigma ((p : EisensteinInt) ^ k)) =
        EisensteinInt.eisensteinNorm (sigma (π ^ k)) *
          EisensteinInt.eisensteinNorm (sigma ((star π) ^ k)) := by
    rw [hp_eq, mul_pow, sigma_mul_of_coprime hcop, norm_mul_complete]
  have hlt1 := sum_divisors_lt_norm_sigma_prime_pow_of_mod_one hp hp3 hk hπ_prime hπ_norm
  have hlt2 := sum_divisors_lt_norm_sigma_prime_pow_of_mod_one hp hp3 hk
    (prime_star_iff.mpr hπ_prime) hstar_norm
  have hS_pos : (0 : ℤ) < ((∑ d ∈ (p ^ k).divisors, d : ℕ) : ℤ) := by
    exact_mod_cast Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero k hp.ne_zero)⟩
  rw [hnorm_split]
  nlinarith

private lemma sum_divisors_sq_le_norm_sigma {m : ℕ} (hm : 0 < m) :
    ((∑ d ∈ m.divisors, d : ℕ) : ℤ) ^ 2 ≤
        EisensteinInt.eisensteinNorm (sigma (m : EisensteinInt)) ∧
      ((∃ p ∈ m.primeFactors, p % 3 ≠ 2) →
        ((∑ d ∈ m.divisors, d : ℕ) : ℤ) ^ 2 <
          EisensteinInt.eisensteinNorm (sigma (m : EisensteinInt))) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hm1
    · simp
    · let p := m.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      let k := m.factorization p
      let r := m / p ^ k
      have hk_pos : 1 ≤ k :=
        Nat.succ_le_of_lt (hp_prime.factorization_pos_of_dvd hm.ne' (Nat.minFac_dvd m))
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hm hpk_dvd) (pow_pos hp_prime.pos k)
      have hcop : Nat.Coprime (p ^ k) r :=
        (Nat.coprime_ordCompl hp_prime hm.ne').pow_left k
      have hm_eq : m = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
      have hr_lt : r < m := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp_prime.one_lt (by omega)
        calc r = 1 * r := (one_mul r).symm
          _ < p ^ k * r := Nat.mul_lt_mul_of_pos_right hpk_gt1 hr_pos
          _ = m := hm_eq.symm
      have hcop_e : IsRelPrime ((p : EisensteinInt) ^ k) (r : EisensteinInt) := by
        have hc : IsCoprime ((p ^ k : ℕ) : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
        have hc2 := hc.map (Int.castRingHom EisensteinInt)
        simpa using hc2.isRelPrime
      have hnorm_prod :
          EisensteinInt.eisensteinNorm (sigma (m : EisensteinInt)) =
            EisensteinInt.eisensteinNorm (sigma ((p : EisensteinInt) ^ k)) *
              EisensteinInt.eisensteinNorm (sigma (r : EisensteinInt)) := by
        conv_lhs => rw [hm_eq, Nat.cast_mul, Nat.cast_pow]
        rw [sigma_mul_of_coprime hcop_e, norm_mul_complete]
      have hsum_prod :
          ((∑ d ∈ m.divisors, d : ℕ) : ℤ) ^ 2 =
            ((∑ d ∈ (p ^ k).divisors, d : ℕ) : ℤ) ^ 2 *
              ((∑ d ∈ r.divisors, d : ℕ) : ℤ) ^ 2 := by
        have hmul_div : ∑ d ∈ m.divisors, d =
          (∑ d ∈ (p ^ k).divisors, d) * ∑ d ∈ r.divisors, d := by
          conv_lhs => rw [hm_eq]
          exact hcop.sum_divisors_mul
        rw [hmul_div, Nat.cast_mul, mul_pow]
      have hpk_part :
          ((∑ d ∈ (p ^ k).divisors, d : ℕ) : ℤ) ^ 2 ≤
              EisensteinInt.eisensteinNorm (sigma ((p : EisensteinInt) ^ k)) ∧
            (p % 3 ≠ 2 →
              ((∑ d ∈ (p ^ k).divisors, d : ℕ) : ℤ) ^ 2 <
                EisensteinInt.eisensteinNorm (sigma ((p : EisensteinInt) ^ k))) := by
        by_cases hp3 : p % 3 = 2
        · refine ⟨?_, fun hne ↦ absurd hp3 hne⟩
          have hsig := sigma_nat_eq_sum_divisors_of_prime_mod_three_eq_two
            (pow_pos hp_prime.pos k) (fun q hq ↦ by
              have hqp : q = p := Nat.prime_eq_prime_of_dvd_pow
                (Nat.mem_primeFactors.mp hq).1 hp_prime (Nat.mem_primeFactors.mp hq).2.1
              exact hqp ▸ hp3)
          rw [Nat.cast_pow] at hsig
          rw [hsig, eisensteinNorm_natCast]
        · have hlt :
              ((∑ d ∈ (p ^ k).divisors, d : ℕ) : ℤ) ^ 2 <
                EisensteinInt.eisensteinNorm (sigma ((p : EisensteinInt) ^ k)) := by
            have hp_mod : p % 3 = 0 ∨ p % 3 = 1 := by omega
            rcases hp_mod with hp0 | hp1
            · have hp_eq3 : p = 3 :=
                ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).mp
                  (Nat.dvd_of_mod_eq_zero hp0)).symm
              rw [hp_eq3]
              exact norm_sigma_three_pow_gt hk_pos
            · exact norm_sigma_prime_pow_mod_one_gt hp_prime hp1 hk_pos
          exact ⟨le_of_lt hlt, fun _ ↦ hlt⟩
      obtain ⟨hr_le, hr_lt_imp⟩ := ih r hr_lt hr_pos
      have hSpk_pos : (0 : ℤ) < ((∑ d ∈ (p ^ k).divisors, d : ℕ) : ℤ) ^ 2 := by
        have h1 : 0 < ∑ d ∈ (p ^ k).divisors, d :=
          Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
            ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero k hp_prime.ne_zero)⟩
        exact sq_pos_of_pos (Nat.cast_pos.mpr h1)
      have hSr_pos : (0 : ℤ) < ((∑ d ∈ r.divisors, d : ℕ) : ℤ) ^ 2 := by
        have h1 : 0 < ∑ d ∈ r.divisors, d :=
          Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
            ⟨1, Nat.one_mem_divisors.mpr hr_pos.ne'⟩
        exact sq_pos_of_pos (Nat.cast_pos.mpr h1)
      refine ⟨?_, ?_⟩
      · rw [hsum_prod, hnorm_prod]
        exact mul_le_mul hpk_part.1 hr_le (le_of_lt hSr_pos)
          (le_trans (le_of_lt hSpk_pos) hpk_part.1)
      · rintro ⟨q, hq_mem, hq_ne2⟩
        obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq_mem
        rw [hsum_prod, hnorm_prod]
        by_cases hqp : q = p
        · subst hqp
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hpk_part.2 hq_ne2) hr_le
            (le_of_lt hSpk_pos) (lt_of_lt_of_le hSr_pos hr_le)
        · have hq_dvd_r : q ∣ r := by
            rw [hm_eq] at hq_dvd
            rcases hq_prime.dvd_mul.mp hq_dvd with hqpk | hqr
            · exact absurd (Nat.prime_eq_prime_of_dvd_pow hq_prime hp_prime hqpk) hqp
            · exact hqr
          have hq_mem_r : q ∈ r.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_r, hr_pos.ne'⟩
          exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hpk_part.1 (hr_lt_imp ⟨q, hq_mem_r, hq_ne2⟩)
            (le_of_lt hSr_pos) (lt_of_lt_of_le hSpk_pos hpk_part.1)

/-- Sharp iff characterization of Remark 2.15: for positive $n \in \mathbb{N}$, $\sigma(n)$
equals the rational sum-of-divisors of $n$ if and only if every rational prime factor of $n$ is
congruent to $2 \pmod 3$. -/
theorem sigma_nat_eq_sum_divisors_iff {n : ℕ} (hn : 0 < n) :
    sigma (n : EisensteinInt) = ((∑ d ∈ n.divisors, d : ℕ) : EisensteinInt) ↔
      ∀ p ∈ n.primeFactors, p % 3 = 2 := by
  refine ⟨fun hsig p hp ↦ ?_, sigma_nat_eq_sum_divisors_of_prime_mod_three_eq_two hn⟩
  by_contra hp_ne2
  have hlt := (sum_divisors_sq_le_norm_sigma hn).2 ⟨p, hp, hp_ne2⟩
  have hnorm := congrArg EisensteinInt.eisensteinNorm hsig
  rw [eisensteinNorm_natCast] at hnorm
  omega

/-- Counterexample to the misprinted $\tau = \omega + 3$ claim in the Section 2 inline examples
(`Perfect.ltx`): for $\tau = \omega + 3$ and $p = 11$, $M_{11}$ is composite (divisible by
$9 + 2\omega$ of norm $67$) and $\tau^{10}\overline{M_{11}}$ is not $\tau$-norm-perfect
($3 \mid N(\sigma(\eta))$ while $3 \nmid N(\tau\eta)$). (The intended value is
$\tau = \omega + 2$.) -/
theorem example_264_omega_plus_three_counterexample :
    let τ : EisensteinInt := QuadraticAlgebra.omega + 3
    ¬ Prime (tauMersenne τ 11) ∧
      ¬ IsTauNormPerfect τ (τ ^ 10 * star (tauMersenne τ 11)) := by
  dsimp only
  let τ : EisensteinInt := QuadraticAlgebra.omega + 3
  have hτ_eq : τ = ⟨3, 1⟩ := by simp only [τ]; ext <;> decide
  have hτ_norm : EisensteinInt.eisensteinNorm τ = 7 := by
    rw [hτ_eq, EisensteinInt.eisensteinNorm_def]; decide
  have hτ_prime : Prime τ := prime_of_norm_natPrime (by decide : Nat.Prime 7) hτ_norm
  have hτ_first : InFirstSextant τ := by
    rw [inFirstSextant_iff_coords, hτ_eq]; decide
  have hmul_eq : tauMersenne τ 11 * (τ - 1) = τ ^ 11 - 1 :=
    tauMersenne_mul_sub_one hτ_prime hτ_first (by decide)
  have hm11_eq : tauMersenne τ 11 = ⟨-25718, -89⟩ := by
    have hsub : (⟨-25718, -89⟩ : EisensteinInt) * (τ - 1) = τ ^ 11 - 1 := by
      rw [hτ_eq]; ext <;> decide
    have hne : τ - 1 ≠ 0 := by rw [hτ_eq]; decide
    exact mul_right_cancel₀ hne (hmul_eq.trans hsub.symm)
  have hcM_eq : star (tauMersenne τ 11) = ⟨-25629, 89⟩ := by
    rw [hm11_eq]; ext <;> decide
  let π : EisensteinInt := ⟨9, 2⟩
  let q : EisensteinInt := ⟨-2675, 777⟩
  have hπ_norm : EisensteinInt.eisensteinNorm π = 67 := by
    rw [EisensteinInt.eisensteinNorm_def]; decide
  have hπ_prime : Prime π := prime_of_norm_natPrime (by decide : Nat.Prime 67) hπ_norm
  have hπ_first : InFirstSextant π := (inFirstSextant_iff_coords _).mpr (by decide)
  have hcM_fac : star (tauMersenne τ 11) = π * q := by
    rw [hcM_eq]; ext <;> decide
  have hq_norm : EisensteinInt.eisensteinNorm q = 9837829 := by
    rw [EisensteinInt.eisensteinNorm_def]; decide
  have hq0 : q ≠ 0 := fun h0 ↦ by
    rw [h0, EisensteinInt.eisensteinNorm_zero] at hq_norm; norm_num at hq_norm
  have hq_nu : ¬ IsUnit q := by
    rw [isUnit_iff_norm_eq_one, hq_norm]; norm_num
  have hcM_not_prime : ¬ Prime (star (tauMersenne τ 11)) := by
    rw [hcM_fac]
    intro hp
    rcases hp.dvd_or_dvd dvd_rfl with h | h
    · have h1 : π * q ∣ π * 1 := by simpa [mul_one] using h
      exact absurd (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hπ_prime.ne_zero).mp h1)) hq_nu
    · have h1 : π * q ∣ 1 * q := by simpa [one_mul] using h
      exact absurd (isUnit_of_dvd_one ((mul_dvd_mul_iff_right hq0).mp h1)) hπ_prime.not_isUnit
  refine ⟨fun hp ↦ hcM_not_prime (prime_star_iff.mpr hp), fun hnp ↦ ?_⟩
  have hcM_norm : EisensteinInt.eisensteinNorm (star (tauMersenne τ 11)) = 659134543 := by
    rw [hcM_eq, EisensteinInt.eisensteinNorm_def]; decide
  have hndvd_πq : ¬ π ∣ q := by
    rintro ⟨r, hr⟩
    have hnorm_dvd := congrArg EisensteinInt.eisensteinNorm hr
    rw [norm_mul_complete, hπ_norm, hq_norm] at hnorm_dvd
    omega
  have hcop_πq : IsRelPrime π q := by
    simpa using isRelPrime_prime_pow_left hπ_prime hndvd_πq 1
  have hndvd_τ : ¬ τ ∣ star (tauMersenne τ 11) := by
    rintro ⟨r, hr⟩
    have hnorm_dvd := congrArg EisensteinInt.eisensteinNorm hr
    rw [norm_mul_complete, hτ_norm, hcM_norm] at hnorm_dvd
    omega
  have hcop_τ : IsRelPrime (τ ^ 10) (star (tauMersenne τ 11)) :=
    isRelPrime_prime_pow_left hτ_prime hndvd_τ 10
  have hsig_eq : sigma (τ ^ 10 * star (tauMersenne τ 11)) =
      tauMersenne τ 11 * ((1 + π) * sigma q) := by
    rw [sigma_mul_of_coprime hcop_τ, ← tauMersenne_def τ 11, hcM_fac,
      sigma_mul_of_coprime hcop_πq, sigma_prime hπ_prime, primaryAssoc_prime hπ_prime,
      firstSextantAssoc_of_inFirstSextant hπ_first]
  have h1π_norm : EisensteinInt.eisensteinNorm (1 + π) = 84 := by
    rw [EisensteinInt.eisensteinNorm_def]; decide
  have h3_dvd_lhs : (3 : ℤ) ∣ EisensteinInt.eisensteinNorm
      (sigma (τ ^ 10 * star (tauMersenne τ 11))) := by
    rw [hsig_eq, norm_mul_complete, norm_mul_complete, h1π_norm]
    exact ⟨EisensteinInt.eisensteinNorm (tauMersenne τ 11) *
      (28 * EisensteinInt.eisensteinNorm (sigma q)), by ring⟩
  have hrhs_norm : EisensteinInt.eisensteinNorm (τ * (τ ^ 10 * star (tauMersenne τ 11))) =
      7 ^ 11 * 659134543 := by
    rw [norm_mul_complete, norm_mul_complete, show EisensteinInt.eisensteinNorm (τ ^ 10) =
      (EisensteinInt.eisensteinNorm τ) ^ 10 by
      clear h3_dvd_lhs hsig_eq; induction 10 with
      | zero => simp [EisensteinInt.eisensteinNorm_one]
      | succ n ih => rw [pow_succ, norm_mul_complete, ih, pow_succ], hτ_norm, hcM_norm]
    ring
  rw [hnp.2, hrhs_norm] at h3_dvd_lhs
  omega

end Papers.arxiv_1608_00157
