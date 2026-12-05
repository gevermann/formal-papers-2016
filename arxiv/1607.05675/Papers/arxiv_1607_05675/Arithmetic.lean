module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Set Reconstruction on the
   Hypercube", arXiv:1607.05675 (v2), https://arxiv.org/abs/1607.05675 (DOI:
   https://doi.org/10.19086/da.2108; Discrete Analysis 2017:17, 10 pp.). Original paper copyright
   (c) 2016-2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Linarith

/-!
# Arithmetic Characterization of the Hypercube Reconstruction Number

This module formalizes the arithmetic equivalence between the nested base-2 logarithm floor
expression `⌊n + 1 - log₂(n + 1 - log₂(n))⌋` and the inequality `k ≤ 2^(n + 1 - k)` for positive
integers `n` and `k`.

## Main declarations

- `Papers.arxiv_1607_05675.hypercubeReconReal`: the real expression
  `n + 1 - log₂(n + 1 - log₂(n))`.
- `Papers.arxiv_1607_05675.hypercubeReconFloor`: its integer floor `⌊hypercubeReconReal n⌋`.
- `Papers.arxiv_1607_05675.hypercubeReconNat`: its natural-number floor `⌊hypercubeReconReal n⌋₊`.
- `Papers.arxiv_1607_05675.two_le_add_one_sub_logb_two`: positivity guard `2 ≤ n + 1 - log₂(n)`
  for `1 ≤ n`, ensuring that the outer `Real.logb 2` is evaluated strictly inside `(0, ∞)`.
- `Papers.arxiv_1607_05675.existsUnique_two_pow_add_le_lt`: unique decomposition
  `2^t + t ≤ n < 2^(t+1) + (t+1)` for `1 ≤ n`.
- `Papers.arxiv_1607_05675.hypercubeReconFloor_eq_of_two_pow_add_le_lt` and
  `Papers.arxiv_1607_05675.hypercubeReconNat_eq_of_two_pow_add_le_lt`: exact evaluation of the
  floor as `n - t` on the `t`-th interval.
- `Papers.arxiv_1607_05675.hypercubeReconFloor_eq_natCast_hypercubeReconNat`,
  `Papers.arxiv_1607_05675.one_le_hypercubeReconNat`, and
  `Papers.arxiv_1607_05675.hypercubeReconNat_le`: bridge and range bounds for `hypercubeReconNat n`.
- `Papers.arxiv_1607_05675.le_of_le_two_pow_add_one_sub`,
  `Papers.arxiv_1607_05675.le_two_zpow_iff_le_two_pow`,
  `Papers.arxiv_1607_05675.le_hypercubeReconNat_iff_le_two_pow`, and
  `Papers.arxiv_1607_05675.le_hypercubeReconNat_iff_le_two_zpow`: equivalence between the floor
  bound, the natural-power inequality `k ≤ 2^(n + 1 - k)`, and the real integer-power inequality
  `k ≤ 2^((n : ℤ) + 1 - k)`.
- `Papers.arxiv_1607_05675.le_floor_sub_logb_iff_le_two_zpow`: the headline equivalence between
  `(k : ℤ) ≤ ⌊n + 1 - log₂(n + 1 - log₂(n))⌋` and `(k : ℝ) ≤ 2^((n : ℤ) + 1 - k)`.
- `Papers.arxiv_1607_05675.isGreatest_hypercubeReconNat`: characterization of `hypercubeReconNat n`
  as the greatest positive integer `k` satisfying `(k : ℝ) ≤ 2^((n : ℤ) + 1 - k)`.

## Source correspondence

Formalizes Theorem 1 (`pebody2017.tex`, lines 208–229) and the arithmetic reduction used in
Corollary 16 (`pebody2017.tex`, lines 726–737) of `arXiv:1607.05675v2`.
-/

public section

namespace Papers.arxiv_1607_05675

/-- The real expression `n + 1 - log₂(n + 1 - log₂(n))` whose floor gives the reconstruction
number of the `n`-dimensional binary hypercube. -/
noncomputable def hypercubeReconReal (n : ℕ) : ℝ :=
  (n : ℝ) + 1 - Real.logb 2 ((n : ℝ) + 1 - Real.logb 2 (n : ℝ))

/-- Definitional unfolding of `hypercubeReconReal`. -/
theorem hypercubeReconReal_def (n : ℕ) :
    hypercubeReconReal n = (n : ℝ) + 1 - Real.logb 2 ((n : ℝ) + 1 - Real.logb 2 (n : ℝ)) := by
  rfl

/-- The integer floor `⌊n + 1 - log₂(n + 1 - log₂(n))⌋`. -/
noncomputable def hypercubeReconFloor (n : ℕ) : ℤ :=
  ⌊hypercubeReconReal n⌋

/-- Definitional unfolding of `hypercubeReconFloor`. -/
theorem hypercubeReconFloor_def (n : ℕ) :
    hypercubeReconFloor n = ⌊hypercubeReconReal n⌋ := by
  rfl

/-- The natural-number floor `⌊n + 1 - log₂(n + 1 - log₂(n))⌋₊`. -/
noncomputable def hypercubeReconNat (n : ℕ) : ℕ :=
  ⌊hypercubeReconReal n⌋₊

/-- Definitional unfolding of `hypercubeReconNat`. -/
theorem hypercubeReconNat_def (n : ℕ) :
    hypercubeReconNat n = ⌊hypercubeReconReal n⌋₊ := by
  rfl

/-- For every positive integer `n`, the inner argument `n + 1 - log₂(n)` is at least `2`, and in
particular strictly positive. -/
theorem two_le_add_one_sub_logb_two {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ (n : ℝ) + 1 - Real.logb 2 (n : ℝ) := by
  have hnat : n ≤ 2 ^ (n - 1) := by
    have hlt : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
    omega
  have hreal : (n : ℝ) ≤ (2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : Real.logb 2 (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hn_pos).2 hreal
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  linarith

private lemma two_pow_add_strictMono : StrictMono (fun t : ℕ ↦ 2 ^ t + t) := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  rw [pow_succ']
  omega

/-- Every positive integer `n` lies in a unique interval `[2^t + t, 2^(t + 1) + (t + 1))`. -/
theorem existsUnique_two_pow_add_le_lt {n : ℕ} (hn : 1 ≤ n) :
    ∃! t : ℕ, 2 ^ t + t ≤ n ∧ n < 2 ^ (t + 1) + (t + 1) := by
  have hex : ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ, 2 ^ t + t ≤ m ∧ m < 2 ^ (t + 1) + (t + 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
      · exact ⟨0, by norm_num, by norm_num⟩
      · obtain ⟨t, hle, hlt⟩ := ih hk
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq
        · exact ⟨t, by omega, hlt'⟩
        · refine ⟨t + 1, by omega, ?_⟩
          have hstep := two_pow_add_strictMono (Nat.lt_succ_self (t + 1))
          omega
  obtain ⟨t, hle, hlt⟩ := hex n hn
  refine ⟨t, ⟨hle, hlt⟩, fun s ⟨hsle, hslt⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hst | hts
  · have hmono : 2 ^ (s + 1) + (s + 1) ≤ 2 ^ t + t :=
      two_pow_add_strictMono.monotone (Nat.succ_le_of_lt hst)
    omega
  · have hmono : 2 ^ (t + 1) + (t + 1) ≤ 2 ^ s + s :=
      two_pow_add_strictMono.monotone (Nat.succ_le_of_lt hts)
    omega

private lemma add_lt_two_pow_add_one {t d : ℕ} :
    2 ^ t + t + d < 2 ^ (t + 1 + d) := by
  induction d with
  | zero =>
    have hlt : t < 2 ^ t := Nat.lt_two_pow_self
    rw [add_zero, pow_succ']
    omega
  | succ d ih =>
    have hpos : 1 ≤ 2 ^ (t + 1 + d) := Nat.one_le_two_pow
    rw [show t + 1 + (d + 1) = (t + 1 + d) + 1 by omega, pow_succ']
    omega

private lemma two_pow_lt_and_le_of_two_pow_add_le_lt {n t : ℕ}
    (hle : 2 ^ t + t ≤ n) (hlt : n < 2 ^ (t + 1) + (t + 1)) :
    (2 : ℝ) ^ t < (n : ℝ) + 1 - Real.logb 2 (n : ℝ) ∧
      (n : ℝ) + 1 - Real.logb 2 (n : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
  have h1n : 1 ≤ n := by
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  constructor
  · have hsub_nat : n < 2 ^ (n + 1 - 2 ^ t) := by
      have hdecomp : n = 2 ^ t + t + (n - (2 ^ t + t)) := by omega
      have hexp : n + 1 - 2 ^ t = t + 1 + (n - (2 ^ t + t)) := by omega
      rw [hexp]
      calc
        n = 2 ^ t + t + (n - (2 ^ t + t)) := hdecomp
        _ < 2 ^ (t + 1 + (n - (2 ^ t + t))) := add_lt_two_pow_add_one
    have hsub_real : (n : ℝ) < (2 : ℝ) ^ ((n + 1 - 2 ^ t : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hsub_nat
    have hlog_lt : Real.logb 2 (n : ℝ) < ((n + 1 - 2 ^ t : ℕ) : ℝ) :=
      (Real.logb_lt_iff_lt_rpow h2gt1 hn_pos).2 hsub_real
    have hle_pow : 2 ^ t ≤ n + 1 := by omega
    have hcast : ((n + 1 - 2 ^ t : ℕ) : ℝ) = (n : ℝ) + 1 - (2 : ℝ) ^ t := by
      rw [Nat.cast_sub hle_pow, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  · by_cases hcase : n < 2 ^ (t + 1)
    · have hle_real : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (t + 1) := by
        have hnat : n + 1 ≤ 2 ^ (t + 1) := hcase
        exact_mod_cast hnat
      have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg h2gt1 (by exact_mod_cast h1n)
      linarith
    · have hpow_le : 2 ^ (t + 1) ≤ n := Nat.le_of_not_lt hcase
      have hpow_le_real : (2 : ℝ) ^ (t + 1) ≤ (n : ℝ) := by exact_mod_cast hpow_le
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (t + 1) := by positivity
      have hlog_ge : ((t + 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have h1 : Real.logb 2 ((2 : ℝ) ^ (t + 1)) = ((t + 1 : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one h2gt1, mul_one]
        rw [← h1]
        exact Real.logb_le_logb_of_le h2gt1 hpow_pos hpow_le_real
      have hupper : (n : ℝ) + 1 - (2 : ℝ) ^ (t + 1) ≤ ((t + 1 : ℕ) : ℝ) := by
        have hnat : n + 1 ≤ 2 ^ (t + 1) + (t + 1) := hlt
        have hreal : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (t + 1) + ((t + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      linarith

private lemma hypercubeReconReal_bounds_of_two_pow_add_le_lt {n t : ℕ}
    (hle : 2 ^ t + t ≤ n) (hlt : n < 2 ^ (t + 1) + (t + 1)) :
    ((n - t : ℕ) : ℝ) ≤ hypercubeReconReal n ∧
      hypercubeReconReal n < ((n - t : ℕ) : ℝ) + 1 := by
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  obtain ⟨hX_gt, hX_le⟩ := two_pow_lt_and_le_of_two_pow_add_le_lt hle hlt
  have hX_pos : (0 : ℝ) < (n : ℝ) + 1 - Real.logb 2 (n : ℝ) :=
    lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ t) hX_gt
  have hlog_gt : (t : ℝ) < Real.logb 2 ((n : ℝ) + 1 - Real.logb 2 (n : ℝ)) := by
    rw [Real.lt_logb_iff_rpow_lt h2gt1 hX_pos, Real.rpow_natCast]
    exact hX_gt
  have hlog_le : Real.logb 2 ((n : ℝ) + 1 - Real.logb 2 (n : ℝ)) ≤ (t : ℝ) + 1 := by
    rw [Real.logb_le_iff_le_rpow h2gt1 hX_pos]
    have hpow : (2 : ℝ) ^ ((t : ℝ) + 1) = (2 : ℝ) ^ (t + 1) := by
      rw [← Nat.cast_add_one, Real.rpow_natCast]
    rw [hpow]
    exact hX_le
  have htn : t ≤ n := by omega
  have hcast : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub htn
  rw [hypercubeReconReal_def, hcast]
  constructor <;> linarith

/-- When `2^t + t ≤ n < 2^(t + 1) + (t + 1)`, the integer floor `hypercubeReconFloor n` equals
`n - t`. -/
theorem hypercubeReconFloor_eq_of_two_pow_add_le_lt {n t : ℕ}
    (hle : 2 ^ t + t ≤ n) (hlt : n < 2 ^ (t + 1) + (t + 1)) :
    hypercubeReconFloor n = (n - t : ℕ) := by
  obtain ⟨hlo, hhi⟩ := hypercubeReconReal_bounds_of_two_pow_add_le_lt hle hlt
  rw [hypercubeReconFloor_def, Int.floor_eq_iff, Int.cast_natCast]
  exact ⟨hlo, hhi⟩

/-- When `2^t + t ≤ n < 2^(t + 1) + (t + 1)`, the natural-number floor `hypercubeReconNat n`
equals `n - t`. -/
theorem hypercubeReconNat_eq_of_two_pow_add_le_lt {n t : ℕ}
    (hle : 2 ^ t + t ≤ n) (hlt : n < 2 ^ (t + 1) + (t + 1)) :
    hypercubeReconNat n = n - t := by
  obtain ⟨hlo, hhi⟩ := hypercubeReconReal_bounds_of_two_pow_add_le_lt hle hlt
  rw [hypercubeReconNat_def, Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo)]
  exact ⟨hlo, hhi⟩

/-- For every positive integer `n`, the integer and natural-number floors of
`hypercubeReconReal n` coincide. -/
theorem hypercubeReconFloor_eq_natCast_hypercubeReconNat {n : ℕ} (hn : 1 ≤ n) :
    hypercubeReconFloor n = (hypercubeReconNat n : ℤ) := by
  obtain ⟨t, ⟨hle, hlt⟩, _⟩ := existsUnique_two_pow_add_le_lt hn
  rw [hypercubeReconFloor_eq_of_two_pow_add_le_lt hle hlt,
    hypercubeReconNat_eq_of_two_pow_add_le_lt hle hlt]

/-- For every positive integer `n`, `hypercubeReconNat n` is at least `1`. -/
theorem one_le_hypercubeReconNat {n : ℕ} (hn : 1 ≤ n) : 1 ≤ hypercubeReconNat n := by
  obtain ⟨t, ⟨hle, hlt⟩, _⟩ := existsUnique_two_pow_add_le_lt hn
  rw [hypercubeReconNat_eq_of_two_pow_add_le_lt hle hlt]
  have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  omega

/-- For every positive integer `n`, `hypercubeReconNat n ≤ n`. -/
theorem hypercubeReconNat_le {n : ℕ} (hn : 1 ≤ n) : hypercubeReconNat n ≤ n := by
  obtain ⟨t, ⟨hle, hlt⟩, _⟩ := existsUnique_two_pow_add_le_lt hn
  rw [hypercubeReconNat_eq_of_two_pow_add_le_lt hle hlt]
  exact Nat.sub_le n t

/-- For a positive integer `n`, any natural number `k` satisfying `k ≤ 2^(n + 1 - k)` also
satisfies `k ≤ n`. -/
theorem le_of_le_two_pow_add_one_sub {n k : ℕ} (hn : 1 ≤ n) (h : k ≤ 2 ^ (n + 1 - k)) :
    k ≤ n := by
  by_contra hgt
  have hsub : n + 1 - k = 0 := by omega
  rw [hsub, pow_zero] at h
  omega

/-- For positive integers `n` and `k`, the real integer-power inequality
`(k : ℝ) ≤ 2^((n : ℤ) + 1 - k)` is equivalent to the natural-number power inequality
`k ≤ 2^(n + 1 - k)`. -/
theorem le_two_zpow_iff_le_two_pow {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ)) ↔ k ≤ 2 ^ (n + 1 - k) := by
  by_cases hkn : k ≤ n + 1
  · have hexp : (n : ℤ) + 1 - (k : ℤ) = ((n + 1 - k : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    exact_mod_cast Iff.rfl
  · have hneg : (n : ℤ) + 1 - (k : ℤ) < 0 := by omega
    have hlt_one : (2 : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ)) < 1 := by
      have := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hneg
      simpa using this
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlhs : ¬ (k : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ)) := by linarith
    have hrhs : ¬ k ≤ 2 ^ (n + 1 - k) := fun h ↦ by
      have := le_of_le_two_pow_add_one_sub hn h
      omega
    exact iff_of_false hlhs hrhs

/-- For a positive integer `n` and any natural number `k`, `k ≤ hypercubeReconNat n` holds if and
only if `k ≤ 2^(n + 1 - k)`. -/
theorem le_hypercubeReconNat_iff_le_two_pow {n k : ℕ} (hn : 1 ≤ n) :
    k ≤ hypercubeReconNat n ↔ k ≤ 2 ^ (n + 1 - k) := by
  obtain ⟨t, ⟨hle, hlt⟩, _⟩ := existsUnique_two_pow_add_le_lt hn
  rw [hypercubeReconNat_eq_of_two_pow_add_le_lt hle hlt]
  constructor
  · intro hk
    have hnt : n - t ≤ 2 ^ (t + 1) := by omega
    have hexp : t + 1 ≤ n + 1 - k := by omega
    have hpow : 2 ^ (t + 1) ≤ 2 ^ (n + 1 - k) :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
    omega
  · intro hk
    by_contra hgt
    have hexp : n + 1 - k ≤ t := by omega
    have hpow : 2 ^ (n + 1 - k) ≤ 2 ^ t :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
    omega

/-- For positive integers `n` and `k`, `k ≤ hypercubeReconNat n` holds if and only if
`(k : ℝ) ≤ 2^((n : ℤ) + 1 - k)`. -/
theorem le_hypercubeReconNat_iff_le_two_zpow {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k ≤ hypercubeReconNat n ↔ (k : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ)) :=
  (le_hypercubeReconNat_iff_le_two_pow hn).trans (le_two_zpow_iff_le_two_pow hn hk).symm

/-- For positive integers `n` and `k`, the floor bound
`(k : ℤ) ≤ ⌊n + 1 - log₂(n + 1 - log₂(n))⌋` holds if and only if
`(k : ℝ) ≤ 2^((n : ℤ) + 1 - k)`. -/
theorem le_floor_sub_logb_iff_le_two_zpow {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k : ℤ) ≤ ⌊(n : ℝ) + 1 - Real.logb 2 ((n : ℝ) + 1 - Real.logb 2 (n : ℝ))⌋ ↔
      (k : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ)) := by
  rw [← hypercubeReconReal_def, ← hypercubeReconFloor_def,
    hypercubeReconFloor_eq_natCast_hypercubeReconNat hn, Nat.cast_le]
  exact le_hypercubeReconNat_iff_le_two_zpow hn hk

/-- For every positive integer `n`, `hypercubeReconNat n` is the greatest positive integer `k`
satisfying `(k : ℝ) ≤ 2^((n : ℤ) + 1 - k)`. -/
theorem isGreatest_hypercubeReconNat {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) + 1 - (k : ℤ))}
      (hypercubeReconNat n) := by
  refine ⟨⟨one_le_hypercubeReconNat hn, ?_⟩, fun k ⟨hk1, hkle⟩ ↦ ?_⟩
  · exact (le_hypercubeReconNat_iff_le_two_zpow hn (one_le_hypercubeReconNat hn)).1 le_rfl
  · exact (le_hypercubeReconNat_iff_le_two_zpow hn hk1).2 hkle

end Papers.arxiv_1607_05675

end
