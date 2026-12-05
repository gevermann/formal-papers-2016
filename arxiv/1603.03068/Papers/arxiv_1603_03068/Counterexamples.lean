module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Terence Tao and Van Vu, "Sum-avoiding sets in groups", arXiv:1603.03068,
https://arxiv.org/abs/1603.03068, Discrete Analysis 2016:15 (updated 2017-01-17),
doi:10.19086/da.887. Original paper copyright (c) 2016 Terence Tao and Van Vu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.Sidon
public import Papers.arxiv_1603_03068.ClassificationOne
public import Papers.arxiv_1603_03068.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Fintype.Basic

/-!
# Counterexamples to Erdős's Question ($k \ge 4$) and Odd-Order Sidon Complements

This module formalizes Propositions 1.3, 1.4, and
1.6 of Terence Tao and Van Vu, *Sum-avoiding sets in groups*
(`arXiv:1603.03068`): the dyadic counterexample in $\mathbb{Z}/2^n\mathbb{Z}$ ($k \ge 5$),
the Mersenne counterexample in $(\mathbb{Z}/(2^{k-1}-1)\mathbb{Z}) \times H$ ($k \ge 4$), and
the bound $\phi(H \setminus B) < 4$ for complements of Sidon sets in odd-order finite groups.

## Main declarations

* `Papers.arxiv_1603_03068.dyadicCounterexampleSet`,
  `Papers.arxiv_1603_03068.finsetSumAvoidingNumber_dyadicCounterexampleSet`,
  `Papers.arxiv_1603_03068.card_dyadicCounterexampleSet`,
  `Papers.arxiv_1603_03068.add_ne_zero_of_mem_dyadicCounterexampleSet`,
  `Papers.arxiv_1603_03068.not_erdosZeroSumQuestion_of_five_le`:
  Proposition 1.3 and refutation for $k \ge 5$.
* `Papers.arxiv_1603_03068.mersenneBaseSet`,
  `Papers.arxiv_1603_03068.mersenneCounterexampleSet`,
  `Papers.arxiv_1603_03068.finsetSumAvoidingNumber_mersenneCounterexampleSet`,
  `Papers.arxiv_1603_03068.card_mersenneCounterexampleSet`,
  `Papers.arxiv_1603_03068.add_ne_zero_of_mem_mersenneCounterexampleSet`,
  `Papers.arxiv_1603_03068.not_erdosZeroSumQuestion_four`:
  Proposition 1.4 and refutation at $k = 4$.
* `Papers.arxiv_1603_03068.IsWeakAddSidon`,
  `Papers.arxiv_1603_03068.isWeakAddSidon_of_isAddSidon`,
  `Papers.arxiv_1603_03068.finsetSumAvoidingNumber_compl_lt_four_of_isWeakAddSidon`,
  `Papers.arxiv_1603_03068.finsetSumAvoidingNumber_compl_lt_four_of_isAddSidon`:
  Proposition 1.6.

## Source correspondence

Section 1 of `taovu2016.tex` (`lines 244–290`):
* `\label{counter}` (`lines 246–257`): `dyadicCounterexampleSet`,
  `finsetSumAvoidingNumber_dyadicCounterexampleSet`, `card_dyadicCounterexampleSet`,
  `add_ne_zero_of_mem_dyadicCounterexampleSet`, `not_erdosZeroSumQuestion_of_five_le`.
* `\label{seven}` (`lines 259–265`): `mersenneBaseSet`, `mersenneCounterexampleSet`,
  `finsetSumAvoidingNumber_mersenneCounterexampleSet`, `card_mersenneCounterexampleSet`,
  `add_ne_zero_of_mem_mersenneCounterexampleSet`, `not_erdosZeroSumQuestion_four`.
* `\label{sidon}` (`lines 280–288`): `IsWeakAddSidon`, `isWeakAddSidon_of_isAddSidon`,
  `finsetSumAvoidingNumber_compl_lt_four_of_isWeakAddSidon`,
  `finsetSumAvoidingNumber_compl_lt_four_of_isAddSidon`.

-/

@[expose] public section

namespace Papers.arxiv_1603_03068

universe u

/-! ### Proposition 1.3: Dyadic counterexample in `ZMod (2 ^ n)` -/

/-- The dyadic counterexample set in `ZMod (2 ^ n)`:
`{(4m + 1) * 2^j mod 2^n | m ∈ ℤ, 0 ≤ j ≤ n - 2}`. -/
def dyadicCounterexampleSet (n : ℕ) : Finset (ZMod (2 ^ n)) :=
  (Finset.range (n - 1)).biUnion fun j ↦
    (Finset.range (2 ^ (n - 2 - j))).image fun (m : ℕ) ↦
      ((4 * (m : ℤ) + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ j

/-- Membership characterization for `dyadicCounterexampleSet n` when `2 ≤ n`. -/
theorem mem_dyadicCounterexampleSet_iff {n : ℕ} (hn : 2 ≤ n) (x : ZMod (2 ^ n)) :
    x ∈ dyadicCounterexampleSet n ↔
      ∃ m : ℤ, ∃ j ≤ n - 2,
        x = ((4 * m + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ j := by
  constructor
  · intro hx
    rw [dyadicCounterexampleSet, Finset.mem_biUnion] at hx
    obtain ⟨j, hj, hx⟩ := hx
    rw [Finset.mem_image] at hx
    obtain ⟨m, _, rfl⟩ := hx
    exact ⟨(m : ℤ), j, by rw [Finset.mem_range] at hj; omega, rfl⟩
  · rintro ⟨m, j, hj, rfl⟩
    rw [dyadicCounterexampleSet, Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_image]
    let M : ℕ := 2 ^ (n - 2 - j)
    have hM_pos : 0 < M := Nat.two_pow_pos _
    let r : ℕ := (m.emod (M : ℤ)).toNat
    have hr_lt : r < M := by
      have h0 : 0 ≤ m.emod (M : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM_pos.ne')
      have hlt : m.emod (M : ℤ) < M := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hM_pos)
      omega
    refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    have hr_int : (r : ℤ) = m.emod (M : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM_pos.ne'))
    have h4M : ((4 * (M : ℤ) : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ j = 0 := by
      have hexp : 2 + (n - 2 - j) + j = n := by omega
      calc
        ((4 * (M : ℤ) : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ j
            = (((2 ^ 2 * 2 ^ (n - 2 - j) * 2 ^ j : ℕ) : ℤ) : ZMod (2 ^ n)) := by
              push_cast [M]; ring
        _ = ((2 ^ n : ℕ) : ZMod (2 ^ n)) := by rw [← pow_add, ← pow_add, hexp]; norm_cast
        _ = 0 := ZMod.natCast_self (2 ^ n)
    have hdiv : m.emod (M : ℤ) + (M : ℤ) * (m / (M : ℤ)) = m := Int.emod_add_mul_ediv m (M : ℤ)
    calc
      ((4 * (r : ℤ) + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ j
          = ((4 * (m.emod (M : ℤ)) + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ j := by
            rw [hr_int]
      _ = ((4 * (m.emod (M : ℤ)) + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ j +
            (((4 * (M : ℤ) : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ j) *
              ((m / (M : ℤ) : ℤ) : ZMod (2 ^ n)) := by
            rw [h4M, zero_mul, add_zero]
      _ = ((4 * (m.emod (M : ℤ) + (M : ℤ) * (m / (M : ℤ))) + 1 : ℤ) : ZMod (2 ^ n)) *
            (2 : ZMod (2 ^ n)) ^ j := by push_cast; ring
      _ = ((4 * m + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ j := by rw [hdiv]

private theorem two_pow_dvd_zmod_cast_eq_zero {n k : ℕ} (hk : k ≤ n) (z : ℤ)
    (hz : (z : ZMod (2 ^ n)) = 0) :
    ((2 ^ k : ℕ) : ℤ) ∣ z := by
  have hdvd : ((2 ^ n : ℕ) : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z (2 ^ n)).mp hz
  have hpow : ((2 ^ k : ℕ) : ℤ) ∣ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow 2 hk
  exact hpow.trans hdvd

private theorem odd_mul_two_pow_not_dvd {k : ℕ} {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) :
    ¬ ((2 ^ (k + 1) : ℕ) : ℤ) ∣ u * ((2 ^ k : ℕ) : ℤ) := by
  intro hdvd
  rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat] at hdvd
  have hpos : (0 : ℤ) < (2 ^ k : ℕ) := by positivity
  exact hu ((mul_dvd_mul_iff_right hpos.ne').mp hdvd)

/-- Cardinality of `dyadicCounterexampleSet n` for `4 ≤ n`. -/
theorem card_dyadicCounterexampleSet {n : ℕ} (hn : 4 ≤ n) :
    (dyadicCounterexampleSet n).card = 2 ^ (n - 1) - 1 := by
  rw [dyadicCounterexampleSet, Finset.card_biUnion]
  · have hcard_each : ∀ j ∈ Finset.range (n - 1),
        ((Finset.range (2 ^ (n - 2 - j))).image fun (m : ℕ) ↦
          ((4 * (m : ℤ) + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ j).card =
          2 ^ (n - 2 - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
      have hdiff0 : (((4 * ((m₁ : ℤ) - (m₂ : ℤ)) : ℤ) * (2 ^ j : ℕ) : ℤ) : ZMod (2 ^ n)) = 0 := by
        convert sub_eq_zero.mpr heq using 1; push_cast; ring
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ n)).mp hdiff0
      have hsplit : (2 ^ n : ℕ) = 2 ^ (n - 2 - j) * 2 ^ (j + 2) := by
        rw [← pow_add]; congr 1; omega
      have hmul : 4 * ((m₁ : ℤ) - (m₂ : ℤ)) * (2 ^ j : ℕ) =
          ((m₁ : ℤ) - (m₂ : ℤ)) * ((2 ^ (j + 2) : ℕ) : ℤ) := by
        push_cast [pow_add]; ring
      rw [hsplit, Nat.cast_mul, hmul] at hdvd
      have hpos : (0 : ℤ) < (2 ^ (j + 2) : ℕ) := by positivity
      have hdvdM := (mul_dvd_mul_iff_right hpos.ne').mp hdvd
      have hltM : ((m₁ : ℤ) - (m₂ : ℤ)).natAbs < 2 ^ (n - 2 - j) := by
        have hm₁' : (m₁ : ℤ) < 2 ^ (n - 2 - j) := by exact_mod_cast hm₁
        have hm₂' : (m₂ : ℤ) < 2 ^ (n - 2 - j) := by exact_mod_cast hm₂
        omega
      have h0 : (m₁ : ℤ) - (m₂ : ℤ) = 0 :=
        Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvdM (by simpa using hltM)
      omega
    rw [Finset.sum_congr rfl hcard_each]
    have hsum : ∀ k : ℕ, ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) = 2 ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ']
        have hcongr : ∑ j ∈ Finset.range k, 2 ^ (k + 1 - 1 - (j + 1)) =
            ∑ j ∈ Finset.range k, 2 ^ (k - 1 - j) :=
          Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
        rw [hcongr, ih, Nat.sub_zero, Nat.pow_succ]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hpow_eq : k + 1 - 1 = k := by omega
        rw [hpow_eq]; omega
    simpa [show n - 1 - 1 = n - 2 by omega] using hsum (n - 1)
  · intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨m₁, _, rfl⟩ := hx₁
    obtain ⟨m₂, _, heq⟩ := hx₂
    have hdisj : ∀ a b : ℕ, a < n - 1 → b < n - 1 → a < b →
        ∀ u₁ u₂ : ℕ,
        ((4 * (u₁ : ℤ) + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ a ≠
        ((4 * (u₂ : ℤ) + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ b := by
      intro a b ha hb hab u₁ u₂ h
      have hz : (((4 * (u₁ : ℤ) + 1) * (2 ^ a : ℕ) -
          (4 * (u₂ : ℤ) + 1) * (2 ^ b : ℕ) : ℤ) : ZMod (2 ^ n)) = 0 := by
        convert sub_eq_zero.mpr h using 1; push_cast; ring
      have hdvd := two_pow_dvd_zmod_cast_eq_zero (k := a + 1) (by omega) _ hz
      have hdvd2 : ((2 ^ (a + 1) : ℕ) : ℤ) ∣ (4 * (u₂ : ℤ) + 1) * (2 ^ b : ℕ) :=
        dvd_mul_of_dvd_right (by exact_mod_cast Nat.pow_dvd_pow 2 (by omega : a + 1 ≤ b)) _
      exact odd_mul_two_pow_not_dvd (u := 4 * (u₁ : ℤ) + 1) (by omega)
        ((dvd_sub_left hdvd2).mp hdvd)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hdisj j₁ j₂ hj₁ hj₂ hlt m₁ m₂ heq.symm
    · exact hdisj j₂ j₁ hj₂ hj₁ hgt m₂ m₁ heq

/-- No two elements of `dyadicCounterexampleSet n` (`4 ≤ n`) sum to `0`. -/
theorem add_ne_zero_of_mem_dyadicCounterexampleSet {n : ℕ} (hn : 4 ≤ n) :
    ∀ a₁ ∈ dyadicCounterexampleSet n, ∀ a₂ ∈ dyadicCounterexampleSet n, a₁ + a₂ ≠ 0 := by
  intro a₁ ha₁ a₂ ha₂ hsum
  rw [mem_dyadicCounterexampleSet_iff (by omega)] at ha₁ ha₂
  obtain ⟨m₁, j₁, hj₁, rfl⟩ := ha₁
  obtain ⟨m₂, j₂, hj₂, rfl⟩ := ha₂
  have hz : (((4 * m₁ + 1) * (2 ^ j₁ : ℕ) +
      (4 * m₂ + 1) * (2 ^ j₂ : ℕ) : ℤ) : ZMod (2 ^ n)) = 0 := by
    convert hsum using 1; push_cast; ring
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hdvd := two_pow_dvd_zmod_cast_eq_zero (k := j₁ + 1) (by omega) _ hz
    have hdvd2 : ((2 ^ (j₁ + 1) : ℕ) : ℤ) ∣ (4 * m₂ + 1) * (2 ^ j₂ : ℕ) :=
      dvd_mul_of_dvd_right (by exact_mod_cast Nat.pow_dvd_pow 2 (by omega : j₁ + 1 ≤ j₂)) _
    exact odd_mul_two_pow_not_dvd (u := 4 * m₁ + 1) (by omega) ((dvd_add_left hdvd2).mp hdvd)
  · have hdvd := two_pow_dvd_zmod_cast_eq_zero (k := j₁ + 2) (by omega) _ hz
    have hfac : (4 * m₁ + 1) * (2 ^ j₁ : ℕ) + (4 * m₂ + 1) * (2 ^ j₁ : ℕ) =
        (2 * (m₁ + m₂) + 1) * ((2 ^ (j₁ + 1) : ℕ) : ℤ) := by
      push_cast [pow_succ']; ring
    rw [hfac] at hdvd
    exact odd_mul_two_pow_not_dvd (u := 2 * (m₁ + m₂) + 1) (by omega) hdvd
  · have hdvd := two_pow_dvd_zmod_cast_eq_zero (k := j₂ + 1) (by omega) _ hz
    have hdvd1 : ((2 ^ (j₂ + 1) : ℕ) : ℤ) ∣ (4 * m₁ + 1) * (2 ^ j₁ : ℕ) :=
      dvd_mul_of_dvd_right (by exact_mod_cast Nat.pow_dvd_pow 2 (by omega : j₂ + 1 ≤ j₁)) _
    exact odd_mul_two_pow_not_dvd (u := 4 * m₂ + 1) (by omega) ((dvd_add_right hdvd1).mp hdvd)

private theorem not_mem_dyadic_of_mod_cases {n : ℕ} (hn : 4 ≤ n) (x : ℤ)
    (h4 : ¬ ((4 : ℤ) ∣ x - 1)) (h8 : ¬ ((8 : ℤ) ∣ x - 2)) (h16 : ¬ ((16 : ℤ) ∣ x - 4))
    (h0 : ¬ ((8 : ℤ) ∣ x)) :
    ((x : ℤ) : ZMod (2 ^ n)) ∉ dyadicCounterexampleSet n := by
  intro hx
  rw [mem_dyadicCounterexampleSet_iff (by omega)] at hx
  obtain ⟨m, j, hj, heq⟩ := hx
  have hz : ((x - (4 * m + 1) * (2 ^ j : ℕ) : ℤ) : ZMod (2 ^ n)) = 0 := by
    convert sub_eq_zero.mpr heq using 1; push_cast; ring
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj3
  · have hdvd := two_pow_dvd_zmod_cast_eq_zero (k := 2) (by omega) _ hz
    exact h4 ((dvd_sub_left (dvd_mul_right 4 m)).mp (by convert hdvd using 1; norm_num; ring))
  · have hdvd := two_pow_dvd_zmod_cast_eq_zero (k := 3) (by omega) _ hz
    exact h8 ((dvd_sub_left (dvd_mul_right 8 m)).mp (by convert hdvd using 1; norm_num; ring))
  · have hdvd := two_pow_dvd_zmod_cast_eq_zero (k := 4) (by omega) _ hz
    exact h16 ((dvd_sub_left (dvd_mul_right 16 m)).mp (by convert hdvd using 1; norm_num; ring))
  · have hdvd := two_pow_dvd_zmod_cast_eq_zero (k := 3) (by omega) _ hz
    have h2j : ((2 ^ 3 : ℕ) : ℤ) ∣ (4 * m + 1) * (2 ^ j : ℕ) :=
      dvd_mul_of_dvd_right (by exact_mod_cast Nat.pow_dvd_pow 2 hj3) _
    exact h0 ((dvd_sub_left h2j).mp (by simpa using hdvd))

/-- Proposition 1.3: `finsetSumAvoidingNumber (dyadicCounterexampleSet n) = 4`
for every `4 ≤ n`. -/
theorem finsetSumAvoidingNumber_dyadicCounterexampleSet {n : ℕ} (hn : 4 ≤ n) :
    finsetSumAvoidingNumber (dyadicCounterexampleSet n) = 4 := by
  apply le_antisymm
  · rw [finsetSumAvoidingNumber_le_iff]
    intro B hBA hBcard
    let e := B.equivFinOfCardEq hBcard
    let f : Fin 5 → ZMod (2 ^ n) := fun i ↦ (e.symm i).1
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ e.symm.injective (Subtype.ext heq)
    have hf_mem : ∀ i, f i ∈ B := fun i ↦ (e.symm i).2
    have hrep : ∀ i : Fin 5, ∃ mj : ℤ × ℕ,
        mj.2 ≤ n - 2 ∧
        f i = ((4 * mj.1 + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ mj.2 := by
      intro i
      obtain ⟨m, j, hj, heq⟩ := (mem_dyadicCounterexampleSet_iff (by omega) _).mp (hBA (hf_mem i))
      exact ⟨(m, j), hj, heq⟩
    choose mj hmj_le hmj_eq using hrep
    let m : Fin 5 → ℤ := fun i ↦ (mj i).1
    let j : Fin 5 → ℕ := fun i ↦ (mj i).2
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ j Finset.univ_nonempty
    by_cases hgap : ∃ i₁ : Fin 5, j i₀ + 2 ≤ j i₁
    · obtain ⟨i₁, hi₁⟩ := hgap
      have hne_i : i₀ ≠ i₁ := fun h ↦ by subst h; omega
      refine ⟨f i₀, hf_mem i₀, f i₁, hf_mem i₁, fun h ↦ hne_i (hf_inj h), ?_⟩
      rw [mem_dyadicCounterexampleSet_iff (by omega)]
      refine ⟨m i₀ + (4 * m i₁ + 1) * (2 ^ (j i₁ - j i₀ - 2) : ℕ), j i₀, hmj_le i₀, ?_⟩
      have hexp : j i₀ + 2 + (j i₁ - j i₀ - 2) = j i₁ := by omega
      have hpow : (2 : ZMod (2 ^ n)) ^ j i₁ =
          4 * (2 : ZMod (2 ^ n)) ^ (j i₁ - j i₀ - 2) * (2 : ZMod (2 ^ n)) ^ j i₀ := by
        calc
          (2 : ZMod (2 ^ n)) ^ j i₁
              = (2 : ZMod (2 ^ n)) ^ (j i₀ + 2 + (j i₁ - j i₀ - 2)) := by rw [hexp]
          _ = (2 : ZMod (2 ^ n)) ^ 2 * (2 : ZMod (2 ^ n)) ^ (j i₁ - j i₀ - 2) *
                (2 : ZMod (2 ^ n)) ^ j i₀ := by ring
          _ = 4 * (2 : ZMod (2 ^ n)) ^ (j i₁ - j i₀ - 2) * (2 : ZMod (2 ^ n)) ^ j i₀ := by
                norm_num
      rw [hmj_eq i₀, hmj_eq i₁]
      dsimp only [m, j] at hpow ⊢
      rw [hpow]
      push_cast; ring
    · push Not at hgap
      let col : Fin 5 → Bool × Bool :=
        fun i ↦ (decide (j i = j i₀), decide ((m i) % 2 = 0))
      have hcard_lt : Fintype.card (Bool × Bool) < Fintype.card (Fin 5) := by decide
      obtain ⟨i₁, i₂, hne_i, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt col hcard_lt
      have hj_eq : j i₁ = j i₂ := by
        have h1 : decide (j i₁ = j i₀) = decide (j i₂ = j i₀) := congrArg Prod.fst hcol
        have hle1 : j i₁ = j i₀ ∨ j i₁ = j i₀ + 1 := by
          have := hi₀_min i₁ (Finset.mem_univ i₁); have := hgap i₁; omega
        have hle2 : j i₂ = j i₀ ∨ j i₂ = j i₀ + 1 := by
          have := hi₀_min i₂ (Finset.mem_univ i₂); have := hgap i₂; omega
        rcases hle1 with h1' | h1' <;> rcases hle2 with h2' | h2' <;> simp_all
      have hj1_le : j i₁ ≤ n - 2 := hmj_le i₁
      have hnot_top : j i₁ < n - 2 := by
        by_contra hge
        have htop1 : j i₁ = n - 2 := by omega
        have htop2 : j i₂ = n - 2 := by rw [← hj_eq, htop1]
        have h4n : (4 : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (n - 2) = 0 := by
          have hexp : 2 + (n - 2) = n := by omega
          calc
            (4 : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (n - 2)
                = ((2 ^ 2 * 2 ^ (n - 2) : ℕ) : ZMod (2 ^ n)) := by push_cast; ring
            _ = ((2 ^ n : ℕ) : ZMod (2 ^ n)) := by rw [← pow_add, hexp]
            _ = 0 := ZMod.natCast_self (2 ^ n)
        have hf_eq : ∀ i, j i = n - 2 → f i = (2 : ZMod (2 ^ n)) ^ (n - 2) := by
          intro i hi
          rw [hmj_eq i]
          change ((4 * m i + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (j i) = _
          rw [hi]
          push_cast
          rw [add_mul, mul_assoc, mul_comm ((m i : ZMod (2 ^ n))), ← mul_assoc, h4n]
          simp
        exact hne_i (hf_inj ((hf_eq i₁ htop1).trans (hf_eq i₂ htop2).symm))
      have hm_par : (m i₁) % 2 = (m i₂) % 2 := by
        have h2 : decide ((m i₁) % 2 = 0) = decide ((m i₂) % 2 = 0) := congrArg Prod.snd hcol
        have h1' : (m i₁) % 2 = 0 ∨ (m i₁) % 2 = 1 := Int.emod_two_eq_zero_or_one _
        have h2' : (m i₂) % 2 = 0 ∨ (m i₂) % 2 = 1 := Int.emod_two_eq_zero_or_one _
        rcases h1' with a | a <;> rcases h2' with b | b <;> simp_all
      have hm_even : (2 : ℤ) ∣ m i₁ + m i₂ := by omega
      obtain ⟨m', hm'⟩ := hm_even
      refine ⟨f i₁, hf_mem i₁, f i₂, hf_mem i₂, fun h ↦ hne_i (hf_inj h), ?_⟩
      rw [mem_dyadicCounterexampleSet_iff (by omega)]
      refine ⟨m', j i₁ + 1, by omega, ?_⟩
      have hsum_m : (4 * m i₁ + 1) + (4 * m i₂ + 1) = (4 * m' + 1) * 2 := by linarith
      rw [hmj_eq i₁, hmj_eq i₂]
      change ((4 * m i₁ + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (j i₁) +
          ((4 * m i₂ + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (j i₂) = _
      rw [← hj_eq]
      calc
        ((4 * m i₁ + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (j i₁) +
            ((4 * m i₂ + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (j i₁)
            = (((4 * m i₁ + 1) + (4 * m i₂ + 1) : ℤ) : ZMod (2 ^ n)) *
                (2 : ZMod (2 ^ n)) ^ (j i₁) := by push_cast; ring
        _ = ((4 * m' + 1 : ℤ) : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (j i₁ + 1) := by
              rw [hsum_m]; push_cast [pow_succ']; ring
  · let B : Finset (ZMod (2 ^ n)) := {1, 2, 5, 10}
    have h16_le : 16 ≤ 2 ^ n :=
      (by norm_num : 16 = 2 ^ 4).symm ▸ Nat.pow_le_pow_right (by norm_num) hn
    have hne_nat : ∀ a b : ℕ, a < 16 → b < 16 → a ≠ b →
        (a : ZMod (2 ^ n)) ≠ (b : ZMod (2 ^ n)) := by
      intro a b ha hb hne heq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_cast_of_lt (ha.trans_le h16_le),
        ZMod.val_cast_of_lt (hb.trans_le h16_le)] at hval
      exact hne hval
    have hBsub : B ⊆ dyadicCounterexampleSet n := fun x hx ↦ by
      rw [mem_dyadicCounterexampleSet_iff (by omega)]
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, 0, by omega, by norm_num⟩
      · exact ⟨0, 1, by omega, by norm_num⟩
      · exact ⟨1, 0, by omega, by norm_num⟩
      · exact ⟨1, 1, by omega, by norm_num⟩
    have hBsum : IsSumAvoidingIn (B : Set (ZMod (2 ^ n)))
        (dyadicCounterexampleSet n : Set (ZMod (2 ^ n))) := by
      intro b₁ hb₁ b₂ hb₂ hne hmem
      simp only [B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hb₁ hb₂
      have hnot : ∀ z : ℤ, (¬ ((4 : ℤ) ∣ z - 1) ∧ ¬ ((8 : ℤ) ∣ z - 2) ∧
          ¬ ((16 : ℤ) ∣ z - 4) ∧ ¬ ((8 : ℤ) ∣ z)) →
          ((z : ZMod (2 ^ n)) ∈ dyadicCounterexampleSet n) → False :=
        fun z ⟨h4, h8, h16, h0⟩ hz ↦ not_mem_dyadic_of_mod_cases hn z h4 h8 h16 h0 hz
      rcases hb₁ with rfl | rfl | rfl | rfl <;> rcases hb₂ with rfl | rfl | rfl | rfl <;>
        first
        | exact hne rfl
        | exact hnot 3 (by omega) (by norm_num at hmem ⊢; exact hmem)
        | exact hnot 6 (by omega) (by norm_num at hmem ⊢; exact hmem)
        | exact hnot 7 (by omega) (by norm_num at hmem ⊢; exact hmem)
        | exact hnot 11 (by omega) (by norm_num at hmem ⊢; exact hmem)
        | exact hnot 12 (by omega) (by norm_num at hmem ⊢; exact hmem)
        | exact hnot 15 (by omega) (by norm_num at hmem ⊢; exact hmem)
    have hBcard : B.card = 4 := by
      have hne' : ∀ a b : ℕ, a < 16 → b < 16 → a ≠ b →
          (a : ZMod (2 ^ n)) ≠ (b : ZMod (2 ^ n)) := hne_nat
      simp only [B]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hne' 5 10 (by omega) (by omega) (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by simpa using hne' 2 5 (by omega) (by omega) (by omega),
          by simpa using hne' 2 10 (by omega) (by omega) (by omega)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by simpa using hne' 1 2 (by omega) (by omega) (by omega),
          by simpa using hne' 1 5 (by omega) (by omega) (by omega),
          by simpa using hne' 1 10 (by omega) (by omega) (by omega)⟩
    simpa [hBcard] using card_le_finsetSumAvoidingNumber hBsub hBsum

/-- Negative resolution of `ErdosZeroSumQuestion k` for all `5 ≤ k` (Proposition 1.3). -/
theorem not_erdosZeroSumQuestion_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    ¬ ErdosZeroSumQuestion.{u} k := by
  rintro ⟨N, hN⟩
  let n : ℕ := max 4 (N + 2)
  have hn : 4 ≤ n := le_max_left 4 (N + 2)
  let e : ZMod (2 ^ n) ≃+ ULift.{u} (ZMod (2 ^ n)) := AddEquiv.ulift.symm
  let A : Finset (ULift.{u} (ZMod (2 ^ n))) :=
    (dyadicCounterexampleSet n).map e.toEquiv.toEmbedding
  have hlt : finsetSumAvoidingNumber A < k := by
    rw [finsetSumAvoidingNumber_map_addEquiv, finsetSumAvoidingNumber_dyadicCounterexampleSet hn]
    omega
  have hcard : N ≤ A.card := by
    rw [Finset.card_map, card_dyadicCounterexampleSet hn]
    have hpow_ge : N + 1 ≤ 2 ^ (n - 1) :=
      (by omega : N + 1 ≤ n - 1).trans Nat.lt_two_pow_self.le
    omega
  obtain ⟨a₁, ha₁, a₂, ha₂, hzero⟩ := hN (ULift.{u} (ZMod (2 ^ n))) A hlt hcard
  rcases Finset.mem_map.mp ha₁ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_map.mp ha₂ with ⟨x₂, hx₂, rfl⟩
  exact add_ne_zero_of_mem_dyadicCounterexampleSet hn x₁ hx₁ x₂ hx₂
    (e.injective (by simpa using hzero))

/-! ### Proposition 1.4: Mersenne-prime counterexample -/

/-- Base set `A₀ = {2 ^ i mod (2 ^ (k - 1) - 1) | i < k - 1}` for the Mersenne counterexample. -/
def mersenneBaseSet (k : ℕ) : Finset (ZMod (2 ^ (k - 1) - 1)) :=
  (Finset.range (k - 1)).image fun i ↦ (2 : ZMod (2 ^ (k - 1) - 1)) ^ i

/-- Product counterexample set `A₀ × H` in `ZMod (2 ^ (k - 1) - 1) × H`. -/
def mersenneCounterexampleSet (k : ℕ) (H : Type*) [Fintype H] :
    Finset (ZMod (2 ^ (k - 1) - 1) × H) :=
  mersenneBaseSet k ×ˢ Finset.univ

private theorem two_pow_lt_mersenne {k i : ℕ} (hk : 4 ≤ k) (hi : i < k - 1) :
    2 ^ i < 2 ^ (k - 1) - 1 := by
  have h1 : 2 ^ i ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 4 ≤ 2 ^ (k - 2) :=
    (by norm_num : 4 = 2 ^ 2).symm ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
  omega

private theorem card_mersenneBaseSet {k : ℕ} (hk : 4 ≤ k) :
    (mersenneBaseSet k).card = k - 1 := by
  rw [mersenneBaseSet, Finset.card_image_of_injOn, Finset.card_range]
  intro i₁ hi₁ i₂ hi₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
  have hv1 : ((2 : ZMod (2 ^ (k - 1) - 1)) ^ i₁).val = 2 ^ i₁ := by
    simpa using ZMod.val_cast_of_lt (two_pow_lt_mersenne hk hi₁)
  have hv2 : ((2 : ZMod (2 ^ (k - 1) - 1)) ^ i₂).val = 2 ^ i₂ := by
    simpa using ZMod.val_cast_of_lt (two_pow_lt_mersenne hk hi₂)
  exact Nat.pow_right_injective (by norm_num) (hv1.symm.trans ((congrArg ZMod.val heq).trans hv2))

private theorem two_mul_mem_mersenneBaseSet {k : ℕ} {a : ZMod (2 ^ (k - 1) - 1)}
    (ha : a ∈ mersenneBaseSet k) :
    2 * a ∈ mersenneBaseSet k := by
  rw [mersenneBaseSet, Finset.mem_image] at ha ⊢
  obtain ⟨i, hi, rfl⟩ := ha
  rw [Finset.mem_range] at hi
  by_cases hi_top : i + 1 < k - 1
  · exact ⟨i + 1, Finset.mem_range.mpr hi_top, by rw [pow_succ']⟩
  · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    have hpow : (2 : ZMod (2 ^ (k - 1) - 1)) ^ (k - 1) = 1 := by
      have hp_pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      have hcast : ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ (k - 1) - 1)) =
          ((2 ^ (k - 1) - 1 : ℕ) : ZMod (2 ^ (k - 1) - 1)) + 1 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hp_pos]
      simpa [ZMod.natCast_self] using hcast
    rw [← pow_succ', show i + 1 = k - 1 by omega, hpow, pow_zero]

private theorem two_pow_add_two_pow_ne_mersenne {k i j : ℕ} (hk : 4 ≤ k)
    (hi : i < k - 1) (hj : j < k - 1) :
    2 ^ i + 2 ^ j ≠ 2 ^ (k - 1) - 1 := by
  wlog hij : i ≤ j generalizing i j
  · rw [add_comm]; exact this hj hi (le_of_not_ge hij)
  intro heq
  have h8 : 8 ≤ 2 ^ (k - 1) :=
    (by norm_num : 8 = 2 ^ 3).symm ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · have hj_ge1 : 1 ≤ j := by
      by_contra hj0; rw [show j = 0 by omega] at heq; omega
    have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    have h2k : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
    have h1 : 2 ^ (j - 1) = 2 ^ (k - 2) - 1 := by omega
    rcases Nat.eq_zero_or_pos (j - 1) with hj1 | hj1
    · rw [hj1, pow_zero] at h1
      have h4 : 4 ≤ 2 ^ (k - 2) :=
        (by norm_num : 4 = 2 ^ 2).symm ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have heven : 2 ∣ 2 ^ (j - 1) := dvd_pow_self 2 hj1.ne'
      have heven2 : 2 ∣ 2 ^ (k - 2) := dvd_pow_self 2 (by omega)
      rw [h1] at heven; omega
  · have heven_sum : 2 ∣ 2 ^ i + 2 ^ j :=
      dvd_add (dvd_pow_self 2 hi_pos.ne') (dvd_pow_self 2 (by omega))
    rw [heq] at heven_sum
    have heven_k : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
    omega

private theorem two_pow_add_two_pow_ne_two_pow {i j r : ℕ} (hne : i ≠ j) :
    2 ^ i + 2 ^ j ≠ 2 ^ r := by
  wlog hij : i < j generalizing i j
  · rw [add_comm]; exact this hne.symm (lt_of_le_of_ne (le_of_not_gt hij) hne.symm)
  intro heq
  rw [show 2 ^ i + 2 ^ j = 2 ^ i * (1 + 2 ^ (j - i)) by
    rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hij.le]] at heq
  have hgt : i < r := by
    by_contra hr_le
    have hle : 2 ^ r ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul_gt : 2 ^ i < 2 ^ i * (1 + 2 ^ (j - i)) := by
      have h1 : 1 ≤ 2 ^ (j - i) := Nat.one_le_two_pow
      calc
        2 ^ i = 2 ^ i * 1 := (mul_one _).symm
        _ < 2 ^ i * (1 + 2 ^ (j - i)) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos i)
    omega
  rw [show 2 ^ r = 2 ^ i * 2 ^ (r - i) by rw [← pow_add, Nat.add_sub_of_le hgt.le]] at heq
  have hcancel := Nat.mul_left_cancel (Nat.two_pow_pos i) heq
  have h1 : 2 ∣ 2 ^ (r - i) := dvd_pow_self 2 (by omega)
  have h2 : 2 ∣ 2 ^ (j - i) := dvd_pow_self 2 (by omega)
  omega

/-- Cardinality of `mersenneCounterexampleSet k H`. Note: Proposition 1.4 of
Tao & Vu assumes `2 ^ (k - 1) - 1` is prime, though the result holds for all `4 ≤ k`. -/
theorem card_mersenneCounterexampleSet {k : ℕ} (hk : 4 ≤ k) (H : Type*) [Fintype H] :
    (mersenneCounterexampleSet k H).card = (k - 1) * Fintype.card H := by
  rw [mersenneCounterexampleSet, Finset.card_product, card_mersenneBaseSet hk, Finset.card_univ]

/-- No two elements of `mersenneCounterexampleSet k H` sum to `0`. Note:
Proposition 1.4 of Tao & Vu assumes `2 ^ (k - 1) - 1` is prime, though the result holds for all
`4 ≤ k`. -/
theorem add_ne_zero_of_mem_mersenneCounterexampleSet {k : ℕ} (hk : 4 ≤ k)
    (H : Type*) [AddCommGroup H] [Fintype H] :
    ∀ a₁ ∈ mersenneCounterexampleSet k H, ∀ a₂ ∈ mersenneCounterexampleSet k H, a₁ + a₂ ≠ 0 := by
  intro a₁ ha₁ a₂ ha₂ hsum
  rw [mersenneCounterexampleSet, Finset.mem_product] at ha₁ ha₂
  have h1 := ha₁.1; have h2 := ha₂.1
  rw [mersenneBaseSet, Finset.mem_image] at h1 h2
  obtain ⟨i, hi, hi_eq⟩ := h1; obtain ⟨j, hj, hj_eq⟩ := h2
  rw [Finset.mem_range] at hi hj
  have hfst : a₁.1 + a₂.1 = 0 := congrArg Prod.fst hsum
  rw [← hi_eq, ← hj_eq] at hfst
  let p := 2 ^ (k - 1) - 1
  have h8 : 8 ≤ 2 ^ (k - 1) :=
    (by norm_num : 8 = 2 ^ 3).symm ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have hi_lt : 2 ^ i < p := two_pow_lt_mersenne hk hi
  have hj_lt : 2 ^ j < p := two_pow_lt_mersenne hk hj
  have hne_p : 2 ^ i + 2 ^ j ≠ p := two_pow_add_two_pow_ne_mersenne hk hi hj
  have hdvd : p ∣ 2 ^ i + 2 ^ j :=
    (ZMod.natCast_eq_zero_iff (2 ^ i + 2 ^ j) p).mp (by simpa [p] using hfst)
  obtain ⟨q, hq⟩ := hdvd
  have hpos : 0 < 2 ^ i + 2 ^ j := by positivity
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
  have hq1 : q ≠ 1 := by intro h; rw [h, mul_one] at hq; exact hne_p hq
  have hge : p * 2 ≤ p * q := Nat.mul_le_mul_left p (by omega)
  omega

/-- Proposition 1.4:
`finsetSumAvoidingNumber (mersenneCounterexampleSet k H) = k - 1`. Note: Proposition 1.4 of
Tao & Vu assumes `2 ^ (k - 1) - 1` is prime, though the result holds for all `4 ≤ k`. -/
theorem finsetSumAvoidingNumber_mersenneCounterexampleSet {k : ℕ} (hk : 4 ≤ k)
    (H : Type*) [AddCommGroup H] [Fintype H] :
    finsetSumAvoidingNumber (mersenneCounterexampleSet k H) = k - 1 := by
  classical
  apply le_antisymm
  · rw [finsetSumAvoidingNumber_le_iff]
    intro B hBA hBcard
    obtain ⟨b₁, hb₁, b₂, hb₂, hne, hfst⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (t := mersenneBaseSet k) (f := Prod.fst)
        (by rw [card_mersenneBaseSet hk, hBcard]; omega)
        (fun b hb ↦ (Finset.mem_product.mp (hBA hb)).1)
    refine ⟨b₁, hb₁, b₂, hb₂, hne, ?_⟩
    rw [mersenneCounterexampleSet, Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    rw [Prod.fst_add, ← hfst, ← two_mul]
    exact two_mul_mem_mersenneBaseSet (Finset.mem_product.mp (hBA hb₁)).1
  · let B : Finset (ZMod (2 ^ (k - 1) - 1) × H) := mersenneBaseSet k ×ˢ {0}
    have hBsub : B ⊆ mersenneCounterexampleSet k H := fun x hx ↦ by
      rw [Finset.mem_product] at hx; rw [mersenneCounterexampleSet, Finset.mem_product]
      exact ⟨hx.1, Finset.mem_univ _⟩
    have hBcard : B.card = k - 1 := by
      rw [Finset.card_product, card_mersenneBaseSet hk, Finset.card_singleton, mul_one]
    have hBsum : IsSumAvoidingIn (B : Set (ZMod (2 ^ (k - 1) - 1) × H))
        (mersenneCounterexampleSet k H : Set (ZMod (2 ^ (k - 1) - 1) × H)) := by
      intro b₁ hb₁ b₂ hb₂ hne hmem
      simp only [B, Finset.coe_product, Finset.coe_singleton, Set.mem_prod,
        Set.mem_singleton_iff, Finset.mem_coe] at hb₁ hb₂
      have hne_fst : b₁.1 ≠ b₂.1 := fun h ↦ hne (Prod.ext h (hb₁.2.trans hb₂.2.symm))
      rw [Finset.mem_coe, mersenneCounterexampleSet, Finset.mem_product] at hmem
      have hsum_fst : b₁.1 + b₂.1 ∈ mersenneBaseSet k := hmem.1
      have h1 := hb₁.1; have h2 := hb₂.1
      rw [mersenneBaseSet, Finset.mem_image] at h1 h2 hsum_fst
      obtain ⟨i, hi, hi_eq⟩ := h1; obtain ⟨j, hj, hj_eq⟩ := h2
      obtain ⟨r, hr, hr_eq⟩ := hsum_fst
      rw [Finset.mem_range] at hi hj hr
      have hne_ij : i ≠ j := fun h ↦ hne_fst (by subst h; exact hi_eq.symm.trans hj_eq)
      let p := 2 ^ (k - 1) - 1
      have hi_lt : 2 ^ i < p := two_pow_lt_mersenne hk hi
      have hj_lt : 2 ^ j < p := two_pow_lt_mersenne hk hj
      have hr_lt : 2 ^ r < p := two_pow_lt_mersenne hk hr
      have hne_p : 2 ^ i + 2 ^ j ≠ p := two_pow_add_two_pow_ne_mersenne hk hi hj
      have hsum_lt_p : 2 ^ i + 2 ^ j < p := by
        have h3' : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [← pow_succ']; congr 1; omega
        have hsum_lt : 2 ^ i + 2 ^ j < 2 ^ (k - 1) := by
          rcases lt_or_gt_of_ne hne_ij with hij | hji
          · have h1' : 2 ^ i < 2 ^ (k - 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
            have h2' : 2 ^ j ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          · have h1' : 2 ^ i ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2' : 2 ^ j < 2 ^ (k - 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
            omega
        exact lt_of_le_of_ne (by omega) hne_p
      have hmod : (((2 ^ i + 2 ^ j : ℕ) : ZMod p)) = (((2 ^ r : ℕ) : ZMod p)) := by
        have h := hr_eq.trans (by rw [← hi_eq, ← hj_eq])
        push_cast [p] at h ⊢; exact h.symm
      have hval := congrArg ZMod.val hmod
      rw [ZMod.val_cast_of_lt hsum_lt_p, ZMod.val_cast_of_lt hr_lt] at hval
      exact two_pow_add_two_pow_ne_two_pow hne_ij hval
    simpa [hBcard] using card_le_finsetSumAvoidingNumber hBsub hBsum

/-- Negative resolution of `ErdosZeroSumQuestion 4` using `ZMod 7 × ZMod (N + 1)`
(`7 = 2 ^ 3 - 1` prime; Proposition 1.4). -/
theorem not_erdosZeroSumQuestion_four : ¬ ErdosZeroSumQuestion.{u} 4 := by
  rintro ⟨N, hN⟩
  have : NeZero (2 ^ (4 - 1) - 1) := ⟨by decide⟩
  let e : ZMod (2 ^ (4 - 1) - 1) × ZMod (N + 1) ≃+
      ULift.{u} (ZMod (2 ^ (4 - 1) - 1) × ZMod (N + 1)) := AddEquiv.ulift.symm
  let A : Finset (ULift.{u} (ZMod (2 ^ (4 - 1) - 1) × ZMod (N + 1))) :=
    (mersenneCounterexampleSet 4 (ZMod (N + 1))).map e.toEquiv.toEmbedding
  have hlt : finsetSumAvoidingNumber A < 4 := by
    rw [finsetSumAvoidingNumber_map_addEquiv,
      finsetSumAvoidingNumber_mersenneCounterexampleSet (by norm_num) (ZMod (N + 1))]
    norm_num
  have hcard : N ≤ A.card := by
    rw [Finset.card_map, card_mersenneCounterexampleSet (by norm_num) (ZMod (N + 1)), ZMod.card]
    omega
  obtain ⟨a₁, ha₁, a₂, ha₂, hzero⟩ :=
    hN (ULift.{u} (ZMod (2 ^ (4 - 1) - 1) × ZMod (N + 1))) A hlt hcard
  rcases Finset.mem_map.mp ha₁ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_map.mp ha₂ with ⟨x₂, hx₂, rfl⟩
  exact add_ne_zero_of_mem_mersenneCounterexampleSet (by norm_num) (ZMod (N + 1))
    x₁ hx₁ x₂ hx₂ (e.injective (by simpa using hzero))

/-! ### Proposition 1.6: Complement of a Sidon set in an odd-order group -/

section SidonComplement

/-- A subset `B` of an additive commutative monoid `H` is a *weak additive Sidon set* if all
sums `a + b` of distinct elements `a ≠ b` in `B` are distinct up to permuting the summands. -/
def IsWeakAddSidon {H : Type*} [AddCommMonoid H] (B : Set H) : Prop :=
  ∀ ⦃a⦄, a ∈ B → ∀ ⦃b⦄, b ∈ B → ∀ ⦃c⦄, c ∈ B → ∀ ⦃d⦄, d ∈ B →
    a ≠ b → c ≠ d → a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Definitional unfolding of `IsWeakAddSidon`. -/
theorem isWeakAddSidon_def {H : Type*} [AddCommMonoid H] (B : Set H) :
    IsWeakAddSidon B =
      (∀ ⦃a⦄, a ∈ B → ∀ ⦃b⦄, b ∈ B → ∀ ⦃c⦄, c ∈ B → ∀ ⦃d⦄, d ∈ B →
        a ≠ b → c ≠ d → a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :=
  rfl

/-- Logical characterization of `IsWeakAddSidon`. -/
@[simp, grind =]
theorem isWeakAddSidon_iff {H : Type*} [AddCommMonoid H] {B : Set H} :
    IsWeakAddSidon B ↔
      ∀ ⦃a⦄, a ∈ B → ∀ ⦃b⦄, b ∈ B → ∀ ⦃c⦄, c ∈ B → ∀ ⦃d⦄, d ∈ B →
        a ≠ b → c ≠ d → a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  Iff.rfl

/-- Every additive Sidon set (`Set.IsAddSidon`) is a weak additive Sidon set. -/
theorem isWeakAddSidon_of_isAddSidon {H : Type*} [AddCommMonoid H] {B : Set H}
    (hB : B.IsAddSidon) : IsWeakAddSidon B :=
  fun _ ha _ hb _ hc _ hd _ _ heq ↦ hB ha hb hc hd heq

private theorem eq_zero_of_two_nsmul_eq_zero_of_odd {H : Type*} [AddCommGroup H] [Fintype H]
    (hodd : Odd (Fintype.card H)) {x : H} (hx : x + x = 0) : x = 0 := by
  have hdvd_ord : addOrderOf x ∣ Fintype.card H := addOrderOf_dvd_card
  have hdvd_2 : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by simpa [two_nsmul] using hx)
  have hnot2 : ¬ 2 ∣ Fintype.card H := by rcases hodd with ⟨k, hk⟩; omega
  have hcop : Nat.Coprime 2 (Fintype.card H) := Nat.prime_two.coprime_iff_not_dvd.mpr hnot2
  have hdvd_1 : addOrderOf x ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_2 hdvd_ord
  simpa [Nat.eq_one_of_dvd_one hdvd_1] using addOrderOf_nsmul_eq_zero x

private theorem not_both_pair_sums_eq {H : Type*} [AddCommGroup H] [Fintype H]
    (hodd : Odd (Fintype.card H)) {u v w z : H} (hvw : v ≠ w)
    (h1 : u + v = w + z) (h2 : u + w = v + z) : False := by
  have hdiff : (v - w) + (v - w) = 0 := by
    have hsub := congrArg₂ (· - ·) h1 h2
    have hleft : (u + v) - (u + w) = v - w := by abel
    have hright : (w + z) - (v + z) = -(v - w) := by abel
    rw [hleft, hright] at hsub
    calc
      (v - w) + (v - w) = (v - w) - (-(v - w)) := by abel
      _ = 0 := sub_eq_zero.mpr hsub
  exact hvw (sub_eq_zero.mp (eq_zero_of_two_nsmul_eq_zero_of_odd hodd hdiff))

/-- Proposition 1.6: In a finite group `H` of odd order, the complement of a
weak additive Sidon set `B` satisfies `finsetSumAvoidingNumber (Finset.univ \ B) < 4`. -/
theorem finsetSumAvoidingNumber_compl_lt_four_of_isWeakAddSidon
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (hodd : Odd (Fintype.card H)) {B : Finset H} (hB : IsWeakAddSidon (B : Set H)) :
    finsetSumAvoidingNumber (Finset.univ \ B) < 4 := by
  by_contra hge
  obtain ⟨C, hCA, hsum, hcard⟩ := exists_isSumAvoidingIn_card_eq (Finset.univ \ B)
  obtain ⟨C', hC'C, hC'card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ C.card)
  let e := C'.equivFinOfCardEq hC'card
  let a : Fin 4 → H := fun i ↦ (e.symm i).1
  have ha_inj : Function.Injective a := fun i₁ i₂ heq ↦ e.symm.injective (Subtype.ext heq)
  have ha_mem : ∀ i, a i ∈ C := fun i ↦ hC'C (e.symm i).2
  have ha_sum_B : ∀ i j : Fin 4, i ≠ j → a i + a j ∈ B := fun i j hij ↦ by
    have hnot : a i + a j ∉ Finset.univ \ B := hsum (ha_mem i) (ha_mem j) (fun h ↦ hij (ha_inj h))
    simpa [Finset.mem_sdiff] using hnot
  let a₀ := a 0; let a₁ := a 1; let a₂ := a 2; let a₃ := a 3
  have hne : ∀ i j : Fin 4, i ≠ j → a i ≠ a j := fun i j hij h ↦ hij (ha_inj h)
  have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide); have h03 := hne 0 3 (by decide)
  have h12 := hne 1 2 (by decide); have h13 := hne 1 3 (by decide); have h23 := hne 2 3 (by decide)
  have hne_01_02 : a₀ + a₁ ≠ a₀ + a₂ := fun h ↦ h12 (add_left_cancel h)
  have hne_01_13 : a₀ + a₁ ≠ a₁ + a₃ := fun h ↦ by
    rw [add_comm a₀ a₁] at h; exact h03 (add_left_cancel h)
  have hne_01_12 : a₀ + a₁ ≠ a₁ + a₂ := fun h ↦ by
    rw [add_comm a₀ a₁] at h; exact h02 (add_left_cancel h)
  have hne_01_03 : a₀ + a₁ ≠ a₀ + a₃ := fun h ↦ h13 (add_left_cancel h)
  have hne_02_12 : a₀ + a₂ ≠ a₁ + a₂ := fun h ↦ h01 (add_right_cancel h)
  have hne_02_03 : a₀ + a₂ ≠ a₀ + a₃ := fun h ↦ h23 (add_left_cancel h)
  by_cases hc1 : a₀ + a₁ = a₂ + a₃
  · have hc2 : a₀ + a₂ ≠ a₁ + a₃ := fun h ↦ not_both_pair_sums_eq hodd h12 hc1 h
    have hc3 : a₁ + a₂ ≠ a₀ + a₃ := fun h ↦ not_both_pair_sums_eq hodd h02
      (u := a₁) (v := a₀) (w := a₂) (z := a₃) (by rw [add_comm a₁ a₀]; exact hc1) h
    rcases hB (ha_sum_B 0 2 (by decide)) (ha_sum_B 1 3 (by decide))
        (ha_sum_B 1 2 (by decide)) (ha_sum_B 0 3 (by decide)) hc2 hc3 (by abel) with
      ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hne_02_12 h; exact hne_02_03 h]
  · by_cases hc2 : a₀ + a₂ = a₁ + a₃
    · have hc3 : a₁ + a₂ ≠ a₀ + a₃ := fun h ↦ not_both_pair_sums_eq hodd h01
        (u := a₂) (v := a₀) (w := a₁) (z := a₃)
        (by rw [add_comm a₂ a₀]; exact hc2) (by rw [add_comm a₂ a₁]; exact h)
      rcases hB (ha_sum_B 0 1 (by decide)) (ha_sum_B 2 3 (by decide))
          (ha_sum_B 1 2 (by decide)) (ha_sum_B 0 3 (by decide)) hc1 hc3 (by abel) with
        ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hne_01_12 h; exact hne_01_03 h]
    · rcases hB (ha_sum_B 0 1 (by decide)) (ha_sum_B 2 3 (by decide))
          (ha_sum_B 0 2 (by decide)) (ha_sum_B 1 3 (by decide)) hc1 hc2 (by abel) with
        ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hne_01_02 h; exact hne_01_13 h]

/-- Corollary of Proposition 1.6 for standard additive Sidon sets (`Set.IsAddSidon`). -/
theorem finsetSumAvoidingNumber_compl_lt_four_of_isAddSidon
    {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (hodd : Odd (Fintype.card H)) {B : Finset H} (hB : (B : Set H).IsAddSidon) :
    finsetSumAvoidingNumber (Finset.univ \ B) < 4 :=
  finsetSumAvoidingNumber_compl_lt_four_of_isWeakAddSidon hodd (isWeakAddSidon_of_isAddSidon hB)

end SidonComplement

end Papers.arxiv_1603_03068
