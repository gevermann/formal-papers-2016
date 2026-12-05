module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giorgis Petridis, "Products of Differences in Prime Order Finite Fields", arXiv:1602.02142v1
(2016-02-05), https://arxiv.org/abs/1602.02142v1. Original paper copyright (c) 2016 Giorgis
Petridis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1602_02142.Defs
public import Papers.arxiv_1602_02142.DilateEnergy
public import Papers.arxiv_1602_02142.EnergySums
public import Papers.arxiv_1602_02142.ExplicitTheoremC

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Large Dilate Additive Energy Sets and Counterexamples

This module defines the set `largeDilateEnergySet A K` of nonzero dilate parameters whose
additive energy exceeds `|A|^3 / K`, provides compiling prime-field counterexamples refuting the
maximum-versus-minimum parameter condition and unit-constant formulation, and proves the repaired
`O(K^4)` cardinality bound over `ZMod p` for Giorgis Petridis, *Products of Differences in Prime
Order Finite Fields* (`arXiv:1602.02142v1 (2016-02-05)`).

## Main declarations

* `Papers.arxiv_1602_02142.largeDilateEnergySet`,
  `Papers.arxiv_1602_02142.largeDilateEnergySet_def`,
  `Papers.arxiv_1602_02142.mem_largeDilateEnergySet`,
  `Papers.arxiv_1602_02142.largeDilateEnergySet_empty`: the finite set of nonzero dilate
  parameters `ξ` satisfying `(#A : ℝ) ^ 3 / K < dilateAddEnergy A ξ`, together with definitional,
  membership, and empty-set APIs.
* `Papers.arxiv_1602_02142.not_largeK_max_pair`,
  `Papers.arxiv_1602_02142.not_largeK_max_growing`,
  `Papers.arxiv_1602_02142.not_largeK_min_unit`: compiling counterexamples over prime fields
  showing that replacing `min` with `max` in the upper bound on `K` (both for fixed `|A| = 2` and
  for arbitrarily large `|A| ≥ M₀`) or omitting a small leading constant `c > 0` in the `min`
  formulation fails.
* `Papers.arxiv_1602_02142.card_largeDilateEnergySet_le`: repaired upper bound
  `#(largeDilateEnergySet A K) ≤ C * K ^ 4` for `0 < K ≤ c * min ((p : ℝ) / #A) (#A ^ (1 / 2))`.

## Source correspondence

`Prod_Diff_Arxiv.tex` (`arXiv:1602.02142v1 (2016-02-05)`):
* Section 2, Lemma 4 (lines 225–245): `largeDilateEnergySet`, `card_largeDilateEnergySet_le`, and
  counterexamples `not_largeK_max_pair`, `not_largeK_max_growing`, `not_largeK_min_unit`.

## Formalization notes

* **Section 2, Lemma 4 (line 226) and Section 6 (line 418) (`max` vs `min` and implicit constant
  in `K`)**: the source text states the upper bound condition `K = O(max {p / |A|, |A|^{1/2}})`
  in Lemma 4 (line 226) and repeats `max` when choosing `K` in Section 6 (line 418), whereas the
  proof (lines 231–233) requires both `K = O(p / |A|)` and `K = O(|A|^{1/2})`, i.e.,
  `K ≤ c * min {p / |A|, |A|^{1/2}}` for a sufficiently small constant `c > 0`. Taking
  `A = {0, 1}` with `K = 3` (`not_largeK_max_pair`), or `A = {0, ..., m - 1}` with `K = 2 * m`
  (`not_largeK_max_growing`), refutes the `max` formulation for arbitrarily large primes `p`, and
  taking `A = (univ : Finset (ZMod p)).erase 0` with `K = p / (p - 1)` (`not_largeK_min_unit`)
  shows that a small constant `c < 1` is needed even with `min`. `card_largeDilateEnergySet_le`
  formalizes the repaired bound with `c * min ...`; see also `README.md ## Formalization Notes`.
-/

@[expose] public section

namespace Papers.arxiv_1602_02142

open Finset
open scoped BigOperators

/-! ### Large dilate additive energy set -/

section LargeDilateEnergySet

/-- The set of nonzero dilate parameters `ξ : F` for which `dilateAddEnergy A ξ` strictly
exceeds `(#A : ℝ) ^ 3 / K`. -/
noncomputable def largeDilateEnergySet {F : Type*} [Ring F] [Fintype F] [DecidableEq F]
    (A : Finset F) (K : ℝ) : Finset F :=
  (univ.erase (0 : F)).filter fun ξ ↦ (#A : ℝ) ^ 3 / K < (dilateAddEnergy A ξ : ℝ)

/-- Definitional unfolding of `largeDilateEnergySet`. -/
theorem largeDilateEnergySet_def {F : Type*} [Ring F] [Fintype F] [DecidableEq F]
    (A : Finset F) (K : ℝ) :
    largeDilateEnergySet A K =
      (univ.erase (0 : F)).filter fun ξ ↦ (#A : ℝ) ^ 3 / K < (dilateAddEnergy A ξ : ℝ) := rfl

/-- Membership characterization for `largeDilateEnergySet`. -/
@[simp, grind =]
theorem mem_largeDilateEnergySet {F : Type*} [Ring F] [Fintype F] [DecidableEq F]
    {A : Finset F} {K : ℝ} {ξ : F} :
    ξ ∈ largeDilateEnergySet A K ↔ ξ ≠ 0 ∧ (#A : ℝ) ^ 3 / K < (dilateAddEnergy A ξ : ℝ) := by
  simp [largeDilateEnergySet_def]

/-- `largeDilateEnergySet` is empty when `A = ∅`. -/
@[simp, grind =]
theorem largeDilateEnergySet_empty {F : Type*} [Ring F] [Fintype F] [DecidableEq F]
    (K : ℝ) : largeDilateEnergySet (∅ : Finset F) K = ∅ := by
  ext ξ
  simp [mem_largeDilateEnergySet]

end LargeDilateEnergySet

/-! ### Statement-discrepancy counterexamples for the large-dilate parameter bound -/

section Counterexamples

private lemma card_largeDilateEnergySet_eq_sub_one_of_forall {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} {K : ℝ}
    (h : ∀ ξ : ZMod p, ξ ≠ 0 → (#A : ℝ) ^ 3 / K < (dilateAddEnergy A ξ : ℝ)) :
    #(largeDilateEnergySet A K) = p - 1 := by
  have heq : largeDilateEnergySet A K = univ.erase 0 := by
    ext ξ
    simp only [mem_largeDilateEnergySet, mem_erase, mem_univ, and_true]
    exact ⟨fun hξ ↦ hξ.1, fun hξ0 ↦ ⟨hξ0, h ξ hξ0⟩⟩
  rw [heq, card_erase_of_mem (mem_univ (0 : ZMod p)), card_univ, ZMod.card p]

/-- Counterexample showing that the `max` condition `K ≤ c * max (p / #A) (#A ^ (1 / 2))` fails
for `A = {0, 1}` and `K = 3` when `p` is sufficiently large. -/
theorem not_largeK_max_pair :
    ¬ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (K : ℝ),
        A.Nonempty → 0 < K →
        K ≤ c * max ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) →
        (#(largeDilateEnergySet A K) : ℝ) ≤ C * K ^ 4 := by
  rintro ⟨c, C, hc, _, h⟩
  let N : ℕ := max 5 (max (Nat.ceil (6 / c)) (Nat.ceil (81 * C + 2)))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes N
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hp5 : 5 ≤ p := (le_max_left _ _).trans hp_ge
  have hpc : 6 / c ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge)
  have hpC : 81 * C + 2 ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hp_ge)
  let A : Finset (ZMod p) := {0, 1}
  have hA_card : #A = 2 := card_pair zero_ne_one
  have hAne : A.Nonempty := ⟨0, by simp [A]⟩
  have hK_le : (3 : ℝ) ≤ c * max ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) := by
    have h1 : (3 : ℝ) ≤ c * ((p : ℝ) / (#A : ℝ)) := by
      rw [hA_card]
      have h6 : 6 ≤ c * (p : ℝ) := by linarith [(div_le_iff₀ hc).mp hpc]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le)
  have hcard : #(largeDilateEnergySet A 3) = p - 1 := by
    refine card_largeDilateEnergySet_eq_sub_one_of_forall fun ξ _ ↦ ?_
    have hdiag : (4 : ℝ) ≤ (dilateAddEnergy A ξ : ℝ) := by
      have hnat : 4 ≤ dilateAddEnergy A ξ := by
        simpa [hA_card] using card_sq_le_dilateAddEnergy A ξ
      exact_mod_cast hnat
    have hlt : (#A : ℝ) ^ 3 / 3 < (4 : ℝ) := by
      rw [hA_card]
      norm_num
    exact hlt.trans_le hdiag
  have hbound := h p A 3 hAne (by norm_num) hK_le
  rw [hcard, Nat.cast_sub (by omega), Nat.cast_one] at hbound
  linarith

/-- Counterexample showing that the `max` condition fails even when `#A ≥ M₀` for any `M₀ : ℕ`,
via `A = {0, 1, ..., max M₀ 2 - 1}` and `K = 2 * #A` for sufficiently large primes `p`. -/
theorem not_largeK_max_growing :
    ∀ M₀ : ℕ, ¬ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (K : ℝ),
        M₀ ≤ #A → 0 < K →
        K ≤ c * max ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) →
        (#(largeDilateEnergySet A K) : ℝ) ≤ C * K ^ 4 := by
  intro M₀
  rintro ⟨c, C, hc, _, h⟩
  let m : ℕ := max M₀ 2
  have hm_ge_M0 : M₀ ≤ m := le_max_left _ _
  have hm_ge_2 : 2 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let N : ℕ :=
    max (m + 1) (max (Nat.ceil (2 * (m : ℝ) ^ 2 / c)) (Nat.ceil (C * (2 * (m : ℝ)) ^ 4 + 2)))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes N
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hmp : m < p := Nat.lt_of_succ_le ((le_max_left _ _).trans hp_ge)
  have hpc : 2 * (m : ℝ) ^ 2 / c ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge)
  have hpC : C * (2 * (m : ℝ)) ^ 4 + 2 ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hp_ge)
  let A : Finset (ZMod p) := (Finset.range m).image (Nat.cast : ℕ → ZMod p)
  have hA_card : #A = m := by
    rw [card_image_of_injOn, card_range]
    intro x hx y hy hxy
    simp only [mem_coe, mem_range] at hx hy
    have hv := congrArg ZMod.val hxy
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hx.trans hmp), Nat.mod_eq_of_lt (hy.trans hmp)] at hv
    exact hv
  have hK_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hK_le : 2 * (m : ℝ) ≤ c * max ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) := by
    have h1 : 2 * (m : ℝ) ≤ c * ((p : ℝ) / (#A : ℝ)) := by
      rw [hA_card, mul_div_assoc', le_div_iff₀ hm_pos]
      have h2m : 2 * (m : ℝ) ^ 2 ≤ c * (p : ℝ) := by linarith [(div_le_iff₀ hc).mp hpc]
      calc 2 * (m : ℝ) * (m : ℝ) = 2 * (m : ℝ) ^ 2 := by ring
        _ ≤ c * (p : ℝ) := h2m
    exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le)
  have hcard : #(largeDilateEnergySet A (2 * (m : ℝ))) = p - 1 := by
    refine card_largeDilateEnergySet_eq_sub_one_of_forall fun ξ _ ↦ ?_
    have hdiag : (m : ℝ) ^ 2 ≤ (dilateAddEnergy A ξ : ℝ) := by
      have hnat : m ^ 2 ≤ dilateAddEnergy A ξ := by
        simpa [hA_card] using card_sq_le_dilateAddEnergy A ξ
      exact_mod_cast hnat
    have hlt : (#A : ℝ) ^ 3 / (2 * (m : ℝ)) < (m : ℝ) ^ 2 := by
      rw [hA_card]
      have heq : (m : ℝ) ^ 3 / (2 * (m : ℝ)) = (m : ℝ) ^ 2 / 2 := by field_simp
      rw [heq]
      have hm2_pos : 0 < (m : ℝ) ^ 2 := by positivity
      linarith
    exact hlt.trans_le hdiag
  have hbound := h p A (2 * (m : ℝ)) (hA_card ▸ hm_ge_M0) hK_pos hK_le
  rw [hcard, Nat.cast_sub (by omega), Nat.cast_one] at hbound
  linarith

/-- Counterexample showing that even with `min`, omitting a small leading constant `c > 0`
(i.e. taking `K ≤ min (p / #A) (#A ^ (1 / 2))`) fails for `A = univ.erase 0` and
`K = p / (p - 1)` when `p` is sufficiently large. -/
theorem not_largeK_min_unit :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (K : ℝ),
        A.Nonempty → 0 < K →
        K ≤ min ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) →
        (#(largeDilateEnergySet A K) : ℝ) ≤ C * K ^ 4 := by
  rintro ⟨C, hC, h⟩
  let N : ℕ := max 5 (Nat.ceil (3 * C + 2))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes N
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hp5 : 5 ≤ p := (le_max_left _ _).trans hp_ge
  have hpC : 3 * C + 2 ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp_ge)
  let A : Finset (ZMod p) := univ.erase 0
  have hA_card : #A = p - 1 := by
    rw [card_erase_of_mem (mem_univ (0 : ZMod p)), card_univ, ZMod.card p]
  have hAne : A.Nonempty := card_pos.mp (by rw [hA_card]; omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let K : ℝ := (p : ℝ) / ((p - 1 : ℕ) : ℝ)
  have hK_pos : 0 < K := div_pos hp_pos hp1_pos
  have hK_le_54 : K ≤ 5 / 4 := by
    dsimp only [K]
    rw [div_le_div_iff₀ hp1_pos (by norm_num), hp1_cast]
    have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    linarith
  have hK_le_sqrt : K ≤ (#A : ℝ) ^ (1 / 2 : ℝ) := by
    have h4 : (4 : ℝ) ≤ (#A : ℝ) := by
      rw [hA_card]
      exact_mod_cast (by omega : 4 ≤ p - 1)
    have h4_rpow : (2 : ℝ) ≤ (#A : ℝ) ^ (1 / 2 : ℝ) := by
      have h2sq : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hle4 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ (#A : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h4 (by norm_num)
      linarith
    linarith
  have hK_min : K ≤ min ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) :=
    le_min (by dsimp only [K]; rw [hA_card]) hK_le_sqrt
  have hcard : #(largeDilateEnergySet A K) = p - 1 := by
    refine card_largeDilateEnergySet_eq_sub_one_of_forall fun ξ hξ ↦ ?_
    have hle := card_pow_four_div_le_dilateAddEnergy A hξ
    rw [hA_card, ZMod.card p] at hle
    have hlhs : (#A : ℝ) ^ 3 / K = ((p - 1 : ℕ) : ℝ) ^ 4 / (p : ℝ) := by
      dsimp only [K]
      rw [hA_card]
      field_simp
    rw [hlhs]
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hmul : ((p - 1 : ℕ) : ℝ) ^ 4 = (dilateAddEnergy A ξ : ℝ) * (p : ℝ) :=
      (div_eq_iff hp_pos.ne').mp heq
    have hnat : (p - 1) ^ 4 = dilateAddEnergy A ξ * p := by exact_mod_cast hmul
    have hdvd : p ∣ (p - 1) ^ 4 := ⟨dilateAddEnergy A ξ, by linarith⟩
    have hdvd1 : p ∣ p - 1 := hp_prime.dvd_of_dvd_pow hdvd
    have hle1 : p ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd1
    omega
  have hbound := h p A K hAne hK_pos hK_min
  rw [hcard] at hbound
  have hK4 : K ^ 4 < 3 := by
    have hpow : K ^ 4 ≤ (5 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ hK_pos.le hK_le_54 4
    linarith [show (5 / 4 : ℝ) ^ 4 < 3 by norm_num]
  have hCK4 : C * K ^ 4 < 3 * C := by nlinarith
  linarith

end Counterexamples

/-! ### Repaired large-dilate cardinality bound -/

section LargeK

/-- There exist constants `c, C > 0` such that for every prime `p`, nonempty
`A : Finset (ZMod p)`, and `0 < K ≤ c * min ((p : ℝ) / #A) (#A ^ (1 / 2 : ℝ))`,
`#(largeDilateEnergySet A K) ≤ C * K ^ 4`. -/
theorem card_largeDilateEnergySet_le :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (K : ℝ),
        A.Nonempty → 0 < K →
        K ≤ c * min ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) →
        (#(largeDilateEnergySet A K) : ℝ) ≤ C * K ^ 4 := by
  obtain ⟨C₁, hC₁_pos, hThmC⟩ := sum_dilateAddEnergy_le_pure_of_mul_le_sq (C₀ := 1) zero_le_one
  refine ⟨min (1 / 2) (1 / (2 * C₁)), (2 * C₁) ^ 4, by positivity, by positivity, ?_⟩
  intro p hp A K hAne hK_pos hK_le
  let X : Finset (ZMod p) := largeDilateEnergySet A K
  change (#X : ℝ) ≤ (2 * C₁) ^ 4 * K ^ 4
  by_cases hXne : X.Nonempty
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have ha_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hAne)
    have hx_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hXne)
    have hX0 : (0 : ZMod p) ∉ X := by
      intro hmem
      exact (mem_largeDilateEnergySet.mp hmem).1 rfl
    have hK_le_p : K ≤ (1 / 2 : ℝ) * ((p : ℝ) / (#A : ℝ)) := by
      have h1 : K ≤ min (1 / 2) (1 / (2 * C₁)) * ((p : ℝ) / (#A : ℝ)) :=
        hK_le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      exact h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hK_le_sqrt : K ≤ (1 / (2 * C₁)) * (#A : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : K ≤ min (1 / 2) (1 / (2 * C₁)) * (#A : ℝ) ^ (1 / 2 : ℝ) :=
        hK_le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
      exact h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have h2Ka_le_p : 2 * K * (#A : ℝ) ≤ (p : ℝ) := by
      have hKa : K * (#A : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) := by
        calc K * (#A : ℝ) ≤ ((1 / 2 : ℝ) * ((p : ℝ) / (#A : ℝ))) * (#A : ℝ) :=
              mul_le_mul_of_nonneg_right hK_le_p ha_pos.le
          _ = (1 / 2 : ℝ) * (p : ℝ) := by field_simp
      linarith
    have hsub_lower : ∀ ξ ∈ X, (#A : ℝ) ^ 3 / (2 * K) ≤
        (dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ) := by
      intro ξ hξ
      have hgt : (#A : ℝ) ^ 3 / K < (dilateAddEnergy A ξ : ℝ) :=
        (mem_largeDilateEnergySet.mp hξ).2
      have hdiv : (#A : ℝ) ^ 4 / (p : ℝ) ≤ (#A : ℝ) ^ 3 / (2 * K) := by
        rw [div_le_div_iff₀ hp_pos (by positivity)]
        calc (#A : ℝ) ^ 4 * (2 * K) = (2 * K * (#A : ℝ)) * (#A : ℝ) ^ 3 := by ring
          _ ≤ (p : ℝ) * (#A : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h2Ka_le_p (by positivity)
          _ = (#A : ℝ) ^ 3 * (p : ℝ) := by ring
      have hhalf : (#A : ℝ) ^ 3 / (2 * K) + (#A : ℝ) ^ 3 / (2 * K) = (#A : ℝ) ^ 3 / K := by ring
      linarith
    have hBKT : ∑ ξ ∈ X, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ≤
        (p : ℝ) * (#A : ℝ) ^ 2 := by
      have hb := sum_dilateAddEnergy_sub_le A hX0
      rw [ZMod.card p] at hb
      exact hb
    have hsum_sub : (#X : ℝ) * ((#A : ℝ) ^ 3 / (2 * K)) ≤ (p : ℝ) * (#A : ℝ) ^ 2 := by
      calc (#X : ℝ) * ((#A : ℝ) ^ 3 / (2 * K))
          = ∑ _ ∈ X, (#A : ℝ) ^ 3 / (2 * K) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ ξ ∈ X, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) :=
            sum_le_sum hsub_lower
        _ ≤ (p : ℝ) * (#A : ℝ) ^ 2 := hBKT
    have h_mul_sq : (#A : ℝ) ^ 2 * (#X : ℝ) ≤ 1 * (p : ℝ) ^ 2 := by
      have hstep : (#A : ℝ) ^ 2 * (#X : ℝ) ≤ 2 * K * (#A : ℝ) * (p : ℝ) := by
        have hpos_fac : 0 < (2 * K) / (#A : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hsum_sub hpos_fac.le
        have hl : (#X : ℝ) * ((#A : ℝ) ^ 3 / (2 * K)) * (2 * K / (#A : ℝ)) =
            (#A : ℝ) ^ 2 * (#X : ℝ) := by field_simp
        have hr : (p : ℝ) * (#A : ℝ) ^ 2 * (2 * K / (#A : ℝ)) =
            2 * K * (#A : ℝ) * (p : ℝ) := by field_simp
        rw [hl, hr] at hmul
        exact hmul
      calc (#A : ℝ) ^ 2 * (#X : ℝ) ≤ (2 * K * (#A : ℝ)) * (p : ℝ) := hstep
        _ ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right h2Ka_le_p hp_pos.le
        _ = 1 * (p : ℝ) ^ 2 := by ring
    have hsum_lower : (#X : ℝ) * ((#A : ℝ) ^ 3 / K) ≤ ∑ ξ ∈ X, (dilateAddEnergy A ξ : ℝ) := by
      calc (#X : ℝ) * ((#A : ℝ) ^ 3 / K)
          = ∑ _ ∈ X, (#A : ℝ) ^ 3 / K := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ ξ ∈ X, (dilateAddEnergy A ξ : ℝ) :=
            sum_le_sum fun ξ hξ ↦ (mem_largeDilateEnergySet.mp hξ).2.le
    have hsum_upper : ∑ ξ ∈ X, (dilateAddEnergy A ξ : ℝ) ≤
        C₁ * ((#A : ℝ) ^ (3 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) +
          (#A : ℝ) ^ (5 / 2 : ℝ) * (#X : ℝ)) := hThmC p A X hX0 h_mul_sq
    have ha3 : (#A : ℝ) ^ (3 : ℝ) = (#A : ℝ) ^ 3 := Real.rpow_natCast (#A : ℝ) 3
    have ha52_mul : (#A : ℝ) ^ (1 / 2 : ℝ) * (#A : ℝ) ^ (5 / 2 : ℝ) = (#A : ℝ) ^ 3 := by
      rw [← Real.rpow_add ha_pos]
      norm_num
    have h2CK_le : 2 * C₁ * K ≤ (#A : ℝ) ^ (1 / 2 : ℝ) := by
      calc 2 * C₁ * K ≤ 2 * C₁ * ((1 / (2 * C₁)) * (#A : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hK_le_sqrt (by positivity)
        _ = (#A : ℝ) ^ (1 / 2 : ℝ) := by field_simp
    have hsecond : C₁ * ((#A : ℝ) ^ (5 / 2 : ℝ) * (#X : ℝ)) ≤
        (1 / 2 : ℝ) * ((#X : ℝ) * ((#A : ℝ) ^ 3 / K)) := by
      have hmul : 2 * C₁ * K * (#A : ℝ) ^ (5 / 2 : ℝ) ≤ (#A : ℝ) ^ 3 := by
        calc 2 * C₁ * K * (#A : ℝ) ^ (5 / 2 : ℝ)
            ≤ (#A : ℝ) ^ (1 / 2 : ℝ) * (#A : ℝ) ^ (5 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h2CK_le (by positivity)
          _ = (#A : ℝ) ^ 3 := ha52_mul
      have hdiv : C₁ * (#A : ℝ) ^ (5 / 2 : ℝ) ≤ (1 / 2 : ℝ) * ((#A : ℝ) ^ 3 / K) := by
        rw [show (1 / 2 : ℝ) * ((#A : ℝ) ^ 3 / K) = (#A : ℝ) ^ 3 / (2 * K) by ring,
          le_div_iff₀ (by positivity)]
        calc C₁ * (#A : ℝ) ^ (5 / 2 : ℝ) * (2 * K)
            = 2 * C₁ * K * (#A : ℝ) ^ (5 / 2 : ℝ) := by ring
          _ ≤ (#A : ℝ) ^ 3 := hmul
      calc C₁ * ((#A : ℝ) ^ (5 / 2 : ℝ) * (#X : ℝ))
          = (#X : ℝ) * (C₁ * (#A : ℝ) ^ (5 / 2 : ℝ)) := by ring
        _ ≤ (#X : ℝ) * ((1 / 2 : ℝ) * ((#A : ℝ) ^ 3 / K)) :=
            mul_le_mul_of_nonneg_left hdiv hx_pos.le
        _ = (1 / 2 : ℝ) * ((#X : ℝ) * ((#A : ℝ) ^ 3 / K)) := by ring
    have hcomb : (1 / 2 : ℝ) * ((#X : ℝ) * ((#A : ℝ) ^ 3 / K)) ≤
        C₁ * (#A : ℝ) ^ 3 * (#X : ℝ) ^ (3 / 4 : ℝ) := by
      have htot := hsum_lower.trans hsum_upper
      rw [ha3, mul_add] at htot
      calc (1 / 2 : ℝ) * ((#X : ℝ) * ((#A : ℝ) ^ 3 / K))
          = (#X : ℝ) * ((#A : ℝ) ^ 3 / K) -
              (1 / 2 : ℝ) * ((#X : ℝ) * ((#A : ℝ) ^ 3 / K)) := by ring
        _ ≤ (C₁ * ((#A : ℝ) ^ 3 * (#X : ℝ) ^ (3 / 4 : ℝ)) +
              C₁ * ((#A : ℝ) ^ (5 / 2 : ℝ) * (#X : ℝ))) -
              C₁ * ((#A : ℝ) ^ (5 / 2 : ℝ) * (#X : ℝ)) := sub_le_sub htot hsecond
        _ = C₁ * (#A : ℝ) ^ 3 * (#X : ℝ) ^ (3 / 4 : ℝ) := by ring
    have hx_le : (#X : ℝ) ≤ 2 * C₁ * K * (#X : ℝ) ^ (3 / 4 : ℝ) := by
      have hfac : 0 < 2 * K / (#A : ℝ) ^ 3 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hcomb hfac.le
      have hl : (1 / 2 : ℝ) * ((#X : ℝ) * ((#A : ℝ) ^ 3 / K)) * (2 * K / (#A : ℝ) ^ 3) =
          (#X : ℝ) := by field_simp
      have hr : C₁ * (#A : ℝ) ^ 3 * (#X : ℝ) ^ (3 / 4 : ℝ) * (2 * K / (#A : ℝ) ^ 3) =
          2 * C₁ * K * (#X : ℝ) ^ (3 / 4 : ℝ) := by field_simp
      rw [hl, hr] at hmul
      exact hmul
    have hx_rpow_split : (#X : ℝ) ^ (1 / 4 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) = (#X : ℝ) := by
      rw [← Real.rpow_add hx_pos]
      norm_num
    have hx14 : (#X : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * C₁ * K := by
      have hx34_pos : 0 < (#X : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
      nth_rw 1 [← hx_rpow_split] at hx_le
      exact le_of_mul_le_mul_right hx_le hx34_pos
    have hpow4 := pow_le_pow_left₀ (Real.rpow_nonneg hx_pos.le _) hx14 4
    have hl4 : ((#X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (#X : ℝ) := by
      rw [← Real.rpow_natCast ((#X : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]
      norm_num
    rw [hl4, mul_pow] at hpow4
    exact hpow4
  · rw [not_nonempty_iff_eq_empty.mp hXne, card_empty, Nat.cast_zero]
    positivity

end LargeK

end Papers.arxiv_1602_02142
