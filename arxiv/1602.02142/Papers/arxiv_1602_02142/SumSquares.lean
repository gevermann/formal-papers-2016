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
public import Papers.arxiv_1602_02142.LargeDilateSet

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Second-Moment Bound for Centered Dilate Additive Energies

This module proves the dyadic-decomposition upper bound on the sum of squares of centered dilate
additive energies over prime fields `ZMod p`, together with concrete `ZMod 5` non-vacuity
witnesses, for Giorgis Petridis, *Products of Differences in Prime Order Finite Fields*
(`arXiv:1602.02142v1 (2016-02-05)`).

## Main declarations

* `Papers.arxiv_1602_02142.sum_sq_dilateAddEnergy_sub_le`: dyadic-decomposition second-moment
  bound `∑ ξ ∈ univ.erase 0, (dilateAddEnergy A ξ - #A ^ 4 / p) ^ 2 ≤`
  `C * (p ^ (2 / 3) * #A ^ (16 / 3) + p * #A ^ (9 / 2))`.
* Concrete non-vacuity witnesses on `ZMod 5` with `A = {0, 1, 2}`:
  `Papers.arxiv_1602_02142.largeDilateEnergySet_zmod_five_witness` and
  `Papers.arxiv_1602_02142.sum_sq_dilateAddEnergy_sub_zmod_five_witness`.

## Source correspondence

`Prod_Diff_Arxiv.tex` (`arXiv:1602.02142v1 (2016-02-05)`):
* Section 6, Proposition 8 (lines 410–463): `sum_sq_dilateAddEnergy_sub_le`.

## Formalization notes

* **Section 6 (line 418) (`max` vs `min` in the parameter `K`)**: line 418 repeats the `max`
  condition `K = O(max {p / |A|, |A|^{1/2}})` from Lemma 4 (line 226), whereas the dyadic
  decomposition requires `K ≤ c * min {p / |A|, |A|^{1/2}}` for a small constant `c > 0`
  (`card_largeDilateEnergySet_le`). `sum_sq_dilateAddEnergy_sub_le` establishes Proposition 8
  unconditionally by applying dyadic pigeonholing in the repaired parameter range together with
  the trivial bound in the small-parameter regimes; see also `README.md ## Formalization Notes`.
-/

@[expose] public section

namespace Papers.arxiv_1602_02142

open Finset
open scoped BigOperators

/-! ### Second-moment bound on centered dilate additive energies -/

section SumSq

private lemma sum_four_pow_Icc_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Icc 1 k, (4 : ℝ) ^ i ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : m + 1 ∉ Icc 1 m := by simp
    rw [hsplit, sum_insert hnot]
    have hpow : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by ring
    linarith

private lemma sum_sq_dilateAddEnergy_sub_le_small {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    {K : ℝ} (hK_pos : 0 < K) :
    ∑ ξ ∈ (univ.erase (0 : ZMod p)).filter fun ξ ↦ (dilateAddEnergy A ξ : ℝ) ≤ (#A : ℝ) ^ 3 / K,
        ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2 ≤
      (p : ℝ) * (#A : ℝ) ^ 5 / K := by
  let S := (univ.erase (0 : ZMod p)).filter fun ξ ↦ (dilateAddEnergy A ξ : ℝ) ≤ (#A : ℝ) ^ 3 / K
  have hS0 : (0 : ZMod p) ∉ S := fun h ↦ notMem_erase 0 univ (mem_filter.mp h).1
  have hterm : ∀ ξ ∈ S,
      ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2 ≤
        ((#A : ℝ) ^ 3 / K) * ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) := by
    intro ξ hξ
    have hξU := (mem_filter.mp hξ).1
    have hξ_le := (mem_filter.mp hξ).2
    have hlow : 0 ≤ (dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ) := by
      have hc := card_pow_four_div_le_dilateAddEnergy A (ne_of_mem_erase hξU)
      rw [ZMod.card p] at hc
      linarith
    have hsub_le : (dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ) ≤ (#A : ℝ) ^ 3 / K := by
      have hdiv_nn : 0 ≤ (#A : ℝ) ^ 4 / (p : ℝ) := by positivity
      linarith
    calc ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2
        = ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) *
            ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) := sq _
      _ ≤ ((#A : ℝ) ^ 3 / K) * ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hsub_le hlow
  have hBKT : ∑ ξ ∈ S, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ≤
      (p : ℝ) * (#A : ℝ) ^ 2 := by
    have hb := sum_dilateAddEnergy_sub_le A hS0
    rw [ZMod.card p] at hb
    exact hb
  calc ∑ ξ ∈ S, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2
      ≤ ∑ ξ ∈ S, ((#A : ℝ) ^ 3 / K) *
          ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) := sum_le_sum hterm
    _ = ((#A : ℝ) ^ 3 / K) *
          ∑ ξ ∈ S, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) := by rw [← mul_sum]
    _ ≤ ((#A : ℝ) ^ 3 / K) * ((p : ℝ) * (#A : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hBKT (by positivity)
    _ = (p : ℝ) * (#A : ℝ) ^ 5 / K := by ring

private lemma sum_sq_dilateAddEnergy_sub_le_shell {c C₀ : ℝ}
    (hLargeK : ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (K : ℝ),
      A.Nonempty → 0 < K →
      K ≤ c * min ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) →
      (#(largeDilateEnergySet A K) : ℝ) ≤ C₀ * K ^ 4)
    {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (hAne : A.Nonempty)
    {i : ℕ} (hi1 : 1 ≤ i)
    (h2i_le : (2 : ℝ) ^ i ≤ c * min ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ))) :
    ∑ ξ ∈ (univ.erase (0 : ZMod p)).filter fun ξ ↦
          (#A : ℝ) ^ 3 / (2 : ℝ) ^ i < (dilateAddEnergy A ξ : ℝ) ∧
          (dilateAddEnergy A ξ : ℝ) ≤ (#A : ℝ) ^ 3 / (2 : ℝ) ^ (i - 1),
        ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2 ≤
      4 * C₀ * (#A : ℝ) ^ 6 * (4 : ℝ) ^ i := by
  let Xi := (univ.erase (0 : ZMod p)).filter fun ξ ↦
    (#A : ℝ) ^ 3 / (2 : ℝ) ^ i < (dilateAddEnergy A ξ : ℝ) ∧
    (dilateAddEnergy A ξ : ℝ) ≤ (#A : ℝ) ^ 3 / (2 : ℝ) ^ (i - 1)
  have hsub : Xi ⊆ largeDilateEnergySet A ((2 : ℝ) ^ i) := by
    intro ξ hξ
    have hξm := mem_filter.mp hξ
    exact mem_largeDilateEnergySet.mpr ⟨ne_of_mem_erase hξm.1, hξm.2.1⟩
  have hcard_Xi : (#Xi : ℝ) ≤ C₀ * ((2 : ℝ) ^ i) ^ 4 := by
    have h1 : (#Xi : ℝ) ≤ (#(largeDilateEnergySet A ((2 : ℝ) ^ i)) : ℝ) := by
      exact_mod_cast card_le_card hsub
    exact h1.trans (hLargeK p A ((2 : ℝ) ^ i) hAne (by positivity) h2i_le)
  have hterm : ∀ ξ ∈ Xi,
      ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2 ≤
        4 * (#A : ℝ) ^ 6 / ((2 : ℝ) ^ i) ^ 2 := by
    intro ξ hξ
    have hξm := mem_filter.mp hξ
    have hlow : 0 ≤ (dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ) := by
      have hc := card_pow_four_div_le_dilateAddEnergy A (ne_of_mem_erase hξm.1)
      rw [ZMod.card p] at hc
      linarith
    have hup : (dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ) ≤
        2 * (#A : ℝ) ^ 3 / (2 : ℝ) ^ i := by
      have hdiv_nn : 0 ≤ (#A : ℝ) ^ 4 / (p : ℝ) := by positivity
      have hpow_eq : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hi1]
      have hrhs : (#A : ℝ) ^ 3 / (2 : ℝ) ^ (i - 1) = 2 * (#A : ℝ) ^ 3 / (2 : ℝ) ^ i := by
        rw [hpow_eq]
        field_simp
      linarith [hξm.2.2]
    calc ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2
        ≤ (2 * (#A : ℝ) ^ 3 / (2 : ℝ) ^ i) ^ 2 := pow_le_pow_left₀ hlow hup 2
      _ = 4 * (#A : ℝ) ^ 6 / ((2 : ℝ) ^ i) ^ 2 := by ring
  calc ∑ ξ ∈ Xi, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2
      ≤ ∑ _ ∈ Xi, (4 * (#A : ℝ) ^ 6 / ((2 : ℝ) ^ i) ^ 2) := sum_le_sum hterm
    _ = (#Xi : ℝ) * (4 * (#A : ℝ) ^ 6 / ((2 : ℝ) ^ i) ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (C₀ * ((2 : ℝ) ^ i) ^ 4) * (4 * (#A : ℝ) ^ 6 / ((2 : ℝ) ^ i) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_Xi (by positivity)
    _ = 4 * C₀ * (#A : ℝ) ^ 6 * ((2 : ℝ) ^ i) ^ 2 := by
        have h2ne : (2 : ℝ) ^ i ≠ 0 := by positivity
        field_simp
    _ = 4 * C₀ * (#A : ℝ) ^ 6 * (4 : ℝ) ^ i := by
        have h24 : ((2 : ℝ) ^ i) ^ 2 = (4 : ℝ) ^ i := by
          rw [← pow_mul, mul_comm i 2, pow_mul]
          norm_num
        rw [h24]

private lemma sum_sq_dilateAddEnergy_sub_le_of_dyadic {c C₀ : ℝ}
    (hLargeK : ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (K : ℝ),
      A.Nonempty → 0 < K →
      K ≤ c * min ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) →
      (#(largeDilateEnergySet A K) : ℝ) ≤ C₀ * K ^ 4)
    {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (hAne : A.Nonempty) (hC₀_nn : 0 ≤ C₀)
    {K : ℝ} (hK_ge : 1 ≤ K)
    (hK_bound : 2 * K ≤ c * min ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ))) :
    ∑ ξ ∈ univ.erase 0,
        ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2 ≤
      (p : ℝ) * (#A : ℝ) ^ 5 / K + 64 * C₀ * (#A : ℝ) ^ 6 * K ^ 2 := by
  have hk_ex : ∃ k : ℕ, K < (2 : ℝ) ^ k := pow_unbounded_of_one_lt K (by norm_num)
  classical
  let k : ℕ := Nat.find hk_ex
  have hk_lt : K < (2 : ℝ) ^ k := Nat.find_spec hk_ex
  have hk_ne_zero : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk_lt
    linarith
  have hk_ge_1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne_zero
  have hk_pred_le : (2 : ℝ) ^ (k - 1) ≤ K :=
    le_of_not_gt (Nat.find_min hk_ex (Nat.sub_lt hk_ge_1 zero_lt_one))
  have hk_pow_le : (2 : ℝ) ^ k ≤ 2 * K := by
    calc (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk_ge_1]
      _ ≤ 2 * K := mul_le_mul_of_nonneg_left hk_pred_le (by norm_num)
  let U : Finset (ZMod p) := univ.erase 0
  let S : Finset (ZMod p) := U.filter fun ξ ↦ (dilateAddEnergy A ξ : ℝ) ≤ (#A : ℝ) ^ 3 / K
  let X : ℕ → Finset (ZMod p) := fun i ↦
    U.filter fun ξ ↦ (#A : ℝ) ^ 3 / (2 : ℝ) ^ i < (dilateAddEnergy A ξ : ℝ) ∧
      (dilateAddEnergy A ξ : ℝ) ≤ (#A : ℝ) ^ 3 / (2 : ℝ) ^ (i - 1)
  let f : ZMod p → ℝ := fun ξ ↦ ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2
  have hf_nonneg : ∀ ξ, 0 ≤ f ξ := fun _ ↦ sq_nonneg _
  have hcover : U ⊆ S ∪ (Icc 1 k).biUnion X := by
    intro ξ hξ
    by_cases hS : (dilateAddEnergy A ξ : ℝ) ≤ (#A : ℝ) ^ 3 / K
    · exact mem_union_left _ (mem_filter.mpr ⟨hξ, hS⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ?_)
      have hgtK : (#A : ℝ) ^ 3 / K < (dilateAddEnergy A ξ : ℝ) := lt_of_not_ge hS
      have hgtk : (#A : ℝ) ^ 3 / (2 : ℝ) ^ k < (dilateAddEnergy A ξ : ℝ) := by
        have hdiv : (#A : ℝ) ^ 3 / (2 : ℝ) ^ k ≤ (#A : ℝ) ^ 3 / K :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hk_lt.le
        exact hdiv.trans_lt hgtK
      have hi_ex : ∃ i : ℕ, (#A : ℝ) ^ 3 / (2 : ℝ) ^ i < (dilateAddEnergy A ξ : ℝ) := ⟨k, hgtk⟩
      let i : ℕ := Nat.find hi_ex
      have hi_lt : (#A : ℝ) ^ 3 / (2 : ℝ) ^ i < (dilateAddEnergy A ξ : ℝ) := Nat.find_spec hi_ex
      have hi_le_k : i ≤ k := Nat.find_min' hi_ex hgtk
      have hi_ne_0 : i ≠ 0 := by
        intro h0
        rw [h0, pow_zero, div_one] at hi_lt
        have hcube : (dilateAddEnergy A ξ : ℝ) ≤ (#A : ℝ) ^ 3 := by
          exact_mod_cast dilateAddEnergy_le_card_cube A (ne_of_mem_erase hξ)
        linarith
      have hi_ge_1 : 1 ≤ i := Nat.pos_of_ne_zero hi_ne_0
      have hi_pred : (dilateAddEnergy A ξ : ℝ) ≤ (#A : ℝ) ^ 3 / (2 : ℝ) ^ (i - 1) :=
        le_of_not_gt (Nat.find_min hi_ex (Nat.sub_lt hi_ge_1 zero_lt_one))
      exact ⟨i, mem_Icc.mpr ⟨hi_ge_1, hi_le_k⟩, mem_filter.mpr ⟨hξ, hi_lt, hi_pred⟩⟩
  have hunion_le : ∀ s t : Finset (ZMod p),
      ∑ ξ ∈ s ∪ t, f ξ ≤ ∑ ξ ∈ s, f ξ + ∑ ξ ∈ t, f ξ := by
    intro s t
    have h1 := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
    have h2 : 0 ≤ ∑ ξ ∈ s ∩ t, f ξ := sum_nonneg fun ξ _ ↦ hf_nonneg ξ
    linarith
  have hbi_le : ∑ ξ ∈ (Icc 1 k).biUnion X, f ξ ≤ ∑ i ∈ Icc 1 k, ∑ ξ ∈ X i, f ξ := by
    have hgen : ∀ s : Finset ℕ, ∑ ξ ∈ s.biUnion X, f ξ ≤ ∑ i ∈ s, ∑ ξ ∈ X i, f ξ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [biUnion_insert, sum_insert ha]
        exact (hunion_le (X a) (s.biUnion X)).trans (add_le_add le_rfl ih)
    exact hgen (Icc 1 k)
  have hsum_split : ∑ ξ ∈ U, f ξ ≤ ∑ ξ ∈ S, f ξ + ∑ i ∈ Icc 1 k, ∑ ξ ∈ X i, f ξ := by
    calc ∑ ξ ∈ U, f ξ
        ≤ ∑ ξ ∈ S ∪ (Icc 1 k).biUnion X, f ξ :=
          sum_le_sum_of_subset_of_nonneg hcover fun ξ _ _ ↦ hf_nonneg ξ
      _ ≤ ∑ ξ ∈ S, f ξ + ∑ ξ ∈ (Icc 1 k).biUnion X, f ξ := hunion_le S _
      _ ≤ ∑ ξ ∈ S, f ξ + ∑ i ∈ Icc 1 k, ∑ ξ ∈ X i, f ξ := add_le_add le_rfl hbi_le
  have hS_bound : ∑ ξ ∈ S, f ξ ≤ (p : ℝ) * (#A : ℝ) ^ 5 / K :=
    sum_sq_dilateAddEnergy_sub_le_small A (by linarith)
  have hX_shell : ∀ i ∈ Icc 1 k, ∑ ξ ∈ X i, f ξ ≤ 4 * C₀ * (#A : ℝ) ^ 6 * (4 : ℝ) ^ i := by
    intro i hi
    have h2i_le : (2 : ℝ) ^ i ≤ c * min ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) := by
      calc (2 : ℝ) ^ i ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (mem_Icc.mp hi).2
        _ ≤ 2 * K := hk_pow_le
        _ ≤ c * min ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) := hK_bound
    exact sum_sq_dilateAddEnergy_sub_le_shell hLargeK hAne (mem_Icc.mp hi).1 h2i_le
  have hX_sum : ∑ i ∈ Icc 1 k, ∑ ξ ∈ X i, f ξ ≤ 64 * C₀ * (#A : ℝ) ^ 6 * K ^ 2 := by
    have hgeom := sum_four_pow_Icc_le k hk_ge_1
    have h4k_le : (4 : ℝ) ^ k ≤ 4 * K ^ 2 := by
      have h1 : ((2 : ℝ) ^ k) ^ 2 ≤ (2 * K) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hk_pow_le 2
      have h24 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]
        norm_num
      linarith
    calc ∑ i ∈ Icc 1 k, ∑ ξ ∈ X i, f ξ
        ≤ ∑ i ∈ Icc 1 k, (4 * C₀ * (#A : ℝ) ^ 6 * (4 : ℝ) ^ i) := sum_le_sum hX_shell
      _ = 4 * C₀ * (#A : ℝ) ^ 6 * ∑ i ∈ Icc 1 k, (4 : ℝ) ^ i := by rw [← mul_sum]
      _ ≤ 4 * C₀ * (#A : ℝ) ^ 6 * ((4 / 3 : ℝ) * (4 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ 4 * C₀ * (#A : ℝ) ^ 6 * ((4 / 3 : ℝ) * (4 * K ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4k_le (by norm_num)) (by positivity)
      _ = (64 / 3 : ℝ) * C₀ * (#A : ℝ) ^ 6 * K ^ 2 := by ring
      _ ≤ 64 * C₀ * (#A : ℝ) ^ 6 * K ^ 2 := by
          have hnn : 0 ≤ C₀ * (#A : ℝ) ^ 6 * K ^ 2 := by positivity
          linarith
  exact hsum_split.trans (add_le_add hS_bound hX_sum)

private lemma sum_sq_dilateAddEnergy_sub_le_case_sqrt {c C₀ c' : ℝ}
    (hc_pos : 0 < c) (hC₀_nn : 0 ≤ C₀) (hc'_pos : 0 < c') (hc'_le : c' ≤ c)
    (hLargeK : ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (K : ℝ),
      A.Nonempty → 0 < K →
      K ≤ c * min ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) →
      (#(largeDilateEnergySet A K) : ℝ) ≤ C₀ * K ^ 4)
    {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (hAne : A.Nonempty)
    (h1_le_pa : 1 ≤ (p : ℝ) / (#A : ℝ))
    (hge1_sqrt : 1 ≤ (c' / 2) * (#A : ℝ) ^ (1 / 2 : ℝ))
    (hcase3 : (#A : ℝ) ^ (1 / 2 : ℝ) ≤ ((p : ℝ) / (#A : ℝ)) ^ (1 / 3 : ℝ)) :
    ∑ ξ ∈ univ.erase 0, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2 ≤
      (2 / c' + 16 * C₀ * c' ^ 2) * ((p : ℝ) * (#A : ℝ) ^ (9 / 2 : ℝ)) := by
  let a : ℝ := (#A : ℝ)
  let pr : ℝ := (p : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (card_pos.mpr hAne)
  have hpa13_le : (pr / a) ^ (1 / 3 : ℝ) ≤ pr / a := by
    calc (pr / a) ^ (1 / 3 : ℝ) ≤ (pr / a) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1_le_pa (by norm_num)
      _ = pr / a := Real.rpow_one _
  let K : ℝ := (c' / 2) * a ^ (1 / 2 : ℝ)
  have hK_bound : 2 * K ≤ c * min (pr / a) (a ^ (1 / 2 : ℝ)) := by
    have hmin : a ^ (1 / 2 : ℝ) ≤ min (pr / a) (a ^ (1 / 2 : ℝ)) :=
      le_min (hcase3.trans hpa13_le) le_rfl
    calc 2 * K = c' * a ^ (1 / 2 : ℝ) := by dsimp only [K]; ring
      _ ≤ c * min (pr / a) (a ^ (1 / 2 : ℝ)) :=
          mul_le_mul hc'_le hmin (by positivity) hc_pos.le
  have hdyad := sum_sq_dilateAddEnergy_sub_le_of_dyadic hLargeK hAne hC₀_nn hge1_sqrt hK_bound
  have hpow5_sub : a ^ 5 / a ^ (1 / 2 : ℝ) = a ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_natCast a 5, ← Real.rpow_sub ha_pos]
    norm_num
  have hterm1 : pr * a ^ 5 / K = (2 / c') * (pr * a ^ (9 / 2 : ℝ)) := by
    dsimp only [K]
    calc pr * a ^ 5 / ((c' / 2) * a ^ (1 / 2 : ℝ))
        = (2 / c') * (pr * (a ^ 5 / a ^ (1 / 2 : ℝ))) := by field_simp
      _ = (2 / c') * (pr * a ^ (9 / 2 : ℝ)) := by rw [hpow5_sub]
  have ha52_le_p : a ^ (5 / 2 : ℝ) ≤ pr := by
    have hpow3 : (a ^ (1 / 2 : ℝ)) ^ 3 ≤ ((pr / a) ^ (1 / 3 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hcase3 3
    have hl3 : (a ^ (1 / 2 : ℝ)) ^ 3 = a ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (a ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul ha_pos.le]
      norm_num
    have hr3 : ((pr / a) ^ (1 / 3 : ℝ)) ^ 3 = pr / a := by
      rw [← Real.rpow_natCast ((pr / a) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hl3, hr3, le_div_iff₀ ha_pos] at hpow3
    have hmul : a ^ (3 / 2 : ℝ) * a = a ^ (5 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one a]
      rw [← Real.rpow_add ha_pos]
      norm_num
    rwa [hmul] at hpow3
  have ha7 : a ^ 7 = a ^ (5 / 2 : ℝ) * a ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_add ha_pos]
    norm_num
  have hK_sq : K ^ 2 = (c' / 2) ^ 2 * a := by
    dsimp only [K]
    rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]
    norm_num
  have hterm2 : 64 * C₀ * a ^ 6 * K ^ 2 ≤ 16 * C₀ * c' ^ 2 * (pr * a ^ (9 / 2 : ℝ)) := by
    calc 64 * C₀ * a ^ 6 * K ^ 2
        = 16 * C₀ * c' ^ 2 * a ^ 7 := by rw [hK_sq]; ring
      _ = 16 * C₀ * c' ^ 2 * (a ^ (5 / 2 : ℝ) * a ^ (9 / 2 : ℝ)) := by rw [ha7]
      _ ≤ 16 * C₀ * c' ^ 2 * (pr * a ^ (9 / 2 : ℝ)) := by gcongr
  calc ∑ ξ ∈ univ.erase (0 : ZMod p), ((dilateAddEnergy A ξ : ℝ) - a ^ 4 / pr) ^ 2
      ≤ pr * a ^ 5 / K + 64 * C₀ * a ^ 6 * K ^ 2 := hdyad
    _ ≤ (2 / c' + 16 * C₀ * c' ^ 2) * (pr * a ^ (9 / 2 : ℝ)) := by
        rw [hterm1]
        linarith [hterm2]

private lemma sum_sq_dilateAddEnergy_sub_le_case_pa {c C₀ c' : ℝ}
    (hc_pos : 0 < c) (hC₀_nn : 0 ≤ C₀) (hc'_pos : 0 < c') (hc'_le : c' ≤ c)
    (hLargeK : ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (K : ℝ),
      A.Nonempty → 0 < K →
      K ≤ c * min ((p : ℝ) / (#A : ℝ)) ((#A : ℝ) ^ (1 / 2 : ℝ)) →
      (#(largeDilateEnergySet A K) : ℝ) ≤ C₀ * K ^ 4)
    {p : ℕ} [hp : Fact p.Prime] {A : Finset (ZMod p)} (hAne : A.Nonempty)
    (h1_le_pa : 1 ≤ (p : ℝ) / (#A : ℝ))
    (hge1_pa : 1 ≤ (c' / 2) * ((p : ℝ) / (#A : ℝ)) ^ (1 / 3 : ℝ))
    (hlt3 : ((p : ℝ) / (#A : ℝ)) ^ (1 / 3 : ℝ) < (#A : ℝ) ^ (1 / 2 : ℝ)) :
    ∑ ξ ∈ univ.erase 0, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2 ≤
      (2 / c' + 16 * C₀ * c' ^ 2) * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ)) := by
  let a : ℝ := (#A : ℝ)
  let pr : ℝ := (p : ℝ)
  have hp_pos : 0 < pr := Nat.cast_pos.mpr hp.out.pos
  have ha_pos : 0 < a := Nat.cast_pos.mpr (card_pos.mpr hAne)
  have hpa13_le : (pr / a) ^ (1 / 3 : ℝ) ≤ pr / a := by
    calc (pr / a) ^ (1 / 3 : ℝ) ≤ (pr / a) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1_le_pa (by norm_num)
      _ = pr / a := Real.rpow_one _
  let K : ℝ := (c' / 2) * (pr / a) ^ (1 / 3 : ℝ)
  have hK_bound : 2 * K ≤ c * min (pr / a) (a ^ (1 / 2 : ℝ)) := by
    have hmin : (pr / a) ^ (1 / 3 : ℝ) ≤ min (pr / a) (a ^ (1 / 2 : ℝ)) :=
      le_min hpa13_le hlt3.le
    calc 2 * K = c' * (pr / a) ^ (1 / 3 : ℝ) := by dsimp only [K]; ring
      _ ≤ c * min (pr / a) (a ^ (1 / 2 : ℝ)) :=
          mul_le_mul hc'_le hmin (by positivity) hc_pos.le
  have hdyad := sum_sq_dilateAddEnergy_sub_le_of_dyadic hLargeK hAne hC₀_nn hge1_pa hK_bound
  have hp_sub : pr / pr ^ (1 / 3 : ℝ) = pr ^ (2 / 3 : ℝ) := by
    nth_rw 1 [← Real.rpow_one pr]
    rw [← Real.rpow_sub hp_pos]
    norm_num
  have ha_add : a ^ 5 * a ^ (1 / 3 : ℝ) = a ^ (16 / 3 : ℝ) := by
    rw [← Real.rpow_natCast a 5, ← Real.rpow_add ha_pos]
    norm_num
  have hterm1 : pr * a ^ 5 / K = (2 / c') * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) := by
    dsimp only [K]
    rw [Real.div_rpow hp_pos.le ha_pos.le]
    calc pr * a ^ 5 / ((c' / 2) * (pr ^ (1 / 3 : ℝ) / a ^ (1 / 3 : ℝ)))
        = (2 / c') * ((pr / pr ^ (1 / 3 : ℝ)) * (a ^ 5 * a ^ (1 / 3 : ℝ))) := by
          have hne : pr ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
          field_simp
      _ = (2 / c') * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) := by rw [hp_sub, ha_add]
  have hp23 : (pr ^ (1 / 3 : ℝ)) ^ 2 = pr ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast (pr ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hp_pos.le]
    norm_num
  have ha23 : (a ^ (1 / 3 : ℝ)) ^ 2 = a ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast (a ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]
    norm_num
  have ha_sub : a ^ 6 / a ^ (2 / 3 : ℝ) = a ^ (16 / 3 : ℝ) := by
    rw [← Real.rpow_natCast a 6, ← Real.rpow_sub ha_pos]
    norm_num
  have hterm2 : 64 * C₀ * a ^ 6 * K ^ 2 =
      16 * C₀ * c' ^ 2 * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) := by
    dsimp only [K]
    rw [Real.div_rpow hp_pos.le ha_pos.le, mul_pow, div_pow, div_pow, hp23, ha23]
    calc 64 * C₀ * a ^ 6 * ((c' ^ 2 / 2 ^ 2) * (pr ^ (2 / 3 : ℝ) / a ^ (2 / 3 : ℝ)))
        = 16 * C₀ * c' ^ 2 * (pr ^ (2 / 3 : ℝ) * (a ^ 6 / a ^ (2 / 3 : ℝ))) := by ring
      _ = 16 * C₀ * c' ^ 2 * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) := by rw [ha_sub]
  calc ∑ ξ ∈ univ.erase (0 : ZMod p), ((dilateAddEnergy A ξ : ℝ) - a ^ 4 / pr) ^ 2
      ≤ pr * a ^ 5 / K + 64 * C₀ * a ^ 6 * K ^ 2 := hdyad
    _ = (2 / c' + 16 * C₀ * c' ^ 2) * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) := by
        rw [hterm1, hterm2]; ring

/-- Second-moment upper bound on centered dilate additive energies over `ZMod p`: there exists
`C > 0` such that for every prime `p` and `A : Finset (ZMod p)`,
`∑ ξ ∈ univ.erase 0, (dilateAddEnergy A ξ - #A ^ 4 / p) ^ 2 ≤`
`C * (p ^ (2 / 3) * #A ^ (16 / 3) + p * #A ^ (9 / 2))`. -/
theorem sum_sq_dilateAddEnergy_sub_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
        ∑ ξ ∈ univ.erase 0,
            ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (p : ℝ)) ^ 2 ≤
          C * ((p : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ) +
            (p : ℝ) * (#A : ℝ) ^ (9 / 2 : ℝ)) := by
  obtain ⟨c, C₀, hc_pos, hC₀_pos, hLargeK⟩ := card_largeDilateEnergySet_le
  let c' : ℝ := min c (1 / 2)
  have hc'_pos : 0 < c' := lt_min hc_pos (by norm_num)
  have hc'_le : c' ≤ c := min_le_left _ _
  refine ⟨2 / c' + 16 * C₀ * c' ^ 2, by positivity, fun p hp A ↦ ?_⟩
  let a : ℝ := (#A : ℝ)
  let pr : ℝ := (p : ℝ)
  have hp_pos : 0 < pr := Nat.cast_pos.mpr hp.out.pos
  have ha_nn : 0 ≤ a := Nat.cast_nonneg _
  have hrhs_nn : 0 ≤ pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) + pr * a ^ (9 / 2 : ℝ) := by positivity
  have hC_ge : 2 / c' ≤ 2 / c' + 16 * C₀ * c' ^ 2 := by
    linarith [show (0 : ℝ) ≤ 16 * C₀ * c' ^ 2 by positivity]
  by_cases hAne : A.Nonempty
  · have ha_pos : 0 < a := Nat.cast_pos.mpr (card_pos.mpr hAne)
    have ha_le_p : a ≤ pr := by
      have h1 : #A ≤ Fintype.card (ZMod p) := card_le_univ A
      rw [ZMod.card p] at h1
      dsimp only [a, pr]
      exact_mod_cast h1
    have h1_le_pa : 1 ≤ pr / a := (one_le_div ha_pos).mpr ha_le_p
    have htriv :
        ∑ ξ ∈ univ.erase (0 : ZMod p), ((dilateAddEnergy A ξ : ℝ) - a ^ 4 / pr) ^ 2 ≤
          pr * a ^ 5 := by
      have h := sum_sq_dilateAddEnergy_sub_le_trivial A
      rw [ZMod.card p] at h
      exact h
    by_cases hcase1 : (c' / 2) * a ^ (1 / 2 : ℝ) < 1
    · have ha12_lt : a ^ (1 / 2 : ℝ) < 2 / c' := by
        rw [lt_div_iff₀ hc'_pos]
        linarith
      have hpow5 : a ^ (9 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a ^ 5 := by
        rw [← Real.rpow_add ha_pos]
        norm_num
      have hpr_a5 : pr * a ^ 5 ≤ (2 / c') * (pr * a ^ (9 / 2 : ℝ)) := by
        calc pr * a ^ 5 = (pr * a ^ (9 / 2 : ℝ)) * a ^ (1 / 2 : ℝ) := by rw [mul_assoc, hpow5]
          _ ≤ (pr * a ^ (9 / 2 : ℝ)) * (2 / c') :=
              mul_le_mul_of_nonneg_left ha12_lt.le (by positivity)
          _ = (2 / c') * (pr * a ^ (9 / 2 : ℝ)) := by ring
      calc ∑ ξ ∈ univ.erase (0 : ZMod p), ((dilateAddEnergy A ξ : ℝ) - a ^ 4 / pr) ^ 2
          ≤ pr * a ^ 5 := htriv
        _ ≤ (2 / c') * (pr * a ^ (9 / 2 : ℝ)) := hpr_a5
        _ ≤ (2 / c') * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) + pr * a ^ (9 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [show (0 : ℝ) ≤ pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) by positivity]
        _ ≤ (2 / c' + 16 * C₀ * c' ^ 2) *
              (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) + pr * a ^ (9 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_ge hrhs_nn
    · have hge1_sqrt : 1 ≤ (c' / 2) * a ^ (1 / 2 : ℝ) := le_of_not_gt hcase1
      by_cases hcase2 : (c' / 2) * (pr / a) ^ (1 / 3 : ℝ) < 1
      · have hpa13_lt : (pr / a) ^ (1 / 3 : ℝ) < 2 / c' := by
          rw [lt_div_iff₀ hc'_pos]
          linarith
        have hp_mul : pr ^ (2 / 3 : ℝ) * pr ^ (1 / 3 : ℝ) = pr := by
          rw [← Real.rpow_add hp_pos]
          norm_num
        have ha_div : a ^ (16 / 3 : ℝ) / a ^ (1 / 3 : ℝ) = a ^ 5 := by
          rw [← Real.rpow_sub ha_pos]
          norm_num
        have hmul_id :
            pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) * (pr / a) ^ (1 / 3 : ℝ) = pr * a ^ 5 := by
          rw [Real.div_rpow hp_pos.le ha_pos.le]
          calc pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) * (pr ^ (1 / 3 : ℝ) / a ^ (1 / 3 : ℝ))
              = (pr ^ (2 / 3 : ℝ) * pr ^ (1 / 3 : ℝ)) * (a ^ (16 / 3 : ℝ) / a ^ (1 / 3 : ℝ)) := by
                ring
            _ = pr * a ^ 5 := by rw [hp_mul, ha_div]
        have hpr_a5 : pr * a ^ 5 ≤ (2 / c') * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) := by
          calc pr * a ^ 5
              = (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) * (pr / a) ^ (1 / 3 : ℝ) := hmul_id.symm
            _ ≤ (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) * (2 / c') :=
                mul_le_mul_of_nonneg_left hpa13_lt.le (by positivity)
            _ = (2 / c') * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) := by ring
        calc ∑ ξ ∈ univ.erase (0 : ZMod p), ((dilateAddEnergy A ξ : ℝ) - a ^ 4 / pr) ^ 2
            ≤ pr * a ^ 5 := htriv
          _ ≤ (2 / c') * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) := hpr_a5
          _ ≤ (2 / c') * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) + pr * a ^ (9 / 2 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith [show (0 : ℝ) ≤ pr * a ^ (9 / 2 : ℝ) by positivity]
          _ ≤ (2 / c' + 16 * C₀ * c' ^ 2) *
                (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) + pr * a ^ (9 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hC_ge hrhs_nn
      · have hge1_pa : 1 ≤ (c' / 2) * (pr / a) ^ (1 / 3 : ℝ) := le_of_not_gt hcase2
        by_cases hcase3 : a ^ (1 / 2 : ℝ) ≤ (pr / a) ^ (1 / 3 : ℝ)
        · calc ∑ ξ ∈ univ.erase (0 : ZMod p), ((dilateAddEnergy A ξ : ℝ) - a ^ 4 / pr) ^ 2
              ≤ (2 / c' + 16 * C₀ * c' ^ 2) * (pr * a ^ (9 / 2 : ℝ)) :=
                sum_sq_dilateAddEnergy_sub_le_case_sqrt hc_pos hC₀_pos.le hc'_pos hc'_le
                  hLargeK hAne h1_le_pa hge1_sqrt hcase3
            _ ≤ (2 / c' + 16 * C₀ * c' ^ 2) *
                  (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) + pr * a ^ (9 / 2 : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                linarith [show (0 : ℝ) ≤ pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) by positivity]
        · calc ∑ ξ ∈ univ.erase (0 : ZMod p), ((dilateAddEnergy A ξ : ℝ) - a ^ 4 / pr) ^ 2
              ≤ (2 / c' + 16 * C₀ * c' ^ 2) * (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ)) :=
                sum_sq_dilateAddEnergy_sub_le_case_pa hc_pos hC₀_pos.le hc'_pos hc'_le
                  hLargeK hAne h1_le_pa hge1_pa (lt_of_not_ge hcase3)
            _ ≤ (2 / c' + 16 * C₀ * c' ^ 2) *
                  (pr ^ (2 / 3 : ℝ) * a ^ (16 / 3 : ℝ) + pr * a ^ (9 / 2 : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                linarith [show (0 : ℝ) ≤ pr * a ^ (9 / 2 : ℝ) by positivity]
  · rw [not_nonempty_iff_eq_empty.mp hAne]
    have hzero : ∑ ξ ∈ univ.erase (0 : ZMod p),
        ((dilateAddEnergy (∅ : Finset (ZMod p)) ξ : ℝ) -
          (#(∅ : Finset (ZMod p)) : ℝ) ^ 4 / pr) ^ 2 = 0 := by
      simp
    rw [hzero]
    positivity

end SumSq

/-! ### Concrete non-vacuity witnesses on `ZMod 5` -/

section Witnesses

private lemma zmod5_card_012 : #({0, 1, 2} : Finset (ZMod 5)) = 3 := by decide
private lemma zmod5_one_ne_zero : (1 : ZMod 5) ≠ 0 := by decide

/-- Non-vacuity witness on `ZMod 5`: for `A = {0, 1, 2}` and `K = 2`, `1` belongs to
`largeDilateEnergySet A K` and `0 < #(largeDilateEnergySet A K)`. -/
theorem largeDilateEnergySet_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    A.Nonempty ∧ (1 : ZMod 5) ∈ largeDilateEnergySet A 2 ∧ 0 < #(largeDilateEnergySet A 2) := by
  intro A
  have hAne : A.Nonempty := ⟨0, by decide⟩
  have hAcard : #A = 3 := zmod5_card_012
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hlow : (#A : ℝ) ^ 3 / 2 < (dilateAddEnergy A 1 : ℝ) := by
    have hc := card_pow_four_div_le_dilateAddEnergy A zmod5_one_ne_zero
    rw [hAcard, ZMod.card 5] at hc
    have hlt : (3 : ℝ) ^ 3 / 2 < (3 : ℝ) ^ 4 / 5 := by norm_num
    rw [hAcard]
    exact hlt.trans_le hc
  have hmem : (1 : ZMod 5) ∈ largeDilateEnergySet A 2 :=
    mem_largeDilateEnergySet.mpr ⟨zmod5_one_ne_zero, hlow⟩
  exact ⟨hAne, hmem, card_pos.mpr ⟨1, hmem⟩⟩

private lemma sum_sq_dilateAddEnergy_sub_pos_of_card_three (A : Finset (ZMod 5)) (hA : #A = 3) :
    0 < ∑ ξ ∈ univ.erase 0, ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (5 : ℝ)) ^ 2 := by
  have h1mem : (1 : ZMod 5) ∈ univ.erase 0 := mem_erase.mpr ⟨zmod5_one_ne_zero, mem_univ _⟩
  have hne : ((dilateAddEnergy A 1 : ℝ) - (#A : ℝ) ^ 4 / (5 : ℝ)) ≠ 0 := by
    intro heq
    have hmul : (dilateAddEnergy A 1 : ℝ) * 5 = (#A : ℝ) ^ 4 := by linarith
    rw [hA] at hmul
    have hnat : dilateAddEnergy A 1 * 5 = 3 ^ 4 := by exact_mod_cast hmul
    omega
  have hterm_pos : 0 < ((dilateAddEnergy A 1 : ℝ) - (#A : ℝ) ^ 4 / (5 : ℝ)) ^ 2 :=
    sq_pos_iff.mpr hne
  exact hterm_pos.trans_le
    (single_le_sum (f := fun ξ ↦ ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (5 : ℝ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) h1mem)

/-- Non-vacuity witness on `ZMod 5`: for `A = {0, 1, 2}`, both sides of
`sum_sq_dilateAddEnergy_sub_le` are strictly positive. -/
theorem sum_sq_dilateAddEnergy_sub_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    0 < ∑ ξ ∈ univ.erase 0,
        ((dilateAddEnergy A ξ : ℝ) - (#A : ℝ) ^ 4 / (5 : ℝ)) ^ 2 ∧
      0 < (5 : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ) +
        (5 : ℝ) * (#A : ℝ) ^ (9 / 2 : ℝ) := by
  intro A
  have hrhs_pos : 0 < (5 : ℝ) ^ (2 / 3 : ℝ) * (#A : ℝ) ^ (16 / 3 : ℝ) +
      (5 : ℝ) * (#A : ℝ) ^ (9 / 2 : ℝ) := by
    rw [show #A = 3 from zmod5_card_012]
    positivity
  exact ⟨sum_sq_dilateAddEnergy_sub_pos_of_card_three A zmod5_card_012, hrhs_pos⟩

end Witnesses

end Papers.arxiv_1602_02142
