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
public import Papers.arxiv_1602_02142.QuadraticIncidence

import Mathlib.Tactic.Positivity

/-!
# Explicit Bourgain-Type Energy Bounds (Theorem C)

This module proves explicit finite-field versions of Bourgain's Theorem C over prime fields
`ZMod p` for both dilate additive energies and shifted multiplicative energies, together with
concrete `ZMod 5` non-vacuity witnesses:

1. **Additive dilate energy bound (`Papers.arxiv_1602_02142.sum_dilateAddEnergy_le_of_mul_le_sq`,
   `Papers.arxiv_1602_02142.sum_dilateAddEnergy_le_pure_of_mul_le_sq`)**: under `0 ∉ X` and
   `(#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2`, Cauchy–Schwarz reduces `∑ x ∈ X, E_+(A, x A)`
   to `√(E_+(A, A) * dilateDiffQuadCount A X)`, which via
   `exists_const_dilateDiffQuadCount_le_zmod` yields
   `C * (E_+(A, A) ^ (1 / 2) * (#A ^ (3 / 2) * #X ^ (3 / 4) + #A * #X))` and the pure-cardinality
   estimate `C * (#A ^ 3 * #X ^ (3 / 4) + #A ^ (5 / 2) * #X)`.
2. **Shifted multiplicative energy bound
   (`Papers.arxiv_1602_02142.sum_shiftMulEnergy_le_of_mul_le_sq`,
   `Papers.arxiv_1602_02142.sum_shiftMulEnergy_le_pure_of_mul_le_sq`)**: under
   `(#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2` (with no zero-exclusion on `A` or `X`), splitting
   each `shiftMulEnergy A x` into at most `4 * #A ^ 2` zero-product quadruples and the remaining
   nonzero-product quadruples—applying Cauchy–Schwarz against `A.erase 0` and
   `exists_const_shiftRatioQuadCount_le_zmod`—yields both the energy-parametrized bound in terms of
   `mulEnergySelf A` and the pure-cardinality bound
   `C * (#X ^ (3 / 4) * #A ^ 3 + #X * #A ^ (5 / 2))`.

## Main declarations

* `Papers.arxiv_1602_02142.sum_dilateAddEnergy_le_of_mul_le_sq`: explicit dilate additive energy
  bound parametrized by `dilateAddEnergy A 1`.
* `Papers.arxiv_1602_02142.sum_dilateAddEnergy_le_pure_of_mul_le_sq`: pure-cardinality explicit
  dilate additive energy bound.
* `Papers.arxiv_1602_02142.sum_shiftMulEnergy_le_of_mul_le_sq`: explicit shifted multiplicative
  energy bound parametrized by `mulEnergySelf A`.
* `Papers.arxiv_1602_02142.sum_shiftMulEnergy_le_pure_of_mul_le_sq`: pure-cardinality explicit
  shifted multiplicative energy bound.
* `Papers.arxiv_1602_02142.sum_dilateAddEnergy_thmC_zmod_five_witness`,
  `Papers.arxiv_1602_02142.sum_shiftMulEnergy_thmC_zmod_five_witness`:
  concrete non-vacuity witnesses on `ZMod 5` with `C₀ = 1`, `A = {0, 1, 2}`, and `X = {1, 2}`.

## Source correspondence

`Prod_Diff_Arxiv.tex` (`arXiv:1602.02142v1 (2016-02-05)`):
* Section 1, Theorem 2 (lines 148–153), and Section 4, proof of Theorem 2 (lines 297–312):
  `sum_dilateAddEnergy_le_of_mul_le_sq`, `sum_dilateAddEnergy_le_pure_of_mul_le_sq`.
* Section 4, Theorem 5 (lines 319–324): `sum_shiftMulEnergy_le_of_mul_le_sq`,
  `sum_shiftMulEnergy_le_pure_of_mul_le_sq`.

## Formalization notes

See `QuadraticIncidence.lean` and `README.md ## Formalization Notes` regarding Section 4, line 318
(`E_×(A) ≤ |A|^3` when `0 ∈ A`); Theorem 5 holds unconditionally as stated by restricting the
Cauchy–Schwarz step in `sum_shiftMulEnergy_le_of_mul_le_sq` and
`sum_shiftMulEnergy_le_pure_of_mul_le_sq` to `A.erase 0` and bounding the zero-product solutions
separately.
-/

@[expose] public section

namespace Papers.arxiv_1602_02142

open Finset
open scoped Combinatorics.Additive BigOperators

/-! ### Private combinatorial and real-exponent helpers -/

private lemma sum_card_filter_mul_card_filter {α β γ : Type*} [DecidableEq γ]
    (U : Finset γ) (S : Finset α) (T : Finset β) (φ : α → γ) (ψ : β → γ)
    (hφ : ∀ a ∈ S, φ a ∈ U) :
    ∑ t ∈ U, #{a ∈ S | φ a = t} * #{b ∈ T | ψ b = t} =
      #{q ∈ S ×ˢ T | φ q.1 = ψ q.2} := by
  classical
  have hdisj : (U : Set γ).PairwiseDisjoint
      fun t ↦ {a ∈ S | φ a = t} ×ˢ {b ∈ T | ψ b = t} := by
    intro t₁ _ t₂ _ hne
    simp only [Function.onFun, disjoint_left, mem_product, mem_filter]
    rintro ⟨a, b⟩ ⟨⟨_, ha⟩, _⟩ ⟨⟨_, ha'⟩, _⟩
    exact hne (ha.symm.trans ha')
  have hbi : U.biUnion (fun t ↦ {a ∈ S | φ a = t} ×ˢ {b ∈ T | ψ b = t}) =
      {q ∈ S ×ˢ T | φ q.1 = ψ q.2} := by
    ext ⟨a, b⟩
    simp only [mem_biUnion, mem_product, mem_filter]
    exact ⟨fun ⟨t, _, ⟨ha, hfa⟩, ⟨hb, hfb⟩⟩ ↦ ⟨⟨ha, hb⟩, hfa.trans hfb.symm⟩,
      fun ⟨⟨ha, hb⟩, heq⟩ ↦ ⟨φ a, hφ a ha, ⟨ha, rfl⟩, ⟨hb, heq.symm⟩⟩⟩
  rw [← hbi, card_biUnion hdisj]
  exact sum_congr rfl fun t _ ↦ (card_product _ _).symm

private lemma card_filter_prod_prop {α β : Type*}
    (X : Finset α) (S : Finset β) (P : α → β → Prop) [∀ x, DecidablePred (P x)] :
    #{v ∈ X ×ˢ S | P v.1 v.2} = ∑ x ∈ X, #{u ∈ S | P x u} := by
  classical
  have hdisj : (X : Set α).PairwiseDisjoint fun x ↦ {x} ×ˢ {u ∈ S | P x u} := by
    intro x₁ _ x₂ _ hne
    simp only [Function.onFun, disjoint_left, mem_product, mem_singleton]
    rintro ⟨a, b⟩ ⟨rfl, _⟩ ⟨rfl, _⟩
    exact hne rfl
  have hbi : X.biUnion (fun x ↦ {x} ×ˢ {u ∈ S | P x u}) =
      {v ∈ X ×ˢ S | P v.1 v.2} := by
    ext ⟨x, u⟩
    simp only [mem_biUnion, mem_product, mem_singleton, mem_filter]
    constructor
    · rintro ⟨y, hy, hxy, hu, hP⟩
      rw [hxy]
      exact ⟨⟨hxy ▸ hy, hu⟩, hP⟩
    · rintro ⟨⟨hx, hu⟩, hP⟩
      exact ⟨x, hx, rfl, hu, hP⟩
  rw [← hbi, card_biUnion hdisj]
  exact sum_congr rfl fun x _ ↦ by rw [card_product, card_singleton, one_mul]

private lemma natCast_rpow_le_of_le (n : ℕ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    (n : ℝ) ^ r ≤ (n : ℝ) ^ s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs : 0 < s := hr.trans_le hrs
    simp [hr.ne', hs.ne']
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hrs

private lemma sqrt_quad_bound_le {S E C₁ : ℝ} {m n : ℕ} (hE : 0 ≤ E) (hC₁ : 0 ≤ C₁)
    (h : S ^ 2 ≤ E * (C₁ * ((m : ℝ) ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) +
      (m : ℝ) ^ 2 * (n : ℝ) * ((m : ℝ) + (n : ℝ))))) :
    S ≤ Real.sqrt (2 * C₁) * (E ^ (1 / 2 : ℝ) *
      ((m : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) + (m : ℝ) * (n : ℝ))) := by
  let a : ℝ := m
  let x : ℝ := n
  have ha : 0 ≤ a := Nat.cast_nonneg m
  have hx : 0 ≤ x := Nat.cast_nonneg n
  have hx_le : x ≤ x ^ (3 / 2 : ℝ) :=
    (Real.rpow_one x).symm.trans_le (natCast_rpow_le_of_le n one_pos (by norm_num))
  have ha_sq : (a ^ (3 / 2 : ℝ)) ^ 2 = a ^ 3 := by
    calc
      (a ^ (3 / 2 : ℝ)) ^ 2 = (a ^ (3 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = a ^ ((3 / 2 : ℝ) * 2) := (Real.rpow_mul ha _ _).symm
      _ = a ^ (3 : ℝ) := by norm_num
      _ = a ^ 3 := Real.rpow_natCast _ 3
  have hx_sq : (x ^ (3 / 4 : ℝ)) ^ 2 = x ^ (3 / 2 : ℝ) := by
    calc
      (x ^ (3 / 4 : ℝ)) ^ 2 = (x ^ (3 / 4 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = x ^ ((3 / 4 : ℝ) * 2) := (Real.rpow_mul hx _ _).symm
      _ = x ^ (3 / 2 : ℝ) := by norm_num
  have hE_sq : (E ^ (1 / 2 : ℝ)) ^ 2 = E := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hE]
  have hC_sq : (Real.sqrt (2 * C₁)) ^ 2 = 2 * C₁ := Real.sq_sqrt (by positivity)
  let B : ℝ := a ^ (3 / 2 : ℝ) * x ^ (3 / 4 : ℝ) + a * x
  have hB_sq : a ^ 3 * x ^ (3 / 2 : ℝ) + a ^ 2 * x * (a + x) ≤ 2 * B ^ 2 := by
    have h1 : a ^ 3 * x ^ (3 / 2 : ℝ) + a ^ 2 * x * (a + x) ≤
        2 * (a ^ 3 * x ^ (3 / 2 : ℝ)) + a ^ 2 * x ^ 2 := by
      have hmul : a ^ 3 * x ≤ a ^ 3 * x ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hx_le (by positivity)
      linarith
    have h2 : 2 * (a ^ 3 * x ^ (3 / 2 : ℝ)) + a ^ 2 * x ^ 2 =
        2 * (a ^ (3 / 2 : ℝ) * x ^ (3 / 4 : ℝ)) ^ 2 + (a * x) ^ 2 := by
      rw [mul_pow, ha_sq, hx_sq]; ring
    have hcross : 0 ≤ a ^ (3 / 2 : ℝ) * x ^ (3 / 4 : ℝ) * (a * x) := by positivity
    have h3 : 2 * (a ^ (3 / 2 : ℝ) * x ^ (3 / 4 : ℝ)) ^ 2 + (a * x) ^ 2 ≤ 2 * B ^ 2 := by
      dsimp only [B]; nlinarith
    exact h1.trans (h2.trans_le h3)
  have hsq : S ^ 2 ≤ (Real.sqrt (2 * C₁) * (E ^ (1 / 2 : ℝ) * B)) ^ 2 := by
    calc
      S ^ 2 ≤ E * (C₁ * (a ^ 3 * x ^ (3 / 2 : ℝ) + a ^ 2 * x * (a + x))) := h
      _ ≤ E * (C₁ * (2 * B ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_sq hC₁) hE
      _ = (2 * C₁) * E * B ^ 2 := by ring
      _ = (Real.sqrt (2 * C₁)) ^ 2 * (E ^ (1 / 2 : ℝ)) ^ 2 * B ^ 2 := by rw [hC_sq, hE_sq]
      _ = (Real.sqrt (2 * C₁) * (E ^ (1 / 2 : ℝ) * B)) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-! ### Explicit Theorem C for dilate additive energies -/

section DilateAddEnergyTheoremC

private lemma sq_sum_dilateAddEnergy_le {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (A X : Finset F) :
    (∑ x ∈ X, dilateAddEnergy A x) ^ 2 ≤ dilateAddEnergy A 1 * dilateDiffQuadCount A X := by
  have instF : Fintype F := Fintype.ofFinite F
  let f : F → ℕ := fun t ↦ #{u ∈ A ×ˢ A | u.1 - u.2 = t}
  let g : F → ℕ := fun t ↦ #{v ∈ X ×ˢ A ×ˢ A | v.1 * (v.2.1 - v.2.2) = t}
  have hfg : ∑ t : F, f t * g t = ∑ x ∈ X, dilateAddEnergy A x := by
    have hg : ∀ t : F, g t = ∑ x ∈ X, #{u ∈ A ×ˢ A | x * (u.1 - u.2) = t} :=
      fun t ↦ card_filter_prod_prop X (A ×ˢ A) (fun x u ↦ x * (u.1 - u.2) = t)
    calc
      ∑ t : F, f t * g t
          = ∑ t : F, f t * ∑ x ∈ X, #{u ∈ A ×ˢ A | x * (u.1 - u.2) = t} := by
              refine sum_congr rfl fun t _ ↦ by rw [hg t]
      _ = ∑ t : F, ∑ x ∈ X, f t * #{u ∈ A ×ˢ A | x * (u.1 - u.2) = t} := by
            refine sum_congr rfl fun t _ ↦ mul_sum _ _ _
      _ = ∑ x ∈ X, ∑ t : F, #{u ∈ A ×ˢ A | u.1 - u.2 = t} *
            #{u ∈ A ×ˢ A | x * (u.1 - u.2) = t} := sum_comm
      _ = ∑ x ∈ X, #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | q.1.1 - q.1.2 = x * (q.2.1 - q.2.2)} := by
            refine sum_congr rfl fun x _ ↦ ?_
            exact sum_card_filter_mul_card_filter univ (A ×ˢ A) (A ×ˢ A)
              (fun u ↦ u.1 - u.2) (fun u ↦ x * (u.1 - u.2)) fun _ _ ↦ mem_univ _
      _ = ∑ x ∈ X, dilateAddEnergy A x := by
            refine sum_congr rfl fun x _ ↦ (dilateAddEnergy_def A x).symm
  have hf2 : ∑ t : F, f t ^ 2 = dilateAddEnergy A 1 := by
    calc
      ∑ t : F, f t ^ 2 = ∑ t : F, f t * f t := sum_congr rfl fun t _ ↦ sq (f t)
      _ = #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | q.1.1 - q.1.2 = q.2.1 - q.2.2} :=
            sum_card_filter_mul_card_filter univ (A ×ˢ A) (A ×ˢ A)
              (fun u ↦ u.1 - u.2) (fun u ↦ u.1 - u.2) fun _ _ ↦ mem_univ _
      _ = #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | q.1.1 - q.1.2 = 1 * (q.2.1 - q.2.2)} := by
            simp only [one_mul]
      _ = dilateAddEnergy A 1 := (dilateAddEnergy_def A 1).symm
  have hg2 : ∑ t : F, g t ^ 2 = dilateDiffQuadCount A X := by
    calc
      ∑ t : F, g t ^ 2 = ∑ t : F, g t * g t := sum_congr rfl fun t _ ↦ sq (g t)
      _ = #{q ∈ (X ×ˢ A ×ˢ A) ×ˢ (X ×ˢ A ×ˢ A) |
            q.1.1 * (q.1.2.1 - q.1.2.2) = q.2.1 * (q.2.2.1 - q.2.2.2)} :=
            sum_card_filter_mul_card_filter univ (X ×ˢ A ×ˢ A) (X ×ˢ A ×ˢ A)
              (fun v ↦ v.1 * (v.2.1 - v.2.2)) (fun v ↦ v.1 * (v.2.1 - v.2.2)) fun _ _ ↦ mem_univ _
      _ = dilateDiffQuadCount A X := (dilateDiffQuadCount_def A X).symm
  rw [← hfg, ← hf2, ← hg2]
  exact sum_mul_sq_le_sq_mul_sq univ f g

/-- Explicit Bourgain Theorem C (Rudnev) for dilate additive energies over `ZMod p`, parametrized
by the additive energy `dilateAddEnergy A 1`: for every `0 ≤ C₀`, there exists `C > 0` such that
for every prime `p` and subsets `A, X : Finset (ZMod p)` with `0 ∉ X` and
`(#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2`, `∑ x ∈ X, dilateAddEnergy A x` is at most
`C * (dilateAddEnergy A 1 ^ (1 / 2) * (#A ^ (3 / 2) * #X ^ (3 / 4) + #A * #X))`. -/
theorem sum_dilateAddEnergy_le_of_mul_le_sq {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A X : Finset (ZMod p)),
        (0 : ZMod p) ∉ X →
        (#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (∑ x ∈ X, (dilateAddEnergy A x : ℝ)) ≤
            C * ((dilateAddEnergy A 1 : ℝ) ^ (1 / 2 : ℝ) *
              ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#A : ℝ) * (#X : ℝ))) := by
  obtain ⟨C₁, hC₁, hquad⟩ := exists_const_dilateDiffQuadCount_le_zmod hC₀
  refine ⟨Real.sqrt (2 * C₁), Real.sqrt_pos.mpr (by positivity), fun p _ A X hX0 hcard ↦ ?_⟩
  have hnat : (∑ x ∈ X, dilateAddEnergy A x) ^ 2 ≤
      dilateAddEnergy A 1 * dilateDiffQuadCount A X := sq_sum_dilateAddEnergy_le A X
  have hreal : (∑ x ∈ X, (dilateAddEnergy A x : ℝ)) ^ 2 ≤
      (dilateAddEnergy A 1 : ℝ) * (dilateDiffQuadCount A X : ℝ) := by
    exact_mod_cast hnat
  have hq : (dilateDiffQuadCount A X : ℝ) ≤
      C₁ * ((#A : ℝ) ^ 3 * (#X : ℝ) ^ (3 / 2 : ℝ) +
        (#A : ℝ) ^ 2 * (#X : ℝ) * ((#A : ℝ) + (#X : ℝ))) := hquad p A X hX0 hcard
  exact sqrt_quad_bound_le (Nat.cast_nonneg _) hC₁.le
    (hreal.trans (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)))

/-- Pure-cardinality form of the explicit Bourgain Theorem C (Rudnev) for dilate additive energies
over `ZMod p`: for every `0 ≤ C₀`, there exists `C > 0` such that for every prime `p` and subsets
`A, X : Finset (ZMod p)` with `0 ∉ X` and `(#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2`,
`∑ x ∈ X, dilateAddEnergy A x ≤ C * (#A ^ 3 * #X ^ (3 / 4) + #A ^ (5 / 2) * #X)`. -/
theorem sum_dilateAddEnergy_le_pure_of_mul_le_sq {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A X : Finset (ZMod p)),
        (0 : ZMod p) ∉ X →
        (#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (∑ x ∈ X, (dilateAddEnergy A x : ℝ)) ≤
            C * ((#A : ℝ) ^ (3 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) +
              (#A : ℝ) ^ (5 / 2 : ℝ) * (#X : ℝ)) := by
  obtain ⟨C, hC, hmain⟩ := sum_dilateAddEnergy_le_of_mul_le_sq hC₀
  refine ⟨C, hC, fun p _ A X hX0 hcard ↦ ?_⟩
  have ha : 0 ≤ (#A : ℝ) := Nat.cast_nonneg _
  have hE1 : (dilateAddEnergy A 1 : ℝ) ≤ (#A : ℝ) ^ 3 := by
    exact_mod_cast dilateAddEnergy_le_card_cube A (one_ne_zero : (1 : ZMod p) ≠ 0)
  have hE_rpow : (dilateAddEnergy A 1 : ℝ) ^ (1 / 2 : ℝ) ≤ (#A : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      (dilateAddEnergy A 1 : ℝ) ^ (1 / 2 : ℝ)
          ≤ ((#A : ℝ) ^ 3) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hE1 (by norm_num)
      _ = (#A : ℝ) ^ (((3 : ℕ) : ℝ) * (1 / 2 : ℝ)) :=
          (Real.rpow_natCast_mul ha 3 (1 / 2)).symm
      _ = (#A : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  have hpow3 : (#A : ℝ) ^ (3 / 2 : ℝ) * (#A : ℝ) ^ (3 / 2 : ℝ) = (#A : ℝ) ^ (3 : ℝ) := by
    rw [← Real.rpow_add' ha (by norm_num)]; norm_num
  have hpow52 : (#A : ℝ) ^ (3 / 2 : ℝ) * (#A : ℝ) = (#A : ℝ) ^ (5 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (#A : ℝ)]
    rw [← Real.rpow_add' ha (by norm_num)]; norm_num
  calc
    (∑ x ∈ X, (dilateAddEnergy A x : ℝ))
        ≤ C * ((dilateAddEnergy A 1 : ℝ) ^ (1 / 2 : ℝ) *
            ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#A : ℝ) * (#X : ℝ))) :=
          hmain p A X hX0 hcard
    _ ≤ C * ((#A : ℝ) ^ (3 / 2 : ℝ) *
          ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#A : ℝ) * (#X : ℝ))) := by
          gcongr
    _ = C * ((#A : ℝ) ^ (3 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#A : ℝ) ^ (5 / 2 : ℝ) * (#X : ℝ)) := by
          rw [mul_add, ← mul_assoc, hpow3, ← mul_assoc, hpow52]

end DilateAddEnergyTheoremC

/-! ### Explicit Theorem C for shifted multiplicative energies -/

section ShiftMulEnergyTheoremC

private lemma shiftMulEnergy_le_four_sq_add_nonzero {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (x : F) :
    shiftMulEnergy A x ≤ 4 * #A ^ 2 +
      #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
        q.1.1 * (q.1.2 + x) = q.2.1 * (q.2.2 + x) ∧ q.1.1 * (q.1.2 + x) ≠ 0} := by
  rw [shiftMulEnergy_def]
  let S := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let E := {q ∈ S | q.1.1 * (q.1.2 + x) = q.2.1 * (q.2.2 + x)}
  have hsplit := card_filter_add_card_filter_not
    (s := E) (p := fun q ↦ q.1.1 * (q.1.2 + x) = 0)
  have hnz_eq : {q ∈ E | ¬q.1.1 * (q.1.2 + x) = 0} =
      {q ∈ S | q.1.1 * (q.1.2 + x) = q.2.1 * (q.2.2 + x) ∧ q.1.1 * (q.1.2 + x) ≠ 0} := by
    ext q; simp only [E, mem_filter, ne_eq]; tauto
  let Z : Finset (F × F) := ({0} ×ˢ A) ∪ (A ×ˢ {-x})
  have hZ_sub : {q ∈ E | q.1.1 * (q.1.2 + x) = 0} ⊆ Z ×ˢ Z := by
    rintro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ hq
    simp only [E, S, mem_filter, mem_product] at hq
    rcases hq with ⟨⟨⟨⟨ha₁, ha₂⟩, ⟨ha₃, ha₄⟩⟩, heq⟩, h0⟩
    have h1 : a₁ = 0 ∨ a₂ = -x := by
      rcases mul_eq_zero.mp h0 with rfl | hadd
      · exact Or.inl rfl
      · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)
    have h0' : a₃ * (a₄ + x) = 0 := heq.symm.trans h0
    have h2 : a₃ = 0 ∨ a₄ = -x := by
      rcases mul_eq_zero.mp h0' with rfl | hadd
      · exact Or.inl rfl
      · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)
    refine mem_product.mpr ⟨?_, ?_⟩
    · rcases h1 with rfl | rfl
      · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self 0, ha₂⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨ha₁, mem_singleton_self (-x)⟩)
    · rcases h2 with rfl | rfl
      · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self 0, ha₄⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨ha₃, mem_singleton_self (-x)⟩)
  have hZ_card : #Z ≤ 2 * #A := by
    calc
      #Z ≤ #({0} ×ˢ A) + #(A ×ˢ {-x}) := card_union_le _ _
      _ = #A + #A := by
            rw [card_product, card_singleton, one_mul, card_product, card_singleton, mul_one]
      _ = 2 * #A := by ring
  have hzero_le : #{q ∈ E | q.1.1 * (q.1.2 + x) = 0} ≤ 4 * #A ^ 2 := by
    calc
      #{q ∈ E | q.1.1 * (q.1.2 + x) = 0} ≤ #(Z ×ˢ Z) := card_le_card hZ_sub
      _ = #Z * #Z := card_product _ _
      _ ≤ (2 * #A) * (2 * #A) := Nat.mul_le_mul hZ_card hZ_card
      _ = 4 * #A ^ 2 := by ring
  rw [← hsplit, hnz_eq]
  exact Nat.add_le_add_right hzero_le _

private lemma sq_sum_shiftMulNonzero_le {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (A X : Finset F) :
    (∑ x ∈ X, #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
      q.1.1 * (q.1.2 + x) = q.2.1 * (q.2.2 + x) ∧ q.1.1 * (q.1.2 + x) ≠ 0}) ^ 2 ≤
      Eₘ[A.erase 0] * shiftRatioQuadCount A X := by
  have instF : Fintype F := Fintype.ofFinite F
  let A₀ : Finset F := A.erase 0
  let Snz : Finset (F × F × F) :=
    (X ×ˢ A ×ˢ A).filter fun v ↦ v.2.1 + v.1 ≠ 0 ∧ v.2.2 + v.1 ≠ 0
  let U : Finset F := (univ : Finset F).erase 0
  let f : F → ℕ := fun t ↦ #{r ∈ A₀ ×ˢ A₀ | r.1 / r.2 = t}
  let g : F → ℕ := fun t ↦ #{v ∈ Snz | (v.2.2 + v.1) / (v.2.1 + v.1) = t}
  have hf_mem : ∀ r ∈ A₀ ×ˢ A₀, r.1 / r.2 ∈ U := by
    intro r hr
    rcases mem_product.mp hr with ⟨hr1, hr2⟩
    exact mem_erase.mpr ⟨div_ne_zero (mem_erase.mp hr1).1 (mem_erase.mp hr2).1, mem_univ _⟩
  have hg_mem : ∀ v ∈ Snz, (v.2.2 + v.1) / (v.2.1 + v.1) ∈ U := by
    intro v hv
    rcases (mem_filter.mp hv).2 with ⟨hv1, hv2⟩
    exact mem_erase.mpr ⟨div_ne_zero hv2 hv1, mem_univ _⟩
  have hfg : ∑ t ∈ U, f t * g t =
      ∑ x ∈ X, #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
        q.1.1 * (q.1.2 + x) = q.2.1 * (q.2.2 + x) ∧ q.1.1 * (q.1.2 + x) ≠ 0} := by
    have hg : ∀ t : F, g t =
        ∑ x ∈ X, #{p ∈ (A ×ˢ A).filter (fun p ↦ p.1 + x ≠ 0 ∧ p.2 + x ≠ 0) |
          (p.2 + x) / (p.1 + x) = t} := by
      intro t
      have h1 : g t = #{v ∈ X ×ˢ A ×ˢ A |
          v.2.1 + v.1 ≠ 0 ∧ v.2.2 + v.1 ≠ 0 ∧ (v.2.2 + v.1) / (v.2.1 + v.1) = t} := by
        dsimp only [g, Snz]
        rw [filter_filter]
        congr 1; ext v; simp only [mem_filter, and_assoc]
      rw [h1, card_filter_prod_prop X (A ×ˢ A)
        (fun x p ↦ p.1 + x ≠ 0 ∧ p.2 + x ≠ 0 ∧ (p.2 + x) / (p.1 + x) = t)]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [filter_filter]
      congr 1; ext p; simp only [mem_filter, and_assoc]
    calc
      ∑ t ∈ U, f t * g t
          = ∑ t ∈ U, f t * ∑ x ∈ X, #{p ∈ (A ×ˢ A).filter (fun p ↦ p.1 + x ≠ 0 ∧ p.2 + x ≠ 0) |
              (p.2 + x) / (p.1 + x) = t} := sum_congr rfl fun t _ ↦ by rw [hg t]
      _ = ∑ t ∈ U, ∑ x ∈ X, f t * #{p ∈ (A ×ˢ A).filter (fun p ↦ p.1 + x ≠ 0 ∧ p.2 + x ≠ 0) |
            (p.2 + x) / (p.1 + x) = t} := sum_congr rfl fun t _ ↦ mul_sum _ _ _
      _ = ∑ x ∈ X, ∑ t ∈ U, f t * #{p ∈ (A ×ˢ A).filter (fun p ↦ p.1 + x ≠ 0 ∧ p.2 + x ≠ 0) |
            (p.2 + x) / (p.1 + x) = t} := sum_comm
      _ = ∑ x ∈ X, #{q ∈ (A₀ ×ˢ A₀) ×ˢ ((A ×ˢ A).filter fun p ↦ p.1 + x ≠ 0 ∧ p.2 + x ≠ 0) |
            q.1.1 / q.1.2 = (q.2.2 + x) / (q.2.1 + x)} := by
            refine sum_congr rfl fun x _ ↦ ?_
            exact sum_card_filter_mul_card_filter U (A₀ ×ˢ A₀)
              ((A ×ˢ A).filter fun p ↦ p.1 + x ≠ 0 ∧ p.2 + x ≠ 0)
              (fun r ↦ r.1 / r.2) (fun p ↦ (p.2 + x) / (p.1 + x)) hf_mem
      _ = ∑ x ∈ X, #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
            q.1.1 * (q.1.2 + x) = q.2.1 * (q.2.2 + x) ∧ q.1.1 * (q.1.2 + x) ≠ 0} := by
            refine sum_congr rfl fun x _ ↦ ?_
            symm
            refine card_bij (fun q _ ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_ ?_
            · rintro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ hq
              simp only [A₀, mem_filter, mem_product, mem_erase] at hq ⊢
              rcases hq with ⟨⟨⟨ha₁, ha₂⟩, ⟨ha₃, ha₄⟩⟩, heq, hnz⟩
              have ha₁_ne : a₁ ≠ 0 := left_ne_zero_of_mul hnz
              have ha₂_ne : a₂ + x ≠ 0 := right_ne_zero_of_mul hnz
              have hnz' : a₃ * (a₄ + x) ≠ 0 := heq ▸ hnz
              have ha₃_ne : a₃ ≠ 0 := left_ne_zero_of_mul hnz'
              have ha₄_ne : a₄ + x ≠ 0 := right_ne_zero_of_mul hnz'
              refine ⟨⟨⟨⟨ha₁_ne, ha₁⟩, ⟨ha₃_ne, ha₃⟩⟩, ⟨⟨ha₂, ha₄⟩, ha₂_ne, ha₄_ne⟩⟩, ?_⟩
              exact (div_eq_div_iff ha₃_ne ha₂_ne).mpr (by simpa [mul_comm] using heq)
            · rintro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ _ ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩ _ h
              simp only [Prod.mk.injEq] at h
              rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
            · rintro ⟨⟨a₁, a₃⟩, ⟨a₂, a₄⟩⟩ hr
              simp only [A₀, mem_filter, mem_product, mem_erase] at hr
              rcases hr with ⟨⟨⟨⟨ha₁_ne, ha₁⟩, ⟨ha₃_ne, ha₃⟩⟩, ⟨⟨ha₂, ha₄⟩, ha₂_ne, ha₄_ne⟩⟩, hdiv⟩
              have heq : a₁ * (a₂ + x) = a₃ * (a₄ + x) :=
                ((div_eq_div_iff ha₃_ne ha₂_ne).mp hdiv).trans (mul_comm _ _)
              exact ⟨((a₁, a₂), (a₃, a₄)), mem_filter.mpr ⟨mem_product.mpr
                ⟨mem_product.mpr ⟨ha₁, ha₂⟩, mem_product.mpr ⟨ha₃, ha₄⟩⟩,
                heq, mul_ne_zero ha₁_ne ha₂_ne⟩, rfl⟩
  have hf2 : ∑ t ∈ U, f t ^ 2 = Eₘ[A₀] := by
    calc
      ∑ t ∈ U, f t ^ 2 = ∑ t ∈ U, f t * f t := sum_congr rfl fun t _ ↦ sq (f t)
      _ = #{q ∈ (A₀ ×ˢ A₀) ×ˢ (A₀ ×ˢ A₀) | q.1.1 / q.1.2 = q.2.1 / q.2.2} :=
            sum_card_filter_mul_card_filter U (A₀ ×ˢ A₀) (A₀ ×ˢ A₀)
              (fun r ↦ r.1 / r.2) (fun r ↦ r.1 / r.2) hf_mem
      _ = #{q ∈ (A₀ ×ˢ A₀) ×ˢ (A₀ ×ˢ A₀) | q.1.1 * q.1.2 = q.2.1 * q.2.2} := by
            refine card_bij (fun q _ ↦ ((q.1.1, q.2.2), (q.2.1, q.1.2))) ?_ ?_ ?_
            · rintro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ hq
              simp only [A₀, mem_filter, mem_product, mem_erase] at hq ⊢
              rcases hq with ⟨⟨⟨⟨ha₁_ne, ha₁⟩, ⟨ha₂_ne, ha₂⟩⟩,
                ⟨⟨ha₃_ne, ha₃⟩, ⟨ha₄_ne, ha₄⟩⟩⟩, hdiv⟩
              exact ⟨⟨⟨⟨ha₁_ne, ha₁⟩, ⟨ha₄_ne, ha₄⟩⟩, ⟨⟨ha₃_ne, ha₃⟩, ⟨ha₂_ne, ha₂⟩⟩⟩,
                (div_eq_div_iff ha₂_ne ha₄_ne).mp hdiv⟩
            · rintro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩⟩ _ ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩ _ h
              simp only [Prod.mk.injEq] at h
              rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
            · rintro ⟨⟨a₁, a₄⟩, ⟨a₃, a₂⟩⟩ hq
              simp only [A₀, mem_filter, mem_product, mem_erase] at hq
              rcases hq with ⟨⟨⟨⟨ha₁_ne, ha₁⟩, ⟨ha₄_ne, ha₄⟩⟩,
                ⟨⟨ha₃_ne, ha₃⟩, ⟨ha₂_ne, ha₂⟩⟩⟩, heq⟩
              exact ⟨((a₁, a₂), (a₃, a₄)), mem_filter.mpr ⟨mem_product.mpr
                ⟨mem_product.mpr ⟨mem_erase.mpr ⟨ha₁_ne, ha₁⟩, mem_erase.mpr ⟨ha₂_ne, ha₂⟩⟩,
                 mem_product.mpr ⟨mem_erase.mpr ⟨ha₃_ne, ha₃⟩, mem_erase.mpr ⟨ha₄_ne, ha₄⟩⟩⟩,
                (div_eq_div_iff ha₂_ne ha₄_ne).mpr heq⟩, rfl⟩
      _ = Eₘ[A₀] := (mulEnergy_eq_card_filter A₀ A₀).symm
  have hg2 : ∑ t ∈ U, g t ^ 2 ≤ shiftRatioQuadCount A X := by
    calc
      ∑ t ∈ U, g t ^ 2 = ∑ t ∈ U, g t * g t := sum_congr rfl fun t _ ↦ sq (g t)
      _ = #{q ∈ Snz ×ˢ Snz |
            (q.1.2.2 + q.1.1) / (q.1.2.1 + q.1.1) = (q.2.2.2 + q.2.1) / (q.2.2.1 + q.2.1)} :=
            sum_card_filter_mul_card_filter U Snz Snz
              (fun v ↦ (v.2.2 + v.1) / (v.2.1 + v.1))
              (fun v ↦ (v.2.2 + v.1) / (v.2.1 + v.1)) hg_mem
      _ ≤ #{q ∈ (X ×ˢ A ×ˢ A) ×ˢ (X ×ˢ A ×ˢ A) |
            q.1.2.1 + q.1.1 ≠ 0 ∧ q.2.2.1 + q.2.1 ≠ 0 ∧
              (q.1.2.2 + q.1.1) * (q.2.2.1 + q.2.1) = (q.1.2.1 + q.1.1) * (q.2.2.2 + q.2.1)} := by
            refine card_le_card fun q hq ↦ ?_
            simp only [Snz, mem_filter, mem_product] at hq ⊢
            rcases hq with ⟨⟨⟨hq1m, hq1n, _⟩, ⟨hq2m, hq2n, _⟩⟩, hdiv⟩
            have hmul := (div_eq_div_iff hq1n hq2n).mp hdiv
            exact ⟨⟨hq1m, hq2m⟩, hq1n, hq2n, hmul.trans (mul_comm _ _)⟩
      _ = shiftRatioQuadCount A X := (shiftRatioQuadCount_def A X).symm
  calc
    (∑ x ∈ X, #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
        q.1.1 * (q.1.2 + x) = q.2.1 * (q.2.2 + x) ∧ q.1.1 * (q.1.2 + x) ≠ 0}) ^ 2
        = (∑ t ∈ U, f t * g t) ^ 2 := by rw [hfg]
    _ ≤ (∑ t ∈ U, f t ^ 2) * (∑ t ∈ U, g t ^ 2) := sum_mul_sq_le_sq_mul_sq U f g
    _ ≤ Eₘ[A₀] * shiftRatioQuadCount A X := by rw [hf2]; exact Nat.mul_le_mul_left _ hg2

private lemma sum_shiftMulEnergy_le_split {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A X : Finset (ZMod p)),
        (#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (∑ x ∈ X, (shiftMulEnergy A x : ℝ)) ≤
            C * ((Eₘ[A.erase 0] : ℝ) ^ (1 / 2 : ℝ) *
              ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#A : ℝ) * (#X : ℝ))) +
              4 * (#A : ℝ) ^ 2 * (#X : ℝ) := by
  obtain ⟨C₁, hC₁, hquad⟩ := exists_const_shiftRatioQuadCount_le_zmod hC₀
  refine ⟨Real.sqrt (2 * C₁), Real.sqrt_pos.mpr (by positivity), fun p _ A X hcard ↦ ?_⟩
  let nzCount : ZMod p → ℕ := fun x ↦ #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
    q.1.1 * (q.1.2 + x) = q.2.1 * (q.2.2 + x) ∧ q.1.1 * (q.1.2 + x) ≠ 0}
  have hsum_nat : ∑ x ∈ X, shiftMulEnergy A x ≤ 4 * #A ^ 2 * #X + ∑ x ∈ X, nzCount x := by
    calc
      ∑ x ∈ X, shiftMulEnergy A x
          ≤ ∑ x ∈ X, (4 * #A ^ 2 + nzCount x) :=
            sum_le_sum fun x _ ↦ shiftMulEnergy_le_four_sq_add_nonzero A x
      _ = ∑ _ ∈ X, 4 * #A ^ 2 + ∑ x ∈ X, nzCount x := sum_add_distrib
      _ = 4 * #A ^ 2 * #X + ∑ x ∈ X, nzCount x := by
            rw [sum_const, smul_eq_mul, mul_comm (#X) _]
  have hsum_real : (∑ x ∈ X, (shiftMulEnergy A x : ℝ)) ≤
      (∑ x ∈ X, (nzCount x : ℝ)) + 4 * (#A : ℝ) ^ 2 * (#X : ℝ) := by
    have h1 : (∑ x ∈ X, (shiftMulEnergy A x : ℝ)) ≤
        4 * (#A : ℝ) ^ 2 * (#X : ℝ) + ∑ x ∈ X, (nzCount x : ℝ) := by
      exact_mod_cast hsum_nat
    linarith
  have hnz_sq : (∑ x ∈ X, (nzCount x : ℝ)) ^ 2 ≤
      (Eₘ[A.erase 0] : ℝ) * (shiftRatioQuadCount A X : ℝ) := by
    exact_mod_cast sq_sum_shiftMulNonzero_le A X
  have hq : (shiftRatioQuadCount A X : ℝ) ≤
      C₁ * ((#A : ℝ) ^ 3 * (#X : ℝ) ^ (3 / 2 : ℝ) +
        (#A : ℝ) ^ 2 * (#X : ℝ) * ((#A : ℝ) + (#X : ℝ))) := hquad p A X hcard
  have hnz_bound := sqrt_quad_bound_le (Nat.cast_nonneg _) hC₁.le
    (hnz_sq.trans (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)))
  linarith

/-- Explicit Bourgain Theorem C (Murphy) for shifted multiplicative energies over `ZMod p`,
parametrized by the self multiplicative energy `mulEnergySelf A`: for every `0 ≤ C₀`, there exists
`C > 0` such that for every prime `p` and subsets `A, X : Finset (ZMod p)` with
`(#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2`, `∑ x ∈ X, shiftMulEnergy A x` is at most
`C * ((mulEnergySelf A : ℝ) ^ (1 / 2) * ((#A : ℝ) ^ (3 / 2) * (#X : ℝ) ^ (3 / 4) + #X * #A))`. -/
theorem sum_shiftMulEnergy_le_of_mul_le_sq {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A X : Finset (ZMod p)),
        (#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (∑ x ∈ X, (shiftMulEnergy A x : ℝ)) ≤
            C * ((mulEnergySelf A : ℝ) ^ (1 / 2 : ℝ) *
              ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#X : ℝ) * (#A : ℝ))) := by
  obtain ⟨C, hC, hsplit⟩ := sum_shiftMulEnergy_le_split hC₀
  refine ⟨C + 4, by positivity, fun p _ A X hcard ↦ ?_⟩
  have hE_le : (Eₘ[A.erase 0] : ℝ) ≤ (mulEnergySelf A : ℝ) := by
    have hnat : Eₘ[A.erase 0] ≤ mulEnergySelf A := by
      rw [mulEnergySelf_eq_mulEnergy]
      exact mulEnergy_mono (erase_subset 0 A) (erase_subset 0 A)
    exact_mod_cast hnat
  have hE_rpow : (Eₘ[A.erase 0] : ℝ) ^ (1 / 2 : ℝ) ≤ (mulEnergySelf A : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hE_le (by norm_num)
  have ha_le : (#A : ℝ) ≤ (mulEnergySelf A : ℝ) ^ (1 / 2 : ℝ) := by
    have hnat : (#A : ℝ) ^ 2 ≤ (mulEnergySelf A : ℝ) := by
      exact_mod_cast card_sq_le_mulEnergySelf A
    calc
      (#A : ℝ) = Real.sqrt ((#A : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ = ((#A : ℝ) ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ (mulEnergySelf A : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg _) hnat (by norm_num)
  have hdeg : 4 * (#A : ℝ) ^ 2 * (#X : ℝ) ≤
      4 * ((mulEnergySelf A : ℝ) ^ (1 / 2 : ℝ) *
        ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#X : ℝ) * (#A : ℝ))) := by
    have h1 : 4 * (#A : ℝ) ^ 2 * (#X : ℝ) = 4 * ((#A : ℝ) * ((#X : ℝ) * (#A : ℝ))) := by ring
    have h2 : (#A : ℝ) * ((#X : ℝ) * (#A : ℝ)) ≤
        (mulEnergySelf A : ℝ) ^ (1 / 2 : ℝ) * ((#X : ℝ) * (#A : ℝ)) := by
      gcongr
    have h3 : (mulEnergySelf A : ℝ) ^ (1 / 2 : ℝ) * ((#X : ℝ) * (#A : ℝ)) ≤
        (mulEnergySelf A : ℝ) ^ (1 / 2 : ℝ) *
          ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#X : ℝ) * (#A : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [show (0 : ℝ) ≤ (#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) by positivity]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num)
  have hmain : C * ((Eₘ[A.erase 0] : ℝ) ^ (1 / 2 : ℝ) *
        ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#A : ℝ) * (#X : ℝ))) ≤
      C * ((mulEnergySelf A : ℝ) ^ (1 / 2 : ℝ) *
        ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#X : ℝ) * (#A : ℝ))) := by
    rw [mul_comm (#A : ℝ) (#X : ℝ)]
    gcongr
  calc
    (∑ x ∈ X, (shiftMulEnergy A x : ℝ))
        ≤ C * ((Eₘ[A.erase 0] : ℝ) ^ (1 / 2 : ℝ) *
            ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#A : ℝ) * (#X : ℝ))) +
            4 * (#A : ℝ) ^ 2 * (#X : ℝ) := hsplit p A X hcard
    _ ≤ C * ((mulEnergySelf A : ℝ) ^ (1 / 2 : ℝ) *
          ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#X : ℝ) * (#A : ℝ))) +
          4 * ((mulEnergySelf A : ℝ) ^ (1 / 2 : ℝ) *
          ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#X : ℝ) * (#A : ℝ))) :=
        add_le_add hmain hdeg
    _ = (C + 4) * ((mulEnergySelf A : ℝ) ^ (1 / 2 : ℝ) *
          ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#X : ℝ) * (#A : ℝ))) := by ring

/-- Pure-cardinality form of the explicit Bourgain Theorem C (Murphy) for shifted multiplicative
energies over `ZMod p`: for every `0 ≤ C₀`, there exists `C > 0` such that for every prime `p` and
subsets `A, X : Finset (ZMod p)` with `(#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2`,
`∑ x ∈ X, shiftMulEnergy A x ≤ C * (#X ^ (3 / 4) * #A ^ 3 + #X * #A ^ (5 / 2))`. -/
theorem sum_shiftMulEnergy_le_pure_of_mul_le_sq {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (A X : Finset (ZMod p)),
        (#A : ℝ) ^ 2 * (#X : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
          (∑ x ∈ X, (shiftMulEnergy A x : ℝ)) ≤
            C * ((#X : ℝ) ^ (3 / 4 : ℝ) * (#A : ℝ) ^ (3 : ℝ) +
              (#X : ℝ) * (#A : ℝ) ^ (5 / 2 : ℝ)) := by
  obtain ⟨C, hC, hsplit⟩ := sum_shiftMulEnergy_le_split hC₀
  refine ⟨C + 4, by positivity, fun p _ A X hcard ↦ ?_⟩
  have ha : 0 ≤ (#A : ℝ) := Nat.cast_nonneg _
  have hE_le : (Eₘ[A.erase 0] : ℝ) ≤ (#A : ℝ) ^ 3 := by
    have hnat : Eₘ[A.erase 0] ≤ #A ^ 3 :=
      (mulEnergy_le_cube_of_zero_notMem (notMem_erase 0 A)).trans
        (Nat.pow_le_pow_left card_erase_le 3)
    exact_mod_cast hnat
  have hE_rpow : (Eₘ[A.erase 0] : ℝ) ^ (1 / 2 : ℝ) ≤ (#A : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      (Eₘ[A.erase 0] : ℝ) ^ (1 / 2 : ℝ)
          ≤ ((#A : ℝ) ^ 3) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hE_le (by norm_num)
      _ = (#A : ℝ) ^ (((3 : ℕ) : ℝ) * (1 / 2 : ℝ)) :=
          (Real.rpow_natCast_mul ha 3 (1 / 2)).symm
      _ = (#A : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  have hpow3 : (#A : ℝ) ^ (3 / 2 : ℝ) * (#A : ℝ) ^ (3 / 2 : ℝ) = (#A : ℝ) ^ (3 : ℝ) := by
    rw [← Real.rpow_add' ha (by norm_num)]; norm_num
  have hpow52 : (#A : ℝ) ^ (3 / 2 : ℝ) * (#A : ℝ) = (#A : ℝ) ^ (5 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (#A : ℝ)]
    rw [← Real.rpow_add' ha (by norm_num)]; norm_num
  have hmain : C * ((Eₘ[A.erase 0] : ℝ) ^ (1 / 2 : ℝ) *
        ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#A : ℝ) * (#X : ℝ))) ≤
      C * ((#X : ℝ) ^ (3 / 4 : ℝ) * (#A : ℝ) ^ (3 : ℝ) + (#X : ℝ) * (#A : ℝ) ^ (5 / 2 : ℝ)) := by
    calc
      C * ((Eₘ[A.erase 0] : ℝ) ^ (1 / 2 : ℝ) *
            ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#A : ℝ) * (#X : ℝ)))
          ≤ C * ((#A : ℝ) ^ (3 / 2 : ℝ) *
              ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#A : ℝ) * (#X : ℝ))) := by
            gcongr
      _ = C * ((#X : ℝ) ^ (3 / 4 : ℝ) * (#A : ℝ) ^ (3 : ℝ) +
            (#X : ℝ) * (#A : ℝ) ^ (5 / 2 : ℝ)) := by
            rw [mul_add, ← mul_assoc, hpow3,
              mul_comm ((#A : ℝ) ^ (3 : ℝ)) ((#X : ℝ) ^ (3 / 4 : ℝ)),
              ← mul_assoc, hpow52, mul_comm ((#A : ℝ) ^ (5 / 2 : ℝ)) (#X : ℝ)]
  have hdeg_pow : (#A : ℝ) ^ 2 ≤ (#A : ℝ) ^ (5 / 2 : ℝ) :=
    (Real.rpow_natCast _ 2).symm.trans_le
      (natCast_rpow_le_of_le (#A) (by norm_num) (by norm_num))
  have hdeg : 4 * (#A : ℝ) ^ 2 * (#X : ℝ) ≤
      4 * ((#X : ℝ) ^ (3 / 4 : ℝ) * (#A : ℝ) ^ (3 : ℝ) + (#X : ℝ) * (#A : ℝ) ^ (5 / 2 : ℝ)) := by
    have h1 : 4 * (#A : ℝ) ^ 2 * (#X : ℝ) ≤ 4 * ((#X : ℝ) * (#A : ℝ) ^ (5 / 2 : ℝ)) := by
      rw [mul_assoc 4 ((#A : ℝ) ^ 2) (#X : ℝ), mul_comm ((#A : ℝ) ^ 2) (#X : ℝ)]
      gcongr
    have h2 : 4 * ((#X : ℝ) * (#A : ℝ) ^ (5 / 2 : ℝ)) ≤
        4 * ((#X : ℝ) ^ (3 / 4 : ℝ) * (#A : ℝ) ^ (3 : ℝ) + (#X : ℝ) * (#A : ℝ) ^ (5 / 2 : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      linarith [show (0 : ℝ) ≤ (#X : ℝ) ^ (3 / 4 : ℝ) * (#A : ℝ) ^ (3 : ℝ) by positivity]
    exact h1.trans h2
  calc
    (∑ x ∈ X, (shiftMulEnergy A x : ℝ))
        ≤ C * ((Eₘ[A.erase 0] : ℝ) ^ (1 / 2 : ℝ) *
            ((#A : ℝ) ^ (3 / 2 : ℝ) * (#X : ℝ) ^ (3 / 4 : ℝ) + (#A : ℝ) * (#X : ℝ))) +
            4 * (#A : ℝ) ^ 2 * (#X : ℝ) := hsplit p A X hcard
    _ ≤ C * ((#X : ℝ) ^ (3 / 4 : ℝ) * (#A : ℝ) ^ (3 : ℝ) + (#X : ℝ) * (#A : ℝ) ^ (5 / 2 : ℝ)) +
          4 * ((#X : ℝ) ^ (3 / 4 : ℝ) * (#A : ℝ) ^ (3 : ℝ) + (#X : ℝ) * (#A : ℝ) ^ (5 / 2 : ℝ)) :=
        add_le_add hmain hdeg
    _ = (C + 4) * ((#X : ℝ) ^ (3 / 4 : ℝ) * (#A : ℝ) ^ (3 : ℝ) +
          (#X : ℝ) * (#A : ℝ) ^ (5 / 2 : ℝ)) := by ring

end ShiftMulEnergyTheoremC

/-! ### Concrete non-vacuity witnesses on `ZMod 5` -/

section Witnesses

/-- Non-vacuity witness on `ZMod 5`: with `C₀ = 1`, `A = {0, 1, 2}`, and `X = {1, 2}`, the
hypotheses of `sum_dilateAddEnergy_le_of_mul_le_sq` and `sum_dilateAddEnergy_le_pure_of_mul_le_sq`
hold and `0 < ∑ x ∈ X, (dilateAddEnergy A x : ℝ)`. -/
theorem sum_dilateAddEnergy_thmC_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    let X : Finset (ZMod 5) := {1, 2}
    (0 : ZMod 5) ∉ X ∧ (#A : ℝ) ^ 2 * (#X : ℝ) ≤ (1 : ℝ) * (5 : ℝ) ^ 2 ∧
      0 < ∑ x ∈ X, (dilateAddEnergy A x : ℝ) := by
  dsimp only
  let A : Finset (ZMod 5) := {0, 1, 2}
  let X : Finset (ZMod 5) := {1, 2}
  refine ⟨by decide, ?_, ?_⟩
  · have hA : #A = 3 := by decide
    have hX : #X = 2 := by decide
    rw [hA, hX]; norm_num
  · have h1X : (1 : ZMod 5) ∈ X := by decide
    have h0A : (0 : ZMod 5) ∈ A := by decide
    have hpos : 0 < (dilateAddEnergy A 1 : ℝ) := by
      have hnat : 0 < dilateAddEnergy A 1 :=
        (pow_pos (card_pos.mpr ⟨0, h0A⟩) 2).trans_le (card_sq_le_dilateAddEnergy A 1)
      exact_mod_cast hnat
    exact hpos.trans_le (single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) h1X)

/-- Non-vacuity witness on `ZMod 5`: with `C₀ = 1`, `A = {0, 1, 2}`, and `X = {1, 2}`, the
hypotheses of `sum_shiftMulEnergy_le_of_mul_le_sq` and `sum_shiftMulEnergy_le_pure_of_mul_le_sq`
hold and `0 < ∑ x ∈ X, (shiftMulEnergy A x : ℝ)`. -/
theorem sum_shiftMulEnergy_thmC_zmod_five_witness :
    let A : Finset (ZMod 5) := {0, 1, 2}
    let X : Finset (ZMod 5) := {1, 2}
    (#A : ℝ) ^ 2 * (#X : ℝ) ≤ (1 : ℝ) * (5 : ℝ) ^ 2 ∧
      0 < ∑ x ∈ X, (shiftMulEnergy A x : ℝ) := by
  dsimp only
  let A : Finset (ZMod 5) := {0, 1, 2}
  let X : Finset (ZMod 5) := {1, 2}
  refine ⟨?_, ?_⟩
  · have hA : #A = 3 := by decide
    have hX : #X = 2 := by decide
    rw [hA, hX]; norm_num
  · have h1X : (1 : ZMod 5) ∈ X := by decide
    have hpos : 0 < (shiftMulEnergy A 1 : ℝ) := by
      exact_mod_cast shiftMulEnergy_zmod_five_witness
    exact hpos.trans_le (single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) h1X)

end Witnesses

end Papers.arxiv_1602_02142
