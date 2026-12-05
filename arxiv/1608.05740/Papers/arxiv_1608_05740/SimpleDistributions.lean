module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Pebody, "Proof of a Conjecture of
   Kleinberg-Sawin-Speyer", arXiv:1608.05740, https://arxiv.org/abs/1608.05740. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_05740.Defs

import Mathlib.Data.Finset.Max
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Simple Distributions and Convexity Reduction (`arXiv:1608.05740`)

This module formalizes Section 2 ("Simple Distributions") of Luke Pebody's *Proof of a Conjecture
of Kleinberg-Sawin-Speyer* (`arXiv:1608.05740`, *Discrete Analysis* 2018:13).

## Main declarations

- **Simultaneous two-valued convex decomposition (Lemma 5)**:
  `exists_convex_decomp_twoValued`: any finite tuple of `PMF`s on a finite type `S` decomposes as
  a finite convex combination of tuples having the same expectation sum in `f : S → ℝ`, with at
  least `n - 1` constant (`PMF.pure`) coordinates and the remaining coordinate supported on at
  most two values.
- **Discrete inverse transform `hatPMF` (`\widehat{φ}`)**:
  `hatPMF`, `hatPMF_apply`, `toReal_hatPMF`, `isDecreasingFinPMF_hatPMF`, `pmfExpectFin_hatPMF`,
  `exists_hatPMF_eq_of_isDecreasingFinPMF`, `hatPMF_convex_comb`.
- **Canonical building-block distributions `U_k` and `V_{k, l, x}`**:
  `uniformIicPMF`, `vMixPMF`, `pmfExpectFin_uniformIicPMF`, `pmfExpectFin_vMixPMF`.
- **Convexity of compatibility and reduction corollary (Corollary 6)**:
  `areCompatibleFin_convex_comb`, `compatibleFin_of_uniform_and_vMix`.

## Source correspondence

In Section 2 ("Simple Distributions") of `pebody.tex`:
- Simultaneous convex decomposition (Lemma 5): `exists_convex_decomp_twoValued`.
- Hat operator `\widehat{φ}` and building blocks `U_k`, `V_{k, l, x}`:
  `hatPMF`, `uniformIicPMF`, `vMixPMF`, `exists_hatPMF_eq_of_isDecreasingFinPMF`.
- Convexity reduction (Corollary 6): `compatibleFin_of_uniform_and_vMix`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset

namespace Papers.arxiv_1608_05740

/-! ### Part A: Simultaneous Convex Decomposition (Lemma 5) -/

section ConvexDecomposition

/-- A probability mass function `π : PMF S` is *two-valued* (at most two support elements) if
there exist `a b : S` such that `π.support ⊆ {a, b}`. -/
def IsAtMostTwoValued {S : Type*} (π : PMF S) : Prop :=
  ∃ a b : S, π.support ⊆ ({a, b} : Set S)

/-- Definitional unfolding of `IsAtMostTwoValued`. -/
lemma isAtMostTwoValued_def {S : Type*} (π : PMF S) :
    IsAtMostTwoValued π ↔ ∃ a b : S, π.support ⊆ ({a, b} : Set S) := Iff.rfl

/-- Every `PMF.pure a` is at most two-valued. -/
lemma isAtMostTwoValued_pure {S : Type*} (a : S) : IsAtMostTwoValued (PMF.pure a) :=
  ⟨a, a, fun x hx ↦ by simp at hx; simp [hx]⟩

private lemma exists_interval_step {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (E : ℝ) (hmin : ∑ i : Fin n, a i ≤ E) (hmax : E ≤ ∑ i : Fin n, b i) :
    ∃ k : Fin n,
      (∑ i : Fin n, if (i : ℕ) < k then b i else a i) ≤ E ∧
      E ≤ (∑ i : Fin n, if (i : ℕ) ≤ k then b i else a i) := by
  let T : ℕ → ℝ := fun k ↦ ∑ i : Fin n, if (i : ℕ) < k then b i else a i
  have hT0 : T 0 = ∑ i : Fin n, a i := Finset.sum_congr rfl fun i _ ↦ by simp
  have hTn : T n = ∑ i : Fin n, b i := Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  by_cases hlast : T (n - 1) ≤ E
  · have hstep : T n = ∑ i : Fin n, if (i : ℕ) ≤ n - 1 then b i else a i :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hlt : (i : ℕ) < n ↔ (i : ℕ) ≤ n - 1 := by omega
        simp [hlt]
    refine ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, hlast, ?_⟩
    simpa [← hstep, hTn] using hmax
  · have h_exists : ∃ k < n, T k ≤ E ∧ E ≤ T (k + 1) := by
      have hT_gt : E < T (n - 1) := lt_of_not_ge hlast
      let S' := (Finset.range n).filter fun k ↦ E < T k
      have hS'_ne : S'.Nonempty :=
        ⟨n - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.sub_lt hn zero_lt_one), hT_gt⟩⟩
      let k1 := S'.min' hS'_ne
      have hk1_mem : k1 ∈ S' := Finset.min'_mem S' hS'_ne
      have hk1_gt : E < T k1 := (Finset.mem_filter.1 hk1_mem).2
      have hk1_lt : k1 < n := Finset.mem_range.1 (Finset.mem_filter.1 hk1_mem).1
      have hk1_pos : 0 < k1 := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, hT0] at hk1_gt; exact absurd hmin hk1_gt.not_ge
      have hk_not_gt : ¬ E < T (k1 - 1) := fun hgt ↦
        have hle := Finset.min'_le S' (k1 - 1)
          (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hgt⟩)
        by omega
      refine ⟨k1 - 1, by omega, le_of_not_gt hk_not_gt, ?_⟩
      rw [Nat.sub_add_cancel hk1_pos]; exact hk1_gt.le
    obtain ⟨k, hk_lt, hk1, hk2⟩ := h_exists
    have hstep : T (k + 1) = ∑ i : Fin n, if (i : ℕ) ≤ k then b i else a i :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hiff : (i : ℕ) < k + 1 ↔ (i : ℕ) ≤ k := Nat.lt_succ_iff
        simp [hiff]
    exact ⟨⟨k, hk_lt⟩, hk1, hstep ▸ hk2⟩

/-- Normalization sum for two-point convex combination PMF. -/
lemma twoPoint_pmf_sum_eq_one {S : Type*} [Fintype S] [DecidableEq S] (a b : S) (α : ℝ)
    (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∑ s : S, ((if s = a then ENNReal.ofReal (1 - α) else 0) +
      (if s = b then ENNReal.ofReal α else 0)) = 1 := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left_iff.2 (fun h ↦ absurd (Finset.mem_univ a) h),
    ite_eq_left_iff.2 (fun h ↦ absurd (Finset.mem_univ b) h),
    ← ENNReal.ofReal_add (sub_nonneg.2 h1) h0, sub_add_cancel, ENNReal.ofReal_one]

/-- Normalization sum for subtracting a component from a finite-support PMF. -/
lemma sum_mixPMF_eq_one {S : Type*} [Fintype S] (φ₁ φ₂ : PMF S) (p₁ : ℝ)
    (hp1 : p₁ < 1) (hle : ∀ s : S, p₁ * (φ₁ s).toReal ≤ (φ₂ s).toReal) :
    ∑ s : S, ENNReal.ofReal (((φ₂ s).toReal - p₁ * (φ₁ s).toReal) / (1 - p₁)) = 1 := by
  have h1p : 0 < 1 - p₁ := sub_pos.2 hp1
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ div_nonneg (sub_nonneg.2 (hle s)) h1p.le,
    ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one φ₂, PMF.sum_toReal_eq_one φ₁, mul_one, div_self h1p.ne',
    ENNReal.ofReal_one]

private def suppCard {S : Type*} [Fintype S] (π : PMF S) : ℕ := by
  classical exact (Finset.univ.filter fun s : S ↦ π s ≠ 0).card

private lemma suppCard_le_of_subset {S : Type*} [Fintype S] {π₁ π₂ : PMF S}
    (hsub : ∀ s : S, π₁ s ≠ 0 → π₂ s ≠ 0) : suppCard π₁ ≤ suppCard π₂ := by
  classical
  refine Finset.card_le_card fun s hs ↦ ?_
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, hsub s hs.2⟩

private lemma suppCard_lt_of_strict {S : Type*} [Fintype S] {π₁ π₂ : PMF S}
    (hsub : ∀ s : S, π₁ s ≠ 0 → π₂ s ≠ 0) {s₀ : S} (hs₀2 : π₂ s₀ ≠ 0) (hs₀1 : π₁ s₀ = 0) :
    suppCard π₁ < suppCard π₂ := by
  classical
  refine Finset.card_lt_card ⟨fun s hs ↦ ?_, fun hle ↦ ?_⟩
  · rw [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, hsub s hs.2⟩
  · have hmem : s₀ ∈ Finset.univ.filter fun s : S ↦ π₁ s ≠ 0 :=
      hle (Finset.mem_filter.2 ⟨Finset.mem_univ s₀, hs₀2⟩)
    exact (Finset.mem_filter.1 hmem).2 hs₀1

private lemma exists_convex_decomp_twoValued_aux {S : Type*} [Fintype S] (f : S → ℝ) {n : ℕ}
    (hn : 0 < n) :
    ∀ M : ℕ, ∀ φ : Fin n → PMF S, (∑ i : Fin n, suppCard (φ i)) ≤ M →
      ∃ (m : ℕ) (w : Fin m → ℝ) (ψ : Fin m → Fin n → PMF S),
        (∀ j : Fin m, 0 < w j) ∧ (∑ j : Fin m, w j = 1) ∧
        (∀ i : Fin n, ∀ s : S, (∑ j : Fin m, w j * (ψ j i s).toReal) = (φ i s).toReal) ∧
        (∀ j : Fin m, (∑ i : Fin n, ∑ s : S, (ψ j i s).toReal * f s) =
          ∑ i : Fin n, ∑ s : S, (φ i s).toReal * f s) ∧
        (∀ j : Fin m, ∃ k : Fin n,
          (∀ i : Fin n, i ≠ k → ∃ a : S, ψ j i = PMF.pure a) ∧ IsAtMostTwoValued (ψ j k)) := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro φ hM
    let Si : Fin n → Finset S := fun i ↦ Finset.univ.filter fun s : S ↦ φ i s ≠ 0
    have hSi_ne : ∀ i : Fin n, (Si i).Nonempty := fun i ↦ by
      obtain ⟨s, hs⟩ := (φ i).support_nonempty
      exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, ((φ i).mem_support_iff s).1 hs⟩⟩
    have hmin_ex : ∀ i : Fin n, ∃ s ∈ Si i, ∀ t ∈ Si i, f s ≤ f t :=
      fun i ↦ Finset.exists_min_image (Si i) f (hSi_ne i)
    have hmax_ex : ∀ i : Fin n, ∃ s ∈ Si i, ∀ t ∈ Si i, f t ≤ f s :=
      fun i ↦ Finset.exists_max_image (Si i) f (hSi_ne i)
    let minS : Fin n → S := fun i ↦ (hmin_ex i).choose
    let maxS : Fin n → S := fun i ↦ (hmax_ex i).choose
    have hmin_mem : ∀ i : Fin n, φ i (minS i) ≠ 0 :=
      fun i ↦ (Finset.mem_filter.1 (hmin_ex i).choose_spec.1).2
    have hmax_mem : ∀ i : Fin n, φ i (maxS i) ≠ 0 :=
      fun i ↦ (Finset.mem_filter.1 (hmax_ex i).choose_spec.1).2
    have hmin_le : ∀ i : Fin n, ∀ s : S, φ i s ≠ 0 → f (minS i) ≤ f s :=
      fun i s hs ↦ (hmin_ex i).choose_spec.2 s (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)
    have hle_max : ∀ i : Fin n, ∀ s : S, φ i s ≠ 0 → f s ≤ f (maxS i) :=
      fun i s hs ↦ (hmax_ex i).choose_spec.2 s (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)
    have hminmax : ∀ i : Fin n, f (minS i) ≤ f (maxS i) :=
      fun i ↦ hmin_le i (maxS i) (hmax_mem i)
    let E : Fin n → ℝ := fun i ↦ ∑ s : S, (φ i s).toReal * f s
    have hE_bounds : ∀ i : Fin n, f (minS i) ≤ E i ∧ E i ≤ f (maxS i) := fun i ↦ by
      constructor
      · calc f (minS i) = ∑ s : S, (φ i s).toReal * f (minS i) := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (φ i), one_mul]
          _ ≤ ∑ s : S, (φ i s).toReal * f s := Finset.sum_le_sum fun s _ ↦ by
              by_cases hs : φ i s = 0
              · simp [hs]
              · exact mul_le_mul_of_nonneg_left (hmin_le i s hs) ENNReal.toReal_nonneg
      · calc ∑ s : S, (φ i s).toReal * f s ≤ ∑ s : S, (φ i s).toReal * f (maxS i) :=
              Finset.sum_le_sum fun s _ ↦ by
                by_cases hs : φ i s = 0
                · simp [hs]
                · exact mul_le_mul_of_nonneg_left (hle_max i s hs) ENNReal.toReal_nonneg
          _ = f (maxS i) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (φ i), one_mul]
    obtain ⟨k, hk_lo, hk_hi⟩ := exists_interval_step hn (fun i ↦ f (minS i)) (fun i ↦ f (maxS i))
      (∑ i : Fin n, E i) (Finset.sum_le_sum fun i _ ↦ (hE_bounds i).1)
      (Finset.sum_le_sum fun i _ ↦ (hE_bounds i).2)
    let L : ℝ := ∑ i : Fin n, if (i : ℕ) < k then f (maxS i) else f (minS i)
    let R : ℝ := ∑ i : Fin n, if (i : ℕ) ≤ k then f (maxS i) else f (minS i)
    have hLR : R - L = f (maxS k) - f (minS k) := by
      dsimp [L, R]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · simp
      · intro i _ hne
        have hne' : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hne (Fin.ext h)
        by_cases hlt : (i : ℕ) < k
        · have hle : (i : ℕ) ≤ k := hlt.le; simp [hlt, hle]
        · have hnle : ¬ (i : ℕ) ≤ k := by omega
          simp [hlt, hnle]
      · intro hc; exact absurd (Finset.mem_univ k) hc
    let α : ℝ := if f (minS k) < f (maxS k) then (∑ i : Fin n, E i - L) / (R - L) else 0
    have hα0 : 0 ≤ α := by
      dsimp [α]; split_ifs with hlt
      · exact div_nonneg (sub_nonneg.2 hk_lo) (by linarith)
      · exact le_rfl
    have hα1 : α ≤ 1 := by
      dsimp [α]; split_ifs with hlt
      · exact (div_le_one (by linarith)).2 (by linarith)
      · exact zero_le_one
    let ψk : PMF S := PMF.ofFintype (fun s : S ↦
      (if s = minS k then ENNReal.ofReal (1 - α) else 0) +
      (if s = maxS k then ENNReal.ofReal α else 0))
      (twoPoint_pmf_sum_eq_one (minS k) (maxS k) α hα0 hα1)
    let ψ0 : Fin n → PMF S := fun i ↦
      if (i : ℕ) < k then PMF.pure (maxS i)
      else if (i : ℕ) = k then ψk
      else PMF.pure (minS i)
    have hψk_toReal : ∀ s : S, (ψk s).toReal =
        (if s = minS k then 1 - α else 0) + (if s = maxS k then α else 0) := fun s ↦ by
      have hne1 : (if s = minS k then ENNReal.ofReal (1 - α) else 0) ≠ ∞ := by
        split_ifs <;> simp
      have hne2 : (if s = maxS k then ENNReal.ofReal α else 0) ≠ ∞ := by
        split_ifs <;> simp
      change ((if s = minS k then ENNReal.ofReal (1 - α) else 0) +
        (if s = maxS k then ENNReal.ofReal α else 0)).toReal = _
      rw [ENNReal.toReal_add hne1 hne2]
      congr 1
      · split_ifs
        · exact ENNReal.toReal_ofReal (sub_nonneg.2 hα1)
        · simp
      · split_ifs
        · exact ENNReal.toReal_ofReal hα0
        · simp
    have hψ0_exp : (∑ i : Fin n, ∑ s : S, (ψ0 i s).toReal * f s) = ∑ i : Fin n, E i := by
      have hterm : ∀ i : Fin n, (∑ s : S, (ψ0 i s).toReal * f s) =
          if (i : ℕ) < k then f (maxS i)
          else if (i : ℕ) = k then (1 - α) * f (minS k) + α * f (maxS k)
          else f (minS i) := fun i ↦ by
        dsimp [ψ0]
        split_ifs with h1 h2
        · rw [Finset.sum_eq_single (maxS i)]
          · simp [PMF.pure_apply]
          · intro b _ hba; simp [PMF.pure_apply, hba]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · have hik : i = k := Fin.ext h2
          subst hik
          simp [hψk_toReal, add_mul, Finset.sum_add_distrib]
        · rw [Finset.sum_eq_single (minS i)]
          · simp [PMF.pure_apply]
          · intro b _ hba; simp [PMF.pure_apply, hba]
          · intro hc; exact absurd (Finset.mem_univ _) hc
      simp_rw [hterm]
      have hsplit : (∑ i : Fin n, if (i : ℕ) < k then f (maxS i)
            else if (i : ℕ) = k then (1 - α) * f (minS k) + α * f (maxS k)
            else f (minS i)) =
          L + α * (f (maxS k) - f (minS k)) := by
        dsimp [L]
        rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · simp; ring
        · intro i _ hne
          have hne' : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hne (Fin.ext h)
          split_ifs <;> simp
        · intro hc; exact absurd (Finset.mem_univ k) hc
      rw [hsplit]
      dsimp [α]; split_ifs with hlt
      · rw [hLR, div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]; ring
      · have heq : f (minS k) = f (maxS k) := le_antisymm (hminmax k) (not_lt.1 hlt)
        rw [heq, sub_self, mul_zero, add_zero]
        have hLR0 : R = L := by linarith [hLR, heq]
        linarith [hk_lo, hk_hi, hLR0]
    have hψ0_pure : ∀ i : Fin n, i ≠ k → ∃ a : S, ψ0 i = PMF.pure a := fun i hik ↦ by
      have hik' : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hik (Fin.ext h)
      by_cases h1 : (i : ℕ) < k
      · exact ⟨maxS i, by dsimp [ψ0]; rw [ite_eq_left h1]⟩
      · exact ⟨minS i, by dsimp [ψ0]; rw [ite_eq_right h1, ite_eq_right hik']⟩
    have hψ0_two : IsAtMostTwoValued (ψ0 k) := by
      have hψk_eq : ψ0 k = ψk := by dsimp [ψ0]; simp
      rw [hψk_eq]
      refine ⟨minS k, maxS k, fun s hs ↦ ?_⟩
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact ((ψk.mem_support_iff s).1 hs) (by simp [ψk, hnot.1, hnot.2])
    have hsupp_sub : ∀ i : Fin n, ∀ s : S, ψ0 i s ≠ 0 → φ i s ≠ 0 := fun i s hs ↦ by
      dsimp [ψ0] at hs
      split_ifs at hs with h1 h2
      · rw [PMF.pure_apply] at hs
        have heq : s = maxS i := by by_contra hne; simp [hne] at hs
        exact heq ▸ hmax_mem i
      · have hik : i = k := Fin.ext h2
        subst hik
        by_cases hm1 : s = minS i
        · exact hm1 ▸ hmin_mem i
        · by_cases hm2 : s = maxS i
          · exact hm2 ▸ hmax_mem i
          · simp [ψk, hm1, hm2] at hs
      · rw [PMF.pure_apply] at hs
        have heq : s = minS i := by by_contra hne; simp [hne] at hs
        exact heq ▸ hmin_mem i
    let Psupp : Finset (Fin n × S) := Finset.univ.filter fun p : Fin n × S ↦ ψ0 p.1 p.2 ≠ 0
    have hPsupp_ne : Psupp.Nonempty := by
      let i0 : Fin n := ⟨0, hn⟩
      obtain ⟨s0, hs0⟩ := (ψ0 i0).support_nonempty
      exact ⟨(i0, s0), Finset.mem_filter.2 ⟨Finset.mem_univ _, ((ψ0 i0).mem_support_iff s0).1 hs0⟩⟩
    let ratio : Fin n × S → ℝ := fun p ↦ (φ p.1 p.2).toReal / (ψ0 p.1 p.2).toReal
    obtain ⟨⟨i0, s0⟩, hmin_p_mem, hmin_p_le⟩ := Finset.exists_min_image Psupp ratio hPsupp_ne
    let p₁ : ℝ := ratio (i0, s0)
    have hψ_pos : ∀ p ∈ Psupp, 0 < (ψ0 p.1 p.2).toReal := fun p hp ↦
      ENNReal.toReal_pos (Finset.mem_filter.1 hp).2 ((ψ0 p.1).apply_ne_top p.2)
    have hφ_pos : ∀ p ∈ Psupp, 0 < (φ p.1 p.2).toReal := fun p hp ↦
      ENNReal.toReal_pos (hsupp_sub p.1 p.2 (Finset.mem_filter.1 hp).2) ((φ p.1).apply_ne_top p.2)
    have hp₁_pos : 0 < p₁ := div_pos (hφ_pos _ hmin_p_mem) (hψ_pos _ hmin_p_mem)
    have hp₁_mul_le : ∀ i : Fin n, ∀ s : S, p₁ * (ψ0 i s).toReal ≤ (φ i s).toReal := fun i s ↦ by
      by_cases hs : ψ0 i s = 0
      · simp [hs, ENNReal.toReal_nonneg]
      · have hmem : (i, s) ∈ Psupp := Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩
        have hpos := hψ_pos (i, s) hmem
        have hle := hmin_p_le (i, s) hmem
        dsimp [p₁] at hle ⊢
        exact (le_div_iff₀ hpos).1 hle
    have hp₁_le_one : p₁ ≤ 1 := by
      have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hp₁_mul_le i0 s
      rw [← Finset.mul_sum, PMF.sum_toReal_eq_one (ψ0 i0), PMF.sum_toReal_eq_one (φ i0),
        mul_one] at hsum
      exact hsum
    by_cases hp₁_eq : p₁ = 1
    · have hpt : ∀ i : Fin n, ∀ s : S, (ψ0 i s).toReal = (φ i s).toReal := fun i s ↦ by
        have hle : ∀ t : S, (ψ0 i t).toReal ≤ (φ i t).toReal := fun t ↦ by
          simpa [hp₁_eq] using hp₁_mul_le i t
        by_contra hne
        have hlt : (ψ0 i s).toReal < (φ i s).toReal := lt_of_le_of_ne (hle s) hne
        have hsum := Finset.sum_lt_sum (fun t _ ↦ hle t) ⟨s, Finset.mem_univ s, hlt⟩
        rw [PMF.sum_toReal_eq_one (ψ0 i), PMF.sum_toReal_eq_one (φ i)] at hsum
        exact lt_irrefl 1 hsum
      refine ⟨1, fun _ ↦ 1, fun _ ↦ ψ0, fun _ ↦ zero_lt_one, by simp, fun i s ↦ by
        simp [hpt i s], fun _ ↦ hψ0_exp, fun _ ↦ ⟨k, hψ0_pure, hψ0_two⟩⟩
    · have hp₁_lt : p₁ < 1 := lt_of_le_of_ne hp₁_le_one hp₁_eq
      have h1p_pos : 0 < 1 - p₁ := sub_pos.2 hp₁_lt
      let φ' : Fin n → PMF S := fun i ↦
        PMF.ofFintype (fun s ↦ ENNReal.ofReal (((φ i s).toReal - p₁ * (ψ0 i s).toReal) / (1 - p₁)))
          (sum_mixPMF_eq_one (ψ0 i) (φ i) p₁ hp₁_lt (hp₁_mul_le i))
      have hφ'_toReal : ∀ i s, (φ' i s).toReal =
          ((φ i s).toReal - p₁ * (ψ0 i s).toReal) / (1 - p₁) := fun i s ↦
        ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.2 (hp₁_mul_le i s)) h1p_pos.le)
      have hφ'_supp : ∀ i s, φ' i s ≠ 0 → φ i s ≠ 0 := fun i s hs ↦ by
        intro h0
        have hle0 : (φ i s).toReal = 0 := by simp [h0]
        have hmul0 : p₁ * (ψ0 i s).toReal ≤ 0 := hle0 ▸ hp₁_mul_le i s
        have hψ0_0 : (ψ0 i s).toReal = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hmul0 hp₁_pos) ENNReal.toReal_nonneg
        have hφ'0 : φ' i s = 0 := by
          change ENNReal.ofReal (((φ i s).toReal - p₁ * (ψ0 i s).toReal) / (1 - p₁)) = 0
          simp [hle0, hψ0_0]
        exact hs hφ'0
      have hi0_lt : suppCard (φ' i0) < suppCard (φ i0) := by
        refine suppCard_lt_of_strict (hφ'_supp i0)
          (hsupp_sub i0 s0 (Finset.mem_filter.1 hmin_p_mem).2) ?_
        have hid : (φ i0 s0).toReal = p₁ * (ψ0 i0 s0).toReal := by
          dsimp [p₁, ratio]; rw [div_mul_cancel₀ _ (hψ_pos (i0, s0) hmin_p_mem).ne']
        change ENNReal.ofReal (((φ i0 s0).toReal - p₁ * (ψ0 i0 s0).toReal) / (1 - p₁)) = 0
        simp [hid]
      have hsum_supp_lt : (∑ i : Fin n, suppCard (φ' i)) < ∑ i : Fin n, suppCard (φ i) :=
        Finset.sum_lt_sum (fun i _ ↦ suppCard_le_of_subset (hφ'_supp i))
          ⟨i0, Finset.mem_univ i0, hi0_lt⟩
      have hM_lt : (∑ i : Fin n, suppCard (φ' i)) < M := lt_of_lt_of_le hsum_supp_lt hM
      obtain ⟨m', w', ψ', hw'_pos, hw'_sum, hψ'_mix, hψ'_exp, hψ'_two⟩ :=
        ih (∑ i : Fin n, suppCard (φ' i)) hM_lt φ' le_rfl
      have hφ'_exp : (∑ i : Fin n, ∑ s : S, (φ' i s).toReal * f s) = ∑ i : Fin n, E i := by
        have h1 : ∀ i : Fin n, ∑ s : S, (φ' i s).toReal * f s =
            ((∑ s : S, (φ i s).toReal * f s) - p₁ * (∑ s : S, (ψ0 i s).toReal * f s)) / (1 - p₁) :=
          fun i ↦ by
            simp_rw [hφ'_toReal, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul,
              Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hψ0_exp]
        change ((∑ i : Fin n, E i) - p₁ * ∑ i : Fin n, E i) / (1 - p₁) = ∑ i : Fin n, E i
        have : (∑ i : Fin n, E i) - p₁ * ∑ i : Fin n, E i = (1 - p₁) * ∑ i : Fin n, E i := by ring
        rw [this, mul_div_cancel_left₀ _ h1p_pos.ne']
      let w : Fin (m' + 1) → ℝ := Fin.cons p₁ (fun j ↦ (1 - p₁) * w' j)
      let ψ : Fin (m' + 1) → Fin n → PMF S := Fin.cons ψ0 ψ'
      refine ⟨m' + 1, w, ψ, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; refine Fin.cases hp₁_pos (fun j' ↦ mul_pos h1p_pos (hw'_pos j')) j
      · simp [w, Fin.sum_univ_succ, ← Finset.mul_sum, hw'_sum]
      · intro i s
        simp only [w, ψ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have hmul : ∑ j' : Fin m', (1 - p₁) * w' j' * (ψ' j' i s).toReal =
            (1 - p₁) * ∑ j' : Fin m', w' j' * (ψ' j' i s).toReal := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ mul_assoc _ _ _
        rw [hmul, hψ'_mix i s, hφ'_toReal i s, mul_div_cancel₀ _ h1p_pos.ne']
        ring
      · intro j; refine Fin.cases hψ0_exp (fun j' ↦ (hψ'_exp j').trans hφ'_exp) j
      · intro j; refine Fin.cases ⟨k, hψ0_pure, hψ0_two⟩ hψ'_two j

/-- **Simultaneous Two-Valued Convex Decomposition**: given any finite
collection `φ : Fin n → PMF S` on a finite type `S` and a weight function `f : S → ℝ`, there
exist finitely many weights `w : Fin m → ℝ` (`w j > 0`, `∑ j, w j = 1`) and tuples
`ψ : Fin m → Fin n → PMF S` such that:
1. `∑ j, w j * (ψ j i s).toReal = (φ i s).toReal` for all `i, s`;
2. `∑ i, ∑ s, (ψ j i s).toReal * f s = ∑ i, ∑ s, (φ i s).toReal * f s` for all `j`;
3. for each `j`, either there exists `k : Fin n` such that `ψ j i` is a point mass (`PMF.pure`)
   for all `i ≠ k` and `ψ j k` is at most two-valued, or every `ψ j i` is a point mass. -/
theorem exists_convex_decomp_twoValued {S : Type*} [Fintype S] (f : S → ℝ) (n : ℕ)
    (φ : Fin n → PMF S) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (ψ : Fin m → Fin n → PMF S),
      (∀ j : Fin m, 0 < w j) ∧ (∑ j : Fin m, w j = 1) ∧
      (∀ i : Fin n, ∀ s : S, (∑ j : Fin m, w j * (ψ j i s).toReal) = (φ i s).toReal) ∧
      (∀ j : Fin m, (∑ i : Fin n, ∑ s : S, (ψ j i s).toReal * f s) =
        ∑ i : Fin n, ∑ s : S, (φ i s).toReal * f s) ∧
      (∀ j : Fin m, (∃ k : Fin n,
        (∀ i : Fin n, i ≠ k → ∃ a : S, ψ j i = PMF.pure a) ∧ IsAtMostTwoValued (ψ j k)) ∨
        (∀ i : Fin n, ∃ a : S, ψ j i = PMF.pure a)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, fun _ ↦ 1, fun _ ↦ φ, fun _ ↦ zero_lt_one, by simp, fun i ↦ i.elim0,
      fun _ ↦ by simp, fun _ ↦ Or.inr fun i ↦ i.elim0⟩
  · obtain ⟨m, w, ψ, h1, h2, h3, h4, h5⟩ :=
      exists_convex_decomp_twoValued_aux f hn (∑ i : Fin n, suppCard (φ i)) φ le_rfl
    exact ⟨m, w, ψ, h1, h2, h3, h4, fun j ↦ Or.inl (h5 j)⟩

end ConvexDecomposition

/-! ### Part B: The Hat Operator `\widehat{φ}`, `U_k`, and `V_{k, l, x}` -/

section HatAndBuildingBlocks

private lemma card_Iic_fin {p : ℕ} (i : Fin p) : (Finset.Iic i).card = (i : ℕ) + 1 := by
  have hbij : (Finset.Iic i).card = (Finset.range ((i : ℕ) + 1)).card := by
    refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range, Nat.lt_succ_iff]; exact Fin.le_def.1 (Finset.mem_Iic.1 hj)
    · intro a _ b _ h; exact Fin.ext h
    · intro k hk
      have hki : k ≤ (i : ℕ) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      exact ⟨⟨k, lt_of_le_of_lt hki i.2⟩, Finset.mem_Iic.2 (Fin.le_def.2 hki), rfl⟩
  exact hbij.trans (by simp)

/-- Normalization sum for the uniform distribution on `{0, ..., i} ⊆ Fin p`. -/
lemma sum_iic_inv_eq_one {p : ℕ} (i : Fin p) :
    ∑ j : Fin p, (if j ≤ i then (((i : ℕ) + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) = 1 := by
  rw [← Finset.sum_filter,
    show (Finset.univ.filter fun j : Fin p ↦ j ≤ i) = Finset.Iic i from by
      ext j; simp [Finset.mem_Iic],
    Finset.sum_const, card_Iic_fin, nsmul_eq_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- Discrete inverse transform `\widehat{φ}` on `Fin p`: sample `i` from `φ` and then `j`
uniformly from `{0, ..., i}`. -/
noncomputable def hatPMF {p : ℕ} (φ : PMF (Fin p)) : PMF (Fin p) :=
  φ.bind fun i ↦
    PMF.ofFintype (fun j : Fin p ↦ if j ≤ i then (((i : ℕ) + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0)
      (sum_iic_inv_eq_one i)

/-- Definitional unfolding of `hatPMF`. -/
lemma hatPMF_def {p : ℕ} (φ : PMF (Fin p)) :
    hatPMF φ = φ.bind fun i ↦
      PMF.ofFintype (fun j : Fin p ↦ if j ≤ i then (((i : ℕ) + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0)
        (sum_iic_inv_eq_one i) :=
  rfl

/-- Pointwise evaluation of `hatPMF φ` in `ℝ≥0∞`. -/
lemma hatPMF_apply {p : ℕ} (φ : PMF (Fin p)) (j : Fin p) :
    hatPMF φ j = ∑ i : Fin p, if j ≤ i then φ i * (((i : ℕ) + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [hatPMF_def, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PMF.ofFintype_apply]
  split_ifs <;> simp

/-- Real-valued pointwise formula for `hatPMF φ`. -/
lemma toReal_hatPMF {p : ℕ} (φ : PMF (Fin p)) (j : Fin p) :
    (hatPMF φ j).toReal = ∑ i : Fin p, if j ≤ i then (φ i).toReal / ((i : ℕ) + 1 : ℝ) else 0 := by
  rw [hatPMF_apply, ENNReal.toReal_sum fun i _ ↦ by
    split_ifs <;> simp [ENNReal.mul_eq_top, φ.apply_ne_top]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one,
      div_eq_mul_inv]
  · simp

/-- `hatPMF φ` is always decreasing (`IsDecreasingFinPMF`). -/
theorem isDecreasingFinPMF_hatPMF {p : ℕ} (φ : PMF (Fin p)) : IsDecreasingFinPMF (hatPMF φ) := by
  intro j₁ j₂ hj
  rw [hatPMF_apply, hatPMF_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h₂ : j₂ ≤ i
  · have h₁ : j₁ ≤ i := hj.trans h₂; simp [h₁, h₂]
  · simp [h₂]

/-- Expectation identity `pmfExpectFin (hatPMF φ) = pmfExpectFin φ / 2`. -/
theorem pmfExpectFin_hatPMF {p : ℕ} (φ : PMF (Fin p)) :
    pmfExpectFin (hatPMF φ) = pmfExpectFin φ / 2 := by
  rw [pmfExpectFin_def, pmfExpectFin_def]
  simp_rw [toReal_hatPMF, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum_j : (∑ j : Fin p, (if j ≤ i then (φ i).toReal / ((i : ℕ) + 1 : ℝ) else 0) * (j.1 : ℝ)) =
      ((φ i).toReal / ((i : ℕ) + 1 : ℝ)) * ∑ j ∈ Finset.Iic i, (j.1 : ℝ) := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j)
      (fun j hj ↦ Finset.mem_Iic.2 (Finset.mem_filter.1 hj).2)
      (fun _ _ _ _ h ↦ h)
      (fun j hj ↦ ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, Finset.mem_Iic.1 hj⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have htri : ∑ j ∈ Finset.Iic i, (j.1 : ℝ) = ((i : ℕ) : ℝ) * ((i : ℕ) + 1 : ℝ) / 2 := by
    have hnat : ∑ j ∈ Finset.Iic i, j.1 = ∑ k ∈ Finset.range ((i : ℕ) + 1), k := by
      refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range, Nat.lt_succ_iff]; exact Fin.le_def.1 (Finset.mem_Iic.1 hj)
      · have hki : k ≤ (i : ℕ) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact ⟨⟨k, lt_of_le_of_lt hki i.2⟩, Finset.mem_Iic.2 (Fin.le_def.2 hki), rfl⟩
    have h2 : ((2 * ∑ j ∈ Finset.Iic i, j.1 : ℕ) : ℝ) =
        (((i : ℕ) * ((i : ℕ) + 1) : ℕ) : ℝ) := by
      rw [hnat]
      exact_mod_cast (by simpa [mul_comm] using Finset.sum_range_id_mul_two ((i : ℕ) + 1))
    have hcast : ∑ j ∈ Finset.Iic i, (j.1 : ℝ) = ((∑ j ∈ Finset.Iic i, j.1 : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]; push_cast at h2; linarith
  rw [hsum_j, htri]
  have hpos : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  field_simp

private lemma sum_Ico_sub_succ {p : ℕ} (g : ℕ → ℝ) (k : ℕ) (hk : k ≤ p) :
    ∑ i ∈ Finset.Ico k p, (g i - g (i + 1)) = g k - g p := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.Ico k (k + m), (g i - g (i + 1)) = g k - g (k + m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k m), ih]
      ring
  simpa [Nat.add_sub_cancel' hk] using h (p - k)

/-- Every decreasing distribution `π : PMF (Fin p)` is of the form `hatPMF φ`. -/
theorem exists_hatPMF_eq_of_isDecreasingFinPMF {p : ℕ} {π : PMF (Fin p)}
    (hπ : IsDecreasingFinPMF π) : ∃ φ : PMF (Fin p), hatPMF φ = π := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < p then (π ⟨k, hk⟩).toReal else 0
  let w : Fin p → ℝ := fun i ↦ ((i : ℕ) + 1 : ℝ) * (g i.1 - g (i.1 + 1))
  have hw_nn : ∀ i : Fin p, 0 ≤ w i := fun i ↦ by
    refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
    have hgi : g i.1 = (π i).toReal := by dsimp [g]; simp [i.2]
    rw [hgi]; dsimp [g]; split_ifs with h1
    · exact hπ.toReal_antitone (Fin.le_def.2 (Nat.le_succ i.1))
    · exact ENNReal.toReal_nonneg
  have hsum_tail : ∀ j : Fin p, ∑ i : Fin p, (if j ≤ i then g i.1 - g (i.1 + 1) else 0) =
      (π j).toReal := fun j ↦ by
    have h1 : ∑ i : Fin p, (if j ≤ i then g i.1 - g (i.1 + 1) else 0) =
        ∑ k ∈ Finset.range p, (if j.1 ≤ k then g k - g (k + 1) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if j.1 ≤ k then g k - g (k + 1) else 0) p]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.le_def]
    rw [h1, ← Finset.sum_filter,
      show (Finset.range p).filter (fun k ↦ j.1 ≤ k) = Finset.Ico j.1 p from by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
      sum_Ico_sub_succ g j.1 j.2.le]
    have hgp : g p = 0 := by dsimp [g]; simp
    have hgj : g j.1 = (π j).toReal := by dsimp [g]; simp [j.2]
    rw [hgp, sub_zero, hgj]
  have hw_sum : ∑ i : Fin p, w i = 1 := by
    have hsplit : ∀ i : Fin p, w i = ∑ j : Fin p, (if j ≤ i then g i.1 - g (i.1 + 1) else 0) :=
      fun i ↦ by
        rw [← Finset.sum_filter,
          show (Finset.univ.filter fun j : Fin p ↦ j ≤ i) = Finset.Iic i from by
            ext j; simp [Finset.mem_Iic],
          Finset.sum_const, card_Iic_fin, nsmul_eq_mul]
        push_cast; rfl
    simp_rw [hsplit]; rw [Finset.sum_comm]
    simp_rw [hsum_tail, PMF.sum_toReal_eq_one π]
  let φ : PMF (Fin p) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i, hw_sum, ENNReal.ofReal_one])
  refine ⟨φ, ?_⟩
  ext j
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), toReal_hatPMF]
  have hterm : ∀ i : Fin p, (if j ≤ i then (φ i).toReal / ((i : ℕ) + 1 : ℝ) else 0) =
      (if j ≤ i then g i.1 - g (i.1 + 1) else 0) := fun i ↦ by
    split_ifs
    · have hφi : (φ i).toReal = w i := ENNReal.toReal_ofReal (hw_nn i)
      rw [hφi]; dsimp [w]; field_simp [show ((i : ℕ) + 1 : ℝ) ≠ 0 by positivity]
    · rfl
  simp_rw [hterm, hsum_tail j]

/-- Convex linearity of `hatPMF`: if `φ` is a convex combination of `ψ j`, then `hatPMF φ` is the
same convex combination of `hatPMF (ψ j)`. -/
theorem hatPMF_convex_comb {p m : ℕ} (w : Fin m → ℝ) (φ : PMF (Fin p))
    (ψ : Fin m → PMF (Fin p))
    (hmix : ∀ i : Fin p, (∑ j : Fin m, w j * (ψ j i).toReal) = (φ i).toReal) :
    ∀ s : Fin p, (∑ j : Fin m, w j * (hatPMF (ψ j) s).toReal) = (hatPMF φ s).toReal := fun s ↦ by
  simp_rw [toReal_hatPMF, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hsi : s ≤ i
  · simp only [hsi, ite_true]
    have hdiv : ∀ j : Fin m, w j * ((ψ j i).toReal / ((i : ℕ) + 1 : ℝ)) =
        (w j * (ψ j i).toReal) / ((i : ℕ) + 1 : ℝ) := fun j ↦ by ring
    simp_rw [hdiv, ← Finset.sum_div, hmix i]
  · simp [hsi]

/-- Uniform distribution `U_k` on `{0, ..., k} ⊆ Fin p` (`k < p`). -/
noncomputable def uniformIicPMF (p : ℕ) (_ : 1 ≤ p) (k : ℕ) (hk : k < p) : PMF (Fin p) :=
  hatPMF (PMF.pure ⟨k, hk⟩)

/-- Definitional unfolding of `uniformIicPMF`. -/
lemma uniformIicPMF_def (p : ℕ) (hp : 1 ≤ p) (k : ℕ) (hk : k < p) :
    uniformIicPMF p hp k hk = hatPMF (PMF.pure ⟨k, hk⟩) := rfl

/-- Pointwise evaluation of `uniformIicPMF` in `ℝ≥0∞`. -/
lemma uniformIicPMF_apply (p : ℕ) (hp : 1 ≤ p) (k : ℕ) (hk : k < p) (j : Fin p) :
    uniformIicPMF p hp k hk j = if j.1 ≤ k then (((k : ℕ) + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformIicPMF_def, hatPMF_apply, Finset.sum_eq_single ⟨k, hk⟩]
  · simp [Fin.le_def]
  · intro i _ hi; split_ifs <;> simp [PMF.pure_apply, hi]
  · intro hc; exact absurd (Finset.mem_univ _) hc

/-- Pointwise real probability of `uniformIicPMF`. -/
lemma toReal_uniformIicPMF (p : ℕ) (hp : 1 ≤ p) (k : ℕ) (hk : k < p) (j : Fin p) :
    (uniformIicPMF p hp k hk j).toReal = if j.1 ≤ k then 1 / ((k : ℝ) + 1) else 0 := by
  rw [uniformIicPMF_def, toReal_hatPMF, Finset.sum_eq_single ⟨k, hk⟩]
  · simp [Fin.le_def]
  · intro i _ hi; split_ifs <;> simp [PMF.pure_apply, hi]
  · intro hc; exact absurd (Finset.mem_univ _) hc

/-- Expectation of `U_k` is `k / 2`. -/
@[simp] theorem pmfExpectFin_uniformIicPMF (p : ℕ) (hp : 1 ≤ p) (k : ℕ) (hk : k < p) :
    pmfExpectFin (uniformIicPMF p hp k hk) = (k : ℝ) / 2 := by
  rw [uniformIicPMF_def, pmfExpectFin_hatPMF, pmfExpectFin_pure]

/-- Normalization sum for the two-point mixture `V_{k, l, x}`. -/
lemma twoPoint_weight_sum_eq_one {p : ℕ} (k l : ℕ) (hk : k < p) (hl : l < p) (hkl : k < l)
    (x : ℝ) (hkx : (k : ℝ) ≤ x) (hxl : x ≤ (l : ℝ)) :
    ∑ i : Fin p,
      ((if i = ⟨k, hk⟩ then ENNReal.ofReal (((l : ℝ) - x) / ((l : ℝ) - (k : ℝ))) else 0) +
       (if i = ⟨l, hl⟩ then ENNReal.ofReal ((x - (k : ℝ)) / ((l : ℝ) - (k : ℝ))) else 0)) = 1 := by
  have hklR : (0 : ℝ) < (l : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (l : ℝ) := Nat.cast_lt.2 hkl; linarith
  have hw0 : 0 ≤ (x - (k : ℝ)) / ((l : ℝ) - (k : ℝ)) := div_nonneg (sub_nonneg.2 hkx) hklR.le
  have hw1 : (x - (k : ℝ)) / ((l : ℝ) - (k : ℝ)) ≤ 1 := (div_le_one hklR).2 (by linarith)
  have hcomp : 1 - (x - (k : ℝ)) / ((l : ℝ) - (k : ℝ)) = ((l : ℝ) - x) / ((l : ℝ) - (k : ℝ)) := by
    field_simp [hklR.ne']; ring
  simpa [hcomp] using twoPoint_pmf_sum_eq_one (⟨k, hk⟩ : Fin p) (⟨l, hl⟩ : Fin p)
    ((x - (k : ℝ)) / ((l : ℝ) - (k : ℝ))) hw0 hw1

/-- Two-point mixture `V_{k, l, x} = ((l - x)/(l - k)) U_k + ((x - k)/(l - k)) U_l` on `Fin p`
for `k < x < l` (in fact defined for all `k ≤ x ≤ l` with `k < l`). -/
noncomputable def vMixPMF (p : ℕ) (_ : 1 ≤ p) (k l : ℕ) (hk : k < p) (hl : l < p) (hkl : k < l)
    (x : ℝ) (hkx : (k : ℝ) ≤ x) (hxl : x ≤ (l : ℝ)) : PMF (Fin p) :=
  hatPMF (PMF.ofFintype (fun i : Fin p ↦
    (if i = ⟨k, hk⟩ then ENNReal.ofReal (((l : ℝ) - x) / ((l : ℝ) - (k : ℝ))) else 0) +
    (if i = ⟨l, hl⟩ then ENNReal.ofReal ((x - (k : ℝ)) / ((l : ℝ) - (k : ℝ))) else 0))
    (twoPoint_weight_sum_eq_one k l hk hl hkl x hkx hxl))

/-- Definitional unfolding of `vMixPMF`. -/
lemma vMixPMF_def (p : ℕ) (hp : 1 ≤ p) (k l : ℕ) (hk : k < p) (hl : l < p) (hkl : k < l)
    (x : ℝ) (hkx : (k : ℝ) ≤ x) (hxl : x ≤ (l : ℝ)) :
    vMixPMF p hp k l hk hl hkl x hkx hxl =
      hatPMF (PMF.ofFintype (fun i : Fin p ↦
        (if i = ⟨k, hk⟩ then ENNReal.ofReal (((l : ℝ) - x) / ((l : ℝ) - (k : ℝ))) else 0) +
        (if i = ⟨l, hl⟩ then ENNReal.ofReal ((x - (k : ℝ)) / ((l : ℝ) - (k : ℝ))) else 0))
        (twoPoint_weight_sum_eq_one k l hk hl hkl x hkx hxl)) := rfl

/-- Real-valued mixture representation of `vMixPMF` as a convex combination of `U_k` and `U_l`. -/
lemma toReal_vMixPMF (p : ℕ) (hp : 1 ≤ p) (k l : ℕ) (hk : k < p) (hl : l < p) (hkl : k < l)
    (x : ℝ) (hkx : (k : ℝ) ≤ x) (hxl : x ≤ (l : ℝ)) (j : Fin p) :
    (vMixPMF p hp k l hk hl hkl x hkx hxl j).toReal =
      (((l : ℝ) - x) / ((l : ℝ) - (k : ℝ))) * (uniformIicPMF p hp k hk j).toReal +
      ((x - (k : ℝ)) / ((l : ℝ) - (k : ℝ))) * (uniformIicPMF p hp l hl j).toReal := by
  have hklR : (0 : ℝ) < (l : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (l : ℝ) := Nat.cast_lt.2 hkl; linarith
  have hw0 : 0 ≤ ((l : ℝ) - x) / ((l : ℝ) - (k : ℝ)) := div_nonneg (sub_nonneg.2 hxl) hklR.le
  have hw1 : 0 ≤ (x - (k : ℝ)) / ((l : ℝ) - (k : ℝ)) := div_nonneg (sub_nonneg.2 hkx) hklR.le
  have hne_kl : (⟨k, hk⟩ : Fin p) ≠ ⟨l, hl⟩ := fun h ↦ hkl.ne (congrArg Fin.val h)
  let φ0 : PMF (Fin p) := PMF.ofFintype (fun i : Fin p ↦
    (if i = ⟨k, hk⟩ then ENNReal.ofReal (((l : ℝ) - x) / ((l : ℝ) - (k : ℝ))) else 0) +
    (if i = ⟨l, hl⟩ then ENNReal.ofReal ((x - (k : ℝ)) / ((l : ℝ) - (k : ℝ))) else 0))
    (twoPoint_weight_sum_eq_one k l hk hl hkl x hkx hxl)
  have hmix : ∀ i : Fin p,
      (((l : ℝ) - x) / ((l : ℝ) - (k : ℝ))) * (PMF.pure ⟨k, hk⟩ i).toReal +
      ((x - (k : ℝ)) / ((l : ℝ) - (k : ℝ))) * (PMF.pure ⟨l, hl⟩ i).toReal = (φ0 i).toReal := by
    intro i
    have h1 : (if i = ⟨k, hk⟩ then
        ENNReal.ofReal (((l : ℝ) - x) / ((l : ℝ) - (k : ℝ))) else 0) ≠ ∞ := by
      split_ifs <;> simp
    have h2 : (if i = ⟨l, hl⟩ then
        ENNReal.ofReal ((x - (k : ℝ)) / ((l : ℝ) - (k : ℝ))) else 0) ≠ ∞ := by
      split_ifs <;> simp
    change _ = ((if i = ⟨k, hk⟩ then ENNReal.ofReal (((l : ℝ) - x) / ((l : ℝ) - (k : ℝ))) else 0) +
      (if i = ⟨l, hl⟩ then ENNReal.ofReal ((x - (k : ℝ)) / ((l : ℝ) - (k : ℝ))) else 0)).toReal
    rw [ENNReal.toReal_add h1 h2]
    by_cases hik : i = ⟨k, hk⟩
    · subst hik; simp [PMF.pure_apply, hne_kl, ENNReal.toReal_ofReal hw0]
    · by_cases hil : i = ⟨l, hl⟩
      · subst hil; simp [PMF.pure_apply, hne_kl.symm, ENNReal.toReal_ofReal hw1]
      · simp [PMF.pure_apply, hik, hil]
  have hconv := hatPMF_convex_comb
    (![((l : ℝ) - x) / ((l : ℝ) - (k : ℝ)), (x - (k : ℝ)) / ((l : ℝ) - (k : ℝ))])
    φ0 (![PMF.pure ⟨k, hk⟩, PMF.pure ⟨l, hl⟩]) (fun i ↦ by
      simpa [Fin.sum_univ_two] using hmix i) j
  simpa [Fin.sum_univ_two, vMixPMF_def, uniformIicPMF_def] using hconv.symm

/-- `vMixPMF` is decreasing (`IsDecreasingFinPMF`). -/
theorem isDecreasingFinPMF_vMixPMF (p : ℕ) (hp : 1 ≤ p) (k l : ℕ) (hk : k < p) (hl : l < p)
    (hkl : k < l) (x : ℝ) (hkx : (k : ℝ) ≤ x) (hxl : x ≤ (l : ℝ)) :
    IsDecreasingFinPMF (vMixPMF p hp k l hk hl hkl x hkx hxl) :=
  isDecreasingFinPMF_hatPMF _

/-- Expectation of `V_{k, l, x}` is `x / 2`. -/
@[simp] theorem pmfExpectFin_vMixPMF (p : ℕ) (hp : 1 ≤ p) (k l : ℕ) (hk : k < p) (hl : l < p)
    (hkl : k < l) (x : ℝ) (hkx : (k : ℝ) ≤ x) (hxl : x ≤ (l : ℝ)) :
    pmfExpectFin (vMixPMF p hp k l hk hl hkl x hkx hxl) = x / 2 := by
  have hklR : (0 : ℝ) < (l : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (l : ℝ) := Nat.cast_lt.2 hkl; linarith
  rw [pmfExpectFin_def]
  simp_rw [toReal_vMixPMF, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    ← pmfExpectFin_def, pmfExpectFin_uniformIicPMF]
  field_simp [hklR.ne']; ring

end HatAndBuildingBlocks

/-! ### Part C: Convexity of Compatibility and Corollary 6 -/

section CompatibilityConvexity

/-- Compatibility (`AreCompatibleFin`) is closed under finite convex combinations sharing the same
triple sum constant `c`. -/
theorem areCompatibleFin_convex_comb {p m : ℕ} (c : ℕ) (w : Fin m → ℝ)
    (hw_nn : ∀ j : Fin m, 0 ≤ w j) (hw_sum : ∑ j : Fin m, w j = 1)
    (π₁ π₂ π₃ : Fin m → PMF (Fin p))
    (hcomp : ∀ j : Fin m, 0 < w j → ∃ μ : PMF (Fin p × Fin p × Fin p),
      μ.map (fun t ↦ t.1) = π₁ j ∧ μ.map (fun t ↦ t.2.1) = π₂ j ∧ μ.map (fun t ↦ t.2.2) = π₃ j ∧
      ∀ t ∈ μ.support, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = c)
    (φ₁ φ₂ φ₃ : PMF (Fin p))
    (hm₁ : ∀ s : Fin p, (∑ j : Fin m, w j * (π₁ j s).toReal) = (φ₁ s).toReal)
    (hm₂ : ∀ s : Fin p, (∑ j : Fin m, w j * (π₂ j s).toReal) = (φ₂ s).toReal)
    (hm₃ : ∀ s : Fin p, (∑ j : Fin m, w j * (π₃ j s).toReal) = (φ₃ s).toReal) :
    AreCompatibleFin φ₁ φ₂ φ₃ := by
  classical
  let t₀ : Fin p := φ₁.support_nonempty.some
  let μj : Fin m → PMF (Fin p × Fin p × Fin p) := fun j ↦
    if hw : 0 < w j then (hcomp j hw).choose else PMF.pure (t₀, t₀, t₀)
  have hμj_m1 : ∀ j : Fin m, 0 < w j → (μj j).map (fun t ↦ t.1) = π₁ j := fun j hw ↦ by
    dsimp [μj]; split_ifs; exact (hcomp j hw).choose_spec.1
  have hμj_m2 : ∀ j : Fin m, 0 < w j → (μj j).map (fun t ↦ t.2.1) = π₂ j := fun j hw ↦ by
    dsimp [μj]; split_ifs; exact (hcomp j hw).choose_spec.2.1
  have hμj_m3 : ∀ j : Fin m, 0 < w j → (μj j).map (fun t ↦ t.2.2) = π₃ j := fun j hw ↦ by
    dsimp [μj]; split_ifs; exact (hcomp j hw).choose_spec.2.2.1
  have hμj_supp : ∀ j : Fin m, 0 < w j →
      ∀ t ∈ (μj j).support, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = c := fun j hw t ht ↦ by
    dsimp [μj] at ht; split_ifs at ht; exact (hcomp j hw).choose_spec.2.2.2 t ht
  have hsum_w : ∑ j : Fin m, ENNReal.ofReal (w j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hw_nn j, hw_sum, ENNReal.ofReal_one]
  let wPMF : PMF (Fin m) := PMF.ofFintype (fun j ↦ ENNReal.ofReal (w j)) hsum_w
  let μ : PMF (Fin p × Fin p × Fin p) := wPMF.bind μj
  have hproj : ∀ (proj : Fin p × Fin p × Fin p → Fin p) (φ : PMF (Fin p))
      (π : Fin m → PMF (Fin p)) (hm : ∀ s, (∑ j, w j * (π j s).toReal) = (φ s).toReal)
      (hpm : ∀ j, 0 < w j → (μj j).map proj = π j), μ.map proj = φ := fun proj φ π hm hpm ↦ by
    ext s
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    have hbind : (μ.map proj) = wPMF.bind (fun j ↦ (μj j).map proj) := by
      dsimp [μ]; rw [PMF.map_bind]
    rw [hbind, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun j _ ↦ by
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    rw [← hm s]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul]
    have hwj : (wPMF j).toReal = w j := ENNReal.toReal_ofReal (hw_nn j)
    rw [hwj]
    by_cases hwpos : 0 < w j
    · rw [hpm j hwpos]
    · have hw0 : w j = 0 := le_antisymm (not_lt.1 hwpos) (hw_nn j)
      simp [hw0]
  refine ⟨μ, c, hproj (fun t ↦ t.1) φ₁ π₁ hm₁ hμj_m1,
    hproj (fun t ↦ t.2.1) φ₂ π₂ hm₂ hμj_m2,
    hproj (fun t ↦ t.2.2) φ₃ π₃ hm₃ hμj_m3, fun t ht ↦ ?_⟩
  rw [PMF.mem_support_iff] at ht
  dsimp [μ] at ht
  rw [tsum_fintype] at ht
  by_contra hne
  have hzero : ∑ j : Fin m, wPMF j * μj j t = 0 := Finset.sum_eq_zero fun j _ ↦ by
    by_cases hwpos : 0 < w j
    · have h0 : μj j t = 0 := by
        by_contra hnt
        exact hne (hμj_supp j hwpos t ((μj j).mem_support_iff t |>.2 hnt))
      simp [h0]
    · have hw0 : w j = 0 := le_antisymm (not_lt.1 hwpos) (hw_nn j)
      have hwPMF0 : wPMF j = 0 := by simp [wPMF, hw0]
      simp [hwPMF0]
  exact ht hzero

/-- Real lower-bound coercion for `V_{y, z, 2(p-1)-x₁-x₂}`. -/
lemma cast_le_sub_sub {x₁ x₂ y m : ℕ} (h : x₁ + x₂ + y ≤ m) :
    (y : ℝ) ≤ (m : ℝ) - (x₁ : ℝ) - (x₂ : ℝ) := by
  have : ((x₁ + x₂ + y : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 h
  push_cast at this; linarith

/-- Real upper-bound coercion for `V_{y, z, 2(p-1)-x₁-x₂}`. -/
lemma cast_sub_sub_le {x₁ x₂ z m : ℕ} (h : m ≤ x₁ + x₂ + z) :
    (m : ℝ) - (x₁ : ℝ) - (x₂ : ℝ) ≤ (z : ℝ) := by
  have : (m : ℝ) ≤ ((x₁ + x₂ + z : ℕ) : ℝ) := Nat.cast_le.2 h
  push_cast at this; linarith

private lemma compatible_of_pure_and_twoValued {p : ℕ} (hp : 1 ≤ p)
    (hU : ∀ x₁ x₂ x₃ : ℕ, ∀ (hx₁ : x₁ < p) (hx₂ : x₂ < p) (hx₃ : x₃ < p),
      x₁ + x₂ + x₃ = 2 * (p - 1) →
      AreCompatibleFin (uniformIicPMF p hp x₁ hx₁) (uniformIicPMF p hp x₂ hx₂)
        (uniformIicPMF p hp x₃ hx₃))
    (hV : ∀ x₁ x₂ y z : ℕ, ∀ (hx₁ : x₁ < p) (hx₂ : x₂ < p) (hy : y < p) (hz : z < p) (hyz : y < z),
      ∀ (hlo : x₁ + x₂ + y < 2 * (p - 1)) (hhi : 2 * (p - 1) < x₁ + x₂ + z),
      AreCompatibleFin (uniformIicPMF p hp x₁ hx₁) (uniformIicPMF p hp x₂ hx₂)
        (vMixPMF p hp y z hy hz hyz (((2 * (p - 1) : ℕ) : ℝ) - x₁ - x₂)
          (cast_le_sub_sub hlo.le) (cast_sub_sub_le hhi.le)))
    (c₁ c₂ : Fin p) (π : PMF (Fin p)) (hπ_two : IsAtMostTwoValued π)
    (hexp : pmfExpectFin (PMF.pure c₁) + pmfExpectFin (PMF.pure c₂) + pmfExpectFin π =
      2 * ((p : ℝ) - 1)) :
    AreCompatibleFin (hatPMF (PMF.pure c₁)) (hatPMF (PMF.pure c₂)) (hatPMF π) := by
  obtain ⟨a, b, hab⟩ := hπ_two
  by_cases ha_eq : a = b
  · subst ha_eq
    have hπ_pure : π = PMF.pure a := by
      ext s; by_cases hsa : s = a
      · have : ∀ t : Fin p, t ≠ a → π t = 0 := fun t ht ↦ by
          by_contra hnt
          have hmem := hab ((π.mem_support_iff t).2 hnt)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hmem
          exact ht hmem
        have h1 := π.tsum_coe
        rw [tsum_fintype, Finset.sum_eq_single a (fun t _ ht ↦ this t ht)
          (fun hc ↦ absurd (Finset.mem_univ a) hc)] at h1
        subst hsa; simp [PMF.pure_apply, h1]
      · have hnot : s ∉ ({a, a} : Set (Fin p)) := by simp [hsa]
        have h0 : π s = 0 := by
          by_contra hnt; exact hnot (hab ((π.mem_support_iff s).2 hnt))
        simp [PMF.pure_apply, hsa, h0]
    rw [hπ_pure] at hexp ⊢
    rw [pmfExpectFin_pure, pmfExpectFin_pure, pmfExpectFin_pure] at hexp
    have hnat_sum : c₁.1 + c₂.1 + a.1 = 2 * (p - 1) := by
      have hp1 : ((p : ℝ) - 1) = ((p - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
      rw [hp1] at hexp; exact_mod_cast hexp
    exact hU c₁.1 c₂.1 a.1 c₁.2 c₂.2 a.2 hnat_sum
  · let y : Fin p := if a.1 < b.1 then a else b
    let z : Fin p := if a.1 < b.1 then b else a
    have hyz : y.1 < z.1 := by
      have hne_ab : a.1 ≠ b.1 := fun heq ↦ ha_eq (Fin.ext heq)
      dsimp [y, z]; split_ifs <;> omega
    have hzy_ne : z ≠ y := fun h ↦ hyz.ne (congrArg Fin.val h.symm)
    have hsupp_yz : π.support ⊆ ({y, z} : Set (Fin p)) := fun s hs ↦ by
      have h := hab hs; dsimp [y, z]; split_ifs <;> simp_all [or_comm]
    have hπ_sum_yz : (π y).toReal + (π z).toReal = 1 := by
      have h0 : ∀ t : Fin p, t ≠ y → t ≠ z → (π t).toReal = 0 := fun t hty htz ↦ by
        by_contra hnt
        have hmem := hsupp_yz ((π.mem_support_iff t).2 (fun ht0 ↦ hnt (by simp [ht0])))
        simp [hty, htz] at hmem
      have h1 := PMF.sum_toReal_eq_one π
      rw [← Finset.add_sum_erase Finset.univ (fun t ↦ (π t).toReal) (Finset.mem_univ y)] at h1
      have h2 := Finset.sum_eq_single z (s := Finset.univ.erase y)
        (fun t ht htz ↦ h0 t (Finset.mem_erase.1 ht).1 htz)
        (fun hc ↦ absurd (Finset.mem_erase.2 ⟨hzy_ne, Finset.mem_univ z⟩) hc)
        (f := fun t ↦ (π t).toReal)
      rw [h2] at h1; exact h1
    have hπ_exp : pmfExpectFin π = (π y).toReal * (y.1 : ℝ) + (π z).toReal * (z.1 : ℝ) := by
      rw [pmfExpectFin_def]
      have h0 : ∀ t : Fin p, t ≠ y → t ≠ z → (π t).toReal * (t.1 : ℝ) = 0 := fun t hty htz ↦ by
        by_contra hnt
        have hmem := hsupp_yz ((π.mem_support_iff t).2 (fun ht0 ↦ hnt (by simp [ht0])))
        simp [hty, htz] at hmem
      rw [← Finset.add_sum_erase Finset.univ (fun t ↦ (π t).toReal * (t.1 : ℝ))
        (Finset.mem_univ y)]
      congr 1
      exact Finset.sum_eq_single z
        (fun t ht htz ↦ h0 t (Finset.mem_erase.1 ht).1 htz)
        (fun hc ↦ absurd (Finset.mem_erase.2 ⟨hzy_ne, Finset.mem_univ z⟩) hc)
    have hp1 : ((p : ℝ) - 1) = ((p - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
    rw [pmfExpectFin_pure, pmfExpectFin_pure, hπ_exp, hp1] at hexp
    let x : ℝ := ((2 * (p - 1) : ℕ) : ℝ) - (c₁.1 : ℝ) - (c₂.1 : ℝ)
    have hx_eq : x = (π y).toReal * (y.1 : ℝ) + (π z).toReal * (z.1 : ℝ) := by
      dsimp [x]; push_cast; linarith
    have hy_nn : 0 ≤ (π y).toReal := ENNReal.toReal_nonneg
    have hz_nn : 0 ≤ (π z).toReal := ENNReal.toReal_nonneg
    by_cases hy0 : (π y).toReal = 0
    · have hz1 : (π z).toReal = 1 := by linarith
      have hπ_pure : π = PMF.pure z := by
        ext s; rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
        by_cases hsz : s = z
        · subst hsz; simp [PMF.pure_apply, hz1]
        · by_cases hsy : s = y
          · subst hsy; simp [PMF.pure_apply, hsz, hy0]
          · have h0 : π s = 0 := by
              by_contra hnt; have := hsupp_yz ((π.mem_support_iff s).2 hnt); simp [hsy, hsz] at this
            simp [PMF.pure_apply, hsz, h0]
      have hnat_sum : c₁.1 + c₂.1 + z.1 = 2 * (p - 1) := by
        have : ((c₁.1 + c₂.1 + z.1 : ℕ) : ℝ) = ((2 * (p - 1) : ℕ) : ℝ) := by
          push_cast; rw [hy0, hz1] at hexp; linarith
        exact_mod_cast this
      rw [hπ_pure]; exact hU c₁.1 c₂.1 z.1 c₁.2 c₂.2 z.2 hnat_sum
    · by_cases hz0 : (π z).toReal = 0
      · have hy1 : (π y).toReal = 1 := by linarith
        have hπ_pure : π = PMF.pure y := by
          ext s; rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
          by_cases hsy : s = y
          · subst hsy; simp [PMF.pure_apply, hy1]
          · by_cases hsz : s = z
            · subst hsz; simp [PMF.pure_apply, hsy, hz0]
            · have h0 : π s = 0 := by
                by_contra hnt
                have := hsupp_yz ((π.mem_support_iff s).2 hnt)
                simp [hsy, hsz] at this
              simp [PMF.pure_apply, hsy, h0]
        have hnat_sum : c₁.1 + c₂.1 + y.1 = 2 * (p - 1) := by
          have : ((c₁.1 + c₂.1 + y.1 : ℕ) : ℝ) = ((2 * (p - 1) : ℕ) : ℝ) := by
            push_cast; rw [hy1, hz0] at hexp; linarith
          exact_mod_cast this
        rw [hπ_pure]; exact hU c₁.1 c₂.1 y.1 c₁.2 c₂.2 y.2 hnat_sum
      · have hy_pos : 0 < (π y).toReal := lt_of_le_of_ne hy_nn (Ne.symm hy0)
        have hz_pos : 0 < (π z).toReal := lt_of_le_of_ne hz_nn (Ne.symm hz0)
        have hyzR : (y.1 : ℝ) < (z.1 : ℝ) := Nat.cast_lt.2 hyz
        have hy_lt_x : (y.1 : ℝ) < x := by nlinarith
        have hx_lt_z : x < (z.1 : ℝ) := by nlinarith
        have hlt1 : c₁.1 + c₂.1 + y.1 < 2 * (p - 1) := by
          have : ((c₁.1 + c₂.1 + y.1 : ℕ) : ℝ) < ((2 * (p - 1) : ℕ) : ℝ) := by
            push_cast; dsimp [x] at hy_lt_x; linarith
          exact_mod_cast this
        have hlt2 : 2 * (p - 1) < c₁.1 + c₂.1 + z.1 := by
          have : ((2 * (p - 1) : ℕ) : ℝ) < ((c₁.1 + c₂.1 + z.1 : ℕ) : ℝ) := by
            push_cast; dsimp [x] at hx_lt_z; linarith
          exact_mod_cast this
        have hπ_eq_v : hatPMF π = vMixPMF p hp y.1 z.1 y.2 z.2 hyz x hy_lt_x.le hx_lt_z.le := by
          have hweights : (π y).toReal = ((z.1 : ℝ) - x) / ((z.1 : ℝ) - (y.1 : ℝ)) ∧
              (π z).toReal = (x - (y.1 : ℝ)) / ((z.1 : ℝ) - (y.1 : ℝ)) := by
            have hnz : (z.1 : ℝ) - (y.1 : ℝ) ≠ 0 := sub_ne_zero.2 hyzR.ne'
            constructor <;> [field_simp [hnz]; field_simp [hnz]] <;> nlinarith [hπ_sum_yz, hx_eq]
          ext s
          rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
            toReal_hatPMF, toReal_vMixPMF, toReal_uniformIicPMF, toReal_uniformIicPMF]
          have h0 : ∀ t : Fin p, t ≠ y → t ≠ z → (π t).toReal = 0 := fun t hty htz ↦ by
            by_contra hnt
            have hmem := hsupp_yz ((π.mem_support_iff t).2 (fun ht0 ↦ hnt (by simp [ht0])))
            simp [hty, htz] at hmem
          have hsplit : (∑ i : Fin p, if s ≤ i then (π i).toReal / ((i : ℕ) + 1 : ℝ) else 0) =
              (if s ≤ y then (π y).toReal / ((y : ℕ) + 1 : ℝ) else 0) +
              (if s ≤ z then (π z).toReal / ((z : ℕ) + 1 : ℝ) else 0) := by
            rw [← Finset.add_sum_erase Finset.univ (fun i : Fin p ↦
              if s ≤ i then (π i).toReal / ((i : ℕ) + 1 : ℝ) else 0) (Finset.mem_univ y)]
            congr 1
            exact Finset.sum_eq_single z
              (fun t ht htz ↦ by
                have hty : t ≠ y := (Finset.mem_erase.1 ht).1
                split_ifs <;> simp [h0 t hty htz])
              (fun hc ↦ absurd (Finset.mem_erase.2 ⟨hzy_ne, Finset.mem_univ z⟩) hc)
          rw [hsplit, hweights.1, hweights.2]
          simp only [Fin.le_def]
          by_cases hsy : s.1 ≤ y.1 <;> by_cases hsz : s.1 ≤ z.1 <;> simp [hsy, hsz] <;> ring
        rw [hπ_eq_v]
        exact hV c₁.1 c₂.1 y.1 z.1 c₁.2 c₂.2 y.2 z.2 hyz hlt1 hlt2

/-- **Convexity Reduction Corollary**: if all triples
`(U_{x₁}, U_{x₂}, U_{x₃})` with `x₁ + x₂ + x₃ = 2(p - 1)` and all triples
`(U_{x₁}, U_{x₂}, V_{y, z, 2(p - 1) - x₁ - x₂})` with `x₁ + x₂ + y < 2(p - 1) < x₁ + x₂ + z`
are compatible, then any triple of decreasing distributions on `Fin p` with expectations summing to
`p - 1` is compatible. -/
theorem compatibleFin_of_uniform_and_vMix {p : ℕ} (hp : 1 ≤ p)
    (hU : ∀ x₁ x₂ x₃ : ℕ, ∀ (hx₁ : x₁ < p) (hx₂ : x₂ < p) (hx₃ : x₃ < p),
      x₁ + x₂ + x₃ = 2 * (p - 1) →
      AreCompatibleFin (uniformIicPMF p hp x₁ hx₁) (uniformIicPMF p hp x₂ hx₂)
        (uniformIicPMF p hp x₃ hx₃))
    (hV : ∀ x₁ x₂ y z : ℕ, ∀ (hx₁ : x₁ < p) (hx₂ : x₂ < p) (hy : y < p) (hz : z < p)
      (hlo : x₁ + x₂ + y < 2 * (p - 1)) (hhi : 2 * (p - 1) < x₁ + x₂ + z),
      AreCompatibleFin (uniformIicPMF p hp x₁ hx₁) (uniformIicPMF p hp x₂ hx₂)
        (vMixPMF p hp y z hy hz (by omega) (((2 * (p - 1) : ℕ) : ℝ) - x₁ - x₂)
          (cast_le_sub_sub hlo.le) (cast_sub_sub_le hhi.le)))
    {π₁ π₂ π₃ : PMF (Fin p)} (h₁ : IsDecreasingFinPMF π₁) (h₂ : IsDecreasingFinPMF π₂)
    (h₃ : IsDecreasingFinPMF π₃)
    (hexp : pmfExpectFin π₁ + pmfExpectFin π₂ + pmfExpectFin π₃ = (p : ℝ) - 1) :
    AreCompatibleFin π₁ π₂ π₃ := by
  obtain ⟨φ₁, rfl⟩ := exists_hatPMF_eq_of_isDecreasingFinPMF h₁
  obtain ⟨φ₂, rfl⟩ := exists_hatPMF_eq_of_isDecreasingFinPMF h₂
  obtain ⟨φ₃, rfl⟩ := exists_hatPMF_eq_of_isDecreasingFinPMF h₃
  rw [pmfExpectFin_hatPMF, pmfExpectFin_hatPMF, pmfExpectFin_hatPMF] at hexp
  have hφ_exp : pmfExpectFin φ₁ + pmfExpectFin φ₂ + pmfExpectFin φ₃ = 2 * ((p : ℝ) - 1) := by
    linarith
  let φ : Fin 3 → PMF (Fin p) := ![φ₁, φ₂, φ₃]
  obtain ⟨m, w, ψ, hw_pos, hw_sum, hmix, hexp_j, htwo_j⟩ :=
    exists_convex_decomp_twoValued (fun s : Fin p ↦ (s.1 : ℝ)) 3 φ
  have hV' : ∀ x₁ x₂ y z : ℕ, ∀ (hx₁ : x₁ < p) (hx₂ : x₂ < p) (hy : y < p) (hz : z < p)
      (_ : y < z) (hlo : x₁ + x₂ + y < 2 * (p - 1)) (hhi : 2 * (p - 1) < x₁ + x₂ + z),
      AreCompatibleFin (uniformIicPMF p hp x₁ hx₁) (uniformIicPMF p hp x₂ hx₂)
        (vMixPMF p hp y z hy hz (by omega) (((2 * (p - 1) : ℕ) : ℝ) - x₁ - x₂)
          (cast_le_sub_sub hlo.le) (cast_sub_sub_le hhi.le)) :=
    fun x₁ x₂ y z hx₁ hx₂ hy hz _ hlo hhi ↦ hV x₁ x₂ y z hx₁ hx₂ hy hz hlo hhi
  have hcomp_j : ∀ j : Fin m, 0 < w j →
      ∃ μ : PMF (Fin p × Fin p × Fin p),
        μ.map (fun t ↦ t.1) = hatPMF (ψ j 0) ∧
        μ.map (fun t ↦ t.2.1) = hatPMF (ψ j 1) ∧
        μ.map (fun t ↦ t.2.2) = hatPMF (ψ j 2) ∧
        ∀ t ∈ μ.support, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = p - 1 := fun j _ ↦ by
    have hj_exp : pmfExpectFin (ψ j 0) + pmfExpectFin (ψ j 1) + pmfExpectFin (ψ j 2) =
        2 * ((p : ℝ) - 1) := by
      have hsum := hexp_j j
      simp only [Fin.sum_univ_three, φ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hsum
      simpa [pmfExpectFin_def] using hsum.trans hφ_exp
    have hcomp_fin : AreCompatibleFin (hatPMF (ψ j 0)) (hatPMF (ψ j 1)) (hatPMF (ψ j 2)) := by
      rcases htwo_j j with ⟨k, hpure, htwo⟩ | hpure_all
      · fin_cases k
        · obtain ⟨c₁, hc₁⟩ := hpure 1 (by decide)
          obtain ⟨c₂, hc₂⟩ := hpure 2 (by decide)
          rw [hc₁, hc₂] at hj_exp ⊢
          exact (compatible_of_pure_and_twoValued hp hU hV' c₂ c₁ (ψ j 0) htwo
            (by linarith)).symm₁₃
        · obtain ⟨c₀, hc₀⟩ := hpure 0 (by decide)
          obtain ⟨c₂, hc₂⟩ := hpure 2 (by decide)
          rw [hc₀, hc₂] at hj_exp ⊢
          exact (compatible_of_pure_and_twoValued hp hU hV' c₀ c₂ (ψ j 1) htwo
            (by linarith)).symm₂₃
        · obtain ⟨c₀, hc₀⟩ := hpure 0 (by decide)
          obtain ⟨c₁, hc₁⟩ := hpure 1 (by decide)
          rw [hc₀, hc₁] at hj_exp ⊢
          exact compatible_of_pure_and_twoValued hp hU hV' c₀ c₁ (ψ j 2) htwo hj_exp
      · obtain ⟨c₀, hc₀⟩ := hpure_all 0
        obtain ⟨c₁, hc₁⟩ := hpure_all 1
        obtain ⟨c₂, hc₂⟩ := hpure_all 2
        rw [hc₀, hc₁, hc₂] at hj_exp ⊢
        exact compatible_of_pure_and_twoValued hp hU hV' c₀ c₁ (PMF.pure c₂)
          (isAtMostTwoValued_pure c₂) hj_exp
    obtain ⟨μ, c, hm₁, hm₂, hm₃, hc⟩ := hcomp_fin
    have hcex := eq_pmfExpectFin_add_of_areCompatibleFin hm₁ hm₂ hm₃ hc
    rw [pmfExpectFin_hatPMF, pmfExpectFin_hatPMF, pmfExpectFin_hatPMF] at hcex
    have hceqp : c = p - 1 := by
      have hp1 : ((p : ℝ) - 1) = ((p - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
      have : (c : ℝ) = ((p - 1 : ℕ) : ℝ) := by rw [← hp1]; linarith
      exact_mod_cast this
    exact ⟨μ, hm₁, hm₂, hm₃, fun t ht ↦ hceqp ▸ hc t ht⟩
  refine areCompatibleFin_convex_comb (p - 1) w (fun j ↦ (hw_pos j).le) hw_sum
    (fun j ↦ hatPMF (ψ j 0)) (fun j ↦ hatPMF (ψ j 1)) (fun j ↦ hatPMF (ψ j 2)) hcomp_j
    (hatPMF φ₁) (hatPMF φ₂) (hatPMF φ₃)
    (hatPMF_convex_comb w φ₁ (fun j ↦ ψ j 0) (hmix 0))
    (hatPMF_convex_comb w φ₂ (fun j ↦ ψ j 1) (hmix 1))
    (hatPMF_convex_comb w φ₃ (fun j ↦ ψ j 2) (hmix 2))

end CompatibilityConvexity

end Papers.arxiv_1608_05740
