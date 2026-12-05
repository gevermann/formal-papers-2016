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

public import Papers.arxiv_1608_05740.SimpleDistributions

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# The Induction Step and Remaining Uniform-Mixture Case (`arXiv:1608.05740`)

This module formalizes Sections 3 ("The Induction Step") and 4 ("The remaining case") of
Luke Pebody's *Proof of a Conjecture of Kleinberg-Sawin-Speyer* (`arXiv:1608.05740`,
*Discrete Analysis* 2018:13).

## Main declarations

- **Section 3 ("The Induction Step")**:
  - `pmfExpectFin_le_half_add_tail`: for any decreasing `π : PMF (Fin p)` and `t < p`,
    `E(π) ≤ t / 2 + (p / 2) * P(π > t)`.
  - `prob_zero_le_tail_add_tail` (Lemma 7):
    `P(π₁ = 0) ≤ P(π₂ > t) + P(π₃ ≥ p - 1 - t)` for decreasing `π₁, π₂, π₃` with expectations
    summing to `p - 1`.
  - `compatibleFin_of_pred_of_last_zero` (Corollary 8): lifting compatibility from
    `Fin (p - 1)` to `Fin p` whenever `π₂ (p - 1) = 0` and `π₃ (p - 1) = 0`.
- **Section 4 ("The remaining case")**:
  - `exists_uniform_sum_uniform`, `uniformIicNatPMF`, `exists_uniform_sum_uniform_nat`
    (Lemma 9): hypergeometric coupling of `U_m`, `U_n` summing to `U_{m + n}`.
  - `compatibleFin_lastcase` (Corollary 10): compatibility of `U_i`, `U_{p - 1}`, and
    `V_{j, p - 1, p - 1 - i}` for `i + j < p - 1`.

## Source correspondence

In `pebody.tex`:
- Lemma 7: `prob_zero_le_tail_add_tail`.
- Corollary 8: `compatibleFin_of_pred_of_last_zero`.
- Lemma 9: `exists_uniform_sum_uniform`, `exists_uniform_sum_uniform_nat`.
- Corollary 10: `compatibleFin_lastcase`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset

namespace Papers.arxiv_1608_05740

/-! ### Part A: Marginal Helpers and The Induction Step (Lemma 7, Corollary 8) -/

section InductionStep

private lemma toReal_map_fst_triple {p : ℕ} (μ : PMF (Fin p × Fin p × Fin p)) (s : Fin p) :
    ((μ.map (fun t ↦ t.1)) s).toReal = ∑ b : Fin p, ∑ c : Fin p, (μ (s, b, c)).toReal := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun t _ ↦ by
    split_ifs <;> simp [PMF.apply_ne_top]]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by simp
  · intro x _ hx; refine Finset.sum_eq_zero fun t₂ _ ↦ by simp [hx.symm]
  · intro hc; exact absurd (Finset.mem_univ s) hc

private lemma toReal_map_snd_triple {p : ℕ} (μ : PMF (Fin p × Fin p × Fin p)) (s : Fin p) :
    ((μ.map (fun t ↦ t.2.1)) s).toReal = ∑ a : Fin p, ∑ c : Fin p, (μ (a, s, c)).toReal := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun t _ ↦ by
    split_ifs <;> simp [PMF.apply_ne_top]]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun c _ ↦ by simp
  · intro y _ hy; refine Finset.sum_eq_zero fun c _ ↦ by simp [hy.symm]
  · intro hc; exact absurd (Finset.mem_univ s) hc

private lemma toReal_map_thd_triple {p : ℕ} (μ : PMF (Fin p × Fin p × Fin p)) (s : Fin p) :
    ((μ.map (fun t ↦ t.2.2)) s).toReal = ∑ a : Fin p, ∑ b : Fin p, (μ (a, b, s)).toReal := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun t _ ↦ by
    split_ifs <;> simp [PMF.apply_ne_top]]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · simp
  · intro z _ hz; simp [hz.symm]
  · intro hc; exact absurd (Finset.mem_univ s) hc

private lemma sum_upIdx_eq_erase_zero {p : ℕ} (hp : 1 ≤ p) (φ : Fin p → ℝ) :
    ∑ j : Fin (p - 1), φ ⟨j.1 + 1, by omega⟩ =
      ∑ k ∈ Finset.univ.erase (⟨0, hp⟩ : Fin p), φ k := by
  refine Finset.sum_bij (fun j _ ↦ ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_ ?_
  · intro j _
    refine Finset.mem_erase.2 ⟨fun h ↦ by
      have hv := congrArg Fin.val h; exact absurd hv (by simp), Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ heq
    rw [Fin.ext_iff] at heq ⊢; dsimp at heq; omega
  · intro k hk
    have hk0 : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.1 hk).1 (Fin.ext h)
    exact ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro _ _; rfl

private lemma sum_loIdx_eq_erase_last {p : ℕ} (hp : 1 ≤ p) (φ : Fin p → ℝ) :
    ∑ j : Fin (p - 1), φ ⟨j.1, by omega⟩ =
      ∑ k ∈ Finset.univ.erase (⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ : Fin p), φ k := by
  refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
  · intro j _
    refine Finset.mem_erase.2 ⟨fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; have := j.2; omega, Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ heq
    rw [Fin.ext_iff] at heq ⊢; exact heq
  · intro k hk
    have hkl : k.1 ≠ p - 1 := fun h ↦ (Finset.mem_erase.1 hk).1 (Fin.ext h)
    exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

private lemma antitone_weighted_sum_Icc {a b : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i j : ℕ, a ≤ i → i ≤ j → j ≤ b → f j ≤ f i) :
    ∑ k ∈ Finset.Icc a b, f k * (k : ℝ) ≤
      (((a : ℝ) + (b : ℝ)) / 2) * ∑ k ∈ Finset.Icc a b, f k := by
  have hrev : ∑ k ∈ Finset.Icc a b, f k * (k : ℝ) =
      ∑ k ∈ Finset.Icc a b, f (a + b - k) * ((a + b - k : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ a + b - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨a + b - k, Finset.mem_Icc.2 (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      rw [show a + b - (a + b - k) = k by omega]
  have hrev_f : ∑ k ∈ Finset.Icc a b, f k = ∑ k ∈ Finset.Icc a b, f (a + b - k) := by
    refine Finset.sum_bij (fun k _ ↦ a + b - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨a + b - k, Finset.mem_Icc.2 (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      rw [show a + b - (a + b - k) = k by omega]
  have hpair : ∑ k ∈ Finset.Icc a b, (f k * (k : ℝ) + f (a + b - k) * ((a + b - k : ℕ) : ℝ)) ≤
      (((a : ℝ) + (b : ℝ)) / 2) * ∑ k ∈ Finset.Icc a b, (f k + f (a + b - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hcast : ((a + b - k : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ a + b), Nat.cast_add]
    rw [hcast]
    have hsign : (f k - f (a + b - k)) * ((k : ℝ) - ((a : ℝ) + (b : ℝ)) / 2) ≤ 0 := by
      rcases le_or_gt (2 * k) (a + b) with hle | hgt
      · have hf_ge : f (a + b - k) ≤ f k := hf k (a + b - k) hk.1 (by omega) (by omega)
        have hlin : (k : ℝ) - ((a : ℝ) + (b : ℝ)) / 2 ≤ 0 := by
          have : (2 * k : ℝ) ≤ (a + b : ℝ) := by exact_mod_cast hle
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hf_ge) hlin
      · have hf_le : f k ≤ f (a + b - k) := hf (a + b - k) k (by omega) (by omega) hk.2
        have hlin : 0 ≤ (k : ℝ) - ((a : ℝ) + (b : ℝ)) / 2 := by
          have : (a + b : ℝ) < (2 * k : ℝ) := by exact_mod_cast hgt
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hf_le) hlin
    linarith
  rw [Finset.sum_add_distrib, ← hrev, Finset.sum_add_distrib, ← hrev_f] at hpair
  linarith

/-- For any decreasing distribution `π : PMF (Fin p)` and `t < p`,
`E(π) ≤ t / 2 + (p / 2) * P(π > t)`. -/
theorem pmfExpectFin_le_half_add_tail {p : ℕ} {π : PMF (Fin p)}
    (hπ : IsDecreasingFinPMF π) {t : ℕ} (ht : t < p) :
    pmfExpectFin π ≤ (t : ℝ) / 2 + (p : ℝ) / 2 *
      ∑ j : Fin p, if t < j.1 then (π j).toReal else 0 := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < p then (π ⟨k, hk⟩).toReal else 0
  have hf_anti : ∀ i j : ℕ, 0 ≤ i → i ≤ j → j ≤ p - 1 → f j ≤ f i := fun i j _ hij hjp ↦ by
    have hi : i < p := by omega
    have hj : j < p := by omega
    dsimp [f]; simp only [hi, hj, dite_true]
    exact hπ.toReal_antitone (Fin.le_def.2 hij)
  have hexp : pmfExpectFin π = ∑ k ∈ Finset.range p, f k * (k : ℝ) := by
    rw [pmfExpectFin_def, ← Fin.sum_univ_eq_sum_range (fun k ↦ f k * (k : ℝ)) p]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]; simp [j.2]
  have hsplit_exp : ∑ k ∈ Finset.range p, f k * (k : ℝ) =
      (∑ k ∈ Finset.Icc 0 t, f k * (k : ℝ)) +
      ∑ k ∈ Finset.Icc (t + 1) (p - 1), f k * (k : ℝ) := by
    have hr : Finset.range p = Finset.Icc 0 t ∪ Finset.Icc (t + 1) (p - 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hd : Disjoint (Finset.Icc 0 t) (Finset.Icc (t + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      rw [Finset.mem_Icc] at h1 h2; omega
    rw [hr, Finset.sum_union hd]
  have h1 : ∑ k ∈ Finset.Icc 0 t, f k * (k : ℝ) ≤
      (((0 : ℝ) + (t : ℝ)) / 2) * ∑ k ∈ Finset.Icc 0 t, f k := by
    simpa using antitone_weighted_sum_Icc fun i j hi hij hjt ↦ hf_anti i j hi hij (by omega)
  have h2 : ∑ k ∈ Finset.Icc (t + 1) (p - 1), f k * (k : ℝ) ≤
      (((t + 1 : ℝ) + (p - 1 : ℝ)) / 2) * ∑ k ∈ Finset.Icc (t + 1) (p - 1), f k := by
    by_cases htp : t + 1 ≤ p - 1
    · have h := antitone_weighted_sum_Icc (a := t + 1) (b := p - 1) fun i j hi hij hjp ↦
        hf_anti i j (by omega) hij hjp
      simpa [Nat.cast_sub (by omega : 1 ≤ p)] using h
    · have he : Finset.Icc (t + 1) (p - 1) = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp [he]
  have htail_eq : ∑ k ∈ Finset.Icc (t + 1) (p - 1), f k =
      ∑ j : Fin p, if t < j.1 then (π j).toReal else 0 := by
    have hfil : (Finset.range p).filter (fun k ↦ t < k) = Finset.Icc (t + 1) (p - 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [← hfil, Finset.sum_filter,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ if t < k then f k else 0) p]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]; simp [j.2]
  have hsum_all : (∑ k ∈ Finset.Icc 0 t, f k) + ∑ k ∈ Finset.Icc (t + 1) (p - 1), f k = 1 := by
    have hr : Finset.range p = Finset.Icc 0 t ∪ Finset.Icc (t + 1) (p - 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hd : Disjoint (Finset.Icc 0 t) (Finset.Icc (t + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      rw [Finset.mem_Icc] at h1 h2; omega
    rw [← Finset.sum_union hd, ← hr, ← Fin.sum_univ_eq_sum_range f p]
    have hf_eq : (∑ j : Fin p, f j.1) = ∑ j : Fin p, (π j).toReal :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; simp [j.2]
    rw [hf_eq, PMF.sum_toReal_eq_one π]
  rw [hexp, hsplit_exp]
  have hSlo :
      ∑ k ∈ Finset.Icc 0 t, f k = 1 - ∑ j : Fin p, if t < j.1 then (π j).toReal else 0 := by
    linarith [hsum_all, htail_eq]
  have h1' : ∑ k ∈ Finset.Icc 0 t, f k * (k : ℝ) ≤
      ((t : ℝ) / 2) * (1 - ∑ j : Fin p, if t < j.1 then (π j).toReal else 0) := by
    simpa [hSlo] using h1
  have h2' : ∑ k ∈ Finset.Icc (t + 1) (p - 1), f k * (k : ℝ) ≤
      (((t : ℝ) + (p : ℝ)) / 2) * ∑ j : Fin p, if t < j.1 then (π j).toReal else 0 := by
    rw [htail_eq] at h2
    linarith
  linarith

/-- **Tail Inequality**: if `π₁, π₂, π₃` are decreasing distributions on
`Fin p` with expectations summing to `p - 1`, then for every integer `0 ≤ t < p`,
`P(π₁ = 0) ≤ P(π₂ > t) + P(π₃ ≥ p - 1 - t)`. -/
theorem prob_zero_le_tail_add_tail {p : ℕ} (hp : 1 ≤ p)
    {π₁ π₂ π₃ : PMF (Fin p)} (h₁ : IsDecreasingFinPMF π₁) (h₂ : IsDecreasingFinPMF π₂)
    (h₃ : IsDecreasingFinPMF π₃)
    (hexp : pmfExpectFin π₁ + pmfExpectFin π₂ + pmfExpectFin π₃ = (p : ℝ) - 1)
    {t : ℕ} (ht : t < p) :
    (π₁ ⟨0, hp⟩).toReal ≤
      (∑ j : Fin p, if t < j.1 then (π₂ j).toReal else 0) +
      (∑ j : Fin p, if p - 1 - t ≤ j.1 then (π₃ j).toReal else 0) := by
  by_cases htp : t = p - 1
  · subst htp
    have h3_one : (∑ j : Fin p, if p - 1 - (p - 1) ≤ j.1 then (π₃ j).toReal else 0) = 1 := by
      simp [PMF.sum_toReal_eq_one π₃]
    have h1_le : (π₁ ⟨0, hp⟩).toReal ≤ 1 := by
      have hle := Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg (a := π₁ j))
        (Finset.mem_univ (⟨0, hp⟩ : Fin p))
      rwa [PMF.sum_toReal_eq_one π₁] at hle
    have h2_nn : 0 ≤ ∑ j : Fin p, if p - 1 < j.1 then (π₂ j).toReal else 0 :=
      Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
    linarith
  · have ht_lt : t < p - 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (by omega)) htp
    have ht3 : p - 2 - t < p := by omega
    have hb1 := pmfExpectFin_le_half_add_tail h₁ (t := 0) hp
    have hb2 := pmfExpectFin_le_half_add_tail h₂ ht
    have hb3 := pmfExpectFin_le_half_add_tail h₃ ht3
    have h1_eq : (∑ j : Fin p, if 0 < j.1 then (π₁ j).toReal else 0) =
        1 - (π₁ ⟨0, hp⟩).toReal := by
      have hsplit : ∑ j : Fin p, (π₁ j).toReal =
          (π₁ ⟨0, hp⟩).toReal + ∑ j : Fin p, if 0 < j.1 then (π₁ j).toReal else 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (π₁ j).toReal)
          (Finset.mem_univ ⟨0, hp⟩)]
        congr 1
        rw [← Finset.sum_filter]
        have hfil : Finset.univ.filter (fun j : Fin p ↦ 0 < j.1) =
            Finset.univ.erase ⟨0, hp⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            Fin.ext_iff]
          exact ⟨fun h ↦ ⟨h.ne', trivial⟩, fun h ↦ Nat.pos_of_ne_zero h.1⟩
        rw [hfil]
      linarith [PMF.sum_toReal_eq_one π₁]
    have h3_eq : (∑ j : Fin p, if p - 2 - t < j.1 then (π₃ j).toReal else 0) =
        ∑ j : Fin p, if p - 1 - t ≤ j.1 then (π₃ j).toReal else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hiff : p - 2 - t < j.1 ↔ p - 1 - t ≤ j.1 := by omega
        simp [hiff]
    have hcast : ((p - 2 - t : ℕ) : ℝ) = (p : ℝ) - 2 - (t : ℝ) := by
      rw [Nat.cast_sub (by omega : t ≤ p - 2), Nat.cast_sub (by omega : 2 ≤ p)]
      norm_num
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hcomb : (p : ℝ) - 1 ≤ ((p : ℝ) - 2) / 2 + ((p : ℝ) / 2) *
        ((1 - (π₁ ⟨0, hp⟩).toReal) +
         (∑ j : Fin p, if t < j.1 then (π₂ j).toReal else 0) +
         (∑ j : Fin p, if p - 1 - t ≤ j.1 then (π₃ j).toReal else 0)) := by
      rw [h1_eq] at hb1
      rw [h3_eq, hcast] at hb3
      linarith
    have hmul : (p : ℝ) / 2 ≤ ((p : ℝ) / 2) *
        ((1 - (π₁ ⟨0, hp⟩).toReal) +
         (∑ j : Fin p, if t < j.1 then (π₂ j).toReal else 0) +
         (∑ j : Fin p, if p - 1 - t ≤ j.1 then (π₃ j).toReal else 0)) := by
      linarith
    have hdiv : 1 ≤ (1 - (π₁ ⟨0, hp⟩).toReal) +
        (∑ j : Fin p, if t < j.1 then (π₂ j).toReal else 0) +
        (∑ j : Fin p, if p - 1 - t ≤ j.1 then (π₃ j).toReal else 0) := by
      nlinarith
    linarith

private lemma intermediate_value_min_sum {p : ℕ} (a b : Fin p → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) (ha1 : ∀ k, a k ≤ 1) (target : ℝ)
    (ht0 : 0 ≤ target) (ht_le : target ≤ ∑ k : Fin p, min (a k) (b k)) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ (∑ k : Fin p, min (min (a k) (b k)) x) = target := by
  let F : ℝ → ℝ := fun x ↦ ∑ k : Fin p, min (min (a k) (b k)) x
  have hF_cont : Continuous F := by
    have hgen : ∀ S : Finset (Fin p),
        Continuous fun x : ℝ ↦ ∑ k ∈ S, min (min (a k) (b k)) x := by
      intro S; induction S using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert k S hk ih =>
        have hstep : Continuous fun x : ℝ ↦
            min (min (a k) (b k)) x + ∑ j ∈ S, min (min (a j) (b j)) x :=
          (continuous_const.min continuous_id).add ih
        simpa [Finset.sum_insert hk] using hstep
    exact hgen Finset.univ
  have hF0 : F 0 = 0 := Finset.sum_eq_zero fun k _ ↦ min_eq_right (le_min (ha k) (hb k))
  have hF1 : F 1 = ∑ k : Fin p, min (a k) (b k) :=
    Finset.sum_congr rfl fun k _ ↦ min_eq_left ((min_le_left _ _).trans (ha1 k))
  have hmem : target ∈ Set.Icc (F 0) (F 1) := ⟨by rw [hF0]; exact ht0, by rw [hF1]; exact ht_le⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc zero_le_one hF_cont.continuousOn hmem
  exact ⟨x, hx_mem.1, hx_mem.2, hx_eq⟩

private lemma two_le_of_last_zero {p : ℕ} (hp : 1 ≤ p) {π : PMF (Fin p)}
    (hlast : π ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ = 0) : 2 ≤ p := by
  by_contra hlt
  have hp1 : p = 1 := by omega
  subst hp1
  have h0 : π 0 = 0 := by convert hlast
  have hsum := PMF.sum_toReal_eq_one π
  rw [Fin.sum_univ_one] at hsum
  simp [h0] at hsum

/-- Normalization sum for `PMF (Fin n)` from nonnegative weights summing to `1`. -/
private lemma sum_ofReal_eq_one {n : ℕ} {w : Fin n → ℝ} (hw_nn : ∀ i : Fin n, 0 ≤ w i)
    (hw_sum : ∑ i : Fin n, w i = 1) :
    ∑ i : Fin n, ENNReal.ofReal (w i) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i, hw_sum, ENNReal.ofReal_one]

/-- **Inductive Compatibility Step**: if all triples of decreasing
distributions on `Fin (p - 1)` with expectations summing to `p - 2` are compatible, then any
triple `π₁, π₂, π₃` of decreasing distributions on `Fin p` with expectations summing to `p - 1`
and `π₂ (p - 1) = π₃ (p - 1) = 0` is compatible. -/
theorem compatibleFin_of_pred_of_last_zero {p : ℕ} (hp : 1 ≤ p)
    (hpred : ∀ (q₁ q₂ q₃ : PMF (Fin (p - 1))),
      IsDecreasingFinPMF q₁ → IsDecreasingFinPMF q₂ → IsDecreasingFinPMF q₃ →
      pmfExpectFin q₁ + pmfExpectFin q₂ + pmfExpectFin q₃ = ((p - 1 : ℕ) : ℝ) - 1 →
      AreCompatibleFin q₁ q₂ q₃)
    {π₁ π₂ π₃ : PMF (Fin p)} (h₁ : IsDecreasingFinPMF π₁) (h₂ : IsDecreasingFinPMF π₂)
    (h₃ : IsDecreasingFinPMF π₃)
    (hexp : pmfExpectFin π₁ + pmfExpectFin π₂ + pmfExpectFin π₃ = (p : ℝ) - 1)
    (hlast₂ : π₂ ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ = 0)
    (hlast₃ : π₃ ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ = 0) :
    AreCompatibleFin π₁ π₂ π₃ := by
  classical
  have hp2 : 2 ≤ p := two_le_of_last_zero hp hlast₂
  let lastIdx : Fin p := ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
  let revIdx : Fin p → Fin p := fun k ↦ ⟨p - 1 - k.1, by omega⟩
  let a : Fin p → ℝ := fun k ↦ (π₂ k).toReal
  let b : Fin p → ℝ := fun k ↦ (π₃ (revIdx k)).toReal
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ ENNReal.toReal_nonneg
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ ENNReal.toReal_nonneg
  have ha_le1 : ∀ k, a k ≤ 1 := fun k ↦ by
    have hle := Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg (a := π₂ j))
      (Finset.mem_univ k)
    rwa [PMF.sum_toReal_eq_one π₂] at hle
  have ha_anti : Antitone a := h₂.toReal_antitone
  have hb_mono : Monotone b := fun k₁ k₂ hk ↦
    h₃.toReal_antitone (Fin.le_def.2 (Nat.sub_le_sub_left (Fin.le_def.1 hk) (p - 1)))
  have ha_last : a lastIdx = 0 := by simp [a, lastIdx, hlast₂]
  have hb_zero : b ⟨0, hp⟩ = 0 := by
    have hrev0 : revIdx ⟨0, hp⟩ = lastIdx := Fin.ext (by dsimp [revIdx, lastIdx])
    simp [b, hrev0, lastIdx, hlast₃]
  have hmin_ge : (π₁ ⟨0, hp⟩).toReal ≤ ∑ k : Fin p, min (a k) (b k) := by
    let Sgt : Finset (Fin p) := Finset.univ.filter fun k : Fin p ↦ b k < a k
    by_cases hSgt : Sgt.Nonempty
    · let tmax : Fin p := Sgt.max' hSgt
      have htmax_mem : tmax ∈ Sgt := Finset.max'_mem Sgt hSgt
      have htmax_gt : b tmax < a tmax := (Finset.mem_filter.1 htmax_mem).2
      have hk_lt : ∀ k : Fin p, k ≤ tmax → b k < a k := fun k hk ↦
        lt_of_le_of_lt (hb_mono hk) (lt_of_lt_of_le htmax_gt (ha_anti hk))
      have hk_ge : ∀ k : Fin p, tmax < k → a k ≤ b k := fun k hk ↦ by
        by_contra hlt
        have hmem : k ∈ Sgt := Finset.mem_filter.2 ⟨Finset.mem_univ k, not_le.1 hlt⟩
        exact absurd (Finset.le_max' Sgt k hmem) (not_le.2 hk)
      have hsplit : ∑ k : Fin p, min (a k) (b k) =
          (∑ k : Fin p, if tmax.1 < k.1 then a k else 0) +
          (∑ k : Fin p, if p - 1 - tmax.1 ≤ k.1 then (π₃ k).toReal else 0) := by
        have hleft : (∑ k : Fin p, min (a k) (b k)) =
            (∑ k : Fin p, if tmax.1 < k.1 then a k else 0) +
            ∑ k : Fin p, if k.1 ≤ tmax.1 then b k else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : tmax.1 < k.1
          · have hnle : ¬ k.1 ≤ tmax.1 := by omega
            simp [hk, hnle, min_eq_left (hk_ge k (Fin.lt_def.2 hk))]
          · have hle : k.1 ≤ tmax.1 := by omega
            simp [hk, hle, min_eq_right (hk_lt k (Fin.le_def.2 hle)).le]
        have hright : (∑ k : Fin p, if k.1 ≤ tmax.1 then b k else 0) =
            ∑ j : Fin p, if p - 1 - tmax.1 ≤ j.1 then (π₃ j).toReal else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun k _ ↦ revIdx k) ?_ ?_ ?_ ?_
          · intro k hk
            have hk_le : k.1 ≤ tmax.1 := (Finset.mem_filter.1 hk).2
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp [revIdx]; omega⟩
          · intro k₁ _ k₂ _ heq
            have heq' : p - 1 - k₁.1 = p - 1 - k₂.1 := congrArg Fin.val heq
            exact Fin.ext (by omega)
          · intro j hj
            have hj_ge : p - 1 - tmax.1 ≤ j.1 := (Finset.mem_filter.1 hj).2
            refine ⟨revIdx j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [revIdx]; omega⟩,
              Fin.ext (by dsimp [revIdx]; omega)⟩
          · intro _ _; rfl
        rw [hleft, hright]
      rw [hsplit]
      exact prob_zero_le_tail_add_tail hp h₁ h₂ h₃ hexp tmax.2
    · have hall : ∀ k : Fin p, a k ≤ b k := fun k ↦ by
        by_contra hlt
        exact hSgt ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, not_le.1 hlt⟩⟩
      have hsum_eq : ∑ k : Fin p, min (a k) (b k) = 1 := by
        simp_rw [fun k ↦ min_eq_left (hall k)]
        exact PMF.sum_toReal_eq_one π₂
      have h1_le : (π₁ ⟨0, hp⟩).toReal ≤ 1 := by
        have hle := Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg (a := π₁ j))
          (Finset.mem_univ ⟨0, hp⟩)
        rwa [PMF.sum_toReal_eq_one π₁] at hle
      linarith
  obtain ⟨x, hx0, _, hFx⟩ := intermediate_value_min_sum a b ha_nn hb_nn ha_le1
    (π₁ ⟨0, hp⟩).toReal ENNReal.toReal_nonneg hmin_ge
  let f : Fin p → ℝ := fun k ↦ min (min (a k) (b k)) x
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ le_min (le_min (ha_nn k) (hb_nn k)) hx0
  have hf_le_a : ∀ k, f k ≤ a k := fun k ↦ (min_le_left _ _).trans (min_le_left _ _)
  have hf_le_b : ∀ k, f k ≤ b k := fun k ↦ (min_le_left _ _).trans (min_le_right _ _)
  have hf_le_x : ∀ k, f k ≤ x := fun k ↦ min_le_right _ _
  have hf_last : f lastIdx = 0 := le_antisymm (ha_last ▸ hf_le_a lastIdx) (hf_nn lastIdx)
  have hf0 : f ⟨0, hp⟩ = 0 := le_antisymm (hb_zero ▸ hf_le_b ⟨0, hp⟩) (hf_nn ⟨0, hp⟩)
  let g₂ : Fin p → ℝ := fun k ↦ a k - f k
  let g₃ : Fin p → ℝ := fun k ↦ (π₃ k).toReal - f (revIdx k)
  have hg₂_nn : ∀ k, 0 ≤ g₂ k := fun k ↦ sub_nonneg.2 (hf_le_a k)
  have hg₃_nn : ∀ k, 0 ≤ g₃ k := fun k ↦ sub_nonneg.2 (hf_le_b (revIdx k) |>.trans_eq (by
    have hrr : revIdx (revIdx k) = k := Fin.ext (by dsimp [revIdx]; omega)
    simp [b, hrr]))
  have hg₂_last : g₂ lastIdx = 0 := by simp [g₂, ha_last, hf_last]
  have hg₃_last : g₃ lastIdx = 0 := by
    have hrev_last : revIdx lastIdx = ⟨0, hp⟩ := Fin.ext (by dsimp [revIdx, lastIdx]; omega)
    simp [g₃, lastIdx, hlast₃, hrev_last, hf0]
  have hg₂_anti : Antitone g₂ := fun k₁ k₂ hk ↦ by
    dsimp [g₂]
    rcases le_or_gt (f k₁) (f k₂) with hle | hgt
    · exact sub_le_sub (ha_anti hk) hle
    · have hf₂_eq : f k₂ = a k₂ := by
        have h1 : f k₂ < b k₂ := hgt.trans_le ((hf_le_b k₁).trans (hb_mono hk))
        have h2 : f k₂ < x := hgt.trans_le (hf_le_x k₁)
        rcases min_cases (min (a k₂) (b k₂)) x with ⟨hm, _⟩ | ⟨hm, _⟩
        · rcases min_cases (a k₂) (b k₂) with ⟨hm2, _⟩ | ⟨hm2, _⟩
          · exact hm.trans hm2
          · exact absurd (hm.trans hm2) h1.ne
        · exact absurd hm h2.ne
      simp [hf₂_eq, sub_nonneg.2 (hf_le_a k₁)]
  have hg₃_anti : Antitone g₃ := fun k₁ k₂ hk ↦ by
    dsimp [g₃]
    have hk_rev : revIdx k₂ ≤ revIdx k₁ :=
      Fin.le_def.2 (Nat.sub_le_sub_left (Fin.le_def.1 hk) (p - 1))
    rcases le_or_gt (f (revIdx k₁)) (f (revIdx k₂)) with hle | hgt
    · exact sub_le_sub (h₃.toReal_antitone hk) hle
    · have hf₂_eq : f (revIdx k₂) = (π₃ k₂).toReal := by
        have h1 : f (revIdx k₂) < a (revIdx k₂) :=
          hgt.trans_le ((hf_le_a (revIdx k₁)).trans (ha_anti hk_rev))
        have h2 : f (revIdx k₂) < x := hgt.trans_le (hf_le_x (revIdx k₁))
        have hrr : revIdx (revIdx k₂) = k₂ := Fin.ext (by dsimp [revIdx]; omega)
        rcases min_cases (min (a (revIdx k₂)) (b (revIdx k₂))) x with ⟨hm, _⟩ | ⟨hm, _⟩
        · rcases min_cases (a (revIdx k₂)) (b (revIdx k₂)) with ⟨hm2, _⟩ | ⟨hm2, _⟩
          · exact absurd (hm.trans hm2) h1.ne
          · exact (hm.trans hm2).trans (by dsimp [b]; rw [hrr])
        · exact absurd hm h2.ne
      have hrr₁ : revIdx (revIdx k₁) = k₁ := Fin.ext (by dsimp [revIdx]; omega)
      have hle₁ : f (revIdx k₁) ≤ (π₃ k₁).toReal := by
        simpa [b, hrr₁] using hf_le_b (revIdx k₁)
      simp [hf₂_eq, sub_nonneg.2 hle₁]
  have hf_rev_sum : ∑ j : Fin p, f (revIdx j) = (π₁ ⟨0, hp⟩).toReal := by
    rw [← hFx]
    refine Finset.sum_bij (fun j _ ↦ revIdx j) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ heq ↦ Fin.ext (by
        have := congrArg Fin.val heq; dsimp [revIdx] at this; omega))
      (fun k _ ↦ ⟨revIdx k, Finset.mem_univ _, Fin.ext (by dsimp [revIdx]; omega)⟩)
      (fun _ _ ↦ rfl)
  by_cases hp1_one : (π₁ ⟨0, hp⟩).toReal = 1
  · have hsum_f1 : ∑ k : Fin p, f k = 1 := hFx.trans hp1_one
    have hg₂_zero : ∀ k : Fin p, g₂ k = 0 := fun k ↦ by
      have hsum0 : ∑ j : Fin p, g₂ j = 0 := by
        dsimp [g₂]; rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one π₂, hsum_f1, sub_self]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hg₂_nn j).1 hsum0 k (Finset.mem_univ k)
    have hg₃_zero : ∀ k : Fin p, g₃ k = 0 := fun k ↦ by
      have hsum0 : ∑ j : Fin p, g₃ j = 0 := by
        dsimp [g₃]
        rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one π₃, hf_rev_sum, hp1_one, sub_self]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hg₃_nn j).1 hsum0 k (Finset.mem_univ k)
    let μ : PMF (Fin p × Fin p × Fin p) :=
      PMF.ofFintype (fun t : Fin p × Fin p × Fin p ↦
        if t.1 = ⟨0, hp⟩ ∧ t.2.2 = revIdx t.2.1 then ENNReal.ofReal (f t.2.1) else 0) (by
        have hsum_t : (∑ t : Fin p × Fin p × Fin p,
            if t.1 = ⟨0, hp⟩ ∧ t.2.2 = revIdx t.2.1 then ENNReal.ofReal (f t.2.1) else 0) =
            ∑ k : Fin p, ENNReal.ofReal (f k) := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
          · simp_rw [Fintype.sum_prod_type, true_and]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_eq_single (revIdx k)]
            · simp
            · intro j _ hj; simp [hj]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · intro i _ hi; refine Finset.sum_eq_zero fun p₂ _ ↦ by simp [hi]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [hsum_t, sum_ofReal_eq_one hf_nn hsum_f1])
    have hm1 : μ.map (fun t ↦ t.1) = π₁ := by
      ext s
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        toReal_map_fst_triple]
      by_cases hs0 : s = ⟨0, hp⟩
      · subst hs0
        have hrow : ∀ k : Fin p, (∑ c : Fin p, (μ (⟨0, hp⟩, k, c)).toReal) = f k := fun k ↦ by
          rw [Finset.sum_eq_single (revIdx k)]
          · simp [μ, ENNReal.toReal_ofReal (hf_nn k)]
          · intro c _ hc; simp [μ, hc]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        simp_rw [hrow]; rw [hsum_f1, hp1_one]
      · have hzero_s : (π₁ s).toReal = 0 := by
          have h1s : (π₁ ⟨0, hp⟩).toReal + (π₁ s).toReal ≤ 1 := by
            have hle := Finset.add_sum_erase Finset.univ (fun j : Fin p ↦ (π₁ j).toReal)
              (Finset.mem_univ (⟨0, hp⟩ : Fin p))
            have hsingle := Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg (a := π₁ j))
              (Finset.mem_erase.2 ⟨hs0, Finset.mem_univ s⟩)
            linarith [PMF.sum_toReal_eq_one π₁]
          linarith [ENNReal.toReal_nonneg (a := π₁ s)]
        rw [hzero_s]
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        simp [μ, hs0]
    have hm2 : μ.map (fun t ↦ t.2.1) = π₂ := by
      ext s
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        toReal_map_snd_triple, Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
      · rw [Finset.sum_eq_single (revIdx s)]
        · simp [μ, hf_nn s]
          have := hg₂_zero s; dsimp [g₂, a] at this; linarith
        · intro c _ hc; simp [μ, hc]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro i _ hi; refine Finset.sum_eq_zero fun c _ ↦ by simp [μ, hi]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hm3 : μ.map (fun t ↦ t.2.2) = π₃ := by
      ext s
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        toReal_map_thd_triple, Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
      · rw [Finset.sum_eq_single (revIdx s)]
        · have hrr : revIdx (revIdx s) = s := Fin.ext (by dsimp [revIdx]; omega)
          simp [μ, hrr, hf_nn (revIdx s)]
          have := hg₃_zero s; dsimp [g₃] at this; linarith
        · intro k _ hk
          have hk' : k.1 ≠ (revIdx s).1 := fun h1 ↦ hk (Fin.ext h1)
          dsimp [revIdx] at hk'
          have hne : s ≠ revIdx k := fun h ↦ hk' (by
            have hv := congrArg Fin.val h; dsimp [revIdx] at hv
            have := k.2; have := s.2; omega)
          simp [μ, hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro i _ hi; refine Finset.sum_eq_zero fun k _ ↦ by simp [μ, hi]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    refine ⟨μ, p - 1, hm1, hm2, hm3, fun t ht ↦ ?_⟩
    rw [PMF.mem_support_iff] at ht
    by_contra hne
    apply ht
    change (if t.1 = ⟨0, hp⟩ ∧ t.2.2 = revIdx t.2.1 then ENNReal.ofReal (f t.2.1) else 0) = 0
    split_ifs with hcond
    · exfalso; apply hne
      have h1 : t.1.1 = 0 := congrArg Fin.val hcond.1
      have h2 : t.2.2.1 = p - 1 - t.2.1.1 := congrArg Fin.val hcond.2
      omega
    · rfl
  · have hp1_le : (π₁ ⟨0, hp⟩).toReal ≤ 1 := by
      have hle := Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg (a := π₁ j))
        (Finset.mem_univ ⟨0, hp⟩)
      rwa [PMF.sum_toReal_eq_one π₁] at hle
    have hp1_lt : (π₁ ⟨0, hp⟩).toReal < 1 := lt_of_le_of_ne hp1_le hp1_one
    let r : ℝ := 1 - (π₁ ⟨0, hp⟩).toReal
    have hr_pos : 0 < r := sub_pos.2 hp1_lt
    let upIdx : Fin (p - 1) → Fin p := fun j ↦ ⟨j.1 + 1, by omega⟩
    let loIdx : Fin (p - 1) → Fin p := fun j ↦ ⟨j.1, by omega⟩
    have hsum1 : ∑ j : Fin (p - 1), (π₁ (upIdx j)).toReal = r := by
      have htot := Finset.add_sum_erase Finset.univ (fun k : Fin p ↦ (π₁ k).toReal)
        (Finset.mem_univ (⟨0, hp⟩ : Fin p))
      rw [PMF.sum_toReal_eq_one π₁] at htot
      rw [sum_upIdx_eq_erase_zero hp (fun k ↦ (π₁ k).toReal)]; linarith
    have hsum2 : ∑ j : Fin (p - 1), g₂ (loIdx j) = r := by
      have htot := Finset.add_sum_erase Finset.univ g₂ (Finset.mem_univ lastIdx)
      have hsum_g2 : ∑ k : Fin p, g₂ k = r := by
        dsimp [g₂]; rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one π₂, hFx]
      rw [sum_loIdx_eq_erase_last hp g₂]; linarith [hg₂_last]
    have hsum3 : ∑ j : Fin (p - 1), g₃ (loIdx j) = r := by
      have htot := Finset.add_sum_erase Finset.univ g₃ (Finset.mem_univ lastIdx)
      have hsum_g3 : ∑ k : Fin p, g₃ k = r := by
        dsimp [g₃]; rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one π₃, hf_rev_sum]
      rw [sum_loIdx_eq_erase_last hp g₃]; linarith [hg₃_last]
    let q₁ : PMF (Fin (p - 1)) := PMF.ofFintype
      (fun j ↦ ENNReal.ofReal ((π₁ (upIdx j)).toReal / r))
      (sum_ofReal_eq_one (fun j ↦ div_nonneg ENNReal.toReal_nonneg hr_pos.le) (by
        rw [← Finset.sum_div, hsum1, div_self hr_pos.ne']))
    let q₂ : PMF (Fin (p - 1)) := PMF.ofFintype
      (fun j ↦ ENNReal.ofReal (g₂ (loIdx j) / r))
      (sum_ofReal_eq_one (fun j ↦ div_nonneg (hg₂_nn _) hr_pos.le) (by
        rw [← Finset.sum_div, hsum2, div_self hr_pos.ne']))
    let q₃ : PMF (Fin (p - 1)) := PMF.ofFintype
      (fun j ↦ ENNReal.ofReal (g₃ (loIdx j) / r))
      (sum_ofReal_eq_one (fun j ↦ div_nonneg (hg₃_nn _) hr_pos.le) (by
        rw [← Finset.sum_div, hsum3, div_self hr_pos.ne']))
    have hq₁_toReal : ∀ j : Fin (p - 1), (q₁ j).toReal = (π₁ (upIdx j)).toReal / r := fun j ↦
      ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hr_pos.le)
    have hq₂_toReal : ∀ j : Fin (p - 1), (q₂ j).toReal = g₂ (loIdx j) / r := fun j ↦
      ENNReal.toReal_ofReal (div_nonneg (hg₂_nn _) hr_pos.le)
    have hq₃_toReal : ∀ j : Fin (p - 1), (q₃ j).toReal = g₃ (loIdx j) / r := fun j ↦
      ENNReal.toReal_ofReal (div_nonneg (hg₃_nn _) hr_pos.le)
    have hq₁_dec : IsDecreasingFinPMF q₁ := fun j₁ j₂ hj ↦ by
      rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        hq₁_toReal, hq₁_toReal]
      exact div_le_div_of_nonneg_right (h₁.toReal_antitone (Fin.le_def.2 (by
        dsimp [upIdx]; exact Nat.add_le_add_right (Fin.le_def.1 hj) 1))) hr_pos.le
    have hq₂_dec : IsDecreasingFinPMF q₂ := fun j₁ j₂ hj ↦ by
      rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        hq₂_toReal, hq₂_toReal]
      exact div_le_div_of_nonneg_right (hg₂_anti (Fin.le_def.2 (Fin.le_def.1 hj))) hr_pos.le
    have hq₃_dec : IsDecreasingFinPMF q₃ := fun j₁ j₂ hj ↦ by
      rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        hq₃_toReal, hq₃_toReal]
      exact div_le_div_of_nonneg_right (hg₃_anti (Fin.le_def.2 (Fin.le_def.1 hj))) hr_pos.le
    have hq_exp1 : r * pmfExpectFin q₁ = pmfExpectFin π₁ - r := by
      rw [pmfExpectFin_def]
      simp_rw [hq₁_toReal]
      have hmul : r * ∑ j : Fin (p - 1), ((π₁ (upIdx j)).toReal / r) * (j.1 : ℝ) =
          ∑ j : Fin (p - 1), (π₁ (upIdx j)).toReal * (j.1 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hr_pos.ne']
      have hbij : ∑ j : Fin (p - 1), (π₁ (upIdx j)).toReal * ((j.1 : ℝ) + 1) = pmfExpectFin π₁ := by
        rw [pmfExpectFin_def, ← Finset.add_sum_erase Finset.univ
          (fun k : Fin p ↦ (π₁ k).toReal * (k.1 : ℝ)) (Finset.mem_univ (⟨0, hp⟩ : Fin p))]
        simp only [Nat.cast_zero, mul_zero, zero_add]
        have hcast : ∀ j : Fin (p - 1), (π₁ (upIdx j)).toReal * ((j.1 : ℝ) + 1) =
            (π₁ (upIdx j)).toReal * ((upIdx j).1 : ℝ) := fun j ↦ by
          dsimp [upIdx]; push_cast; rfl
        simp_rw [hcast]
        exact sum_upIdx_eq_erase_zero hp (fun k ↦ (π₁ k).toReal * (k.1 : ℝ))
      have hsplit : ∑ j : Fin (p - 1), (π₁ (upIdx j)).toReal * ((j.1 : ℝ) + 1) =
          (∑ j : Fin (p - 1), (π₁ (upIdx j)).toReal * (j.1 : ℝ)) +
          ∑ j : Fin (p - 1), (π₁ (upIdx j)).toReal := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      linarith
    have hq_exp2 : r * pmfExpectFin q₂ = pmfExpectFin π₂ - ∑ k : Fin p, f k * (k.1 : ℝ) := by
      rw [pmfExpectFin_def]
      simp_rw [hq₂_toReal]
      have hmul : r * ∑ j : Fin (p - 1), (g₂ (loIdx j) / r) * (j.1 : ℝ) =
          ∑ j : Fin (p - 1), g₂ (loIdx j) * (j.1 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hr_pos.ne']
      have hfull : ∑ j : Fin (p - 1), g₂ (loIdx j) * (j.1 : ℝ) = ∑ k : Fin p, g₂ k * (k.1 : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun k : Fin p ↦ g₂ k * (k.1 : ℝ))
          (Finset.mem_univ lastIdx), hg₂_last, zero_mul, zero_add]
        exact sum_loIdx_eq_erase_last hp (fun k ↦ g₂ k * (k.1 : ℝ))
      rw [hmul, hfull]
      dsimp [g₂, a]; simp_rw [sub_mul, Finset.sum_sub_distrib, ← pmfExpectFin_def]
    have hq_exp3 : r * pmfExpectFin q₃ =
        pmfExpectFin π₃ - ∑ k : Fin p, f k * (((p - 1 : ℕ) : ℝ) - (k.1 : ℝ)) := by
      rw [pmfExpectFin_def]
      simp_rw [hq₃_toReal]
      have hmul : r * ∑ j : Fin (p - 1), (g₃ (loIdx j) / r) * (j.1 : ℝ) =
          ∑ j : Fin (p - 1), g₃ (loIdx j) * (j.1 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hr_pos.ne']
      have hfull : ∑ j : Fin (p - 1), g₃ (loIdx j) * (j.1 : ℝ) = ∑ k : Fin p, g₃ k * (k.1 : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun k : Fin p ↦ g₃ k * (k.1 : ℝ))
          (Finset.mem_univ lastIdx), hg₃_last, zero_mul, zero_add]
        exact sum_loIdx_eq_erase_last hp (fun k ↦ g₃ k * (k.1 : ℝ))
      have hrev_exp : ∑ k : Fin p, f (revIdx k) * (k.1 : ℝ) =
          ∑ k : Fin p, f k * (((p - 1 : ℕ) : ℝ) - (k.1 : ℝ)) := by
        refine Finset.sum_bij (fun k _ ↦ revIdx k) (fun _ _ ↦ Finset.mem_univ _)
          (fun k₁ _ k₂ _ heq ↦ Fin.ext (by
            have := congrArg Fin.val heq; dsimp [revIdx] at this; omega))
          (fun k _ ↦ ⟨revIdx k, Finset.mem_univ _, Fin.ext (by dsimp [revIdx]; omega)⟩)
          (fun k _ ↦ by
            congr 1; dsimp [revIdx]
            rw [Nat.cast_sub (by omega : k.1 ≤ p - 1)]; ring)
      rw [hmul, hfull]
      dsimp [g₃]; simp_rw [sub_mul, Finset.sum_sub_distrib, ← pmfExpectFin_def, hrev_exp]
    have hq_exp_sum :
        pmfExpectFin q₁ + pmfExpectFin q₂ + pmfExpectFin q₃ = ((p - 1 : ℕ) : ℝ) - 1 := by
      have hcomb_f : (∑ k : Fin p, f k * (k.1 : ℝ)) +
          (∑ k : Fin p, f k * (((p - 1 : ℕ) : ℝ) - (k.1 : ℝ))) =
          ((p - 1 : ℕ) : ℝ) * (π₁ ⟨0, hp⟩).toReal := by
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ k : Fin p, f k * (k.1 : ℝ) + f k * (((p - 1 : ℕ) : ℝ) - (k.1 : ℝ)) =
            ((p - 1 : ℕ) : ℝ) * f k := fun k ↦ by ring
        simp_rw [hterm]
        rw [← Finset.mul_sum, hFx]
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
      have hmul_eq : r * (pmfExpectFin q₁ + pmfExpectFin q₂ + pmfExpectFin q₃) =
          r * (((p - 1 : ℕ) : ℝ) - 1) := by
        calc r * (pmfExpectFin q₁ + pmfExpectFin q₂ + pmfExpectFin q₃)
            = r * pmfExpectFin q₁ + r * pmfExpectFin q₂ + r * pmfExpectFin q₃ := by ring
          _ = (pmfExpectFin π₁ + pmfExpectFin π₂ + pmfExpectFin π₃) - r -
              ((p - 1 : ℕ) : ℝ) * (π₁ ⟨0, hp⟩).toReal := by
                linarith [hq_exp1, hq_exp2, hq_exp3, hcomb_f]
          _ = ((p : ℝ) - 1) - r - ((p : ℝ) - 1) * (1 - r) := by rw [hexp, hp1]; dsimp [r]; ring
          _ = r * (((p - 1 : ℕ) : ℝ) - 1) := by rw [hp1]; ring
      exact mul_left_cancel₀ hr_pos.ne' hmul_eq
    obtain ⟨μ', c', hq1m, hq2m, hq3m, hc'⟩ := hpred q₁ q₂ q₃ hq₁_dec hq₂_dec hq₃_dec hq_exp_sum
    have hc'eq : c' = p - 2 := by
      have hc'r := eq_pmfExpectFin_add_of_areCompatibleFin hq1m hq2m hq3m hc'
      rw [hq_exp_sum] at hc'r
      have hp2c : ((p - 2 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_sub hp, Nat.cast_one]; push_cast; ring
      have : (c' : ℝ) = ((p - 2 : ℕ) : ℝ) := by rw [hp2c]; exact hc'r
      exact_mod_cast this
    let embed : Fin (p - 1) × Fin (p - 1) × Fin (p - 1) → Fin p × Fin p × Fin p :=
      fun t ↦ (upIdx t.1, loIdx t.2.1, loIdx t.2.2)
    let μ_emb : PMF (Fin p × Fin p × Fin p) := μ'.map embed
    let wFun : Fin p × Fin p × Fin p → ℝ≥0∞ := fun t ↦
      (if t.1 = ⟨0, hp⟩ ∧ t.2.2 = revIdx t.2.1 then ENNReal.ofReal (f t.2.1) else 0) +
      ENNReal.ofReal r * μ_emb t
    have hw_sum : ∑ t : Fin p × Fin p × Fin p, wFun t = 1 := by
      rw [Finset.sum_add_distrib]
      have hpart1 : (∑ t : Fin p × Fin p × Fin p,
          if t.1 = ⟨0, hp⟩ ∧ t.2.2 = revIdx t.2.1 then ENNReal.ofReal (f t.2.1) else 0) =
          ENNReal.ofReal (1 - r) := by
        have h1 : (∑ t : Fin p × Fin p × Fin p,
            if t.1 = ⟨0, hp⟩ ∧ t.2.2 = revIdx t.2.1 then ENNReal.ofReal (f t.2.1) else 0) =
            ∑ k : Fin p, ENNReal.ofReal (f k) := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
          · simp_rw [Fintype.sum_prod_type, true_and]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_eq_single (revIdx k)]
            · simp
            · intro c _ hc; simp [hc]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · intro i _ hi; refine Finset.sum_eq_zero fun t₂ _ ↦ by simp [hi]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hf_nn k), hFx]
        congr 1; dsimp [r]; ring
      have hpart2 : (∑ t : Fin p × Fin p × Fin p, ENNReal.ofReal r * μ_emb t) =
          ENNReal.ofReal r := by
        rw [← Finset.mul_sum, show (∑ t : Fin p × Fin p × Fin p, μ_emb t) = 1 from
          (tsum_fintype _).symm.trans μ_emb.tsum_coe, mul_one]
      have h1r_nn : 0 ≤ 1 - r := by dsimp [r]; linarith [ENNReal.toReal_nonneg (a := π₁ ⟨0, hp⟩)]
      rw [hpart1, hpart2, ← ENNReal.ofReal_add h1r_nn hr_pos.le, sub_add_cancel,
        ENNReal.ofReal_one]
    let μ : PMF (Fin p × Fin p × Fin p) := PMF.ofFintype wFun hw_sum
    have hw_toReal : ∀ t : Fin p × Fin p × Fin p, (μ t).toReal =
        (if t.1 = ⟨0, hp⟩ ∧ t.2.2 = revIdx t.2.1 then f t.2.1 else 0) + r * (μ_emb t).toReal :=
      fun t ↦ by
        have hne1 : (if t.1 = ⟨0, hp⟩ ∧ t.2.2 = revIdx t.2.1 then
            ENNReal.ofReal (f t.2.1) else 0) ≠ ∞ := by split_ifs <;> simp
        have hne2 : ENNReal.ofReal r * μ_emb t ≠ ∞ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)
        change ((if t.1 = ⟨0, hp⟩ ∧ t.2.2 = revIdx t.2.1 then
          ENNReal.ofReal (f t.2.1) else 0) + ENNReal.ofReal r * μ_emb t).toReal = _
        rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr_pos.le]
        congr 1
        split_ifs
        · exact ENNReal.toReal_ofReal (hf_nn t.2.1)
        · simp
    have hup_inj : Function.Injective upIdx := fun j₁ j₂ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [upIdx] at this; omega)
    have hlo_inj : Function.Injective loIdx := fun j₁ j₂ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [loIdx] at this; omega)
    have hmap_emb1 : μ_emb.map (fun t ↦ t.1) = q₁.map upIdx := by
      dsimp [μ_emb]; rw [PMF.map_comp, ← hq1m, PMF.map_comp]; rfl
    have hmap_emb2 : μ_emb.map (fun t ↦ t.2.1) = q₂.map loIdx := by
      dsimp [μ_emb]; rw [PMF.map_comp, ← hq2m, PMF.map_comp]; rfl
    have hmap_emb3 : μ_emb.map (fun t ↦ t.2.2) = q₃.map loIdx := by
      dsimp [μ_emb]; rw [PMF.map_comp, ← hq3m, PMF.map_comp]; rfl
    have hm1 : μ.map (fun t ↦ t.1) = π₁ := by
      ext s
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        toReal_map_fst_triple]
      simp_rw [hw_toReal, Finset.sum_add_distrib, ← Finset.mul_sum, ← toReal_map_fst_triple,
        hmap_emb1]
      have h1_part : (∑ b : Fin p, ∑ c : Fin p,
          if s = ⟨0, hp⟩ ∧ c = revIdx b then f b else 0) =
          if s = ⟨0, hp⟩ then (π₁ ⟨0, hp⟩).toReal else 0 := by
        by_cases hs0 : s = ⟨0, hp⟩
        · rw [ite_eq_left hs0]
          calc (∑ b : Fin p, ∑ c : Fin p, if s = ⟨0, hp⟩ ∧ c = revIdx b then f b else 0)
              = ∑ b : Fin p, f b := by
                  refine Finset.sum_congr rfl fun b _ ↦ ?_
                  rw [Finset.sum_eq_single (revIdx b)]
                  · simp [hs0]
                  · intro c _ hc; simp [hc]
                  · intro hc; exact absurd (Finset.mem_univ _) hc
            _ = (π₁ ⟨0, hp⟩).toReal := hFx
        · simp [hs0]
      have h2_part : r * ((q₁.map upIdx) s).toReal =
          if s = ⟨0, hp⟩ then 0 else (π₁ s).toReal := by
        by_cases hs0 : s = ⟨0, hp⟩
        · have hz : (q₁.map upIdx) s = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            exact Finset.sum_eq_zero fun j _ ↦ by
              split_ifs with heq
              · exfalso; have := congrArg Fin.val (hs0.symm.trans heq); dsimp [upIdx] at this; omega
              · rfl
          rw [ite_eq_left hs0, hz]; simp
        · rw [PMF.map_apply, tsum_fintype]
          have hspos : 1 ≤ s.1 := Nat.pos_of_ne_zero fun h ↦ hs0 (Fin.ext h)
          let j₀ : Fin (p - 1) := ⟨s.1 - 1, by omega⟩
          have hj₀ : s = upIdx j₀ := Fin.ext (by dsimp [upIdx, j₀]; omega)
          rw [Finset.sum_eq_single j₀]
          · rw [ite_eq_left hj₀, hq₁_toReal, ← hj₀, ite_eq_right hs0]
            field_simp [hr_pos.ne']
          · intro j _ hj; rw [ite_eq_right (fun heq ↦ hj (hup_inj (heq.symm.trans hj₀)))]
          · intro hc; exact absurd (Finset.mem_univ j₀) hc
      rw [h1_part, h2_part]
      split_ifs with hs0
      · subst hs0; simp
      · simp
    have hm2 : μ.map (fun t ↦ t.2.1) = π₂ := by
      ext s
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        toReal_map_snd_triple]
      simp_rw [hw_toReal, Finset.sum_add_distrib, ← Finset.mul_sum, ← toReal_map_snd_triple,
        hmap_emb2]
      have h1_part : (∑ a : Fin p, ∑ c : Fin p,
          if a = ⟨0, hp⟩ ∧ c = revIdx s then f s else 0) = f s := by
        rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
        · simp
        · intro a _ ha; simp [ha]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      have h2_part : r * ((q₂.map loIdx) s).toReal = g₂ s := by
        by_cases hlast : s = lastIdx
        · subst hlast
          have hz : (q₂.map loIdx) lastIdx = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            exact Finset.sum_eq_zero fun j _ ↦ by
              split_ifs with heq
              · exfalso; have := congrArg Fin.val heq; dsimp [loIdx, lastIdx] at this; omega
              · rfl
          rw [hz]; simp [hg₂_last]
        · rw [PMF.map_apply, tsum_fintype]
          have hslt : s.1 < p - 1 := by
            have hne : s.1 ≠ p - 1 := fun h ↦ hlast (Fin.ext h)
            omega
          let j₀ : Fin (p - 1) := ⟨s.1, hslt⟩
          have hj₀ : s = loIdx j₀ := Fin.ext rfl
          rw [Finset.sum_eq_single j₀]
          · rw [ite_eq_left hj₀, hq₂_toReal, ← hj₀]; field_simp [hr_pos.ne']
          · intro j _ hj; rw [ite_eq_right (fun heq ↦ hj (hlo_inj (heq.symm.trans hj₀)))]
          · intro hc; exact absurd (Finset.mem_univ j₀) hc
      rw [h1_part, h2_part]; dsimp [g₂, a]; ring
    have hm3 : μ.map (fun t ↦ t.2.2) = π₃ := by
      ext s
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        toReal_map_thd_triple]
      simp_rw [hw_toReal, Finset.sum_add_distrib, ← Finset.mul_sum, ← toReal_map_thd_triple,
        hmap_emb3]
      have h1_part : (∑ a : Fin p, ∑ b : Fin p,
          if a = ⟨0, hp⟩ ∧ s = revIdx b then f b else 0) = f (revIdx s) := by
        rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
        · rw [Finset.sum_eq_single (revIdx s)]
          · have hrr : revIdx (revIdx s) = s := Fin.ext (by dsimp [revIdx]; omega)
            simp [hrr]
          · intro b _ hb
            have hb' : b.1 ≠ (revIdx s).1 := fun h1 ↦ hb (Fin.ext h1)
            dsimp [revIdx] at hb'
            have hne : s ≠ revIdx b := fun h ↦ hb' (by
              have hv := congrArg Fin.val h; dsimp [revIdx] at hv
              have := b.2; have := s.2; omega)
            rw [ite_eq_right (fun hc ↦ hne hc.2)]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ by simp [ha]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      have h2_part : r * ((q₃.map loIdx) s).toReal = g₃ s := by
        by_cases hlast : s = lastIdx
        · subst hlast
          have hz : (q₃.map loIdx) lastIdx = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            exact Finset.sum_eq_zero fun j _ ↦ by
              split_ifs with heq
              · exfalso; have := congrArg Fin.val heq; dsimp [loIdx, lastIdx] at this; omega
              · rfl
          rw [hz]; simp [hg₃_last]
        · rw [PMF.map_apply, tsum_fintype]
          have hslt : s.1 < p - 1 := by
            have hne : s.1 ≠ p - 1 := fun h ↦ hlast (Fin.ext h)
            omega
          let j₀ : Fin (p - 1) := ⟨s.1, hslt⟩
          have hj₀ : s = loIdx j₀ := Fin.ext rfl
          rw [Finset.sum_eq_single j₀]
          · rw [ite_eq_left hj₀, hq₃_toReal, ← hj₀]; field_simp [hr_pos.ne']
          · intro j _ hj; rw [ite_eq_right (fun heq ↦ hj (hlo_inj (heq.symm.trans hj₀)))]
          · intro hc; exact absurd (Finset.mem_univ j₀) hc
      rw [h1_part, h2_part]; dsimp [g₃]; ring
    refine ⟨μ, p - 1, hm1, hm2, hm3, fun t ht ↦ ?_⟩
    rw [PMF.mem_support_iff] at ht
    change wFun t ≠ 0 at ht
    by_cases h1 : t.1 = ⟨0, hp⟩ ∧ t.2.2 = revIdx t.2.1
    · have h1v : t.1.1 = 0 := congrArg Fin.val h1.1
      have h2v : t.2.2.1 = p - 1 - t.2.1.1 := congrArg Fin.val h1.2
      omega
    · have h2_ne : μ_emb t ≠ 0 := by
        intro h0
        apply ht
        dsimp [wFun]; simp [h1, h0]
      have ht_emb : t ∈ μ_emb.support := (μ_emb.mem_support_iff t).2 h2_ne
      rw [PMF.support_map] at ht_emb
      rcases ht_emb with ⟨s, hs, rfl⟩
      have hsum_s := hc' s hs
      rw [hc'eq] at hsum_s
      dsimp [embed, upIdx, loIdx]
      omega

end InductionStep

/-! ### Part B: The Remaining Case (Lemma 9 and Corollary 10) -/

section RemainingCase

private lemma sum_range_choose_mul_choose (a b n : ℕ) :
    ∑ y ∈ Finset.range (n + 1), (a + y).choose a * (b + n - y).choose b =
      (a + b + n + 1).choose (a + b + 1) := by
  have hgen : ∀ s : ℕ, ∀ a b n : ℕ, a + n = s →
      ∑ y ∈ Finset.range (n + 1), (a + y).choose a * (b + n - y).choose b =
        (a + b + n + 1).choose (a + b + 1) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro a b n hsum
      rcases a with _ | a'
      · clear ih hsum
        simp only [Nat.zero_add, Nat.choose_zero_right, one_mul]
        have hsum_add : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (b + k).choose b =
            (b + m + 1).choose (b + 1) := fun m ↦ by
          induction m with
          | zero => simp
          | succ m' ihm =>
            rw [Finset.sum_range_succ, ihm, Nat.add_assoc b m' 1,
              Nat.add_comm ((b + (m' + 1)).choose (b + 1)),
              ← Nat.choose_succ_succ (b + (m' + 1)) b]
        have hflip : ∑ y ∈ Finset.range (n + 1), (b + n - y).choose b =
            ∑ k ∈ Finset.range (n + 1), (b + k).choose b := by
          refine Finset.sum_bij (fun y _ ↦ n - y) ?_ ?_ ?_ ?_
          · intro y hy; rw [Finset.mem_range] at hy ⊢; omega
          · intro y₁ hy₁ y₂ hy₂ heq; rw [Finset.mem_range] at hy₁ hy₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨n - k, Finset.mem_range.2 (by omega), by omega⟩
          · intro y hy; rw [Finset.mem_range] at hy; congr 1; omega
        exact hflip.trans (hsum_add n)
      · rcases n with _ | n'
        · simp
        · rw [Finset.sum_range_succ']
          have h0 : (a' + 1 + 0).choose (a' + 1) * (b + (n' + 1) - 0).choose b =
              (a' + 0).choose a' * (b + (n' + 1) - 0).choose b := by simp
          have hsplit : ∑ y ∈ Finset.range (n' + 1),
              (a' + 1 + (y + 1)).choose (a' + 1) * (b + (n' + 1) - (y + 1)).choose b =
              (∑ y ∈ Finset.range (n' + 1),
                (a' + (y + 1)).choose a' * (b + (n' + 1) - (y + 1)).choose b) +
              ∑ y ∈ Finset.range (n' + 1),
                (a' + 1 + y).choose (a' + 1) * (b + n' - y).choose b := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hid : a' + 1 + (y + 1) = (a' + 1 + y) + 1 := by omega
            have hsub : b + (n' + 1) - (y + 1) = b + n' - y := by omega
            have haid : a' + (y + 1) = a' + 1 + y := by omega
            rw [hid, haid, Nat.choose_succ_succ (a' + 1 + y) a', Nat.add_mul, hsub]
          have hcomb1 : (∑ y ∈ Finset.range (n' + 1),
              (a' + (y + 1)).choose a' * (b + (n' + 1) - (y + 1)).choose b) +
              (a' + 0).choose a' * (b + (n' + 1) - 0).choose b =
              ∑ y ∈ Finset.range (n' + 1 + 1),
                (a' + y).choose a' * (b + (n' + 1) - y).choose b := by
            symm; exact Finset.sum_range_succ'
              (fun y ↦ (a' + y).choose a' * (b + (n' + 1) - y).choose b) (n' + 1)
          have ih1 := ih (a' + (n' + 1)) (by omega) a' b (n' + 1) rfl
          have ih2 := ih ((a' + 1) + n') (by omega) (a' + 1) b n' rfl
          have hch : (a' + b + (n' + 1) + 1 + 1).choose (a' + b + 1 + 1) =
              (a' + b + (n' + 1) + 1).choose (a' + b + 1) +
              (a' + b + (n' + 1) + 1).choose (a' + b + 2) := Nat.choose_succ_succ _ _
          have hc : a' + 1 + b + n' + 1 = a' + b + (n' + 1) + 1 := by omega
          have hd : a' + 1 + b + 1 = a' + b + 2 := by omega
          have he : a' + 1 + b + (n' + 1) + 1 = a' + b + (n' + 1) + 1 + 1 := by omega
          calc (∑ y ∈ Finset.range (n' + 1),
                (a' + 1 + (y + 1)).choose (a' + 1) * (b + (n' + 1) - (y + 1)).choose b) +
                (a' + 1 + 0).choose (a' + 1) * (b + (n' + 1) - 0).choose b
              = (a' + b + (n' + 1) + 1).choose (a' + b + 1) +
                  (a' + 1 + b + n' + 1).choose (a' + 1 + b + 1) := by
                rw [hsplit, h0]; linarith [hcomb1, ih1, ih2]
            _ = (a' + 1 + b + (n' + 1) + 1).choose (a' + 1 + b + 1) := by
                rw [hc, hd, he, hch]
  exact hgen (a + n) a b n rfl

private noncomputable def hyperJointFun (m n : ℕ) (x : Fin (m + 1)) (y : Fin (n + 1)) : ℝ≥0∞ :=
  (((x.1 + y.1).choose x.1 * ((m - x.1) + (n - y.1)).choose (m - x.1) : ℕ) : ℝ≥0∞) /
    (((m + n + 1) * (m + n).choose m : ℕ) : ℝ≥0∞)

private lemma hyperJoint_row_sum (m n : ℕ) (x : Fin (m + 1)) :
    ∑ y : Fin (n + 1), hyperJointFun m n x y = (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  have hnum_nat : ∑ y : Fin (n + 1),
      (x.1 + y.1).choose x.1 * ((m - x.1) + (n - y.1)).choose (m - x.1) =
      (m + n + 1).choose (m + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun y ↦
      (x.1 + y).choose x.1 * ((m - x.1) + (n - y)).choose (m - x.1)) (n + 1)]
    have hsub : ∑ y ∈ Finset.range (n + 1),
        (x.1 + y).choose x.1 * ((m - x.1) + (n - y)).choose (m - x.1) =
        ∑ y ∈ Finset.range (n + 1),
        (x.1 + y).choose x.1 * ((m - x.1) + n - y).choose (m - x.1) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyn : y ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hy)
      rw [show (m - x.1) + (n - y) = (m - x.1) + n - y by omega]
    rw [hsub, sum_range_choose_mul_choose x.1 (m - x.1) n]
    congr 1 <;> omega
  have hnum_cast : ∑ y : Fin (n + 1), hyperJointFun m n x y =
      ((m + n + 1).choose (m + 1) : ℝ≥0∞) / (((m + n + 1) * (m + n).choose m : ℕ) : ℝ≥0∞) := by
    dsimp [hyperJointFun]
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, ← Nat.cast_sum, hnum_nat, mul_comm]
  have hid : (m + n + 1) * (m + n).choose m = (m + n + 1).choose (m + 1) * (m + 1) :=
    Nat.add_one_mul_choose_eq (m + n) m
  rw [hnum_cast]
  have hidE : (((m + n + 1) * (m + n).choose m : ℕ) : ℝ≥0∞) =
      ((m + 1 : ℕ) : ℝ≥0∞) * ((m + n + 1).choose (m + 1) : ℝ≥0∞) := by
    exact_mod_cast (by rw [hid, mul_comm])
  have hm0 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hmT : ((m + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_eq_inv_mul, hidE, ENNReal.mul_inv (Or.inl hm0) (Or.inl hmT)]
  have hc : ((m + n + 1).choose (m + 1) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m + 1 ≤ m + n + 1)).ne'
  have hcT : ((m + n + 1).choose (m + 1) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  calc (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((m + n + 1).choose (m + 1) : ℝ≥0∞)⁻¹) *
        ((m + n + 1).choose (m + 1) : ℝ≥0∞)
      = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          (((m + n + 1).choose (m + 1) : ℝ≥0∞)⁻¹ * ((m + n + 1).choose (m + 1) : ℝ≥0∞)) := by ring
    _ = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * 1 := by rw [ENNReal.inv_mul_cancel hc hcT]
    _ = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := mul_one _

private lemma hyperJoint_symm (m n : ℕ) (x : Fin (m + 1)) (y : Fin (n + 1)) :
    hyperJointFun m n x y = hyperJointFun n m y x := by
  dsimp [hyperJointFun]
  have h1 : (x.1 + y.1).choose x.1 = (y.1 + x.1).choose y.1 := by
    rw [Nat.add_comm x.1 y.1, Nat.choose_symm_add]
  have h2 : ((m - x.1) + (n - y.1)).choose (m - x.1) =
      ((n - y.1) + (m - x.1)).choose (n - y.1) := by
    rw [Nat.add_comm (m - x.1) (n - y.1), Nat.choose_symm_add]
  have h3 : (m + n + 1) * (m + n).choose m = (n + m + 1) * (n + m).choose n := by
    rw [Nat.add_comm m n, Nat.choose_symm_add]
  rw [h1, h2, h3]

private lemma hyperJoint_col_sum (m n : ℕ) (y : Fin (n + 1)) :
    ∑ x : Fin (m + 1), hyperJointFun m n x y = (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  simp_rw [hyperJoint_symm m n]
  exact hyperJoint_row_sum n m y

private lemma hyperJoint_total_sum (m n : ℕ) :
    ∑ p : Fin (m + 1) × Fin (n + 1), hyperJointFun m n p.1 p.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [hyperJoint_row_sum m n, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)

private lemma hyperJoint_diag_sum (m n : ℕ) (s : Fin (m + n + 1)) :
    ∑ p : Fin (m + 1) × Fin (n + 1),
      (if p.1.1 + p.2.1 = s.1 then hyperJointFun m n p.1 p.2 else 0) =
      (((m + n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  have hnum_nat : ∑ p : Fin (m + 1) × Fin (n + 1),
      (if p.1.1 + p.2.1 = s.1 then
        (p.1.1 + p.2.1).choose p.1.1 * ((m - p.1.1) + (n - p.2.1)).choose (m - p.1.1)
      else 0) = (m + n).choose m := by
    have hv := Nat.add_choose_eq s.1 (m + n - s.1) m
    have hs_eq : s.1 + (m + n - s.1) = m + n := by omega
    rw [hs_eq] at hv
    rw [hv, ← Finset.sum_filter]
    have hbij : ∑ p ∈ Finset.univ.filter
          (fun p : Fin (m + 1) × Fin (n + 1) ↦ p.1.1 + p.2.1 = s.1),
          (p.1.1 + p.2.1).choose p.1.1 * ((m - p.1.1) + (n - p.2.1)).choose (m - p.1.1) =
        ∑ r ∈ (Finset.antidiagonal m).filter (fun r : ℕ × ℕ ↦ r.1 ≤ s.1 ∧ s.1 - r.1 ≤ n),
          s.1.choose r.1 * (m + n - s.1).choose r.2 := by
      refine Finset.sum_bij (fun p _ ↦ (p.1.1, m - p.1.1)) ?_ ?_ ?_ ?_
      · intro p hp
        have hp' := (Finset.mem_filter.1 hp).2
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        refine ⟨by omega, by omega, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1.1 = p₂.1.1 := congrArg Prod.fst heq
        have hp₁' := (Finset.mem_filter.1 hp₁).2
        have hp₂' := (Finset.mem_filter.1 hp₂).2
        exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
      · intro r hr
        obtain ⟨hr_anti, hr1, hr2⟩ := Finset.mem_filter.1 hr
        rw [Finset.mem_antidiagonal] at hr_anti
        refine ⟨(⟨r.1, by omega⟩, ⟨s.1 - r.1, by omega⟩),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        exact Prod.ext rfl (by dsimp; omega)
      · intro p hp
        have hp' := (Finset.mem_filter.1 hp).2
        have hm1 : (m - p.1.1) + (n - p.2.1) = m + n - s.1 := by omega
        rw [hp', hm1]
    rw [hbij]
    refine Finset.sum_subset
      (Finset.filter_subset (fun r : ℕ × ℕ ↦ r.1 ≤ s.1 ∧ s.1 - r.1 ≤ n) (Finset.antidiagonal m))
      fun r hr hnot ↦ ?_
    rw [Finset.mem_antidiagonal] at hr
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    by_cases hr1 : r.1 ≤ s.1
    · have hr2 : n < s.1 - r.1 := hnot (Finset.mem_antidiagonal.2 hr) hr1
      have hgt : m + n - s.1 < r.2 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
    · have hgt : s.1 < r.1 := lt_of_not_ge hr1
      rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
  have hsum_eq : ∑ p : Fin (m + 1) × Fin (n + 1),
      (if p.1.1 + p.2.1 = s.1 then hyperJointFun m n p.1 p.2 else 0) =
      ((m + n).choose m : ℝ≥0∞) / (((m + n + 1) * (m + n).choose m : ℕ) : ℝ≥0∞) := by
    have hsplit : ∀ p : Fin (m + 1) × Fin (n + 1),
        (if p.1.1 + p.2.1 = s.1 then hyperJointFun m n p.1 p.2 else 0) =
        (((m + n + 1) * (m + n).choose m : ℕ) : ℝ≥0∞)⁻¹ *
        ((if p.1.1 + p.2.1 = s.1 then
          ((p.1.1 + p.2.1).choose p.1.1 * ((m - p.1.1) + (n - p.2.1)).choose (m - p.1.1) : ℕ)
        else 0 : ℕ) : ℝ≥0∞) := fun p ↦ by
      dsimp [hyperJointFun]; split_ifs <;> simp [ENNReal.div_eq_inv_mul, mul_comm]
    simp_rw [hsplit, ← Finset.mul_sum, ← Nat.cast_sum, hnum_nat]
    rw [mul_comm, ← div_eq_mul_inv]
  rw [hsum_eq, Nat.cast_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
  have hc0 : ((m + n).choose m : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right m n)).ne'
  have hcT : ((m + n).choose m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  calc (((m + n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((m + n).choose m : ℝ≥0∞)⁻¹) * ((m + n).choose m : ℝ≥0∞)
      = ((m + n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          (((m + n).choose m : ℝ≥0∞)⁻¹ * ((m + n).choose m : ℝ≥0∞)) := by ring
    _ = ((m + n + 1 : ℕ) : ℝ≥0∞)⁻¹ * 1 := by rw [ENNReal.inv_mul_cancel hc0 hcT]
    _ = ((m + n + 1 : ℕ) : ℝ≥0∞)⁻¹ := mul_one _

/-- **Uniform Sum Coupling**: for any `m + n < p`, there exists a joint
distribution `ν : PMF (Fin p × Fin p)` whose marginals are `U_m` and `U_n` and whose
coordinatewise sum `x₁ + x₂` (in `Fin p`) is distributed as `U_{m + n}`. -/
theorem exists_uniform_sum_uniform {p : ℕ} (hp : 1 ≤ p) (m n : ℕ) (hmn : m + n < p) :
    ∃ ν : PMF (Fin p × Fin p),
      ν.map Prod.fst = uniformIicPMF p hp m (by omega) ∧
      ν.map Prod.snd = uniformIicPMF p hp n (by omega) ∧
      ν.map (fun t ↦ ⟨min (t.1.1 + t.2.1) (p - 1), by omega⟩) =
        uniformIicPMF p hp (m + n) hmn ∧
      ∀ t ∈ ν.support, t.1.1 ≤ m ∧ t.2.1 ≤ n := by
  let μ₀ : PMF (Fin (m + 1) × Fin (n + 1)) :=
    PMF.ofFintype (fun t ↦ hyperJointFun m n t.1 t.2) (hyperJoint_total_sum m n)
  let emb : Fin (m + 1) × Fin (n + 1) → Fin p × Fin p :=
    fun t ↦ (⟨t.1.1, by omega⟩, ⟨t.2.1, by omega⟩)
  let ν : PMF (Fin p × Fin p) := μ₀.map emb
  refine ⟨ν, ?_, ?_, ?_, ?_⟩
  · ext s
    dsimp only [ν]
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, uniformIicPMF_apply]
    by_cases hs : s.1 ≤ m
    · let x₀ : Fin (m + 1) := ⟨s.1, Nat.lt_succ_of_le hs⟩
      rw [ite_eq_left hs]
      trans (∑ y : Fin (n + 1), μ₀ (x₀, y))
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single x₀]
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          have heq : s = (Prod.fst ∘ emb) (x₀, y) := Fin.ext rfl
          rw [ite_eq_left heq]
        · intro x _ hx
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          have hne : s ≠ (Prod.fst ∘ emb) (x, y) := fun h ↦
            hx (Fin.ext (by have := congrArg Fin.val h; dsimp [x₀, emb] at this; exact this.symm))
          rw [ite_eq_right hne]
        · intro hc; exact absurd (Finset.mem_univ x₀) hc
      · exact hyperJoint_row_sum m n x₀
    · rw [ite_eq_right hs]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs with heq
      · exfalso; have := congrArg Fin.val heq; dsimp [emb] at this
        exact hs (this ▸ Nat.le_of_lt_succ a.1.2)
      · rfl
  · ext s
    dsimp only [ν]
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, uniformIicPMF_apply]
    by_cases hs : s.1 ≤ n
    · let y₀ : Fin (n + 1) := ⟨s.1, Nat.lt_succ_of_le hs⟩
      rw [ite_eq_left hs]
      trans (∑ x : Fin (m + 1), μ₀ (x, y₀))
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single y₀]
        · have heq : s = (Prod.snd ∘ emb) (x, y₀) := Fin.ext rfl
          rw [ite_eq_left heq]
        · intro y _ hy
          have hne : s ≠ (Prod.snd ∘ emb) (x, y) := fun h ↦
            hy (Fin.ext (by have := congrArg Fin.val h; dsimp [y₀, emb] at this; exact this.symm))
          rw [ite_eq_right hne]
        · intro hc; exact absurd (Finset.mem_univ y₀) hc
      · exact hyperJoint_col_sum m n y₀
    · rw [ite_eq_right hs]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs with heq
      · exfalso; have := congrArg Fin.val heq; dsimp [emb] at this
        exact hs (this ▸ Nat.le_of_lt_succ a.2.2)
      · rfl
  · ext s
    dsimp only [ν]
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, uniformIicPMF_apply]
    by_cases hs : s.1 ≤ m + n
    · let s₀ : Fin (m + n + 1) := ⟨s.1, Nat.lt_succ_of_le hs⟩
      rw [ite_eq_left hs]
      trans (∑ a : Fin (m + 1) × Fin (n + 1),
          if a.1.1 + a.2.1 = s₀.1 then hyperJointFun m n a.1 a.2 else 0)
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        have ha_le : a.1.1 + a.2.1 ≤ p - 1 := by
          have ha1 := Nat.le_of_lt_succ a.1.2
          have ha2 := Nat.le_of_lt_succ a.2.2
          omega
        have hmin : min (a.1.1 + a.2.1) (p - 1) = a.1.1 + a.2.1 := min_eq_left ha_le
        have hiff : s = ((fun t : Fin p × Fin p ↦
              (⟨min (t.1.1 + t.2.1) (p - 1), by omega⟩ : Fin p)) ∘ emb) a ↔
            a.1.1 + a.2.1 = s₀.1 := by
          dsimp [emb, s₀]
          rw [Fin.ext_iff]
          simp [hmin, eq_comm]
        by_cases hcond : a.1.1 + a.2.1 = s₀.1
        · rw [ite_eq_left (hiff.2 hcond), ite_eq_left hcond]; rfl
        · rw [ite_eq_right (mt hiff.1 hcond), ite_eq_right hcond]
      · exact hyperJoint_diag_sum m n s₀
    · rw [ite_eq_right hs]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs with heq
      · exfalso
        have hv := congrArg Fin.val heq; dsimp [emb] at hv
        have ha1 := Nat.le_of_lt_succ a.1.2
        have ha2 := Nat.le_of_lt_succ a.2.2
        rw [min_eq_left (by omega)] at hv; omega
      · rfl
  · intro t ht
    rw [PMF.support_map] at ht
    rcases ht with ⟨a, _, rfl⟩
    exact ⟨Nat.le_of_lt_succ a.1.2, Nat.le_of_lt_succ a.2.2⟩

/-- Uniform distribution `U_m` on `{0, ..., m} ⊆ ℕ`. -/
noncomputable def uniformIicNatPMF (m : ℕ) : PMF ℕ :=
  finPMFToNat (uniformIicPMF (m + 1) (Nat.succ_pos m) m (Nat.lt_succ_self m))

/-- Definitional unfolding of `uniformIicNatPMF`. -/
lemma uniformIicNatPMF_def (m : ℕ) :
    uniformIicNatPMF m =
      finPMFToNat (uniformIicPMF (m + 1) (Nat.succ_pos m) m (Nat.lt_succ_self m)) := rfl

/-- Pointwise evaluation of `uniformIicNatPMF`. -/
@[simp] lemma uniformIicNatPMF_apply (m n : ℕ) :
    uniformIicNatPMF m n = if n ≤ m then (((m : ℕ) + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hn : n < m + 1
  · rw [uniformIicNatPMF_def, finPMFToNat_apply_lt _ hn, uniformIicPMF_apply]
  · have hnot : ¬ n ≤ m := by omega
    rw [uniformIicNatPMF_def, finPMFToNat_apply_of_ge _ (Nat.le_of_not_lt hn), ite_eq_right hnot]

private lemma finPMFToNat_uniformIicPMF {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (hk : k < p) :
    finPMFToNat (uniformIicPMF p hp k hk) = uniformIicNatPMF k := by
  ext n; rw [uniformIicNatPMF_apply]
  by_cases hn : n < p
  · rw [finPMFToNat_apply_lt _ hn, uniformIicPMF_apply]
  · have hnot : ¬ n ≤ k := by omega
    rw [finPMFToNat_apply_of_ge _ (Nat.le_of_not_lt hn), ite_eq_right hnot]

/-- **Uniform Sum Coupling (`PMF ℕ`)**: for any `m, n : ℕ`, there exists a joint distribution
`ν : PMF (ℕ × ℕ)` with marginals `U_m` and `U_n` whose coordinatewise sum is `U_{m + n}`. -/
theorem exists_uniform_sum_uniform_nat (m n : ℕ) :
    ∃ ν : PMF (ℕ × ℕ),
      ν.map Prod.fst = uniformIicNatPMF m ∧
      ν.map Prod.snd = uniformIicNatPMF n ∧
      ν.map (fun t ↦ t.1 + t.2) = uniformIicNatPMF (m + n) := by
  let p : ℕ := m + n + 1
  have hp : 1 ≤ p := Nat.succ_pos _
  have hmn : m + n < p := Nat.lt_succ_self _
  obtain ⟨ν₀, h1, h2, hs, hsupp⟩ := exists_uniform_sum_uniform hp m n hmn
  let emb : Fin p × Fin p → ℕ × ℕ := fun t ↦ (t.1.1, t.2.1)
  refine ⟨ν₀.map emb, ?_, ?_, ?_⟩
  · rw [PMF.map_comp, show Prod.fst ∘ emb = Fin.val ∘ Prod.fst from rfl, ← PMF.map_comp, h1,
      ← finPMFToNat_def, finPMFToNat_uniformIicPMF]
  · rw [PMF.map_comp, show Prod.snd ∘ emb = Fin.val ∘ Prod.snd from rfl, ← PMF.map_comp, h2,
      ← finPMFToNat_def, finPMFToNat_uniformIicPMF]
  · rw [PMF.map_comp, ← finPMFToNat_uniformIicPMF hp (m + n) hmn, finPMFToNat_def, ← hs,
      PMF.map_comp]
    ext k; rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h0 : ν₀ t = 0
    · simp [h0]
    · have ht := hsupp t ((ν₀.mem_support_iff t).2 h0)
      have hmin : min (t.1.1 + t.2.1) (p - 1) = t.1.1 + t.2.1 := by dsimp [p]; omega
      dsimp [emb]; simp [hmin]

/-- **Remaining Case Corollary**: for `i + j < p - 1` (generalizing `0 < i` in Corollary 10), the
triple `(U_i, U_{p - 1}, V_{j, p - 1, p - 1 - i})` is compatible (with sum `p - 1`). -/
theorem compatibleFin_lastcase {p : ℕ} (hp : 1 ≤ p) (i j : ℕ) (hij : i + j < p - 1) :
    ∃ μ : PMF (Fin p × Fin p × Fin p),
      μ.map (fun t ↦ t.1) = uniformIicPMF p hp i (by omega) ∧
      μ.map (fun t ↦ t.2.1) = uniformIicPMF p hp (p - 1) (by omega) ∧
      μ.map (fun t ↦ t.2.2) = vMixPMF p hp j (p - 1) (by omega) (by omega) (by omega)
        ((p - 1 : ℕ) - (i : ℝ)) (by
          have : ((i + j : ℕ) : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_lt.2 hij
          push_cast at this; linarith)
        (by
          have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
          linarith) ∧
      ∀ t ∈ μ.support, (t.1 : ℕ) + (t.2.1 : ℕ) + (t.2.2 : ℕ) = p - 1 := by
  have hi_lt : i < p := by omega
  have hj_lt : j < p := by omega
  have hp1_lt : p - 1 < p := by omega
  have hj_lt_p1 : j < p - 1 := by omega
  have hij_lt : i + j < p := by omega
  let k : ℕ := p - (i + j + 2)
  have hik_lt : i + k < p := by dsimp [k]; omega
  obtain ⟨ν₁, hν1_1, hν1_2, hν1_s, hν1_supp⟩ := exists_uniform_sum_uniform hp i j hij_lt
  obtain ⟨ν₂, hν2_1, hν2_2, hν2_s, hν2_supp⟩ := exists_uniform_sum_uniform hp i k hik_lt
  let f₁ : Fin p × Fin p → Fin p × Fin p × Fin p :=
    fun t ↦ (t.1, ⟨p - 1 - min (t.1.1 + t.2.1) (p - 1), by omega⟩, t.2)
  let f₂ : Fin p × Fin p → Fin p × Fin p × Fin p :=
    fun t ↦ (t.1, t.2, ⟨p - 1 - min (t.1.1 + t.2.1) (p - 1), by omega⟩)
  let μ₁ : PMF (Fin p × Fin p × Fin p) := ν₁.map f₁
  let μ₂ : PMF (Fin p × Fin p × Fin p) := ν₂.map f₂
  let w₁ : ℝ := ((i + j + 1 : ℕ) : ℝ) / (p : ℝ)
  let w₂ : ℝ := ((p - (i + j + 1) : ℕ) : ℝ) / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hw₁_pos : 0 < w₁ := div_pos (by positivity) hp_pos
  have hw₂_pos : 0 < w₂ := div_pos (by exact_mod_cast (by omega : 0 < p - (i + j + 1))) hp_pos
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    have hnat : ((i + j + 1 : ℕ) : ℝ) + ((p - (i + j + 1) : ℕ) : ℝ) = (p : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' (by omega : i + j + 1 ≤ p)
    rw [← add_div, hnat, div_self hp_pos.ne']
  let coin : PMF Bool := PMF.ofFintype
    (fun b ↦ if b then ENNReal.ofReal w₁ else ENNReal.ofReal w₂) (by
      simp [← ENNReal.ofReal_add hw₁_pos.le hw₂_pos.le, hw_sum])
  let μ : PMF (Fin p × Fin p × Fin p) := coin.bind fun b ↦ if b then μ₁ else μ₂
  have hμ_proj : ∀ (proj : Fin p × Fin p × Fin p → Fin p) (s : Fin p),
      ((μ.map proj) s).toReal = w₁ * ((μ₁.map proj) s).toReal + w₂ * ((μ₂.map proj) s).toReal :=
    fun proj s ↦ by
      rw [PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, ENNReal.toReal_add
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      simp [coin, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw₁_pos.le,
        ENNReal.toReal_ofReal hw₂_pos.le]
  have hm1 : μ.map (fun t ↦ t.1) = uniformIicPMF p hp i hi_lt := by
    ext s
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hμ_proj]
    have h1 : μ₁.map (fun t ↦ t.1) = uniformIicPMF p hp i hi_lt := by
      dsimp [μ₁]; rw [PMF.map_comp]; exact hν1_1
    have h2 : μ₂.map (fun t ↦ t.1) = uniformIicPMF p hp i hi_lt := by
      dsimp [μ₂]; rw [PMF.map_comp]; exact hν2_1
    rw [h1, h2]
    calc w₁ * (uniformIicPMF p hp i hi_lt s).toReal +
          w₂ * (uniformIicPMF p hp i hi_lt s).toReal
        = (w₁ + w₂) * (uniformIicPMF p hp i hi_lt s).toReal := by ring
      _ = (uniformIicPMF p hp i hi_lt s).toReal := by rw [hw_sum, one_mul]
  let revOp : Fin p → Fin p := fun u ↦ ⟨p - 1 - u.1, by omega⟩
  have hrev_inv : Function.Involutive revOp := fun u ↦ Fin.ext (by dsimp [revOp]; omega)
  have hm2 : μ.map (fun t ↦ t.2.1) = uniformIicPMF p hp (p - 1) hp1_lt := by
    ext s
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hμ_proj,
      toReal_uniformIicPMF]
    have h1 : μ₁.map (fun t ↦ t.2.1) = (uniformIicPMF p hp (i + j) hij_lt).map revOp := by
      dsimp [μ₁]; rw [PMF.map_comp, ← hν1_s, PMF.map_comp]; rfl
    have h2 : μ₂.map (fun t ↦ t.2.1) = uniformIicPMF p hp k (by dsimp [k]; omega) := by
      dsimp [μ₂]; rw [PMF.map_comp]; exact hν2_2
    have h1s : ((μ₁.map (fun t ↦ t.2.1)) s).toReal =
        (uniformIicPMF p hp (i + j) hij_lt (revOp s)).toReal := by
      rw [h1, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (revOp s)]
      · rw [ite_eq_left (hrev_inv s).symm]
      · intro u _ hu; rw [ite_eq_right (fun heq ↦ hu (hrev_inv.injective (by
          rw [heq, hrev_inv])))]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [h1s, h2, toReal_uniformIicPMF, toReal_uniformIicPMF]
    have hslt : s.1 ≤ p - 1 := Nat.le_pred_of_lt s.2
    rw [ite_eq_left hslt]
    have h1iff : (revOp s).1 ≤ i + j ↔ p - (i + j + 1) ≤ s.1 := by dsimp [revOp]; omega
    have hk_eq : (k : ℝ) + 1 = ((p - (i + j + 1) : ℕ) : ℝ) := by
      dsimp [k]; exact_mod_cast (by omega : p - (i + j + 2) + 1 = p - (i + j + 1))
    simp_rw [h1iff]
    by_cases hcmp : s.1 ≤ k
    · have hnot : ¬ p - (i + j + 1) ≤ s.1 := by dsimp [k] at hcmp; omega
      rw [ite_eq_right hnot, ite_eq_left hcmp]
      dsimp [w₂]; rw [hk_eq]
      have hp1c : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (by omega : p - 1 + 1 = p)
      have hnz : ((p - (i + j + 1) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : p - (i + j + 1) ≠ 0)
      rw [hp1c]; field_simp [hnz]; ring
    · have hge : p - (i + j + 1) ≤ s.1 := by dsimp [k] at hcmp; omega
      rw [ite_eq_left hge, ite_eq_right hcmp]
      dsimp [w₁]
      have hp1c : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (by omega : p - 1 + 1 = p)
      have hij_c : ((i + j : ℕ) : ℝ) + 1 = ((i + j + 1 : ℕ) : ℝ) := by
        exact_mod_cast rfl
      rw [hp1c, hij_c]; field_simp [hp_pos.ne']; ring
  have hm3 : μ.map (fun t ↦ t.2.2) =
      vMixPMF p hp j (p - 1) hj_lt hp1_lt hj_lt_p1 ((p - 1 : ℕ) - (i : ℝ))
        (by
          have : ((i + j : ℕ) : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_lt.2 hij
          push_cast at this; linarith)
        (by
          have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
          linarith) := by
    ext s
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hμ_proj,
      toReal_vMixPMF, toReal_uniformIicPMF, toReal_uniformIicPMF]
    have h1 : μ₁.map (fun t ↦ t.2.2) = uniformIicPMF p hp j hj_lt := by
      dsimp [μ₁]; rw [PMF.map_comp]; exact hν1_2
    have h2 : μ₂.map (fun t ↦ t.2.2) = (uniformIicPMF p hp (i + k) hik_lt).map revOp := by
      dsimp [μ₂]; rw [PMF.map_comp, ← hν2_s, PMF.map_comp]; rfl
    have h2s : ((μ₂.map (fun t ↦ t.2.2)) s).toReal =
        (uniformIicPMF p hp (i + k) hik_lt (revOp s)).toReal := by
      rw [h2, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (revOp s)]
      · rw [ite_eq_left (hrev_inv s).symm]
      · intro u _ hu; rw [ite_eq_right (fun heq ↦ hu (hrev_inv.injective (by
          rw [heq, hrev_inv])))]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [h1, h2s, toReal_uniformIicPMF, toReal_uniformIicPMF]
    have hslt : s.1 ≤ p - 1 := Nat.le_pred_of_lt s.2
    rw [ite_eq_left hslt]
    have h2iff : (revOp s).1 ≤ i + k ↔ j + 1 ≤ s.1 := by dsimp [revOp, k]; omega
    simp_rw [h2iff]
    have hp1c : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (by omega : p - 1 + 1 = p)
    have hden_jk : ((p - 1 : ℕ) : ℝ) - (j : ℝ) ≠ 0 := by
      have : (j : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_lt.2 hj_lt_p1; linarith
    have hik_c : ((i + k : ℕ) : ℝ) + 1 = (p : ℝ) - (j : ℝ) - 1 := by
      dsimp [k]
      have h1 : i + (p - (i + j + 2)) + 1 = p - (j + 1) := by omega
      have h2 : ((p - (j + 1) : ℕ) : ℝ) = (p : ℝ) - ((j + 1 : ℕ) : ℝ) :=
        Nat.cast_sub (by omega : j + 1 ≤ p)
      have h3 : ((i + (p - (i + j + 2)) : ℕ) : ℝ) + 1 = ((p - (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [h3, h2]; push_cast; ring
    have hp1_val : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp, Nat.cast_one]
    by_cases hsj : s.1 ≤ j
    · have hnot : ¬ j + 1 ≤ s.1 := by omega
      rw [ite_eq_left hsj, ite_eq_right hnot]
      dsimp [w₁]
      rw [hp1c, hp1_val]
      have hp_nz : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hj_nz : (j : ℝ) + 1 ≠ 0 := by positivity
      have hpnj : (p : ℝ) - 1 - (j : ℝ) ≠ 0 := by rwa [← hp1_val]
      field_simp [hp_nz, hj_nz, hpnj]
      push_cast; ring
    · have hge : j + 1 ≤ s.1 := by omega
      rw [ite_eq_right hsj, ite_eq_left hge]
      dsimp [w₂]
      rw [hp1c, hik_c, hp1_val]
      have hw₂_val : ((p - (i + j + 1) : ℕ) : ℝ) = (p : ℝ) - (i : ℝ) - (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : i + j + 1 ≤ p)]; push_cast; ring
      rw [hw₂_val]
      have hp_nz : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hpnj : (p : ℝ) - 1 - (j : ℝ) ≠ 0 := by rwa [← hp1_val]
      have hpnj2 : (p : ℝ) - (j : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp_nz, hpnj, hpnj2]
      ring
  refine ⟨μ, hm1, hm2, hm3, fun t ht ↦ ?_⟩
  rw [PMF.mem_support_iff] at ht
  change (coin.bind fun b ↦ if b then μ₁ else μ₂) t ≠ 0 at ht
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool] at ht
  by_contra hne
  have h1 : μ₁ t = 0 := by
    by_contra hnt
    have ht1 : t ∈ μ₁.support := (μ₁.mem_support_iff t).2 hnt
    dsimp [μ₁] at ht1
    rw [PMF.support_map] at ht1
    rcases ht1 with ⟨u, hu, rfl⟩
    have hsu := hν1_supp u hu
    have hmin : min (u.1.1 + u.2.1) (p - 1) = u.1.1 + u.2.1 := min_eq_left (by omega)
    apply hne
    dsimp [f₁]; rw [hmin]; omega
  have h2 : μ₂ t = 0 := by
    by_contra hnt
    have ht2 : t ∈ μ₂.support := (μ₂.mem_support_iff t).2 hnt
    dsimp [μ₂] at ht2
    rw [PMF.support_map] at ht2
    rcases ht2 with ⟨u, hu, rfl⟩
    have hsu := hν2_supp u hu
    have hmin : min (u.1.1 + u.2.1) (p - 1) = u.1.1 + u.2.1 :=
      min_eq_left (by dsimp [k] at hsu; omega)
    apply hne
    dsimp [f₂]; rw [hmin]; dsimp [k] at hsu; omega
  simp [h1, h2] at ht

end RemainingCase

end Papers.arxiv_1608_05740
