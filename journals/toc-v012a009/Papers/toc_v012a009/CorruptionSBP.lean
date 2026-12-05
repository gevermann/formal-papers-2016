module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös and Thomas Watson, "Communication
   Complexity of Set-Disjointness for All Probabilities", toc-v012a009, DOI:
   https://doi.org/10.4086/toc.2016.v012a009. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v012a009.Defs
import CslibFrontier.Computability.Communication.Disjointness
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characterization of SBP by Corruption and `SBP(DISJ) = Θ(n)`

This module formalizes Section 3, Theorem 1.1, and Corollary 1.2 of *Communication Complexity of
Set-Disjointness for All Probabilities* by Mika Göös and Thomas Watson (`toc-v012a009`,
DOI: `10.4086/toc.2016.v012a009`).

## Main results

* `Papers.toc_v012a009.claim_3_1`: averaging lemma (Claim 3.1) fixing public randomness of an
  SBP protocol while preserving the asymmetric acceptance ratio.
* `Papers.toc_v012a009.corrBoundWith_le_sbpComplexity`: corruption lower bound on `SBP(f)` for
  any bias threshold `η ∈ (0, 1/2)` (Section 3.1).
* `Papers.toc_v012a009.claim_3_2`: row-truncation subrectangle lemma (Claim 3.2).
* `Papers.toc_v012a009.sbpComplexity_le_two_add_corrBound`: `SBP(f) ≤ 2 + Corr(f)` via von
  Neumann's minimax theorem (Section 3.2).
* `Papers.toc_v012a009.theorem_1_1`: `Corr(f) / 8 ≤ SBP(f) ≤ 4 * Corr(f)` for every Boolean
  function `f` on finite domains (Theorem 1.1).
* `Papers.toc_v012a009.corrBoundWith_le_mul_corrBound`: bias-constant robustness of the
  corruption bound (Klauck, cited in Section 3).
* `Papers.toc_v012a009.corollary_1_2`, `Papers.toc_v012a009.corrBound_disjointness_bounds`:
  `SBP(DISJ_n) = Θ(n)` and `Corr(DISJ_n) = Θ(n)` (Corollary 1.2), deduced from Razborov's
  corruption lemma (`Cslib.Communication.Disjointness.corrupted_hardDist`).
-/

public section

namespace Papers.toc_v012a009

open Cslib Cslib.Communication Cslib.Probability
open scoped BigOperators ENNReal

variable {X Y : Type*}

/-! ### Basic properties of balanced distributions and `maxBiasedRectMass` -/

/-- If `f` is non-constant, a balanced distribution exists (half mass on a `1`-input, half on a
`0`-input). -/
theorem exists_isBalanced_of_nonconst {f : X → Y → Bool}
    (h1 : ∃ x y, f x y = true) (h0 : ∃ x y, f x y = false) :
    ∃ μ : PMF (X × Y), IsBalanced μ f := by
  classical
  obtain ⟨x₁, y₁, hf₁⟩ := h1
  obtain ⟨x₀, y₀, hf₀⟩ := h0
  let μ : PMF (X × Y) :=
    (PMF.uniformOfFintype Bool).map fun b => if b then (x₁, y₁) else (x₀, y₀)
  refine ⟨μ, ?_⟩
  rw [isBalanced_iff, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_toReal,
    Fintype.sum_bool]
  simp [PMF.uniformOfFintype_apply, hf₁, hf₀, ENNReal.toReal_inv]

section BasicCorruption

/-- Every balanced distribution on `X × Y` has a `1`-input of mass at least `1 / (2 |X| |Y|)`. -/
private theorem exists_true_mass_ge [Fintype X] [Fintype Y] {μ : PMF (X × Y)} {f : X → Y → Bool}
    (hμ : IsBalanced μ f) :
    ∃ x y, f x y = true ∧ 1 / (2 * (Fintype.card X : ℝ) * Fintype.card Y) ≤ (μ (x, y)).toReal := by
  have hsum : ∑ q : X × Y, (if f q.1 q.2 = true then (μ q).toReal else 0) = 1 / 2 := by
    have h := hμ.measure_true
    rw [PMF.toOuterMeasure_apply_toReal] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases hf : f xy.1 xy.2 = true <;> simp [hf]
  have hne : (Finset.univ : Finset (X × Y)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum
    norm_num at hsum
  have hpos : (0 : ℝ) < Fintype.card (X × Y) := by
    exact_mod_cast Finset.card_pos.mpr hne
  by_contra! hlt
  have hcard_eq : (Fintype.card (X × Y) : ℝ) = (Fintype.card X : ℝ) * Fintype.card Y := by
    rw [Fintype.card_prod, Nat.cast_mul]
  have hsum_lt : ∑ q : X × Y, (if f q.1 q.2 = true then (μ q).toReal else 0) <
      ∑ _q : X × Y, 1 / (2 * (Fintype.card X : ℝ) * Fintype.card Y) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun q _ => ?_
    by_cases hfq : f q.1 q.2 = true
    · simp only [hfq, ↓reduceIte]
      exact hlt q.1 q.2 hfq
    · simp only [hfq]
      have hXY0 : (0 : ℝ) < (Fintype.card X : ℝ) * Fintype.card Y := by linarith
      have h2 : (0 : ℝ) < 2 * (Fintype.card X : ℝ) * Fintype.card Y := by linarith
      exact div_pos zero_lt_one h2
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_eq] at hsum_lt
  have hXY : (0 : ℝ) < (Fintype.card X : ℝ) * Fintype.card Y := by linarith
  have hrhs : (Fintype.card X : ℝ) * Fintype.card Y *
      (1 / (2 * (Fintype.card X : ℝ) * Fintype.card Y)) = 1 / 2 := by
    have hne' : (Fintype.card X : ℝ) * Fintype.card Y ≠ 0 := hXY.ne'
    calc (Fintype.card X : ℝ) * Fintype.card Y *
          (1 / (2 * (Fintype.card X : ℝ) * Fintype.card Y))
        = ((Fintype.card X : ℝ) * Fintype.card Y) /
            ((Fintype.card X : ℝ) * Fintype.card Y) / 2 := by ring
      _ = 1 / 2 := by rw [div_self hne']
  linarith

/-- The set of masses of `η`-biased rectangles is finite. -/
private theorem biasedRectMass_finite [Finite X] [Finite Y] (μ : PMF (X × Y))
    (f : X → Y → Bool) (η : ℝ) :
    {m : ℝ | ∃ (A : Finset X) (B : Finset Y),
      IsBiasedRect μ f η A B ∧ m = rectMass μ A B}.Finite := by
  refine (Set.toFinite (Set.range fun R : Finset X × Finset Y => rectMass μ R.1 R.2)).subset ?_
  rintro m ⟨A, B, -, rfl⟩
  exact ⟨(A, B), rfl⟩

/-- The empty rectangle is `η`-biased for any `η`, so the set of biased rectangle masses is
nonempty. -/
private theorem biasedRectMass_nonempty (μ : PMF (X × Y)) (f : X → Y → Bool) (η : ℝ) :
    {m : ℝ | ∃ (A : Finset X) (B : Finset Y),
      IsBiasedRect μ f η A B ∧ m = rectMass μ A B}.Nonempty :=
  ⟨0, ∅, ∅, isBiasedRect_empty_left μ f η ∅, (rectMass_empty_left μ ∅).symm⟩

variable [Finite X] [Finite Y]

/-- The supremum `maxBiasedRectMass` is attained by some `η`-biased rectangle. -/
theorem exists_isBiasedRect_eq_maxBiasedRectMass (μ : PMF (X × Y)) (f : X → Y → Bool) (η : ℝ) :
    ∃ (A : Finset X) (B : Finset Y),
      IsBiasedRect μ f η A B ∧ rectMass μ A B = maxBiasedRectMass μ f η := by
  have hmem := (biasedRectMass_finite μ f η).isCompact.sSup_mem (biasedRectMass_nonempty μ f η)
  obtain ⟨A, B, hbias, heq⟩ := hmem
  exact ⟨A, B, hbias, heq.symm⟩

/-- Every `η`-biased rectangle has mass at most `maxBiasedRectMass μ f η`. -/
theorem rectMass_le_maxBiasedRectMass {μ : PMF (X × Y)} {f : X → Y → Bool} {η : ℝ}
    {A : Finset X} {B : Finset Y} (h : IsBiasedRect μ f η A B) :
    rectMass μ A B ≤ maxBiasedRectMass μ f η :=
  le_csSup (biasedRectMass_finite μ f η).bddAbove ⟨A, B, h, rfl⟩

omit [Finite X] [Finite Y] in
/-- Under a balanced distribution with `η ≥ 0`, `maxBiasedRectMass` is at least
`1 / (2 |X| |Y|)`. -/
theorem inv_two_card_le_maxBiasedRectMass [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {f : X → Y → Bool} {η : ℝ}
    (hμ : IsBalanced μ f) (hη : 0 ≤ η) :
    1 / (2 * (Fintype.card X : ℝ) * Fintype.card Y) ≤ maxBiasedRectMass μ f η := by
  classical
  obtain ⟨x, y, hxy, hmass⟩ := exists_true_mass_ge hμ
  have hbias : IsBiasedRect μ f η {x} {y} := by
    simp only [isBiasedRect_iff, rectMassOf_singleton, rectMass_singleton, hxy, Bool.true_eq_false,
      ↓reduceIte]
    exact mul_nonneg hη ENNReal.toReal_nonneg
  calc 1 / (2 * (Fintype.card X : ℝ) * Fintype.card Y) ≤ (μ (x, y)).toReal := hmass
    _ = rectMass μ {x} {y} := (rectMass_singleton μ x y).symm
    _ ≤ maxBiasedRectMass μ f η := rectMass_le_maxBiasedRectMass hbias

/-- Under a balanced distribution with `η ≥ 0`, `maxBiasedRectMass` is strictly positive. -/
theorem maxBiasedRectMass_pos {μ : PMF (X × Y)} {f : X → Y → Bool} {η : ℝ}
    (hμ : IsBalanced μ f) (hη : 0 ≤ η) :
    0 < maxBiasedRectMass μ f η := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  obtain ⟨x, y, hxy, hmass⟩ := exists_true_mass_ge hμ
  have hX : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
  have hY : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨y⟩
  have hpos : 0 < 1 / (2 * (Fintype.card X : ℝ) * Fintype.card Y) := by positivity
  exact hpos.trans_le (inv_two_card_le_maxBiasedRectMass hμ hη)

/-- Under a balanced distribution with `η < 1`, every `η`-biased rectangle has mass at most
`1 / (2 * (1 - η))`. -/
theorem maxBiasedRectMass_le {μ : PMF (X × Y)} {f : X → Y → Bool} {η : ℝ}
    (hμ : IsBalanced μ f) (hη : η < 1) :
    maxBiasedRectMass μ f η ≤ 1 / (2 * (1 - η)) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  obtain ⟨A, B, hbias, heq⟩ := exists_isBiasedRect_eq_maxBiasedRectMass μ f η
  rw [← heq]
  have h1 : rectMassOf μ f true A B ≤ 1 / 2 := by
    have hbal := hμ.measure_true
    rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type] at hbal
    rw [rectMassOf_eq_sum]
    calc ∑ x ∈ A, ∑ y ∈ B, (if f x y = true then (μ (x, y)).toReal else 0)
        ≤ ∑ x ∈ A, ∑ y : Y, (if f x y = true then (μ (x, y)).toReal else 0) :=
          Finset.sum_le_sum fun x _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
              fun y _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      _ ≤ ∑ x : X, ∑ y : Y, (if f x y = true then (μ (x, y)).toReal else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ =>
            Finset.sum_nonneg fun y _ => by
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      _ = 1 / 2 := by
          rw [← hbal]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hf : f x y = true <;> simp [hf]
  have hsplit := rectMass_eq_add μ f A B
  have hηpos : 0 < 1 - η := by linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - η))]
  rw [isBiasedRect_iff] at hbias
  nlinarith

/-- The set defining `corrBoundWith η f` is bounded above whenever `0 ≤ η`. -/
theorem corrBoundWith_bddAbove {η : ℝ} (hη : 0 ≤ η) (f : X → Y → Bool) :
    BddAbove {c : ℝ | ∃ μ : PMF (X × Y), IsBalanced μ f ∧
      c = Real.logb 2 (1 / maxBiasedRectMass μ f η)} := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  refine ⟨Real.logb 2 (2 * (Fintype.card X : ℝ) * Fintype.card Y), ?_⟩
  rintro c ⟨μ, hμ, rfl⟩
  have hmpos := maxBiasedRectMass_pos hμ hη
  have hmge := inv_two_card_le_maxBiasedRectMass hμ hη
  have hpos : (0 : ℝ) < 2 * (Fintype.card X : ℝ) * Fintype.card Y := by
    obtain ⟨x, y, -, -⟩ := exists_true_mass_ge hμ
    have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
    have : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨y⟩
    positivity
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  rw [div_le_iff₀ hmpos]
  have := (div_le_iff₀ hpos).mp hmge
  linarith

/-- Lower-bound introduction rule for `corrBoundWith`: any balanced distribution witnesses a lower
bound on `corrBoundWith η f`. -/
theorem le_corrBoundWith {μ : PMF (X × Y)} {f : X → Y → Bool} {η : ℝ}
    (hη : 0 ≤ η) (hμ : IsBalanced μ f) :
    Real.logb 2 (1 / maxBiasedRectMass μ f η) ≤ corrBoundWith η f :=
  le_csSup (corrBoundWith_bddAbove hη f) ⟨μ, hμ, rfl⟩

/-- `corrBoundWith η f` is nonnegative whenever `0 ≤ η ≤ 1 / 2`. -/
theorem corrBoundWith_nonneg {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (f : X → Y → Bool) :
    0 ≤ corrBoundWith η f := by
  refine Real.sSup_nonneg fun c ⟨μ, hμ, hc⟩ => ?_
  rw [hc]
  have hmpos := maxBiasedRectMass_pos hμ hη0
  have hmle := maxBiasedRectMass_le hμ (by linarith : η < 1)
  refine Real.logb_nonneg one_lt_two ?_
  rw [one_le_div hmpos]
  have h1 : (1 : ℝ) / (2 * (1 - η)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

/-- For a non-constant function, `4 / 5 ≤ corrBound f` (since `maxBiasedRectMass ≤ 4 / 7` and
`2^4 ≤ (7/4)^5`). -/
theorem four_fifths_le_corrBound {f : X → Y → Bool}
    (h1 : ∃ x y, f x y = true) (h0 : ∃ x y, f x y = false) :
    4 / 5 ≤ corrBound f := by
  obtain ⟨μ, hμ⟩ := exists_isBalanced_of_nonconst h1 h0
  refine le_trans ?_ (le_corrBoundWith (by norm_num) hμ)
  have hmpos := maxBiasedRectMass_pos hμ (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hmle : maxBiasedRectMass μ f (1 / 8) ≤ 4 / 7 := by
    have h := maxBiasedRectMass_le hμ (by norm_num : (1 / 8 : ℝ) < 1)
    linarith
  have h74 : (7 / 4 : ℝ) ≤ 1 / maxBiasedRectMass μ f (1 / 8) := by
    rw [le_div_iff₀ hmpos]
    linarith
  have hlog_ge : Real.logb 2 (7 / 4) ≤ Real.logb 2 (1 / maxBiasedRectMass μ f (1 / 8)) :=
    Real.logb_le_logb_of_le one_lt_two (by norm_num) h74
  have hpow : (2 : ℝ) ^ (4 : ℕ) ≤ (7 / 4 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog5 : (4 : ℝ) ≤ 5 * Real.logb 2 (7 / 4) := by
    have h := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
    exact h
  linarith

/-- For any balanced `μ`, there exists an `η`-biased rectangle of mass at least
`2 ^ (-corrBoundWith η f)`. -/
theorem exists_isBiasedRect_ge_two_rpow_neg_corr {μ : PMF (X × Y)} {f : X → Y → Bool} {η : ℝ}
    (hη0 : 0 ≤ η) (hμ : IsBalanced μ f) :
    ∃ (A : Finset X) (B : Finset Y),
      IsBiasedRect μ f η A B ∧ (2 : ℝ) ^ (-corrBoundWith η f) ≤ rectMass μ A B := by
  obtain ⟨A, B, hbias, heq⟩ := exists_isBiasedRect_eq_maxBiasedRectMass μ f η
  refine ⟨A, B, hbias, ?_⟩
  rw [heq]
  have hmpos := maxBiasedRectMass_pos hμ hη0
  have hlog : Real.logb 2 (1 / maxBiasedRectMass μ f η) ≤ corrBoundWith η f :=
    le_corrBoundWith hη0 hμ
  have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hrpow
  rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) hmpos]
  simpa [one_div] using hrpow

end BasicCorruption

/-! ### Section 3.1: `SBP(f) ≥ Ω(Corr(f))` and Claim 3.1 -/

section LowerBound

/-- **Claim 3.1** (generalized to any ratio `c > 0`; `c = 1 / 16` is the paper's exact statement):
given a distribution `p` over outcomes and `[0, 1]`-valued conditional acceptance probabilities
`q, r` with `∑' i, p i * q i ≥ α` and `∑' i, p i * r i ≤ (c / 2) * α`, there exists an outcome
`i ∈ p.support` with `q i ≥ α / 2` and `r i ≤ c * q i`. -/
theorem claim_3_1 {ι : Type*} (p : PMF ι) (q r : ι → ℝ) {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hEq : α ≤ ∑' i, (p i).toReal * q i)
    (hEr : ∑' i, (p i).toReal * r i ≤ c / 2 * α) :
    ∃ i ∈ p.support, α / 2 ≤ q i ∧ r i ≤ c * q i := by
  by_contra! h
  have hpt : ∀ i ∈ p.support, c * (q i - α / 2) < r i := by
    intro i hi
    by_cases hqi : α / 2 ≤ q i
    · have hri := h i hi hqi
      nlinarith
    · push Not at hqi
      have : c * (q i - α / 2) < 0 := mul_neg_of_pos_of_neg hc (by linarith)
      linarith [hr0 i]
  have hsum_q : Summable fun i => (p i).toReal * q i :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg ENNReal.toReal_nonneg (hq0 i))
      (fun i => mul_le_of_le_one_right ENNReal.toReal_nonneg (hq1 i)) (PMF.summable_toReal p)
  have hsum_r : Summable fun i => (p i).toReal * r i :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg ENNReal.toReal_nonneg (hr0 i))
      (fun i => mul_le_of_le_one_right ENNReal.toReal_nonneg (hr1 i)) (PMF.summable_toReal p)
  have hsum_lhs : Summable fun i => (p i).toReal * (c * (q i - α / 2)) := by
    have heq : (fun i => (p i).toReal * (c * (q i - α / 2))) =
        fun i => c * ((p i).toReal * q i) - (c * (α / 2)) * (p i).toReal := by
      funext i; ring
    rw [heq]
    exact (hsum_q.mul_left c).sub ((PMF.summable_toReal p).mul_left (c * (α / 2)))
  obtain ⟨i₀, hi₀⟩ := p.support_nonempty
  have hp₀ : 0 < (p i₀).toReal := ENNReal.toReal_pos hi₀ (PMF.apply_ne_top p i₀)
  have hlt : ∑' i, (p i).toReal * (c * (q i - α / 2)) < ∑' i, (p i).toReal * r i := by
    refine Summable.tsum_lt_tsum (i := i₀) (fun i => ?_) ?_ hsum_lhs hsum_r
    · by_cases hi : i ∈ p.support
      · exact mul_le_mul_of_nonneg_left (hpt i hi).le ENNReal.toReal_nonneg
      · simp [(PMF.apply_eq_zero_iff p i).mpr hi]
    · exact mul_lt_mul_of_pos_left (hpt i₀ hi₀) hp₀
  have hlhs_val : ∑' i, (p i).toReal * (c * (q i - α / 2)) =
      c * (∑' i, (p i).toReal * q i) - c * (α / 2) := by
    have heq : (fun i => (p i).toReal * (c * (q i - α / 2))) =
        fun i => c * ((p i).toReal * q i) - (c * (α / 2)) * (p i).toReal := by
      funext i; ring
    rw [heq, Summable.tsum_sub (hsum_q.mul_left c)
      ((PMF.summable_toReal p).mul_left (c * (α / 2))),
      tsum_mul_left, tsum_mul_left, PMF.tsum_toReal, mul_one]
  rw [hlhs_val] at hlt
  nlinarith

variable [Finite X] [Finite Y]

/-- Core corruption argument for a fixed balanced distribution `μ` and a public-coin
`(α, (η / 4) * α)` protocol `π` of depth at most `d`:
`log₂(1 / maxBiasedRectMass μ f η) ≤ d + log₂(1 / α) + 3` (Section 3.1). -/
theorem logb_maxBiasedRectMass_le_of_pubSolvesGap
    {μ : PMF (X × Y)} {f : X → Y → Bool} {η α : ℝ} {π : PublicCoin X Y Bool} {d : ℕ}
    (hμ : IsBalanced μ f) (hη : 0 < η) (hα : 0 < α)
    (hπ : PubSolvesGap π α (η / 4 * α) f) (hd : π.depth ≤ d) :
    Real.logb 2 (1 / maxBiasedRectMass μ f η) ≤ (d : ℝ) + Real.logb 2 (1 / α) + 3 := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  -- Conditional acceptance probabilities `q p` (given `f = true`) and `r p` (given `f = false`).
  let q : Protocol X Y Bool → ℝ := fun p =>
    2 * ∑ xy : X × Y, if f xy.1 xy.2 = true ∧ p.run xy.1 xy.2 = true then (μ xy).toReal else 0
  let r : Protocol X Y Bool → ℝ := fun p =>
    2 * ∑ xy : X × Y, if f xy.1 xy.2 = false ∧ p.run xy.1 xy.2 = true then (μ xy).toReal else 0
  have hq0 : ∀ p, 0 ≤ q p := fun p =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
  have hr0 : ∀ p, 0 ≤ r p := fun p =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
  have hsum1 : ∑ xy : X × Y, (if f xy.1 xy.2 = true then (μ xy).toReal else 0) = 1 / 2 := by
    have h := hμ.measure_true
    rw [PMF.toOuterMeasure_apply_toReal] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases hf : f xy.1 xy.2 = true <;> simp [hf]
  have hsum0 : ∑ xy : X × Y, (if f xy.1 xy.2 = false then (μ xy).toReal else 0) = 1 / 2 := by
    have h := hμ.measure_false
    rw [PMF.toOuterMeasure_apply_toReal] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases hf : f xy.1 xy.2 = false <;> simp [hf]
  have hq1 : ∀ p, q p ≤ 1 := fun p => by
    have hle : ∑ xy : X × Y, (if f xy.1 xy.2 = true ∧ p.run xy.1 xy.2 = true then
        (μ xy).toReal else 0) ≤
        ∑ xy : X × Y, (if f xy.1 xy.2 = true then (μ xy).toReal else 0) :=
      Finset.sum_le_sum fun xy _ => by
        by_cases h1 : f xy.1 xy.2 = true <;> by_cases h2 : p.run xy.1 xy.2 = true <;>
          simp [h1, h2, ENNReal.toReal_nonneg]
    dsimp only [q]; linarith
  have hr1 : ∀ p, r p ≤ 1 := fun p => by
    have hle : ∑ xy : X × Y, (if f xy.1 xy.2 = false ∧ p.run xy.1 xy.2 = true then
        (μ xy).toReal else 0) ≤
        ∑ xy : X × Y, (if f xy.1 xy.2 = false then (μ xy).toReal else 0) :=
      Finset.sum_le_sum fun xy _ => by
        by_cases h1 : f xy.1 xy.2 = false <;> by_cases h2 : p.run xy.1 xy.2 = true <;>
          simp [h1, h2, ENNReal.toReal_nonneg]
    dsimp only [r]; linarith
  -- Exchange `∑' p` and `∑ xy` using summability.
  have htsum_acc (xy : X × Y) :
      ∑' p, (π p).toReal * (if p.run xy.1 xy.2 = true then (1 : ℝ) else 0) =
        pubAcceptProb π xy.1 xy.2 := by
    rw [pubAcceptProb_eq_tsum]
    refine tsum_congr fun p => ?_
    by_cases hp : p.run xy.1 xy.2 = true <;> simp [hp]
  have hEq : α ≤ ∑' p, (π p).toReal * q p := by
    have hsumm (xy : X × Y) : Summable fun p =>
        (π p).toReal *
          (if f xy.1 xy.2 = true ∧ p.run xy.1 xy.2 = true then (μ xy).toReal else 0) :=
      Summable.of_nonneg_of_le
        (fun p => mul_nonneg ENNReal.toReal_nonneg
          (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]))
        (fun p => (mul_le_mul_of_nonneg_left
          (by split_ifs <;> [exact PMF.toReal_apply_le_one μ xy; exact zero_le_one])
          ENNReal.toReal_nonneg).trans_eq (mul_one _))
        (PMF.summable_toReal π)
    have hswap : ∑' p, (π p).toReal * q p =
        2 * ∑ xy : X × Y,
          (if f xy.1 xy.2 = true then (μ xy).toReal * pubAcceptProb π xy.1 xy.2 else 0) := by
      have h1 : (fun p => (π p).toReal * q p) =
          fun p => 2 * ∑ xy : X × Y, (π p).toReal *
            (if f xy.1 xy.2 = true ∧ p.run xy.1 xy.2 = true then (μ xy).toReal else 0) := by
        funext p
        dsimp only [q]
        rw [← mul_assoc, mul_comm (π p).toReal 2, mul_assoc, Finset.mul_sum]
      rw [h1, tsum_mul_left, Summable.tsum_finsetSum (fun xy _ => hsumm xy)]
      congr 1
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hf : f xy.1 xy.2 = true
      · simp only [hf, true_and, ↓reduceIte]
        rw [← htsum_acc xy, ← tsum_mul_left]
        refine tsum_congr fun p => ?_
        by_cases hp : p.run xy.1 xy.2 = true <;> simp [hp, mul_comm]
      · simp [hf]
    rw [hswap]
    have hge : ∑ xy : X × Y, (if f xy.1 xy.2 = true then (μ xy).toReal * α else 0) ≤
        ∑ xy : X × Y,
          (if f xy.1 xy.2 = true then (μ xy).toReal * pubAcceptProb π xy.1 xy.2 else 0) :=
      Finset.sum_le_sum fun xy _ => by
        by_cases hf : f xy.1 xy.2 = true
        · simp only [hf, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hπ.1 xy.1 xy.2 hf) ENNReal.toReal_nonneg
        · simp [hf]
    have hmul : ∑ xy : X × Y, (if f xy.1 xy.2 = true then (μ xy).toReal * α else 0) =
        (1 / 2) * α := by
      rw [← hsum1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xy _ => by split_ifs <;> ring
    linarith
  have hEr : ∑' p, (π p).toReal * r p ≤ (η / 2) / 2 * α := by
    have hsumm (xy : X × Y) : Summable fun p =>
        (π p).toReal *
          (if f xy.1 xy.2 = false ∧ p.run xy.1 xy.2 = true then (μ xy).toReal else 0) :=
      Summable.of_nonneg_of_le
        (fun p => mul_nonneg ENNReal.toReal_nonneg
          (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]))
        (fun p => (mul_le_mul_of_nonneg_left
          (by split_ifs <;> [exact PMF.toReal_apply_le_one μ xy; exact zero_le_one])
          ENNReal.toReal_nonneg).trans_eq (mul_one _))
        (PMF.summable_toReal π)
    have hswap : ∑' p, (π p).toReal * r p =
        2 * ∑ xy : X × Y,
          (if f xy.1 xy.2 = false then (μ xy).toReal * pubAcceptProb π xy.1 xy.2 else 0) := by
      have h1 : (fun p => (π p).toReal * r p) =
          fun p => 2 * ∑ xy : X × Y, (π p).toReal *
            (if f xy.1 xy.2 = false ∧ p.run xy.1 xy.2 = true then (μ xy).toReal else 0) := by
        funext p
        dsimp only [r]
        rw [← mul_assoc, mul_comm (π p).toReal 2, mul_assoc, Finset.mul_sum]
      rw [h1, tsum_mul_left, Summable.tsum_finsetSum (fun xy _ => hsumm xy)]
      congr 1
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hf : f xy.1 xy.2 = false
      · simp only [hf, true_and, ↓reduceIte]
        rw [← htsum_acc xy, ← tsum_mul_left]
        refine tsum_congr fun p => ?_
        by_cases hp : p.run xy.1 xy.2 = true <;> simp [hp, mul_comm]
      · simp [hf]
    rw [hswap]
    have hle : ∑ xy : X × Y,
        (if f xy.1 xy.2 = false then (μ xy).toReal * pubAcceptProb π xy.1 xy.2 else 0) ≤
        ∑ xy : X × Y, (if f xy.1 xy.2 = false then (μ xy).toReal * (η / 4 * α) else 0) :=
      Finset.sum_le_sum fun xy _ => by
        by_cases hf : f xy.1 xy.2 = false
        · simp only [hf, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hπ.2 xy.1 xy.2 hf) ENNReal.toReal_nonneg
        · simp [hf]
    have hmul : ∑ xy : X × Y, (if f xy.1 xy.2 = false then (μ xy).toReal * (η / 4 * α) else 0) =
        (1 / 2) * (η / 4 * α) := by
      rw [← hsum0, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xy _ => by split_ifs <;> ring
    linarith
  -- Step 1: Apply Claim 3.1 to fix a deterministic protocol `p* ∈ π.support`.
  obtain ⟨p, hp_supp, hqp, hrp⟩ :=
    claim_3_1 π q r hα (by positivity : 0 < η / 2) hq0 hq1 hr0 hr1 hEq hEr
  have hpd : p.depth ≤ d := Nat.cast_le.mp ((PublicCoin.depth_le_depth hp_supp).trans hd)
  -- Step 2: Partition accepting inputs into leaf rectangles of `p`.
  set M := maxBiasedRectMass μ f η with hMdef
  have hMpos : 0 < M := maxBiasedRectMass_pos hμ hη.le
  let leafA : Fin p.leafCount → Finset X := fun i => Finset.univ.filter fun x => x ∈ p.leafAlice i
  let leafB : Fin p.leafCount → Finset Y := fun i => Finset.univ.filter fun y => y ∈ p.leafBob i
  let accLeaves : Finset (Fin p.leafCount) := Finset.univ.filter fun i => p.leafOutput i = true
  let largeLeaves : Finset (Fin p.leafCount) :=
    accLeaves.filter fun i => M < rectMass μ (leafA i) (leafB i)
  let smallLeaves : Finset (Fin p.leafCount) :=
    accLeaves.filter fun i => ¬ M < rectMass μ (leafA i) (leafB i)
  have hsum_leaf (g : X → Y → ℝ) :
      ∑ xy : X × Y, (if p.run xy.1 xy.2 = true then g xy.1 xy.2 else 0) =
        ∑ i ∈ accLeaves, ∑ x ∈ leafA i, ∑ y ∈ leafB i, g x y := by
    rw [Fintype.sum_prod_type, p.sum_eq_sum_leaves, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconst : ∀ x ∈ leafA i, ∀ y ∈ leafB i, p.run x y = p.leafOutput i := fun x hx y hy =>
      Protocol.run_eq_leafOutput (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    change (∑ x ∈ leafA i, ∑ y ∈ leafB i, if p.run x y = true then g x y else 0) = _
    by_cases hi : p.leafOutput i = true
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      simp [hconst x hx y hy, hi]
    · simp only [hi]
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      simp [hconst x hx y hy, hi]
  have hq_eq : q p / 2 = ∑ i ∈ accLeaves, rectMassOf μ f true (leafA i) (leafB i) := by
    dsimp only [q]
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    have hrew :
        (∑ xy : X × Y, if f xy.1 xy.2 = true ∧ p.run xy.1 xy.2 = true then (μ xy).toReal else 0) =
        ∑ xy : X × Y,
          if p.run xy.1 xy.2 = true then
            (if f xy.1 xy.2 = true then (μ xy).toReal else 0)
          else 0 :=
      Finset.sum_congr rfl fun xy _ => by
        by_cases h1 : f xy.1 xy.2 = true <;> by_cases h2 : p.run xy.1 xy.2 = true <;> simp [h1, h2]
    rw [hrew, hsum_leaf (fun x y => if f x y = true then (μ (x, y)).toReal else 0)]
    rfl
  have hr_eq : r p / 2 = ∑ i ∈ accLeaves, rectMassOf μ f false (leafA i) (leafB i) := by
    dsimp only [r]
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    have hrew :
        (∑ xy : X × Y, if f xy.1 xy.2 = false ∧ p.run xy.1 xy.2 = true then (μ xy).toReal else 0) =
        ∑ xy : X × Y,
          if p.run xy.1 xy.2 = true then
            (if f xy.1 xy.2 = false then (μ xy).toReal else 0)
          else 0 :=
      Finset.sum_congr rfl fun xy _ => by
        by_cases h1 : f xy.1 xy.2 = false <;> by_cases h2 : p.run xy.1 xy.2 = true <;> simp [h1, h2]
    rw [hrew, hsum_leaf (fun x y => if f x y = false then (μ (x, y)).toReal else 0)]
    rfl
  -- Every large leaf is NOT `η`-biased, so `rectMassOf false > η * rectMass`.
  have hlarge_err : ∀ i ∈ largeLeaves,
      η * rectMass μ (leafA i) (leafB i) < rectMassOf μ f false (leafA i) (leafB i) := by
    intro i hi
    have hgt : M < rectMass μ (leafA i) (leafB i) := (Finset.mem_filter.mp hi).2
    by_contra hle
    push Not at hle
    have hbias : IsBiasedRect μ f η (leafA i) (leafB i) := hle
    linarith [rectMass_le_maxBiasedRectMass hbias]
  -- Total measure of large accepting leaves is strictly less than half the total accepting measure.
  have htot_ge : q p / 2 ≤ ∑ i ∈ accLeaves, rectMass μ (leafA i) (leafB i) := by
    rw [hq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [rectMass_eq_add μ f]
    linarith [rectMassOf_nonneg μ f false (leafA i) (leafB i)]
  have hlarge_lt : ∑ i ∈ largeLeaves, rectMass μ (leafA i) (leafB i) <
      (1 / 2) * ∑ i ∈ accLeaves, rectMass μ (leafA i) (leafB i) := by
    by_contra hge
    push Not at hge
    have hne : largeLeaves.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hge
      linarith
    have hstrict : ∑ i ∈ largeLeaves, η * rectMass μ (leafA i) (leafB i) <
        ∑ i ∈ largeLeaves, rectMassOf μ f false (leafA i) (leafB i) :=
      Finset.sum_lt_sum_of_nonempty hne hlarge_err
    rw [← Finset.mul_sum] at hstrict
    have hsub : ∑ i ∈ largeLeaves, rectMassOf μ f false (leafA i) (leafB i) ≤
        ∑ i ∈ accLeaves, rectMassOf μ f false (leafA i) (leafB i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        rectMassOf_nonneg μ f false _ _
    have : η / 2 * (q p / 2) < r p / 2 := by
      rw [hr_eq]
      nlinarith
    linarith
  have hsplit_leaves : ∑ i ∈ largeLeaves, rectMass μ (leafA i) (leafB i) +
      ∑ i ∈ smallLeaves, rectMass μ (leafA i) (leafB i) =
      ∑ i ∈ accLeaves, rectMass μ (leafA i) (leafB i) :=
    Finset.sum_filter_add_sum_filter_not accLeaves _ _
  have hsmall_gt : α / 8 < ∑ i ∈ smallLeaves, rectMass μ (leafA i) (leafB i) := by
    linarith
  have hsmall_le : ∑ i ∈ smallLeaves, rectMass μ (leafA i) (leafB i) ≤ (2 : ℝ) ^ d * M := by
    calc ∑ i ∈ smallLeaves, rectMass μ (leafA i) (leafB i)
        ≤ ∑ _i ∈ smallLeaves, M :=
          Finset.sum_le_sum fun i hi => not_lt.mp (Finset.mem_filter.mp hi).2
      _ = (smallLeaves.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p.leafCount : ℝ) * M := by
          gcongr
          exact_mod_cast (Finset.card_le_univ smallLeaves).trans_eq (Fintype.card_fin p.leafCount)
      _ ≤ (2 : ℝ) ^ d * M := by
          gcongr
          exact_mod_cast p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right two_pos hpd)
  -- Take `logb 2` of `1 / M ≤ 2 ^ d * (1 / α) * 8`.
  have hbound : 1 / M ≤ (2 : ℝ) ^ d * (1 / α) * 2 ^ (3 : ℕ) := by
    rw [div_le_iff₀ hMpos]
    have hmul := mul_le_mul_of_nonneg_left (hsmall_gt.le.trans hsmall_le)
      (by positivity : (0 : ℝ) ≤ 8 / α)
    have hlhs : 8 / α * (α / 8) = 1 := by field_simp [hα.ne']
    have hrhs : 8 / α * ((2 : ℝ) ^ d * M) = (2 : ℝ) ^ d * (1 / α) * 2 ^ (3 : ℕ) * M := by
      field_simp [hα.ne']; ring
    linarith
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hbound
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, mul_one] at hlog
  linarith

/-- **Section 3.1**: for any `η > 0` and `k : ℕ` with `(1/2)^k ≤ η / 4`,
`Corr_η(f) ≤ (k + 3) * SBP(f)` for every Boolean function `f` on finite domains. -/
theorem corrBoundWith_le_mul_sbpComplexity {η : ℝ} {k : ℕ}
    (hη0 : 0 < η) (hk : (1 / 2 : ℝ) ^ k ≤ η / 4) (f : X → Y → Bool) :
    corrBoundWith η f ≤ ((k : ℝ) + 3) * sbpComplexity f := by
  by_cases hnonconst : (∃ x y, f x y = true) ∧ (∃ x y, f x y = false)
  · obtain ⟨h1, h0⟩ := hnonconst
    refine csSup_le ?_ ?_
    · obtain ⟨μ, hμ⟩ := exists_isBalanced_of_nonconst h1 h0
      exact ⟨_, μ, hμ, rfl⟩
    · rintro _ ⟨μ, hμ, rfl⟩
      suffices h : Real.logb 2 (1 / maxBiasedRectMass μ f η) / ((k : ℝ) + 3) ≤ sbpComplexity f by
        have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
        rwa [div_le_iff₀ hk3, mul_comm] at h
      refine le_sbpComplexity fun α d hα0 hα1 hd => ?_
      obtain ⟨π, hπ, hπd⟩ := pubGapComplexity_le_iff.mp hd
      have hd1 : 1 ≤ d := by
        have h1d := one_le_depth_of_pubSolvesGap hπ (by linarith) h1 h0
        exact Nat.cast_le.mp (h1d.trans hπd)
      have hamp : PubSolvesGap (pubAndAmplify π k) (α ^ k) (η / 4 * α ^ k) f := by
        have hbase := hπ.andAmplify hα0.le k
        refine hbase.mono le_rfl ?_
        rw [div_eq_mul_inv, mul_pow, inv_pow, mul_comm (α ^ k)]
        exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hk) (by positivity)
      have hcor := logb_maxBiasedRectMass_le_of_pubSolvesGap hμ hη0 (pow_pos hα0 k) hamp
        (depth_pubAndAmplify_le hπd k)
      have hlogpow : Real.logb 2 (1 / α ^ k) = (k : ℝ) * Real.logb 2 (1 / α) := by
        rw [one_div, ← inv_pow, ← one_div, Real.logb_pow]
      rw [hlogpow] at hcor
      have hlognn : 0 ≤ Real.logb 2 (1 / α) :=
        Real.logb_nonneg one_lt_two ((one_le_div hα0).mpr hα1)
      have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      rw [div_le_iff₀ hk3]
      push_cast at hcor
      nlinarith
  · -- If `f` is constant, no balanced distribution exists, so `corrBoundWith η f = 0`.
    have := Fintype.ofFinite X
    have := Fintype.ofFinite Y
    have hno : ¬∃ μ : PMF (X × Y), IsBalanced μ f := by
      rintro ⟨μ, hμ⟩
      apply hnonconst
      constructor
      · obtain ⟨x, y, hf, _⟩ := exists_true_mass_ge hμ
        exact ⟨x, y, hf⟩
      · have h0 := hμ.measure_false
        rw [PMF.toOuterMeasure_apply_toReal] at h0
        by_contra! hall
        rw [Finset.sum_eq_zero fun q _ => by simp [hall q.1 q.2]] at h0
        norm_num at h0
    rw [corrBoundWith_eq_zero_of_no_balanced hno]
    exact mul_nonneg (by positivity) (sbpComplexity_nonneg f)

/-- **Theorem 1.1 (lower bound)**: `Corr(f) ≤ 8 * SBP(f)` for every Boolean function `f`. -/
theorem corrBound_le_eight_mul_sbpComplexity (f : X → Y → Bool) :
    corrBound f ≤ 8 * sbpComplexity f := by
  rw [corrBound_eq_corrBoundWith]
  have h := corrBoundWith_le_mul_sbpComplexity (η := 1 / 8) (k := 5) (by norm_num) (by norm_num) f
  norm_num at h
  exact h

end LowerBound

/-! ### Section 3.2: `SBP(f) ≤ 2 + Corr(f)` via Claim 3.2 and Minimax -/

section UpperBound

variable [Finite X] [Finite Y]

/-- Prefix average of a nondecreasingly sorted sequence of nonnegative ratios is at most the
overall average: if `a i / w i ≤ a j / w j` for `i ≤ j` (with `0 < w i`), then
`(∑_{i < k} a i) * (∑_j w j) ≤ (∑_j a j) * (∑_{i < k} w i)`. -/
private theorem prefix_ratio_le_total {m : ℕ} (a w : Fin m → ℝ)
    (hmono : ∀ i j : Fin m, i ≤ j → a i * w j ≤ a j * w i) (k : ℕ) :
    (∑ i : Fin m with i.val < k, a i) * (∑ j : Fin m, w j) ≤
      (∑ j : Fin m, a j) * (∑ i : Fin m with i.val < k, w i) := by
  classical
  let P : Finset (Fin m) := Finset.univ.filter fun i => i.val < k
  let Q : Finset (Fin m) := Finset.univ.filter fun i => ¬ i.val < k
  have hsplit_w : ∑ j : Fin m, w j = (∑ i ∈ P, w i) + ∑ j ∈ Q, w j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < k) w).symm
  have hsplit_a : ∑ j : Fin m, a j = (∑ i ∈ P, a i) + ∑ j ∈ Q, a j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < k) a).symm
  rw [hsplit_w, hsplit_a, mul_add, add_mul]
  have hcross : (∑ i ∈ P, a i) * (∑ j ∈ Q, w j) ≤ (∑ j ∈ Q, a j) * (∑ i ∈ P, w i) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := Q) (t := P)]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hi' : i.val < k := (Finset.mem_filter.mp hi).2
    have hj' : k ≤ j.val := not_lt.mp (Finset.mem_filter.mp hj).2
    exact hmono i j (Fin.le_def.mpr (by omega))
  linarith

/-- **Claim 3.2** (Section 3.2): for every balanced distribution `μ`, setting `α := 2 ^ (-Corr(f))`,
there exists a rectangle `A ×ˢ B` such that `μ(A ×ˢ B | f = 1) ≥ α` and `μ(A ×ˢ B | f = 0) ≤ α / 2`
(equivalently `rectMassOf μ f true A B ≥ α / 2` and `rectMassOf μ f false A B ≤ α / 4`). -/
theorem claim_3_2 {μ : PMF (X × Y)} {f : X → Y → Bool} (hμ : IsBalanced μ f) :
    let α := (2 : ℝ) ^ (-corrBound f)
    ∃ (A : Finset X) (B : Finset Y),
      α / 2 ≤ rectMassOf μ f true A B ∧ rectMassOf μ f false A B ≤ α / 4 := by
  classical
  intro α
  have hα_pos : 0 < α := Real.rpow_pos_of_pos two_pos _
  obtain ⟨S_A, B, hbias, hmass⟩ :=
    exists_isBiasedRect_ge_two_rpow_neg_corr (η := 1 / 8) (by norm_num) hμ
  -- Discard zero-mass rows from `S_A`.
  let posRows : Finset X := S_A.filter fun x => 0 < rectMass μ {x} B
  have hpos_mass : rectMass μ posRows B = rectMass μ S_A B := by
    rw [rectMass_eq_sum, rectMass_eq_sum]
    dsimp only [posRows]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : 0 < rectMass μ {x} B
    · simp [hx]
    · have h0 : ∑ y ∈ B, (μ (x, y)).toReal = 0 :=
        le_antisymm (by simpa [rectMass_singleton_left] using not_lt.mp hx)
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      simpa [hx] using h0.symm
  have hpos_massOf (b : Bool) : rectMassOf μ f b posRows B = rectMassOf μ f b S_A B := by
    rw [rectMassOf_eq_sum, rectMassOf_eq_sum]
    dsimp only [posRows]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : 0 < rectMass μ {x} B
    · simp [hx]
    · have h0 : ∑ y ∈ B, (μ (x, y)).toReal = 0 :=
        le_antisymm (by simpa [rectMass_singleton_left] using not_lt.mp hx)
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      have hle : ∑ y ∈ B, (if f x y = b then (μ (x, y)).toReal else 0) ≤
          ∑ y ∈ B, (μ (x, y)).toReal :=
        Finset.sum_le_sum fun y _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      have hge : 0 ≤ ∑ y ∈ B, (if f x y = b then (μ (x, y)).toReal else 0) :=
        Finset.sum_nonneg fun y _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      have hb0 : ∑ y ∈ B, (if f x y = b then (μ (x, y)).toReal else 0) = 0 := by linarith
      simpa [hx] using hb0.symm
  -- Sort the positive-mass rows by their `0`-error ratio `ρ(x) = μ(row x ∩ 0) / μ(row x)`.
  set m := posRows.card with hmdef
  let e : Fin m ≃ posRows := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let rowW : Fin m → ℝ := fun i => rectMass μ {(e i).1} B
  let rowA : Fin m → ℝ := fun i => rectMassOf μ f false {(e i).1} B
  let ratio : Fin m → ℝ := fun i => rowA i / rowW i
  let σ : Equiv.Perm (Fin m) := Tuple.sort ratio
  let row : Fin m → X := fun i => (e (σ i)).1
  have hrow_inj : Function.Injective row := fun i j h =>
    σ.injective (e.injective (Subtype.ext h))
  have hrow_pos : ∀ i : Fin m, 0 < rowW (σ i) := fun i =>
    (Finset.mem_filter.mp (e (σ i)).2).2
  have hrow_mono : ∀ i j : Fin m, i ≤ j → rowA (σ i) * rowW (σ j) ≤ rowA (σ j) * rowW (σ i) := by
    intro i j hij
    have hr : ratio (σ i) ≤ ratio (σ j) := Tuple.monotone_sort ratio hij
    dsimp only [ratio] at hr
    rwa [div_le_div_iff₀ (hrow_pos i) (hrow_pos j)] at hr
  -- Prefix row sets `pref k = {row i | i < k}`.
  let pref : ℕ → Finset X := fun k => (Finset.univ.filter fun i : Fin m => i.val < k).image row
  have hpref_mass (k : ℕ) : rectMass μ (pref k) B =
      ∑ i : Fin m with i.val < k, rowW (σ i) := by
    simp only [pref, rectMass_eq_sum, Finset.sum_image (fun i _ j _ h => hrow_inj h), rowW, row,
      Finset.sum_singleton]
  have hpref_massOf (b : Bool) (k : ℕ) : rectMassOf μ f b (pref k) B =
      ∑ i : Fin m with i.val < k, rectMassOf μ f b {row i} B := by
    simp only [pref, rectMassOf_eq_sum, Finset.sum_image (fun i _ j _ h => hrow_inj h),
      Finset.sum_singleton]
  have hpref_all : pref m = posRows := by
    ext x
    simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact (e (σ i)).2
    · intro hx
      refine ⟨σ.symm (e.symm ⟨x, hx⟩), (σ.symm (e.symm ⟨x, hx⟩)).isLt, ?_⟩
      simp [row]
  have hpref_bias (k : ℕ) : IsBiasedRect μ f (1 / 8) (pref k) B := by
    rw [isBiasedRect_iff, hpref_massOf, hpref_mass]
    have htotalW : ∑ j : Fin m, rowW (σ j) = rectMass μ S_A B := by
      rw [← hpos_mass, ← hpref_all, hpref_mass]
      refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
    have htotalA : ∑ j : Fin m, rowA (σ j) = rectMassOf μ f false S_A B := by
      rw [← hpos_massOf false, ← hpref_all, hpref_massOf false]
      refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
    have hpre := prefix_ratio_le_total (fun i => rowA (σ i)) (fun i => rowW (σ i)) hrow_mono k
    rw [htotalW, htotalA] at hpre
    have hSA_pos : 0 < rectMass μ S_A B := hα_pos.trans_le hmass
    have h1 : (∑ i : Fin m with i.val < k, rowA (σ i)) * rectMass μ S_A B ≤
        (1 / 8 * rectMass μ S_A B) * (∑ i : Fin m with i.val < k, rowW (σ i)) :=
      hpre.trans (mul_le_mul_of_nonneg_right (isBiasedRect_iff.mp hbias)
        (Finset.sum_nonneg fun i _ => (hrow_pos i).le))
    have h2 : (∑ i : Fin m with i.val < k, rowA (σ i)) ≤
        1 / 8 * (∑ i : Fin m with i.val < k, rowW (σ i)) := by
      nlinarith
    simpa [rowA, row] using h2
  -- Check that the full prefix `pref m` has `1`-mass `≥ (7 / 8) * α > α / 2`.
  have hm_ge : α / 2 ≤ rectMassOf μ f true (pref m) B := by
    rw [hpref_all, hpos_massOf true]
    have hsplit := rectMass_eq_add μ f S_A B
    rw [isBiasedRect_iff] at hbias
    have hα_le : α ≤ rectMass μ S_A B := hmass
    linarith
  -- Find the least `k ≤ m` such that `α / 2 ≤ rectMassOf μ f true (pref k) B`.
  let P : ℕ → Prop := fun k => α / 2 ≤ rectMassOf μ f true (pref k) B
  have hex : ∃ k, P k := ⟨m, hm_ge⟩
  let k := Nat.find hex
  have hk_ge : α / 2 ≤ rectMassOf μ f true (pref k) B := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have h0 : rectMassOf μ f true (pref 0) B = 0 := by
      simp [pref, rectMassOf_eq_sum]
    rw [hk0', h0] at hk_ge
    linarith
  have hk_le_m : k ≤ m := Nat.find_min' hex hm_ge
  by_cases hsmall : rectMassOf μ f true (pref k) B ≤ α
  · refine ⟨pref k, B, hk_ge, ?_⟩
    have hb := hpref_bias k
    rw [isBiasedRect_iff, rectMass_eq_add μ f] at hb
    linarith
  · push Not at hsmall
    have hprev : rectMassOf μ f true (pref (k - 1)) B < α / 2 :=
      not_le.mp (Nat.find_min hex (by omega : k - 1 < k))
    -- Single row `row ⟨k - 1, _⟩` has `1`-mass `> α / 2`; restrict to its `1`-entries!
    let idx : Fin m := ⟨k - 1, by omega⟩
    have hrow_diff : rectMassOf μ f true (pref k) B - rectMassOf μ f true (pref (k - 1)) B =
        rectMassOf μ f true {row idx} B := by
      rw [hpref_massOf true k, hpref_massOf true (k - 1)]
      have hset : (Finset.univ.filter fun i : Fin m => i.val < k) =
          insert idx (Finset.univ.filter fun i : Fin m => i.val < k - 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]
        omega
      rw [hset, Finset.sum_insert]
      · ring
      · simp [idx]
    let B' : Finset Y := B.filter fun y => f (row idx) y = true
    refine ⟨{row idx}, B', ?_, ?_⟩
    · have hB'_true : rectMassOf μ f true {row idx} B' = rectMassOf μ f true {row idx} B := by
        simp only [rectMassOf_singleton_left, B', Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => by
          by_cases h : f (row idx) y = true <;> simp [h]
      rw [hB'_true]
      linarith
    · have hB'_false : rectMassOf μ f false {row idx} B' = 0 := by
        simp only [rectMassOf_singleton_left, B', Finset.sum_filter]
        refine Finset.sum_eq_zero fun y _ => by
          by_cases h : f (row idx) y = true <;> simp [h]
      rw [hB'_false]
      linarith

/-- The 2-bit deterministic protocol checking membership in a rectangle `A ×ˢ B`. -/
def rectProtocol [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y) :
    Protocol X Y Bool :=
  Protocol.alice (fun x => decide (x ∈ A))
    (Protocol.output false)
    (Protocol.bob (fun y => decide (y ∈ B)) (Protocol.output false) (Protocol.output true))

omit [Finite X] [Finite Y] in
/-- Depth of `rectProtocol` is `2`. -/
@[simp] theorem depth_rectProtocol [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y) :
    (rectProtocol A B).depth = 2 := by
  simp [rectProtocol]

omit [Finite X] [Finite Y] in
/-- `rectProtocol A B` accepts `(x, y)` iff `x ∈ A ∧ y ∈ B`. -/
theorem run_rectProtocol [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (x : X) (y : Y) :
    (rectProtocol A B).run x y = decide (x ∈ A ∧ y ∈ B) := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [rectProtocol, hx, hy]

/-- **Section 3.2**: `SBP(f) ≤ 2 + Corr(f)` for every Boolean function `f` on finite domains. -/
theorem sbpComplexity_le_two_add_corrBound (f : X → Y → Bool) :
    sbpComplexity f ≤ 2 + corrBound f := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  by_cases hnonconst : (∃ x y, f x y = true) ∧ (∃ x y, f x y = false)
  · obtain ⟨h1, h0⟩ := hnonconst
    set α : ℝ := (2 : ℝ) ^ (-corrBound f) with hαdef
    have hα_pos : 0 < α := Real.rpow_pos_of_pos two_pos _
    have hcorr_nn : 0 ≤ corrBound f := corrBoundWith_nonneg (by norm_num) (by norm_num) f
    have hα_le_one : α ≤ 1 := by
      rw [hαdef]
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have hdenom : 0 < 1 - α / 2 := by linarith
    -- Define the finite game payoff matrix `M R q` (columns = rectangles, rows = inputs).
    let M : (Finset X × Finset Y) → (X × Y) → ℝ := fun R q =>
      if f q.1 q.2 = true then
        if q.1 ∈ R.1 ∧ q.2 ∈ R.2 then 1 else 0
      else
        if q.1 ∈ R.1 ∧ q.2 ∈ R.2 then 0 else α / (1 - α / 2)
    -- For every input distribution `ν`, some rectangle achieves expected payoff `≥ α`.
    have hgame : ∀ ν : PMF (X × Y), ∃ R : Finset X × Finset Y,
        ∑ q : X × Y, (ν q).toReal * (-M R q) ≤ -α := by
      intro ν
      set p1 : ℝ := (ν.toOuterMeasure {q | f q.1 q.2 = true}).toReal with hp1def
      set p0 : ℝ := (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal with hp0def
      have hp_sum : p1 + p0 = 1 := by
        have hcomp := PMF.toOuterMeasure_toReal_add_compl ν {q : X × Y | f q.1 q.2 = true}
        have heq : {q : X × Y | f q.1 q.2 = true}ᶜ = {q | f q.1 q.2 = false} := by
          ext q; cases f q.1 q.2 <;> simp
        rwa [heq] at hcomp
      have hp1_eq : p1 = ∑ q : X × Y, if f q.1 q.2 = true then (ν q).toReal else 0 := by
        rw [hp1def, PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hf : f q.1 q.2 = true <;> simp [hf]
      have hp0_eq : p0 = ∑ q : X × Y, if f q.1 q.2 = false then (ν q).toReal else 0 := by
        rw [hp0def, PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hf : f q.1 q.2 = false <;> simp [hf]
      by_cases hp0z : p0 = 0
      · -- `ν` is supported on `1`-inputs: take `R = univ × univ`.
        refine ⟨(Finset.univ, Finset.univ), ?_⟩
        have hval : ∑ q : X × Y, (ν q).toReal * M (Finset.univ, Finset.univ) q = p1 := by
          rw [hp1_eq]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hf : f q.1 q.2 = true <;> simp [M, hf]
        have hneg : ∑ q : X × Y, (ν q).toReal * (-M (Finset.univ, Finset.univ) q) = -p1 := by
          simp only [mul_neg, Finset.sum_neg_distrib, hval]
        rw [hneg]
        linarith
      · by_cases hp1z : p1 = 0
        · -- `ν` is supported on `0`-inputs: take `R = ∅ × ∅`.
          refine ⟨(∅, ∅), ?_⟩
          have hval : ∑ q : X × Y, (ν q).toReal * M (∅, ∅) q = p0 * (α / (1 - α / 2)) := by
            rw [hp0_eq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            cases hf : f q.1 q.2 <;> simp [M, hf]
          have hneg : ∑ q : X × Y, (ν q).toReal * (-M (∅, ∅) q) = -(p0 * (α / (1 - α / 2))) := by
            simp only [mul_neg, Finset.sum_neg_distrib, hval]
          rw [hneg]
          have hp01 : p0 = 1 := by linarith
          rw [hp01, one_mul]
          have hge : α ≤ α / (1 - α / 2) := by
            rw [le_div_iff₀ hdenom]
            nlinarith
          linarith
        · -- Both `p1 > 0` and `p0 > 0`: balance `ν` into `μ'` and invoke Claim 3.2.
          have hp1_pos : 0 < p1 := ENNReal.toReal_nonneg.lt_of_ne' hp1z
          have hp0_pos : 0 < p0 := ENNReal.toReal_nonneg.lt_of_ne' hp0z
          let w : X × Y → ℝ := fun q =>
            if f q.1 q.2 = true then (ν q).toReal / (2 * p1) else (ν q).toReal / (2 * p0)
          have hw_nn : ∀ q, 0 ≤ w q := fun q => by
            dsimp only [w]
            split_ifs <;> positivity
          have hw_sum : ∑ q : X × Y, w q = 1 := by
            have hsplit : ∑ q : X × Y, w q =
                (∑ q : X × Y, if f q.1 q.2 = true then (ν q).toReal else 0) / (2 * p1) +
                (∑ q : X × Y, if f q.1 q.2 = false then (ν q).toReal else 0) / (2 * p0) := by
              rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ => ?_
              cases hf : f q.1 q.2 <;> simp [w, hf]
            rw [hsplit, ← hp1_eq, ← hp0_eq]
            field_simp [hp1_pos.ne', hp0_pos.ne']
            ring
          let μ' : PMF (X × Y) := PMF.ofFintype (fun q => ENNReal.ofReal (w q)) (by
            rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => hw_nn q, hw_sum, ENNReal.ofReal_one])
          have hμ'_apply (q : X × Y) : (μ' q).toReal = w q := by
            rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn q)]
          have hμ'_bal : IsBalanced μ' f := by
            rw [isBalanced_iff, PMF.toOuterMeasure_apply_toReal]
            refine Eq.trans ?_ (show
                (∑ q : X × Y, if f q.1 q.2 = true then (ν q).toReal else 0) / (2 * p1) = 1 / 2 by
              rw [← hp1_eq]; field_simp [hp1_pos.ne'])
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hf : f q.1 q.2 = true <;> simp [hμ'_apply, w, hf]
          obtain ⟨A, B, hR1, hR0⟩ := claim_3_2 hμ'_bal
          refine ⟨(A, B), ?_⟩
          have hrect1 : rectMassOf μ' f true A B =
              (rectMassOf ν f true A B) / (2 * p1) := by
            simp only [rectMassOf_eq_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases hf : f x y = true <;> simp [hμ'_apply, w, hf]
          have hrect0 : rectMassOf μ' f false A B =
              (rectMassOf ν f false A B) / (2 * p0) := by
            simp only [rectMassOf_eq_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases hf : f x y = false <;> simp [hμ'_apply, w, hf]
          have hν1 : α * p1 ≤ rectMassOf ν f true A B := by
            rw [hrect1, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p1)] at hR1
            linarith
          have hν0 : rectMassOf ν f false A B ≤ (α / 2) * p0 := by
            rw [hrect0, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p0)] at hR0
            linarith
          have hpay : ∑ q : X × Y, (ν q).toReal * M (A, B) q =
              rectMassOf ν f true A B + (p0 - rectMassOf ν f false A B) * (α / (1 - α / 2)) := by
            have hrect_eq (b : Bool) : rectMassOf ν f b A B =
                ∑ q : X × Y, if f q.1 q.2 = b ∧ q.1 ∈ A ∧ q.2 ∈ B then (ν q).toReal else 0 := by
              rw [Fintype.sum_prod_type, rectMassOf_eq_sum]
              calc ∑ x ∈ A, ∑ y ∈ B, (if f x y = b then (ν (x, y)).toReal else 0)
                  = ∑ x ∈ A, ∑ y : Y,
                      if f x y = b ∧ x ∈ A ∧ y ∈ B then (ν (x, y)).toReal else 0 := by
                    refine Finset.sum_congr rfl fun x hx => ?_
                    rw [← Finset.sum_subset (Finset.subset_univ B)]
                    · refine Finset.sum_congr rfl fun y hy => by
                        by_cases hf : f x y = b <;> simp [hf, hx, hy]
                    · intro y _ hy; simp [hy]
                _ = ∑ x : X, ∑ y : Y,
                      if f x y = b ∧ x ∈ A ∧ y ∈ B then (ν (x, y)).toReal else 0 := by
                    refine Finset.sum_subset (Finset.subset_univ A) fun x _ hx => ?_
                    exact Finset.sum_eq_zero fun y _ => by simp [hx]
            rw [hrect_eq true, hrect_eq false, hp0_eq, ← Finset.sum_sub_distrib, Finset.sum_mul,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            cases hf : f q.1 q.2 <;> by_cases hR : q.1 ∈ A ∧ q.2 ∈ B <;> simp [M, hf, hR]
          have hneg : ∑ q : X × Y, (ν q).toReal * (-M (A, B) q) =
              -(∑ q : X × Y, (ν q).toReal * M (A, B) q) := by
            simp only [mul_neg, Finset.sum_neg_distrib]
          rw [hneg, hpay]
          have hpart0 : α * p0 ≤ (p0 - rectMassOf ν f false A B) * (α / (1 - α / 2)) := by
            have hsub : (1 - α / 2) * p0 ≤ p0 - rectMassOf ν f false A B := by linarith
            calc α * p0 = (1 - α / 2) * p0 * (α / (1 - α / 2)) := by
                  rw [mul_comm (1 - α / 2) p0, mul_assoc, mul_div_cancel₀ _ hdenom.ne', mul_comm]
              _ ≤ (p0 - rectMassOf ν f false A B) * (α / (1 - α / 2)) :=
                mul_le_mul_of_nonneg_right hsub (by positivity)
          linarith [show α * p1 + α * p0 = α by linear_combination α * hp_sum]
    -- Apply von Neumann's minimax theorem (`PMF.exists_forall_sum_mul_le`).
    obtain ⟨D, hD⟩ := PMF.exists_forall_sum_mul_le (fun R q => -M R q) hgame
    let π : PublicCoin X Y Bool := D.map fun R => rectProtocol R.1 R.2
    have hπ_depth : π.depth ≤ (2 : ℕ) :=
      PMF.maxCost_map_le_of_le Protocol.depth _ D fun R _ => by simp
    have hπ_solves : PubSolvesGap π α (α / 2) f := by
      have hD' (q : X × Y) : α ≤ ∑ R : Finset X × Finset Y, (D R).toReal * M R q := by
        have hq := hD q
        simp only [mul_neg, Finset.sum_neg_distrib] at hq
        linarith
      constructor
      · intro x y hf
        have hq := hD' (x, y)
        rw [pubAcceptProb_map_eq_sum]
        refine hq.trans_eq (Finset.sum_congr rfl fun R _ => ?_)
        by_cases hR : x ∈ R.1 ∧ y ∈ R.2 <;> simp [M, hf, run_rectProtocol, hR]
      · intro x y hf
        have hq := hD' (x, y)
        have hsum_M : ∑ R : Finset X × Finset Y, (D R).toReal * M R (x, y) =
            (1 - pubAcceptProb π x y) * (α / (1 - α / 2)) := by
          rw [pubAcceptProb_map_eq_sum]
          have h1 : 1 - ∑ R : Finset X × Finset Y,
              (if (rectProtocol R.1 R.2).run x y = true then (D R).toReal else 0) =
              ∑ R : Finset X × Finset Y,
                if x ∈ R.1 ∧ y ∈ R.2 then 0 else (D R).toReal := by
            rw [← PMF.sum_toReal D, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun R _ => ?_
            by_cases hR : x ∈ R.1 ∧ y ∈ R.2 <;> simp [run_rectProtocol, hR]
          rw [h1, Finset.sum_mul]
          refine Finset.sum_congr rfl fun R _ => ?_
          by_cases hR : x ∈ R.1 ∧ y ∈ R.2 <;> simp [M, hf, hR]
        rw [hsum_M] at hq
        have hmul : α * (1 - α / 2) ≤ (1 - pubAcceptProb π x y) * α := by
          rw [mul_div_assoc'] at hq
          have := (le_div_iff₀ hdenom).mp hq
          linarith
        nlinarith
    have hlog : Real.logb 2 (1 / α) = corrBound f := by
      rw [hαdef, one_div, Real.rpow_neg (by norm_num), inv_inv,
        Real.logb_rpow (by norm_num) (by norm_num)]
    calc sbpComplexity f ≤ (2 : ℕ) + Real.logb 2 (1 / α) :=
          sbpComplexity_le hα_pos hα_le_one (pubGapComplexity_le_depth hπ_solves |>.trans hπ_depth)
      _ = 2 + corrBound f := by rw [Nat.cast_ofNat, hlog]
  · -- If `f` is constant, `sbpComplexity f = 0 ≤ 2 + corrBound f`.
    have hconst : (∀ x y, f x y = true) ∨ (∀ x y, f x y = false) := by
      by_cases h1 : ∃ x y, f x y = true
      · left
        intro x y
        by_contra hf
        exact hnonconst ⟨h1, x, y, Bool.eq_false_iff.mpr hf⟩
      · right
        intro x y
        exact Bool.eq_false_iff.mpr fun hf => h1 ⟨x, y, hf⟩
    have hsbp0 : sbpComplexity f ≤ 0 := by
      rcases hconst with htrue | hfalse
      · have hsol : PubSolvesGap (PMF.pure (Protocol.output true)) 1 (1 / 2) f :=
          ⟨fun x y _ => by simp [pubAcceptProb_pure],
            fun x y hf => by rw [htrue x y] at hf; exact Bool.noConfusion hf⟩
        simpa using sbpComplexity_le (d := 0) zero_lt_one le_rfl
          ((pubGapComplexity_le_depth hsol).trans (by simp))
      · have hsol : PubSolvesGap (PMF.pure (Protocol.output false)) 1 (1 / 2) f :=
          ⟨fun x y hf => by rw [hfalse x y] at hf; exact Bool.noConfusion hf,
            fun x y _ => by simp [pubAcceptProb_pure]⟩
        simpa using sbpComplexity_le (d := 0) zero_lt_one le_rfl
          ((pubGapComplexity_le_depth hsol).trans (by simp))
    have hcorr_nn : 0 ≤ corrBound f := corrBoundWith_nonneg (by norm_num) (by norm_num) f
    linarith

/-- **Theorem 1.1** (Section 1.3 & Section 3): for every Boolean function `f : X → Y → Bool` on
finite domains, `Corr(f) / 8 ≤ SBP(f) ≤ 4 * Corr(f)` (and `SBP(f) ≤ 2 + Corr(f)`). -/
theorem theorem_1_1 (f : X → Y → Bool) :
    corrBound f / 8 ≤ sbpComplexity f ∧ sbpComplexity f ≤ 4 * corrBound f := by
  refine ⟨by linarith [corrBound_le_eight_mul_sbpComplexity f], ?_⟩
  by_cases hnonconst : (∃ x y, f x y = true) ∧ (∃ x y, f x y = false)
  · have h45 := four_fifths_le_corrBound hnonconst.1 hnonconst.2
    linarith [sbpComplexity_le_two_add_corrBound f]
  · have hconst : (∀ x y, f x y = true) ∨ (∀ x y, f x y = false) := by
      by_cases h1 : ∃ x y, f x y = true
      · left
        intro x y
        by_contra hf
        exact hnonconst ⟨h1, x, y, Bool.eq_false_iff.mpr hf⟩
      · right
        intro x y
        exact Bool.eq_false_iff.mpr fun hf => h1 ⟨x, y, hf⟩
    have hsbp0 : sbpComplexity f ≤ 0 := by
      rcases hconst with htrue | hfalse
      · have hsol : PubSolvesGap (PMF.pure (Protocol.output true)) 1 (1 / 2) f :=
          ⟨fun x y _ => by simp [pubAcceptProb_pure],
            fun x y hf => by rw [htrue x y] at hf; exact Bool.noConfusion hf⟩
        simpa using sbpComplexity_le (d := 0) zero_lt_one le_rfl
          ((pubGapComplexity_le_depth hsol).trans (by simp))
      · have hsol : PubSolvesGap (PMF.pure (Protocol.output false)) 1 (1 / 2) f :=
          ⟨fun x y hf => by rw [hfalse x y] at hf; exact Bool.noConfusion hf,
            fun x y _ => by simp [pubAcceptProb_pure]⟩
        simpa using sbpComplexity_le (d := 0) zero_lt_one le_rfl
          ((pubGapComplexity_le_depth hsol).trans (by simp))
    have hcorr_nn : 0 ≤ corrBound f := corrBoundWith_nonneg (by norm_num) (by norm_num) f
    linarith

/-- **Bias-constant robustness of corruption** (Klauck, cited in Section 3): for any `η > 0`
and `k` with `(1/2)^k ≤ η / 4`, `Corr_η(f) ≤ 4 * (k + 3) * Corr(f)`. -/
theorem corrBoundWith_le_mul_corrBound {η : ℝ} {k : ℕ}
    (hη0 : 0 < η) (hk : (1 / 2 : ℝ) ^ k ≤ η / 4) (f : X → Y → Bool) :
    corrBoundWith η f ≤ 4 * ((k : ℝ) + 3) * corrBound f := by
  have h1 := corrBoundWith_le_mul_sbpComplexity hη0 hk f
  have h2 := (theorem_1_1 f).2
  nlinarith

end UpperBound

/-! ### Corollary 1.2: `SBP(DISJ_n) = Θ(n)` and `Corr(DISJ_n) = Θ(n)` -/

section DisjointnessCorruption

/-- `(27 / 32) ^ r ≤ (1 / 2) ^ (r / 5)` since `(27 / 32) ^ 5 ≤ 1 / 2`. -/
private theorem pow_27_32_le_half_pow (r : ℕ) :
    (27 / 32 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ (r / 5) := by
  have h5 : (27 / 32 : ℝ) ^ 5 ≤ 1 / 2 := by norm_num
  have hr : r = 5 * (r / 5) + r % 5 := (Nat.div_add_mod r 5).symm
  calc (27 / 32 : ℝ) ^ r = ((27 / 32 : ℝ) ^ 5) ^ (r / 5) * (27 / 32 : ℝ) ^ (r % 5) := by
        rw [← pow_mul, ← pow_add, ← hr]
    _ ≤ (1 / 2 : ℝ) ^ (r / 5) * 1 := by
        gcongr
        exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = (1 / 2 : ℝ) ^ (r / 5) := mul_one _

/-- From Razborov's corruption lemma (`Disjointness.corrupted_hardDist`), `Corr_{1/36}` of
disjointness on `2m + 1` points is at least `((m + 1) / 48) / 5 - 5`. -/
theorem corrBoundWith_disjoint_finset_ge {m : ℕ} :
    ((((m + 1) / 48) / 5 : ℕ) : ℝ) - 5 ≤
      corrBoundWith (1 / 36) (fun x y : Finset (Fin (2 * m + 1)) => decide (Disjoint x y)) := by
  have hU : Fintype.card (Fin (2 * m + 1)) = 2 * m + 1 := Fintype.card_fin _
  let μ := Disjointness.hardDist m hU
  have hbal : IsBalanced μ (fun x y => decide (Disjoint x y)) :=
    Disjointness.hardDist_toOuterMeasure_disjoint hU
  set r := (m + 1) / 48
  have hr : 48 * r ≤ m + 1 := Nat.mul_div_le (m + 1) 48
  have hcor := Disjointness.corrupted_hardDist hU hr
  -- Every `(1/36)`-biased rectangle has mass `≤ (648 / 17) * ((27 / 32)^r / 2) ≤ 32 * (1/2)^(r/5)`.
  have hmax : maxBiasedRectMass μ (fun x y => decide (Disjoint x y)) (1 / 36) ≤
      32 * (1 / 2 : ℝ) ^ (r / 5) := by
    obtain ⟨A, B, hbias, heq⟩ :=
      exists_isBiasedRect_eq_maxBiasedRectMass μ (fun x y => decide (Disjoint x y)) (1 / 36)
    rw [← heq]
    have hAB := hcor A B
    have h1 : (∑ x ∈ A, ∑ y ∈ B,
        if decide (Disjoint x y) = true then (μ (x, y)).toReal else 0) =
        rectMassOf μ (fun x y => decide (Disjoint x y)) true A B := rfl
    have h0 : (∑ x ∈ A, ∑ y ∈ B,
        if decide (Disjoint x y) = true then 0 else (μ (x, y)).toReal) =
        rectMassOf μ (fun x y => decide (Disjoint x y)) false A B := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : Disjoint x y <;> simp [h]
    rw [h1, h0] at hAB
    have hsplit := rectMass_eq_add μ (fun x y => decide (Disjoint x y)) A B
    have hpow := pow_27_32_le_half_pow r
    have h17 : rectMass μ A B ≤ (324 / 17 : ℝ) * (27 / 32 : ℝ) ^ r := by
      rw [isBiasedRect_iff] at hbias
      linarith
    have h324 : (324 / 17 : ℝ) ≤ 32 := by norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (r / 5)]
  have hmpos : 0 < maxBiasedRectMass μ (fun x y => decide (Disjoint x y)) (1 / 36) :=
    maxBiasedRectMass_pos hbal (by norm_num)
  have hinv : (2 : ℝ) ^ (r / 5) / 32 ≤
      1 / maxBiasedRectMass μ (fun x y => decide (Disjoint x y)) (1 / 36) := by
    rw [div_le_div_iff₀ (by norm_num) hmpos, one_mul]
    have h2 : (2 : ℝ) ^ (r / 5) * (32 * (1 / 2 : ℝ) ^ (r / 5)) = 32 := by
      rw [one_div, inv_pow]
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (r / 5))]
  have hlog : (((r / 5 : ℕ) : ℝ) - 5) ≤
      Real.logb 2 (1 / maxBiasedRectMass μ (fun x y => decide (Disjoint x y)) (1 / 36)) := by
    have h := Real.logb_le_logb_of_le one_lt_two (by positivity) hinv
    rw [Real.logb_div (by positivity) (by norm_num), Real.logb_pow,
      show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, mul_one] at h
    exact h
  exact hlog.trans (le_corrBoundWith (by norm_num) hbal)

/-- Helper: embedding `Finset (Fin k)` into `BitString n` via `Fin.castLEEmb` preserves
`disjointness`. -/
private theorem disjointness_indicator_castLE {k n : ℕ} (hkn : k ≤ n)
    (x y : Finset (Fin k)) :
    disjointness (fun i : Fin n => decide (i ∈ x.map (Fin.castLEEmb hkn)))
      (fun i : Fin n => decide (i ∈ y.map (Fin.castLEEmb hkn))) =
      decide (Disjoint x y) := by
  unfold disjointness
  refine decide_eq_decide.mpr ?_
  rw [← Finset.disjoint_map (Fin.castLEEmb hkn), Finset.disjoint_left]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact forall_congr' fun i => by tauto

/-- **Corollary 1.2** (Section 1.3): `SBP(DISJ_n) = Θ(n)` for all `n ≥ 1`, with explicit universal
constants `n / 10000 ≤ SBP(DISJ_n) ≤ n + 1` (for all `n : ℕ`). -/
theorem corollary_1_2 (n : ℕ) :
    (n : ℝ) / 10000 ≤ sbpComplexity (disjointness : BitString n → BitString n → Bool) ∧
      sbpComplexity (disjointness : BitString n → BitString n → Bool) ≤ (n : ℝ) + 1 := by
  refine ⟨?_, sbpComplexity_le_succ _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sbpComplexity_nonneg]
  by_cases hlarge : 10000 ≤ n
  · set m := (n - 1) / 2
    have hmn : 2 * m + 1 ≤ n := by omega
    have hcorr := corrBoundWith_disjoint_finset_ge (m := m)
    have hsbp_sub : corrBoundWith (1 / 36)
        (fun x y : Finset (Fin (2 * m + 1)) => decide (Disjoint x y)) ≤
        11 * sbpComplexity (fun x y : Finset (Fin (2 * m + 1)) => decide (Disjoint x y)) := by
      have h := corrBoundWith_le_mul_sbpComplexity (η := 1 / 36) (k := 8) (by norm_num)
        (by norm_num) (fun x y : Finset (Fin (2 * m + 1)) => decide (Disjoint x y))
      norm_num at h
      exact h
    have hcomap : sbpComplexity (fun x y : Finset (Fin (2 * m + 1)) => decide (Disjoint x y)) ≤
        sbpComplexity (disjointness : BitString n → BitString n → Bool) := by
      simpa only [disjointness_indicator_castLE hmn] using
        sbpComplexity_comap_le (disjointness : BitString n → BitString n → Bool)
          (fun x : Finset (Fin (2 * m + 1)) => fun i => decide (i ∈ x.map (Fin.castLEEmb hmn)))
          (fun y : Finset (Fin (2 * m + 1)) => fun i => decide (i ∈ y.map (Fin.castLEEmb hmn)))
    have hnat : 11 * n + 50000 ≤ 10000 * (((m + 1) / 48) / 5) := by omega
    have hnatR : 11 * (n : ℝ) + 50000 ≤ 10000 * ((((m + 1) / 48) / 5 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  · -- For `1 ≤ n < 10000`, `disjointness` is non-constant, so `SBP(DISJ_n) ≥ 1 ≥ n / 10000`.
    have h1 : ∃ x y : BitString n, disjointness x y = true :=
      ⟨fun _ => false, fun _ => false, by simp [disjointness]⟩
    have h0 : ∃ x y : BitString n, disjointness x y = false :=
      ⟨fun _ => true, fun _ => true, by
        simp only [disjointness, decide_eq_false_iff_not, not_forall]
        exact ⟨⟨0, hn⟩, by decide⟩⟩
    have hge1 : 1 ≤ sbpComplexity (disjointness : BitString n → BitString n → Bool) := by
      refine le_sbpComplexity fun α d hα0 hα1 hd => ?_
      obtain ⟨μ, hμ, hμd⟩ := pubGapComplexity_le_iff.mp hd
      have hd1 : 1 ≤ d :=
        Nat.cast_le.mp ((one_le_depth_of_pubSolvesGap hμ (by linarith) h1 h0).trans hμd)
      have hlog : 0 ≤ Real.logb 2 (1 / α) := Real.logb_nonneg one_lt_two ((one_le_div hα0).mpr hα1)
      have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      linarith
    have hsmall : (n : ℝ) ≤ 10000 := by exact_mod_cast (show n ≤ 10000 by omega)
    linarith

/-- Corruption bound of `DISJ_n` is `Θ(n)` (via Corollary 1.2 and Theorem 1.1). -/
theorem corrBound_disjointness_bounds (n : ℕ) :
    (n : ℝ) / 40000 ≤ corrBound (disjointness : BitString n → BitString n → Bool) ∧
      corrBound (disjointness : BitString n → BitString n → Bool) ≤ 8 * ((n : ℝ) + 1) := by
  have h1 := theorem_1_1 (disjointness : BitString n → BitString n → Bool)
  have h2 := corollary_1_2 n
  exact ⟨by linarith, by linarith⟩

end DisjointnessCorruption

end Papers.toc_v012a009
