module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty,
   "Further investigations on a question of Zhang and Lü", arXiv:1608.02228v2,
   https://arxiv.org/abs/1608.02228, DOI: https://doi.org/10.1515/aupcsm-2015-0008. Original
   paper copyright (c) 2016 Abhijit Banerjee, Bikash Chakraborty, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02228.Defs
public import Papers.arxiv_1608_02228.SharingCounting
public import Mathlib.Analysis.Calculus.LogDeriv

import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Weighted Value Sharing and Counting Inequalities

Formalizes weighted value sharing (`Definition 1.6`), weighted small-function sharing, divisor
identities for `f / a`, and the global and relative IM partition and zero-derivative avoiding
counting inequalities used in Section 2 and Section 3.

## Main declarations

* `Papers.arxiv_1608_02228.weightedMult`, `Papers.arxiv_1608_02228.SharesWeightedOn`,
  `Papers.arxiv_1608_02228.SharesWeighted`,
  `Papers.arxiv_1608_02228.SharesSmallFunWeighted`
* `Papers.arxiv_1608_02228.valDivisor_div_one_eq_of_order_zero`,
  `Papers.arxiv_1608_02228.sharesWeightedOn_div_one_of_sharesSmallFunWeighted`
* `Papers.arxiv_1608_02228.sharesWeighted_one_partition`,
  `Papers.arxiv_1608_02228.sharesWeightedOn_one_partition`
* `Papers.arxiv_1608_02228.valDivisor_one_ge_two_of_reducedLeft`,
  `Papers.arxiv_1608_02228.valDivisor_one_ge_three_of_reducedLeft_of_one_le`,
  `Papers.arxiv_1608_02228.valDivisor_zero_and_deriv_of_two_le_valDivisor_one`
* `Papers.arxiv_1608_02228.reducedCountingLeft_le_zeroDerivAvoid_zero`,
  `Papers.arxiv_1608_02228.reducedCountingLeft_le_logCounting_logDeriv_zero`

## Source correspondence

* `main.tex` (`arXiv:1608.02228v2`):
  - Definition 1.6: `weightedMult`, `SharesWeightedOn`, `SharesWeighted`,
    `SharesSmallFunWeighted`, `sharesWeightedOn_one_partition`.
  - Section 2 & Section 3 (`main.tex:257,297,311,335`):
    `reducedCountingEqualGeTwo_add_reducedCountingLeft_add_truncated_le`,
    `reducedCountingEqualGeTwo_add_left_add_two_mul_right_le_of_one_le`,
    `reducedCountingEqualGeTwo_add_two_mul_left_add_two_mul_right_le_of_two_le`,
    `two_mul_reducedCountingLeft_le_zeroDerivAvoid_zero_of_one_le`.

## Formalization notes

None in this module; see `README.md`.
-/

public section

open Filter MeasureTheory MeromorphicOn Real Set Topology ValueDistribution
open scoped ENNReal

namespace Papers.arxiv_1608_02228

/-! ### Section 3: Weighted Value Sharing (Definition 1.6) -/

/-- Weighted multiplicity `min (m.toNat) (k + 1)` in `ℕ∞` (Definition 1.6),
wrapping `ValueDistribution.truncatedWeight`. -/
noncomputable def weightedMult (m : ℤ) (k : ℕ∞) : ℕ∞ :=
  (ValueDistribution.truncatedWeight m.toNat k : ℕ∞)

theorem weightedMult_def (m : ℤ) (k : ℕ∞) :
    weightedMult m k = min (m.toNat : ℕ∞) (k + 1) := by
  cases k with
  | top => simp [weightedMult, ValueDistribution.truncatedWeight_top]
  | coe k₀ =>
    rw [weightedMult, ValueDistribution.truncatedWeight_coe]
    norm_cast

@[simp]
theorem weightedMult_top (m : ℤ) : weightedMult m ⊤ = (m.toNat : ℕ∞) := by
  simp [weightedMult_def]

theorem weightedMult_zero (m : ℤ) : weightedMult m 0 = min (m.toNat : ℕ∞) 1 := by
  simp [weightedMult_def]

/-- `f` and `g` share `a` with weight `k` on a subset `U ⊆ ℂ`. -/
def SharesWeightedOn (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, weightedMult (valDivisor f a z) k = weightedMult (valDivisor g a z) k

/-- `f` and `g` share `a` with weight `k` on all of `ℂ` (Definition 1.6),
aliasing `ValueDistribution.SharesValueWithWeight`. -/
abbrev SharesWeighted (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) : Prop :=
  ValueDistribution.SharesValueWithWeight f g a k

/-- `f` and `g` share the small function `a` with weight `k`, i.e., `f - a` and `g - a`
share `(0, k)`. -/
def SharesSmallFunWeighted (f g a : ℂ → ℂ) (k : ℕ∞) : Prop :=
  SharesWeighted (fun z ↦ f z - a z) (fun z ↦ g z - a z) 0 k

theorem sharesWeightedOn_def (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) (U : Set ℂ) :
    SharesWeightedOn f g a k U ↔
      ∀ z ∈ U, weightedMult (valDivisor f a z) k = weightedMult (valDivisor g a z) k :=
  Iff.rfl

theorem sharesWeighted_iff_sharesWeightedOn (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) :
    SharesWeighted f g a k ↔ SharesWeightedOn f g a k univ := by
  rw [SharesWeighted, ValueDistribution.sharesValueWithWeight_def, sharesWeightedOn_def]
  simp only [mem_univ, forall_true_left, weightedMult, ValueDistribution.valueMultiplicity_def,
    Nat.cast_inj]

theorem sharesWeighted_def (f g : ℂ → ℂ) (a : WithTop ℂ) (k : ℕ∞) :
    SharesWeighted f g a k ↔ SharesWeightedOn f g a k univ :=
  sharesWeighted_iff_sharesWeightedOn f g a k

theorem sharesSmallFunWeighted_def (f g a : ℂ → ℂ) (k : ℕ∞) :
    SharesSmallFunWeighted f g a k ↔
      SharesWeighted (fun z ↦ f z - a z) (fun z ↦ g z - a z) 0 k :=
  Iff.rfl

theorem SharesWeightedOn.symm {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞} {U : Set ℂ}
    (h : SharesWeightedOn f g a k U) : SharesWeightedOn g f a k U :=
  fun z hz ↦ (h z hz).symm

theorem SharesWeighted.symm {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (h : SharesWeighted f g a k) : SharesWeighted g f a k :=
  ValueDistribution.SharesValueWithWeight.symm h

theorem SharesSmallFunWeighted.symm {f g a : ℂ → ℂ} {k : ℕ∞}
    (h : SharesSmallFunWeighted f g a k) : SharesSmallFunWeighted g f a k := SharesWeighted.symm h

theorem SharesWeightedOn.trans {f g h : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞} {U : Set ℂ}
    (h₁ : SharesWeightedOn f g a k U) (h₂ : SharesWeightedOn g h a k U) :
    SharesWeightedOn f h a k U := fun z hz ↦ (h₁ z hz).trans (h₂ z hz)

theorem SharesWeighted.trans {f g h : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞}
    (h₁ : SharesWeighted f g a k) (h₂ : SharesWeighted g h a k) :
    SharesWeighted f h a k := ValueDistribution.SharesValueWithWeight.trans h₁ h₂

theorem SharesSmallFunWeighted.trans {f g h a : ℂ → ℂ} {k : ℕ∞}
    (h₁ : SharesSmallFunWeighted f g a k) (h₂ : SharesSmallFunWeighted g h a k) :
    SharesSmallFunWeighted f h a k := SharesWeighted.trans h₁ h₂

theorem SharesWeightedOn.subset {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞} {U V : Set ℂ}
    (hVU : V ⊆ U) (h : SharesWeightedOn f g a k U) : SharesWeightedOn f g a k V :=
  fun z hz ↦ h z (hVU hz)

theorem SharesWeighted.sharesWeightedOn {f g : ℂ → ℂ} {a : WithTop ℂ} {k : ℕ∞} (U : Set ℂ)
    (h : SharesWeighted f g a k) : SharesWeightedOn f g a k U :=
  ((sharesWeighted_def f g a k).mp h).subset (subset_univ U)

theorem SharesWeightedOn.mono_weight {f g : ℂ → ℂ} {a : WithTop ℂ} {p k : ℕ∞} {U : Set ℂ}
    (hpk : p ≤ k) (h : SharesWeightedOn f g a k U) : SharesWeightedOn f g a p U := by
  intro z hz
  have h1 : p + 1 ≤ k + 1 := add_le_add_left hpk 1
  simpa [weightedMult_def, min_assoc, min_eq_right h1] using
    congrArg (fun x ↦ min x (p + 1)) (h z hz)

theorem SharesWeighted.mono_weight {f g : ℂ → ℂ} {a : WithTop ℂ} {p k : ℕ∞}
    (hpk : p ≤ k) (h : SharesWeighted f g a k) : SharesWeighted f g a p :=
  ValueDistribution.SharesValueWithWeight.mono hpk h

theorem SharesSmallFunWeighted.mono_weight {f g a : ℂ → ℂ} {p k : ℕ∞}
    (hpk : p ≤ k) (h : SharesSmallFunWeighted f g a k) : SharesSmallFunWeighted f g a p :=
  SharesWeighted.mono_weight hpk h

theorem SharesWeightedOn.congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) {a : WithTop ℂ} {k : ℕ∞}
    {U : Set ℂ} (h : SharesWeightedOn f₁ g₁ a k U) : SharesWeightedOn f₂ g₂ a k U := by
  intro z hz; rw [← valDivisor_congr_codiscrete hf a, ← valDivisor_congr_codiscrete hg a]
  exact h z hz

theorem SharesWeighted.congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) {a : WithTop ℂ} {k : ℕ∞}
    (h : SharesWeighted f₁ g₁ a k) : SharesWeighted f₂ g₂ a k :=
  ValueDistribution.SharesValueWithWeight.congr_codiscrete hf hg h

theorem SharesSmallFunWeighted.congr_codiscrete {f₁ f₂ g₁ g₂ a₁ a₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) (ha : a₁ =ᶠ[codiscrete ℂ] a₂)
    {k : ℕ∞} (h : SharesSmallFunWeighted f₁ g₁ a₁ k) : SharesSmallFunWeighted f₂ g₂ a₂ k :=
  SharesWeighted.congr_codiscrete (hf.sub ha) (hg.sub ha) h

theorem sharesWeightedOn_top_iff (f g : ℂ → ℂ) (a : WithTop ℂ) (U : Set ℂ) :
    SharesWeightedOn f g a ⊤ U ↔ ∀ z ∈ U, valDivisor f a z = valDivisor g a z := by
  simp only [sharesWeightedOn_def, weightedMult_top, Nat.cast_inj]
  refine forall₂_congr fun z _ ↦ ?_
  have hf := valDivisor_apply_nonneg f a z
  have hg := valDivisor_apply_nonneg g a z
  omega

theorem sharesWeightedOn_zero_iff (f g : ℂ → ℂ) (a : WithTop ℂ) (U : Set ℂ) :
    SharesWeightedOn f g a 0 U ↔ ∀ z ∈ U, (0 < valDivisor f a z ↔ 0 < valDivisor g a z) := by
  simp only [sharesWeightedOn_def, weightedMult_zero]
  refine forall₂_congr fun z _ ↦ ?_
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (valDivisor_apply_nonneg f a z)
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (valDivisor_apply_nonneg g a z)
  rw [hp, hq]; simp only [Int.toNat_natCast]
  rcases p with _ | p <;> rcases q with _ | q <;> simp

theorem sharesWeightedOn_iff_lt (f g : ℂ → ℂ) (a : WithTop ℂ) (k₀ : ℕ) (U : Set ℂ) :
    SharesWeightedOn f g a (k₀ : ℕ∞) U ↔
      ∀ z ∈ U, (valDivisor f a z ≤ (k₀ : ℤ) ∧ valDivisor f a z = valDivisor g a z) ∨
        ((k₀ : ℤ) < valDivisor f a z ∧ (k₀ : ℤ) < valDivisor g a z) := by
  simp only [sharesWeightedOn_def, weightedMult_def]
  refine forall₂_congr fun z _ ↦ ?_
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (valDivisor_apply_nonneg f a z)
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (valDivisor_apply_nonneg g a z)
  rw [hp, hq]; simp only [Int.toNat_natCast]
  have hcast : (k₀ : ℕ∞) + 1 = ((k₀ + 1 : ℕ) : ℕ∞) := by norm_cast
  rw [hcast]
  rcases le_or_gt p k₀ with hp' | hp' <;> rcases le_or_gt q k₀ with hq' | hq'
  · have hp1 : (p : ℕ∞) ≤ ((k₀ + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : p ≤ k₀ + 1)
    have hq1 : (q : ℕ∞) ≤ ((k₀ + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : q ≤ k₀ + 1)
    rw [min_eq_left hp1, min_eq_left hq1, Nat.cast_inj]; omega
  · have hp1 : (p : ℕ∞) ≤ ((k₀ + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : p ≤ k₀ + 1)
    have hq1 : ((k₀ + 1 : ℕ) : ℕ∞) ≤ (q : ℕ∞) := by exact_mod_cast (by omega : k₀ + 1 ≤ q)
    rw [min_eq_left hp1, min_eq_right hq1, Nat.cast_inj]; omega
  · have hp1 : ((k₀ + 1 : ℕ) : ℕ∞) ≤ (p : ℕ∞) := by exact_mod_cast (by omega : k₀ + 1 ≤ p)
    have hq1 : (q : ℕ∞) ≤ ((k₀ + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : q ≤ k₀ + 1)
    rw [min_eq_right hp1, min_eq_left hq1, Nat.cast_inj]; omega
  · have hp1 : ((k₀ + 1 : ℕ) : ℕ∞) ≤ (p : ℕ∞) := by exact_mod_cast (by omega : k₀ + 1 ≤ p)
    have hq1 : ((k₀ + 1 : ℕ) : ℕ∞) ≤ (q : ℕ∞) := by exact_mod_cast (by omega : k₀ + 1 ≤ q)
    rw [min_eq_right hp1, min_eq_right hq1]
    exact iff_of_true rfl (Or.inr ⟨by omega, by omega⟩)

/-- At any `z` where `meromorphicOrderAt a z = 0`, the `1`-divisor of `f / a` equals the
`0`-divisor of `f - a`. -/
theorem valDivisor_div_one_eq_of_order_zero {f a : ℂ → ℂ} (hf : Meromorphic f)
    (ha : Meromorphic a) {z : ℂ} (hz : meromorphicOrderAt a z = 0) :
    valDivisor (fun w ↦ f w / a w) 1 z = valDivisor (fun w ↦ f w - a w) 0 z := by
  have ha_ne0 : ∀ᶠ w in 𝓝[≠] z, a w ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (ha z)).mp (by simp [hz])
  have hcongr : (fun w ↦ f w / a w - 1) =ᶠ[𝓝[≠] z] fun w ↦ (f w - a w) / a w := by
    filter_upwards [ha_ne0] with w hw; field_simp [hw]
  have hord : meromorphicOrderAt (fun w ↦ f w / a w - 1) z =
      meromorphicOrderAt (fun w ↦ f w - a w) z := by
    rw [meromorphicOrderAt_congr hcongr]
    change meromorphicOrderAt ((fun w ↦ f w - a w) / a) z = _
    rw [meromorphicOrderAt_div ((hf z).fun_sub (ha z)) (ha z), hz, sub_zero]
  change valDivisor (fun w ↦ f w / a w) ((1 : ℂ) : WithTop ℂ) z = _
  rw [valDivisor_coe, valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
    Function.locallyFinsuppWithin.posPart_apply,
    divisor_apply ((hf.fun_div ha).fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z),
    divisor_apply (hf.fun_sub ha).meromorphicOn (mem_univ z), hord]

/-- If `f` and `g` share small function `a` with weight `k`, then `f / a` and `g / a` share
`1` with weight `k` away from the zeros and poles of `a`. -/
theorem sharesWeightedOn_div_one_of_sharesSmallFunWeighted {f g a : ℂ → ℂ} {k : ℕ∞}
    (hf : Meromorphic f) (hg : Meromorphic g) (ha : Meromorphic a)
    (hfg : SharesSmallFunWeighted f g a k) :
    SharesWeightedOn (fun z ↦ f z / a z) (fun z ↦ g z / a z) 1 k
      {z | meromorphicOrderAt a z = 0} := by
  intro z hz
  rw [valDivisor_div_one_eq_of_order_zero hf ha hz, valDivisor_div_one_eq_of_order_zero hg ha hz]
  exact ((sharesWeighted_def _ _ _ _).mp hfg) z (mem_univ z)

private lemma nsmul_logCounting (c : ℕ) (D : Function.locallyFinsupp ℂ ℤ) (r : ℝ) :
    (c : ℝ) * D.logCounting r = (c • D).logCounting r := by
  rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul]

private lemma two_mul_logCounting (D : Function.locallyFinsupp ℂ ℤ) (r : ℝ) :
    2 * D.logCounting r = ((2 : ℕ) • D).logCounting r := by
  rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul]; norm_num

private lemma nsmul_divisor_apply (c : ℕ) (D : Function.locallyFinsupp ℂ ℤ) (z : ℂ) :
    (c • D) z = (c : ℤ) * D z := by
  change (c • (D : ℂ → ℤ)) z = _
  simp [Pi.smul_apply]

private lemma truncZeroTop_apply_of_mem {a : ℂ → ℂ} (ha : Meromorphic a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) (z : ℂ) :
    (valDivisor a 0).truncate₁ z + (valDivisor a ⊤).truncate₁ z =
      if meromorphicOrderAt a z = 0 then 0 else 1 := by
  have hntop : meromorphicOrderAt a z ≠ ⊤ := fun htop ↦
    ha0 ((ha.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
  lift meromorphicOrderAt a z to ℤ using hntop with n hn
  have hdiv : divisor a univ z = n := by
    rw [divisor_apply ha.meromorphicOn (mem_univ z), ← hn, WithTop.untop₀_coe]
  rw [Function.locallyFinsuppWithin.truncate_apply, Function.locallyFinsuppWithin.truncate_apply,
    valDivisor_zero, valDivisor_top, Function.locallyFinsuppWithin.posPart_apply,
    Function.locallyFinsuppWithin.negPart_apply, hdiv]
  simp only [posPart_def, negPart_def]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hne : (n : WithTop ℤ) ≠ 0 := by exact_mod_cast hn0
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; omega

private lemma logCounting_le_add_truncZeroTop_of_pointwise {a : ℂ → ℂ} (ha : Meromorphic a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) (D₁ D₂ : Function.locallyFinsupp ℂ ℤ) (k : ℕ) {r : ℝ}
    (hr : 1 ≤ r) (h0 : ∀ z, meromorphicOrderAt a z = 0 → D₁ z ≤ D₂ z)
    (h1 : ∀ z, meromorphicOrderAt a z ≠ 0 → D₁ z ≤ D₂ z + k) :
    D₁.logCounting r ≤
      D₂.logCounting r + (k : ℝ) * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  rw [← truncatedLogCounting_valDivisor a 0, ← truncatedLogCounting_valDivisor a ⊤,
    ← Pi.add_apply, ← map_add, nsmul_logCounting, ← Pi.add_apply, ← map_add]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, nsmul_divisor_apply,
    Function.locallyFinsuppWithin.coe_add, Pi.add_apply, truncZeroTop_apply_of_mem ha ha0 z]
  split_ifs with hza
  · simpa using h0 z hza
  · simpa using h1 z hza

/-- Global IM partition identity: when `F` and `G` share `(1, 0)` on all of `ℂ`,
`N̄(r, 1; F) = N^{1)}_E(r, 1; F) + N̄^{(2}_E(r, 1; F) + N̄_L(r, 1; F) + N̄_L(r, 1; G)`. -/
theorem sharesWeighted_one_partition {F G : ℂ → ℂ} (hFG : SharesWeighted F G 1 0) (r : ℝ) :
    truncatedLogCounting F 1 r =
      countingEqualOne F G 1 r + reducedCountingEqualGeTwo F G 1 r +
        reducedCountingLeft F G 1 r + reducedCountingLeft G F 1 r := by
  obtain ⟨D_E1, hD_E1, hE1⟩ := exists_divisor_countingEqualOne F G 1
  obtain ⟨D_E2, hD_E2, hE2⟩ := exists_divisor_reducedCountingEqualGeTwo F G 1
  obtain ⟨D_LF, hD_LF, hLF⟩ := exists_divisor_reducedCountingLeft F G 1
  obtain ⟨D_LG, hD_LG, hLG⟩ := exists_divisor_reducedCountingLeft G F 1
  have him := (sharesWeightedOn_zero_iff F G 1 univ).mp ((sharesWeighted_def F G 1 0).mp hFG)
  have hdiv : (valDivisor F 1).truncate₁ = D_E1 + D_E2 + D_LF + D_LG := by
    ext z
    simp only [Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      hD_E1 z, hD_E2 z, hD_LF z, hD_LG z]
    have hp := valDivisor_apply_nonneg F 1 z
    have hq := valDivisor_apply_nonneg G 1 z
    have hiff := him z (mem_univ z)
    split_ifs <;> omega
  rw [← truncatedLogCounting_valDivisor, hE1, hE2, hLF, hLG, hdiv, map_add, map_add, map_add]
  rfl

/-- Relative IM partition inequality away from the zeros and poles of `a`. -/
theorem sharesWeightedOn_one_partition {F G a : ℂ → ℂ} {l : ℕ∞} (ha : Meromorphic a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 l {z | meromorphicOrderAt a z = 0}) {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting F 1 r ≤
      countingEqualOne F G 1 r + reducedCountingEqualGeTwo F G 1 r +
        reducedCountingLeft F G 1 r + reducedCountingLeft G F 1 r +
        (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  obtain ⟨D_E1, hD_E1, hE1⟩ := exists_divisor_countingEqualOne F G 1
  obtain ⟨D_E2, hD_E2, hE2⟩ := exists_divisor_reducedCountingEqualGeTwo F G 1
  obtain ⟨D_LF, hD_LF, hLF⟩ := exists_divisor_reducedCountingLeft F G 1
  obtain ⟨D_LG, hD_LG, hLG⟩ := exists_divisor_reducedCountingLeft G F 1
  have him := (sharesWeightedOn_zero_iff F G 1 _).mp (hFG.mono_weight bot_le)
  have hsum : (D_E1 + D_E2 + D_LF + D_LG).logCounting r =
      D_E1.logCounting r + D_E2.logCounting r + D_LF.logCounting r + D_LG.logCounting r := by
    simp only [map_add, Pi.add_apply]
  rw [← truncatedLogCounting_valDivisor, hE1, hE2, hLF, hLG, ← hsum]
  simpa only [Nat.cast_one, one_mul] using
    logCounting_le_add_truncZeroTop_of_pointwise ha ha0 _ _ 1 hr
      (fun z hza ↦ by
        simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
          Function.locallyFinsuppWithin.truncate_apply, hD_E1 z, hD_E2 z, hD_LF z, hD_LG z]
        have hp := valDivisor_apply_nonneg F 1 z
        have hq := valDivisor_apply_nonneg G 1 z
        have hiff := him z hza
        split_ifs <;> omega)
      (fun z _ ↦ by
        simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
          Function.locallyFinsuppWithin.truncate_apply, hD_E1 z, hD_E2 z, hD_LF z, hD_LG z]
        have hp := valDivisor_apply_nonneg F 1 z
        split_ifs <;> omega)

/-- Counting inequality used in the `l = 0` case (`main.tex:335`):
`N̄^{(2}_E(r, 1; F) + N̄_L(r, 1; G) + N̄(r, 1; G) ≤ N(r, 1; G)`. -/
theorem reducedCountingEqualGeTwo_add_reducedCountingLeft_add_truncated_le (F G : ℂ → ℂ)
    {r : ℝ} (hr : 1 ≤ r) :
    reducedCountingEqualGeTwo F G 1 r + reducedCountingLeft G F 1 r +
        truncatedLogCounting G 1 r ≤ logCounting G 1 r := by
  obtain ⟨D_E2, hD_E2, hE2⟩ := exists_divisor_reducedCountingEqualGeTwo F G 1
  obtain ⟨D_LG, hD_LG, hLG⟩ := exists_divisor_reducedCountingLeft G F 1
  rw [hE2, hLG, ← truncatedLogCounting_valDivisor, ← logCounting_valDivisor,
    ← Pi.add_apply, ← map_add, ← Pi.add_apply, ← map_add]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.truncate_apply, hD_E2 z, hD_LG z]
  have hp := valDivisor_apply_nonneg F 1 z
  have hq := valDivisor_apply_nonneg G 1 z
  split_ifs <;> omega

private lemma reducedCountingEqualGeTwo_add_mul_left_add_two_mul_right_le {F G a : ℂ → ℂ}
    {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (ha : Meromorphic a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 (c : ℕ∞) {z | meromorphicOrderAt a z = 0})
    {r : ℝ} (hr : 1 ≤ r) :
    reducedCountingEqualGeTwo F G 1 r + (c : ℝ) * reducedCountingLeft F G 1 r +
        2 * reducedCountingLeft G F 1 r + truncatedLogCounting G 1 r ≤
      logCounting G 1 r + 2 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  obtain ⟨D_E2, hD_E2, hE2⟩ := exists_divisor_reducedCountingEqualGeTwo F G 1
  obtain ⟨D_LF, hD_LF, hLF⟩ := exists_divisor_reducedCountingLeft F G 1
  obtain ⟨D_LG, hD_LG, hLG⟩ := exists_divisor_reducedCountingLeft G F 1
  have hc := (sharesWeightedOn_iff_lt F G 1 c _).mp hFG
  have hc1z : (1 : ℤ) ≤ c := by exact_mod_cast hc1
  have hc2z : (c : ℤ) ≤ 2 := by exact_mod_cast hc2
  have hsum :
      (D_E2 + c • D_LF + (2 : ℕ) • D_LG + (valDivisor G 1).truncate₁).logCounting r =
        D_E2.logCounting r + (c : ℝ) * D_LF.logCounting r + 2 * D_LG.logCounting r +
          (valDivisor G 1).truncate₁.logCounting r := by
    simp only [map_add, map_nsmul, Pi.add_apply, nsmul_eq_mul]; norm_num
  rw [hE2, hLF, hLG, ← truncatedLogCounting_valDivisor, ← logCounting_valDivisor, ← hsum]
  refine logCounting_le_add_truncZeroTop_of_pointwise ha ha0 _ _ 2 hr
    (fun z hza ↦ ?_) (fun z _ ↦ ?_)
  · simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, nsmul_divisor_apply,
      Function.locallyFinsuppWithin.truncate_apply, hD_E2 z, hD_LF z, hD_LG z]
    have hp := valDivisor_apply_nonneg F 1 z
    have hq := valDivisor_apply_nonneg G 1 z
    rcases hc z hza with ⟨_, hEq⟩ | ⟨hgtF, hgtG⟩ <;>
      split_ifs <;> simp only [mul_one, mul_zero] <;> omega
  · simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, nsmul_divisor_apply,
      Function.locallyFinsuppWithin.truncate_apply, hD_E2 z, hD_LF z, hD_LG z]
    have hp := valDivisor_apply_nonneg F 1 z
    have hq := valDivisor_apply_nonneg G 1 z
    split_ifs <;> simp only [mul_one, mul_zero] <;> omega

/-- Counting inequality used in the `l ≥ 1` case (`main.tex:297`). -/
theorem reducedCountingEqualGeTwo_add_left_add_two_mul_right_le_of_one_le {F G a : ℂ → ℂ}
    {l : ℕ∞} (hl : 1 ≤ l) (ha : Meromorphic a) (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 l {z | meromorphicOrderAt a z = 0}) {r : ℝ} (hr : 1 ≤ r) :
    reducedCountingEqualGeTwo F G 1 r + reducedCountingLeft F G 1 r +
        2 * reducedCountingLeft G F 1 r + truncatedLogCounting G 1 r ≤
      logCounting G 1 r + 2 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  simpa using reducedCountingEqualGeTwo_add_mul_left_add_two_mul_right_le
    le_rfl (by decide) ha ha0 (hFG.mono_weight hl) hr

/-- Counting inequality used in the `l ≥ 2` case (`main.tex:311`). -/
theorem reducedCountingEqualGeTwo_add_two_mul_left_add_two_mul_right_le_of_two_le
    {F G a : ℂ → ℂ} {l : ℕ∞} (hl : 2 ≤ l) (ha : Meromorphic a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 l {z | meromorphicOrderAt a z = 0}) {r : ℝ} (hr : 1 ≤ r) :
    reducedCountingEqualGeTwo F G 1 r + 2 * reducedCountingLeft F G 1 r +
        2 * reducedCountingLeft G F 1 r + truncatedLogCounting G 1 r ≤
      logCounting G 1 r + 2 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  simpa using reducedCountingEqualGeTwo_add_mul_left_add_two_mul_right_le
    (by decide) le_rfl ha ha0 (hFG.mono_weight hl) hr

/-- Pointwise multiplicity bound at any `1`-point counted in `N̄_L(r, 1; F)` for `l = 0`. -/
theorem valDivisor_one_ge_two_of_reducedLeft {F G : ℂ → ℂ} {z : ℂ}
    (h1 : 1 ≤ valDivisor G 1 z) (h2 : valDivisor G 1 z < valDivisor F 1 z) :
    2 ≤ valDivisor F 1 z := by omega

/-- Pointwise multiplicity bound at any `1`-point in `U` counted in `N̄_L(r, 1; F)` for `l ≥ 1`.
-/
theorem valDivisor_one_ge_three_of_reducedLeft_of_one_le {F G : ℂ → ℂ} {l : ℕ∞} {U : Set ℂ}
    (hl : 1 ≤ l) (hFG : SharesWeightedOn F G 1 l U) {z : ℂ} (hz : z ∈ U)
    (_h1 : 1 ≤ valDivisor G 1 z) (h2 : valDivisor G 1 z < valDivisor F 1 z) :
    3 ≤ valDivisor F 1 z := by
  have hcase := (sharesWeightedOn_iff_lt F G 1 1 U).mp (hFG.mono_weight hl) z hz
  rcases hcase with ⟨_, hEq⟩ | ⟨hgtF, _⟩ <;> omega

/-- At any `1`-point of `F` of multiplicity `p ≥ 2`, `F` has `0`-divisor `0` and both `deriv F`
and `logDeriv F` have zeros of order `p - 1`. -/
theorem valDivisor_zero_and_deriv_of_two_le_valDivisor_one {F : ℂ → ℂ} (hF : Meromorphic F)
    {z : ℂ} (h2 : 2 ≤ valDivisor F 1 z) :
    valDivisor F 0 z = 0 ∧
      valDivisor (deriv F) 0 z = valDivisor F 1 z - 1 ∧
      valDivisor (logDeriv F) 0 z = valDivisor F 1 z - 1 := by
  have hFm1 : Meromorphic (fun w ↦ F w - 1) := hF.fun_sub (Meromorphic.const 1)
  have h2' : 2 ≤ valDivisor F ((1 : ℂ) : WithTop ℂ) z := h2
  rw [valDivisor_coe, Function.locallyFinsuppWithin.posPart_apply] at h2'
  have hdiv_pos : 0 < divisor (fun w ↦ F w - 1) univ z := by
    rw [posPart_def] at h2'
    change 2 ≤ max (divisor (fun w ↦ F w - 1) univ z) 0 at h2'; omega
  have hntop : meromorphicOrderAt (fun w ↦ F w - 1) z ≠ ⊤ := fun htop ↦ by
    rw [divisor_apply hFm1.meromorphicOn (mem_univ z), htop, WithTop.untop₀_top] at hdiv_pos
    exact lt_irrefl _ hdiv_pos
  lift meromorphicOrderAt (fun w ↦ F w - 1) z to ℤ using hntop with p hp
  have hp2 : 2 ≤ p := by
    rw [divisor_apply hFm1.meromorphicOn (mem_univ z), ← hp, WithTop.untop₀_coe, posPart_def]
      at h2'
    change 2 ≤ max p 0 at h2'; omega
  have hp_eq : valDivisor F 1 z = p := by
    change valDivisor F ((1 : ℂ) : WithTop ℂ) z = p
    rw [valDivisor_coe, Function.locallyFinsuppWithin.posPart_apply,
      divisor_apply hFm1.meromorphicOn (mem_univ z), ← hp, WithTop.untop₀_coe, posPart_def]
    change max p 0 = p; omega
  have hF_sum : F = (fun w ↦ F w - 1) + fun _ ↦ (1 : ℂ) := by ext w; simp
  have hord_1 : meromorphicOrderAt (fun _ : ℂ ↦ (1 : ℂ)) z = 0 := by
    rw [meromorphicOrderAt_const, ite_eq_right_iff]; exact fun h ↦ absurd h one_ne_zero
  have hord_F : meromorphicOrderAt F z = 0 := by
    rw [hF_sum, meromorphicOrderAt_add_eq_right_of_lt (hFm1 z)
      (by rw [hord_1, ← hp]; exact_mod_cast (by omega : 0 < p)), hord_1]
  have hval_F0 : valDivisor F 0 z = 0 := by
    rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
      divisor_apply hF.meromorphicOn (mem_univ z), hord_F, WithTop.untop₀_zero]; simp
  have hd_eq : deriv (fun w ↦ F w - 1) = deriv F := by ext w; exact deriv_sub_const 1
  have hord_dF : meromorphicOrderAt (deriv F) z = ((p - 1 : ℤ) : WithTop ℤ) := by
    rw [← hd_eq]
    exact meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hp.symm
  have hval_dF : valDivisor (deriv F) 0 z = p - 1 := by
    rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
      divisor_apply hF.deriv.meromorphicOn (mem_univ z), hord_dF, WithTop.untop₀_coe, posPart_def]
    omega
  have hord_log : meromorphicOrderAt (logDeriv F) z = ((p - 1 : ℤ) : WithTop ℤ) := by
    rw [logDeriv, meromorphicOrderAt_div (hF.deriv z) (hF z), hord_F, sub_zero, hord_dF]
  have hval_log : valDivisor (logDeriv F) 0 z = p - 1 := by
    rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
      divisor_apply hF.logDeriv.meromorphicOn (mem_univ z), hord_log, WithTop.untop₀_coe,
      posPart_def]
    omega
  exact ⟨hval_F0, hval_dF.trans (by omega), hval_log.trans (by omega)⟩

/-- Unconditional bound `N̄_L(r, 1; F) ≤ N_0(r, 0; F' | F ≠ 0)`. -/
theorem reducedCountingLeft_le_zeroDerivAvoid_zero {F G : ℂ → ℂ} (hF : Meromorphic F)
    {r : ℝ} (hr : 1 ≤ r) : reducedCountingLeft F G 1 r ≤ zeroDerivAvoid F {0} r := by
  obtain ⟨D_LF, hD_LF, hLF⟩ := exists_divisor_reducedCountingLeft F G 1
  obtain ⟨D_Z, hD_Z, hZ⟩ := exists_divisor_zeroDerivAvoid F {0}
  rw [hLF, hZ]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [hD_LF z, hD_Z z, Finset.mem_singleton, forall_eq, WithTop.coe_zero]
  split_ifs with hL hz₁ hz₂
  · obtain ⟨_, h_d, _⟩ :=
      valDivisor_zero_and_deriv_of_two_le_valDivisor_one hF (z := z) (by omega)
    omega
  · obtain ⟨h0, h_d, _⟩ :=
      valDivisor_zero_and_deriv_of_two_le_valDivisor_one hF (z := z) (by omega)
    exact absurd ⟨by omega, h0⟩ hz₁
  · exact hz₂.1.le
  · exact le_rfl

/-- Unconditional bound `N̄_L(r, 1; F) ≤ N(r, 0; F'/F)`. -/
theorem reducedCountingLeft_le_logCounting_logDeriv_zero {F G : ℂ → ℂ}
    (hF : IsNonconstantMeromorphic F) {r : ℝ} (hr : 1 ≤ r) :
    reducedCountingLeft F G 1 r ≤ logCounting (logDeriv F) 0 r :=
  (reducedCountingLeft_le_zeroDerivAvoid_zero hF.meromorphic hr).trans
    (zeroDerivAvoid_singleton_zero_le_logCounting_logDeriv_zero hF hr)

/-- Factor-2 bound `2 * N̄_L(r, 1; F) ≤ N_0(r, 0; F' | F ≠ 0) + 2 * (N̄(r, 0; a) + N̄(r, ∞; a))`
when `1 ≤ l`. -/
theorem two_mul_reducedCountingLeft_le_zeroDerivAvoid_zero_of_one_le {F G a : ℂ → ℂ}
    {l : ℕ∞} (hl : 1 ≤ l) (hF : Meromorphic F) (ha : Meromorphic a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 l {z | meromorphicOrderAt a z = 0}) {r : ℝ} (hr : 1 ≤ r) :
    2 * reducedCountingLeft F G 1 r ≤
      zeroDerivAvoid F {0} r + 2 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) := by
  obtain ⟨D_LF, hD_LF, hLF⟩ := exists_divisor_reducedCountingLeft F G 1
  obtain ⟨D_Z, hD_Z, hZ⟩ := exists_divisor_zeroDerivAvoid F {0}
  rw [hLF, hZ, two_mul_logCounting]
  refine logCounting_le_add_truncZeroTop_of_pointwise ha ha0 _ _ 2 hr
    (fun z hza ↦ ?_) (fun z _ ↦ ?_)
  · simp only [nsmul_divisor_apply, hD_LF z, hD_Z z, Finset.mem_singleton, forall_eq,
      WithTop.coe_zero]
    split_ifs with hL hz₁ hz₂
    · have h3 := valDivisor_one_ge_three_of_reducedLeft_of_one_le hl hFG hza hL.1 hL.2
      obtain ⟨_, h_d, _⟩ :=
        valDivisor_zero_and_deriv_of_two_le_valDivisor_one hF (z := z) (by omega)
      omega
    · have h3 := valDivisor_one_ge_three_of_reducedLeft_of_one_le hl hFG hza hL.1 hL.2
      obtain ⟨h0, h_d, _⟩ :=
        valDivisor_zero_and_deriv_of_two_le_valDivisor_one hF (z := z) (by omega)
      exact absurd ⟨by omega, h0⟩ hz₁
    · have := hz₂.1; omega
    · norm_num
  · simp only [nsmul_divisor_apply, hD_LF z, hD_Z z, Finset.mem_singleton, forall_eq,
      WithTop.coe_zero]
    split_ifs with hL hz₁ hz₂
    · omega
    · omega
    · have := hz₂.1; omega
    · norm_num

/-- Factor-2 bound `2 * N̄_L(r, 1; F) ≤ N(r, 0; F'/F) + 2 * (N̄(r, 0; a) + N̄(r, ∞; a))`
when `1 ≤ l`. -/
theorem two_mul_reducedCountingLeft_le_logCounting_logDeriv_zero_of_one_le {F G a : ℂ → ℂ}
    {l : ℕ∞} (hl : 1 ≤ l) (hF : IsNonconstantMeromorphic F) (ha : Meromorphic a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0)
    (hFG : SharesWeightedOn F G 1 l {z | meromorphicOrderAt a z = 0}) {r : ℝ} (hr : 1 ≤ r) :
    2 * reducedCountingLeft F G 1 r ≤
      logCounting (logDeriv F) 0 r +
        2 * (truncatedLogCounting a 0 r + truncatedLogCounting a ⊤ r) :=
  (two_mul_reducedCountingLeft_le_zeroDerivAvoid_zero_of_one_le hl hF.meromorphic ha ha0 hFG
    hr).trans (add_le_add_left (zeroDerivAvoid_singleton_zero_le_logCounting_logDeriv_zero hF hr)
      _)

end Papers.arxiv_1608_02228
