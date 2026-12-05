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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated

import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Relative Sharing Counting Functions and Zero-Derivative Avoiding Counting

Formalizes the Section 1 relative sharing counting functions (`Definition 1.5`), the Section 2
zero-derivative avoiding counting functions `N_0` and `N̄_0` together with their ramification and
logarithmic-derivative bounds, and supporting meromorphic order and iterated-derivative lemmas.

## Main declarations

* `Papers.arxiv_1608_02228.meromorphic_iteratedDeriv`,
  `Papers.arxiv_1608_02228.meromorphicOrderAt_iteratedDeriv_of_lt_zero`,
  `Papers.arxiv_1608_02228.meromorphicOrderAt_iteratedDeriv_nonneg`,
  `Papers.arxiv_1608_02228.iteratedDeriv_congr_codiscrete`,
  `Papers.arxiv_1608_02228.meromorphic_const_of_deriv_eq_zero_codiscrete`
* `Papers.arxiv_1608_02228.IsNonconstantMeromorphic.eventually_sub_ne_zero`,
  `Papers.arxiv_1608_02228.IsNonconstantMeromorphic.meromorphicOrderAt_sub_ne_top`,
  `Papers.arxiv_1608_02228.IsNonconstantMeromorphic.not_deriv_codiscrete_zero`,
  `Papers.arxiv_1608_02228.IsNonconstantMeromorphic.meromorphicOrderAt_deriv_ne_top`
* `Papers.arxiv_1608_02228.reducedCountingGe_two_eq_logCounting`,
  `Papers.arxiv_1608_02228.exists_divisor_reducedCountingGe_two`
* `Papers.arxiv_1608_02228.reducedCountingLeft`,
  `Papers.arxiv_1608_02228.countingEqualOne`,
  `Papers.arxiv_1608_02228.reducedCountingEqualGeTwo`
* `Papers.arxiv_1608_02228.reducedZeroDerivAvoid`,
  `Papers.arxiv_1608_02228.zeroDerivAvoid`,
  `Papers.arxiv_1608_02228.zeroDerivAvoid_eq_logCounting_deriv_sub`,
  `Papers.arxiv_1608_02228.zeroDerivAvoid_singleton_zero_le_logCounting_logDeriv_zero`,
  `Papers.arxiv_1608_02228.logCounting_logDeriv_top_le`

## Source correspondence

* `main.tex` (`arXiv:1608.02228v2`):
  - Definition 1.5: `reducedCountingLeft`, `countingEqualOne`, `reducedCountingEqualGeTwo`.
  - Section 2 (`N_0`, `N̄_0`, Lemma 2.12 bounds): `reducedZeroDerivAvoid`, `zeroDerivAvoid`,
    `zeroDerivAvoid_eq_logCounting_deriv_sub`,
    `zeroDerivAvoid_singleton_zero_le_logCounting_logDeriv_zero`,
    `logCounting_logDeriv_top_le`.

## Formalization notes

None in this module; see `README.md`.
-/

public section

open Filter MeasureTheory MeromorphicOn Real Set Topology ValueDistribution
open scoped ENNReal

namespace Papers.arxiv_1608_02228

/-! ### Preliminary Divisor and Meromorphic Helpers -/

private noncomputable def restrictDivisor (D₀ : Function.locallyFinsupp ℂ ℤ) (g : ℂ → ℤ)
    (hg : g.support ⊆ D₀.support) : Function.locallyFinsupp ℂ ℤ where
  toFun := g
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' z _ := by
    obtain ⟨t, ht₁, ht₂⟩ := D₀.supportLocallyFiniteWithinDomain z (mem_univ z)
    exact ⟨t, ht₁, ht₂.subset (inter_subset_inter_right t hg)⟩

/-- Every iterated derivative of a meromorphic function on `ℂ` is meromorphic. -/
theorem meromorphic_iteratedDeriv {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) :
    Meromorphic (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv

/-- At a pole of order `-n > 0`, the `k`-th derivative has order `n - k`. -/
theorem meromorphicOrderAt_iteratedDeriv_of_lt_zero {f : ℂ → ℂ} {z : ℂ}
    (hneg : meromorphicOrderAt f z < 0) (k : ℕ) :
    ∃ n : ℤ, n < 0 ∧ meromorphicOrderAt f z = n ∧
      meromorphicOrderAt (iteratedDeriv k f) z = ((n - (k : ℤ) : ℤ) : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hneg.ne_top
  have hn_neg : n < 0 := by simpa [← hn] using hneg
  refine ⟨n, hn_neg, hn.symm, ?_⟩
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hn.symm
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hne0 : ((n - (k : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    simpa [sub_sub, Nat.cast_add, Nat.cast_one, add_assoc] using
      meromorphicOrderAt_deriv_eq_sub_one hne0 ih

/-- Nonnegative meromorphic order is preserved by iterated differentiation. -/
theorem meromorphicOrderAt_iteratedDeriv_nonneg {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hnn : 0 ≤ meromorphicOrderAt f z) (k : ℕ) :
    0 ≤ meromorphicOrderAt (iteratedDeriv k f) z := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hnn
  | succ k ih =>
    rw [iteratedDeriv_succ]
    obtain ⟨G, hG_an, hG_eq⟩ :=
      ((meromorphic_iteratedDeriv hf k z).meromorphicOrderAt_nonneg_iff).mp ih
    rw [meromorphicOrderAt_congr hG_eq.nhdsNE_deriv]
    exact hG_an.deriv.meromorphicOrderAt_nonneg

/-- Codiscrete equality on `ℂ` is preserved by iterated derivatives. -/
theorem iteratedDeriv_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g)
    (k : ℕ) : iteratedDeriv k f =ᶠ[codiscrete ℂ] iteratedDeriv k g := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hfg
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, EventuallyEq, Filter.Eventually,
      mem_codiscrete_iff_forall_mem_nhdsNE]
    intro z
    have h_nhds : iteratedDeriv k f =ᶠ[𝓝[≠] z] iteratedDeriv k g :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp ih z
    exact h_nhds.nhdsNE_deriv

/-- A meromorphic function on `ℂ` whose derivative vanishes codiscretely is codiscretely
constant. -/
theorem meromorphic_const_of_deriv_eq_zero_codiscrete {h : ℂ → ℂ} (hh : Meromorphic h)
    (hd : deriv h =ᶠ[codiscrete ℂ] 0) : ∃ c : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  have hnonneg : ∀ z : ℂ, 0 ≤ meromorphicOrderAt h z := fun z ↦ by
    by_contra! hneg
    obtain ⟨n, hn_neg, hn_eq, _⟩ := meromorphicOrderAt_iteratedDeriv_of_lt_zero hneg 1
    have hord_d : meromorphicOrderAt (deriv h) z = ((n - 1 : ℤ) : WithTop ℤ) :=
      meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hn_neg.ne) hn_eq
    have hcod : deriv h =ᶠ[𝓝[≠] z] (0 : ℂ → ℂ) := mem_codiscrete_iff_forall_mem_nhdsNE.mp hd z
    rw [meromorphicOrderAt_eq_top_iff.mpr hcod] at hord_d
    exact WithTop.top_ne_coe hord_d
  set h₀ := toMeromorphicNFOn h univ
  have hh_eq : h =ᶠ[codiscrete ℂ] h₀ :=
    toMeromorphicNFOn_eqOn_codiscrete hh.meromorphicOn
  have hh₀_nf : MeromorphicNFOn h₀ univ := meromorphicNFOn_toMeromorphicNFOn h univ
  have hh₀_an : ∀ z : ℂ, AnalyticAt ℂ h₀ z := fun z ↦ by
    rw [← (hh₀_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hh.meromorphicOn (mem_univ z)]
    exact hnonneg z
  have hdh₀_cont : Continuous (deriv h₀) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hh₀_an z).deriv.continuousAt
  have hdh₀_cod : deriv h₀ =ᶠ[codiscrete ℂ] 0 := by
    have h1 := iteratedDeriv_congr_codiscrete hh_eq.symm 1
    simp only [iteratedDeriv_one] at h1
    exact h1.trans hd
  have hdh₀_zero : ∀ z : ℂ, deriv h₀ z = 0 := fun z ↦ by
    have h_nhds : deriv h₀ =ᶠ[𝓝[≠] z] (0 : ℂ → ℂ) :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hdh₀_cod z
    exact tendsto_nhds_unique hdh₀_cont.continuousAt.continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' h_nhds.symm)
  have hconst := is_const_of_deriv_eq_zero (fun z ↦ (hh₀_an z).differentiableAt) hdh₀_zero
  exact ⟨h₀ 0, hh_eq.mono fun z hz ↦ hz.trans (hconst z 0)⟩

/-- A non-constant meromorphic function takes any finite value only on a discrete set. -/
theorem IsNonconstantMeromorphic.eventually_sub_ne_zero {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : ℂ) : ∀ᶠ z in codiscrete ℂ, f z - a ≠ 0 := by
  have hm : Meromorphic (fun w ↦ f w - a) := hf.meromorphic.fun_sub (Meromorphic.const a)
  have hntop : ∀ z : ℂ, meromorphicOrderAt (fun w ↦ f w - a) z ≠ ⊤ := fun z htop ↦
    hf.not_const ⟨a,
      ((hm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩).mono
        fun _ hw ↦ sub_eq_zero.mp hw⟩
  change ∀ᶠ z in codiscreteWithin univ, f z - a ≠ 0
  exact hm.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hntop z

/-- Any finite value `a : ℂ` gives finite meromorphic order for `f - a` when `f` is
non-constant meromorphic. -/
theorem IsNonconstantMeromorphic.meromorphicOrderAt_sub_ne_top {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a z : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - a) z ≠ ⊤ := fun htop ↦ by
  have hm : Meromorphic (fun w ↦ f w - a) := hf.meromorphic.fun_sub (Meromorphic.const a)
  exact hf.not_const ⟨a,
    ((hm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩).mono
      fun _ hw ↦ sub_eq_zero.mp hw⟩

/-- The derivative of a non-constant meromorphic function is not codiscretely zero. -/
theorem IsNonconstantMeromorphic.not_deriv_codiscrete_zero {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) : ¬ (deriv f =ᶠ[codiscrete ℂ] 0) := fun hd ↦
  hf.not_const (meromorphic_const_of_deriv_eq_zero_codiscrete hf.meromorphic hd)

/-- The derivative of a non-constant meromorphic function has finite meromorphic order
everywhere. -/
theorem IsNonconstantMeromorphic.meromorphicOrderAt_deriv_ne_top {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (z : ℂ) :
    meromorphicOrderAt (deriv f) z ≠ ⊤ := fun htop ↦
  hf.not_deriv_codiscrete_zero
    ((hf.meromorphic.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)

/-- Bridges `reducedCountingGe f a 2 r` from `Defs.lean` to the difference of truncated
divisors of `valDivisor f a`. -/
theorem reducedCountingGe_two_eq_logCounting (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    reducedCountingGe f a 2 r =
      ((valDivisor f a).truncate (2 : ℤ) (by norm_num) -
        (valDivisor f a).truncate₁).logCounting r := by
  have h := pTruncatedLogCounting_two f a r
  rw [pTruncatedLogCounting_eq_truncate_logCounting, ← truncatedLogCounting_valDivisor] at h
  simp only [Nat.cast_ofNat] at h
  rw [map_sub, Pi.sub_apply]
  linarith

/-- Expresses `reducedCountingGe f a 2` as `D.logCounting` for a `{0, 1}`-valued divisor
supported on points of multiplicity `≥ 2`. -/
theorem exists_divisor_reducedCountingGe_two (f : ℂ → ℂ) (a : WithTop ℂ) :
    ∃ D : Function.locallyFinsupp ℂ ℤ,
      (∀ z, D z = if 2 ≤ valDivisor f a z then 1 else 0) ∧
        ∀ r, reducedCountingGe f a 2 r = D.logCounting r := by
  refine ⟨(valDivisor f a).truncate (2 : ℤ) (by norm_num) - (valDivisor f a).truncate₁,
    fun z ↦ ?_, fun r ↦ reducedCountingGe_two_eq_logCounting f a r⟩
  simp only [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply,
    Function.locallyFinsuppWithin.truncate_apply]
  have hnn := valDivisor_apply_nonneg f a z
  split_ifs <;> omega

/-! ### Section 1: Relative Sharing Counting Functions (Definition 1.5) -/

private noncomputable def reducedCountingLeftDivisor (f g : ℂ → ℂ) (a : WithTop ℂ) :
    Function.locallyFinsupp ℂ ℤ :=
  restrictDivisor (valDivisor f a)
    (fun z ↦ if 1 ≤ valDivisor g a z ∧ valDivisor g a z < valDivisor f a z then 1 else 0)
    fun z hz ↦ by
      rw [Function.mem_support] at hz ⊢
      split_ifs at hz with h <;> [omega; exact absurd rfl hz]

@[simp]
private lemma reducedCountingLeftDivisor_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    reducedCountingLeftDivisor f g a z =
      if 1 ≤ valDivisor g a z ∧ valDivisor g a z < valDivisor f a z then 1 else 0 := rfl

private noncomputable def countingEqualOneDivisor (f g : ℂ → ℂ) (a : WithTop ℂ) :
    Function.locallyFinsupp ℂ ℤ :=
  restrictDivisor (valDivisor f a)
    (fun z ↦ if valDivisor f a z = 1 ∧ valDivisor g a z = 1 then 1 else 0)
    fun z hz ↦ by
      rw [Function.mem_support] at hz ⊢
      split_ifs at hz with h <;> [omega; exact absurd rfl hz]

@[simp]
private lemma countingEqualOneDivisor_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    countingEqualOneDivisor f g a z =
      if valDivisor f a z = 1 ∧ valDivisor g a z = 1 then 1 else 0 := rfl

private noncomputable def reducedCountingEqualGeTwoDivisor (f g : ℂ → ℂ) (a : WithTop ℂ) :
    Function.locallyFinsupp ℂ ℤ :=
  restrictDivisor (valDivisor f a)
    (fun z ↦ if valDivisor f a z = valDivisor g a z ∧ 2 ≤ valDivisor f a z then 1 else 0)
    fun z hz ↦ by
      rw [Function.mem_support] at hz ⊢
      split_ifs at hz with h <;> [omega; exact absurd rfl hz]

@[simp]
private lemma reducedCountingEqualGeTwoDivisor_apply (f g : ℂ → ℂ) (a : WithTop ℂ) (z : ℂ) :
    reducedCountingEqualGeTwoDivisor f g a z =
      if valDivisor f a z = valDivisor g a z ∧ 2 ≤ valDivisor f a z then 1 else 0 := rfl

/-- Relative left reduced counting function `N̄_L(r, a; f)` with respect to `g`
(Definition 1.5), aliasing `ValueDistribution.sharedHigherLogCounting`. -/
noncomputable abbrev reducedCountingLeft (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) : ℝ :=
  ValueDistribution.sharedHigherLogCounting f g a r

/-- Counting function `N^{1)}_E(r, a; f)` relative to `g` (Definition 1.5),
aliasing `ValueDistribution.sharedSimpleLogCounting`. -/
noncomputable abbrev countingEqualOne (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) : ℝ :=
  ValueDistribution.sharedSimpleLogCounting f g a r

/-- Reduced counting function `N̄^{(2}_E(r, a; f)` relative to `g` (Definition 1.5),
aliasing `ValueDistribution.sharedEqualGeTwoLogCounting`. -/
noncomputable abbrev reducedCountingEqualGeTwo (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) : ℝ :=
  ValueDistribution.sharedEqualGeTwoLogCounting f g a r

private lemma logCounting_filter_truncate₁_eq_restrict {f g : ℂ → ℂ} {a : WithTop ℂ}
    (P : ℂ → ℤ → Prop) [DecidablePred fun z ↦ P z (valDivisor f a z)] {h : ℂ → ℤ}
    (hh : h.support ⊆ (valDivisor f a).support)
    (hpt : ∀ z, (ValueDistribution.valueMultiplicity f a z : ℤ) = valDivisor f a z →
      (ValueDistribution.valueMultiplicity g a z : ℤ) = valDivisor g a z →
      min (if P z (valDivisor f a z) then valDivisor f a z else 0) 1 = h z)
    (r : ℝ) :
    (ValueDistribution.filterDivisor (valDivisor f a) P).truncate₁.logCounting r =
      (restrictDivisor (valDivisor f a) h hh).logCounting r := by
  refine congrFun (congrArg Function.locallyFinsuppWithin.logCounting ?_) r
  ext z
  rw [Function.locallyFinsuppWithin.truncate_apply, ValueDistribution.filterDivisor_apply]
  exact hpt z (ValueDistribution.natCast_valueMultiplicity f a z)
    (ValueDistribution.natCast_valueMultiplicity g a z)

private lemma reducedCountingLeft_eq_divisor (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    reducedCountingLeft f g a r = (reducedCountingLeftDivisor f g a).logCounting r := by
  rw [reducedCountingLeft, ValueDistribution.sharedHigherLogCounting_def]
  exact logCounting_filter_truncate₁_eq_restrict (g := g) _ _
    (fun z _ _ ↦ by split_ifs <;> omega) r

private lemma countingEqualOne_eq_divisor (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    countingEqualOne f g a r = (countingEqualOneDivisor f g a).logCounting r := by
  rw [countingEqualOne, ValueDistribution.sharedSimpleLogCounting_def]
  exact logCounting_filter_truncate₁_eq_restrict (g := g) _ _
    (fun z _ _ ↦ by split_ifs <;> omega) r

private lemma reducedCountingEqualGeTwo_eq_divisor (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    reducedCountingEqualGeTwo f g a r = (reducedCountingEqualGeTwoDivisor f g a).logCounting r := by
  rw [reducedCountingEqualGeTwo, ValueDistribution.sharedEqualGeTwoLogCounting_def]
  exact logCounting_filter_truncate₁_eq_restrict (g := g) _ _
    (fun z _ _ ↦ by split_ifs <;> omega) r

/-- Divisor representation for `reducedCountingLeft`. -/
theorem exists_divisor_reducedCountingLeft (f g : ℂ → ℂ) (a : WithTop ℂ) :
    ∃ D : Function.locallyFinsupp ℂ ℤ,
      (∀ z, D z = if 1 ≤ valDivisor g a z ∧ valDivisor g a z < valDivisor f a z then 1 else 0) ∧
        ∀ r, reducedCountingLeft f g a r = D.logCounting r :=
  ⟨reducedCountingLeftDivisor f g a, fun _ ↦ rfl, reducedCountingLeft_eq_divisor f g a⟩

/-- Divisor representation for `countingEqualOne`. -/
theorem exists_divisor_countingEqualOne (f g : ℂ → ℂ) (a : WithTop ℂ) :
    ∃ D : Function.locallyFinsupp ℂ ℤ,
      (∀ z, D z = if valDivisor f a z = 1 ∧ valDivisor g a z = 1 then 1 else 0) ∧
        ∀ r, countingEqualOne f g a r = D.logCounting r :=
  ⟨countingEqualOneDivisor f g a, fun _ ↦ rfl, countingEqualOne_eq_divisor f g a⟩

/-- Divisor representation for `reducedCountingEqualGeTwo`. -/
theorem exists_divisor_reducedCountingEqualGeTwo (f g : ℂ → ℂ) (a : WithTop ℂ) :
    ∃ D : Function.locallyFinsupp ℂ ℤ,
      (∀ z, D z =
        if valDivisor f a z = valDivisor g a z ∧ 2 ≤ valDivisor f a z then 1 else 0) ∧
        ∀ r, reducedCountingEqualGeTwo f g a r = D.logCounting r :=
  ⟨reducedCountingEqualGeTwoDivisor f g a, fun _ ↦ rfl, reducedCountingEqualGeTwo_eq_divisor f g a⟩

theorem reducedCountingLeft_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedCountingLeft f g a r :=
  ValueDistribution.sharedHigherLogCounting_nonneg f g a hr

theorem countingEqualOne_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ countingEqualOne f g a r :=
  ValueDistribution.sharedSimpleLogCounting_nonneg f g a hr

theorem reducedCountingEqualGeTwo_nonneg (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedCountingEqualGeTwo f g a r :=
  ValueDistribution.sharedEqualGeTwoLogCounting_nonneg f g a hr

theorem reducedCountingLeft_congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) (a : WithTop ℂ) (r : ℝ) :
    reducedCountingLeft f₁ g₁ a r = reducedCountingLeft f₂ g₂ a r :=
  congrFun (ValueDistribution.sharedHigherLogCounting_congr_codiscrete hf hg a) r

theorem countingEqualOne_congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) (a : WithTop ℂ) (r : ℝ) :
    countingEqualOne f₁ g₁ a r = countingEqualOne f₂ g₂ a r :=
  congrFun (ValueDistribution.sharedSimpleLogCounting_congr_codiscrete hf hg a) r

theorem reducedCountingEqualGeTwo_congr_codiscrete {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : f₁ =ᶠ[codiscrete ℂ] f₂) (hg : g₁ =ᶠ[codiscrete ℂ] g₂) (a : WithTop ℂ) (r : ℝ) :
    reducedCountingEqualGeTwo f₁ g₁ a r = reducedCountingEqualGeTwo f₂ g₂ a r :=
  congrFun (ValueDistribution.sharedEqualGeTwoLogCounting_congr_codiscrete hf hg a) r

theorem countingEqualOne_comm (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    countingEqualOne f g a r = countingEqualOne g f a r :=
  congrFun (ValueDistribution.sharedSimpleLogCounting_symm f g a) r

theorem reducedCountingEqualGeTwo_comm (f g : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    reducedCountingEqualGeTwo f g a r = reducedCountingEqualGeTwo g f a r :=
  congrFun (ValueDistribution.sharedEqualGeTwoLogCounting_symm f g a) r

theorem reducedCountingLeft_le_truncatedLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ}
    (hr : 1 ≤ r) : reducedCountingLeft f g a r ≤ truncatedLogCounting f a r :=
  ValueDistribution.sharedHigherLogCounting_le_truncatedLogCounting f g a hr

theorem reducedCountingLeft_le_reducedCountingGe_two (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ}
    (hr : 1 ≤ r) : reducedCountingLeft f g a r ≤ reducedCountingGe f a 2 r := by
  rw [reducedCountingLeft_eq_divisor, reducedCountingGe_two_eq_logCounting]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [reducedCountingLeftDivisor_apply, Function.locallyFinsuppWithin.coe_sub,
    Pi.sub_apply, Function.locallyFinsuppWithin.truncate_apply]
  have hnn := valDivisor_apply_nonneg f a z; split_ifs <;> omega

theorem reducedCountingEqualGeTwo_le_reducedCountingGe_two (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ}
    (hr : 1 ≤ r) : reducedCountingEqualGeTwo f g a r ≤ reducedCountingGe f a 2 r := by
  rw [reducedCountingEqualGeTwo_eq_divisor, reducedCountingGe_two_eq_logCounting]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [reducedCountingEqualGeTwoDivisor_apply, Function.locallyFinsuppWithin.coe_sub,
    Pi.sub_apply, Function.locallyFinsuppWithin.truncate_apply]
  have hnn := valDivisor_apply_nonneg f a z; split_ifs <;> omega

theorem countingEqualOne_le_truncatedLogCounting (f g : ℂ → ℂ) (a : WithTop ℂ) {r : ℝ}
    (hr : 1 ≤ r) : countingEqualOne f g a r ≤ truncatedLogCounting f a r :=
  ValueDistribution.sharedSimpleLogCounting_le_truncatedLogCounting f g a hr

/-! ### Section 2: Zero-Derivative Avoiding Counting Functions (`N_0` and `N̄_0`) -/

private noncomputable def reducedZeroDerivAvoidDivisor (F : ℂ → ℂ) (S : Finset ℂ) :
    Function.locallyFinsupp ℂ ℤ :=
  restrictDivisor (valDivisor (deriv F) 0)
    (fun z ↦ if 0 < valDivisor (deriv F) 0 z ∧
      ∀ a ∈ S, valDivisor F (a : WithTop ℂ) z = 0 then 1 else 0)
    fun z hz ↦ by
      rw [Function.mem_support] at hz ⊢
      split_ifs at hz with h <;> [exact h.1.ne'; exact absurd rfl hz]

@[simp]
private lemma reducedZeroDerivAvoidDivisor_apply (F : ℂ → ℂ) (S : Finset ℂ) (z : ℂ) :
    reducedZeroDerivAvoidDivisor F S z =
      if 0 < valDivisor (deriv F) 0 z ∧
        ∀ a ∈ S, valDivisor F (a : WithTop ℂ) z = 0 then 1 else 0 := rfl

private noncomputable def zeroDerivAvoidDivisor (F : ℂ → ℂ) (S : Finset ℂ) :
    Function.locallyFinsupp ℂ ℤ :=
  restrictDivisor (valDivisor (deriv F) 0)
    (fun z ↦ if 0 < valDivisor (deriv F) 0 z ∧
      ∀ a ∈ S, valDivisor F (a : WithTop ℂ) z = 0 then valDivisor (deriv F) 0 z else 0)
    fun z hz ↦ by
      rw [Function.mem_support] at hz ⊢
      split_ifs at hz with h <;> [exact h.1.ne'; exact absurd rfl hz]

@[simp]
private lemma zeroDerivAvoidDivisor_apply (F : ℂ → ℂ) (S : Finset ℂ) (z : ℂ) :
    zeroDerivAvoidDivisor F S z =
      if 0 < valDivisor (deriv F) 0 z ∧
        ∀ a ∈ S, valDivisor F (a : WithTop ℂ) z = 0 then valDivisor (deriv F) 0 z else 0 := rfl

/-- Reduced counting function `N̄_0(r, 0; F' | F ∉ S)` of zeros of `deriv F` avoiding values
`a ∈ S` of `F`, counted once each. Coincides with
`ValueDistribution.ramificationTruncatedLogCounting` for meromorphic functions `F`. -/
noncomputable def reducedZeroDerivAvoid (F : ℂ → ℂ) (S : Finset ℂ) (r : ℝ) : ℝ :=
  (reducedZeroDerivAvoidDivisor F S).logCounting r

/-- Counting function `N_0(r, 0; F' | F ∉ S)` of zeros of `deriv F` avoiding values `a ∈ S`
of `F`, counted with multiplicity. Coincides with `ValueDistribution.ramificationLogCounting`
for meromorphic functions `F`. -/
noncomputable def zeroDerivAvoid (F : ℂ → ℂ) (S : Finset ℂ) (r : ℝ) : ℝ :=
  (zeroDerivAvoidDivisor F S).logCounting r

/-- For any meromorphic function `F`, `reducedZeroDerivAvoid F S` equals
`ValueDistribution.ramificationTruncatedLogCounting F S`. -/
theorem reducedZeroDerivAvoid_eq_ramificationTruncatedLogCounting {F : ℂ → ℂ} (hF : Meromorphic F)
    (S : Finset ℂ) (r : ℝ) :
    reducedZeroDerivAvoid F S r = ValueDistribution.ramificationTruncatedLogCounting F S r := by
  rw [reducedZeroDerivAvoid, ValueDistribution.ramificationTruncatedLogCounting_def]
  refine congrFun (congrArg Function.locallyFinsuppWithin.logCounting ?_) r
  ext z; classical
  rw [Function.locallyFinsuppWithin.truncate_apply, ValueDistribution.filterDivisor_apply,
    reducedZeroDerivAvoidDivisor_apply]
  change _ = min (if valDivisor F ⊤ z = 0 ∧ ∀ a ∈ S, valDivisor F (a : WithTop ℂ) z = 0
    then valDivisor (deriv F) 0 z else 0) 1
  by_cases hd0 : 0 < valDivisor (deriv F) 0 z
  · have htop0 : valDivisor F ⊤ z = 0 := by
      by_contra htop
      have htop_pos : 0 < valDivisor F ⊤ z := by
        have := valDivisor_apply_nonneg F ⊤ z; omega
      have hdiv_neg : divisor F univ z < 0 := by
        rw [valDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def] at htop_pos
        omega
      have hord_neg : meromorphicOrderAt F z < 0 := by
        by_contra! hnn
        have hun := WithTop.untop₀_nonneg.mpr hnn
        rw [divisor_apply hF.meromorphicOn (mem_univ z)] at hdiv_neg
        omega
      obtain ⟨n, hn_neg, hn_eq, _⟩ := meromorphicOrderAt_iteratedDeriv_of_lt_zero hord_neg 1
      have hord_d : meromorphicOrderAt (deriv F) z = ((n - 1 : ℤ) : WithTop ℤ) :=
        meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hn_neg.ne) hn_eq
      have hval0 : valDivisor (deriv F) 0 z = 0 := by
        rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
          divisor_apply hF.deriv.meromorphicOn (mem_univ z), hord_d,
          WithTop.untop₀_coe, posPart_def]
        omega
      omega
    simp only [htop0, hd0, true_and]
    split_ifs <;> omega
  · have hdz : valDivisor (deriv F) 0 z = 0 := by
      have := valDivisor_apply_nonneg (deriv F) 0 z; omega
    simp only [hdz]
    split_ifs <;> omega

/-- For any meromorphic function `F`, `zeroDerivAvoid F S` equals
`ValueDistribution.ramificationLogCounting F S`. -/
theorem zeroDerivAvoid_eq_ramificationLogCounting {F : ℂ → ℂ} (hF : Meromorphic F)
    (S : Finset ℂ) (r : ℝ) :
    zeroDerivAvoid F S r = ValueDistribution.ramificationLogCounting F S r := by
  rw [zeroDerivAvoid, ValueDistribution.ramificationLogCounting_def]
  refine congrFun (congrArg Function.locallyFinsuppWithin.logCounting ?_) r
  ext z; classical
  rw [ValueDistribution.filterDivisor_apply, zeroDerivAvoidDivisor_apply]
  change _ = if valDivisor F ⊤ z = 0 ∧ ∀ a ∈ S, valDivisor F (a : WithTop ℂ) z = 0
    then valDivisor (deriv F) 0 z else 0
  by_cases hd0 : 0 < valDivisor (deriv F) 0 z
  · have htop0 : valDivisor F ⊤ z = 0 := by
      by_contra htop
      have htop_pos : 0 < valDivisor F ⊤ z := by
        have := valDivisor_apply_nonneg F ⊤ z; omega
      have hdiv_neg : divisor F univ z < 0 := by
        rw [valDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def] at htop_pos
        omega
      have hord_neg : meromorphicOrderAt F z < 0 := by
        by_contra! hnn
        have hun := WithTop.untop₀_nonneg.mpr hnn
        rw [divisor_apply hF.meromorphicOn (mem_univ z)] at hdiv_neg
        omega
      obtain ⟨n, hn_neg, hn_eq, _⟩ := meromorphicOrderAt_iteratedDeriv_of_lt_zero hord_neg 1
      have hord_d : meromorphicOrderAt (deriv F) z = ((n - 1 : ℤ) : WithTop ℤ) :=
        meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hn_neg.ne) hn_eq
      have hval0 : valDivisor (deriv F) 0 z = 0 := by
        rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
          divisor_apply hF.deriv.meromorphicOn (mem_univ z), hord_d,
          WithTop.untop₀_coe, posPart_def]
        omega
      omega
    simp only [htop0, hd0, true_and]
  · have hdz : valDivisor (deriv F) 0 z = 0 := by
      have := valDivisor_apply_nonneg (deriv F) 0 z; omega
    simp only [hdz]
    split_ifs <;> omega

/-- Divisor representation for `reducedZeroDerivAvoid`. -/
theorem exists_divisor_reducedZeroDerivAvoid (F : ℂ → ℂ) (S : Finset ℂ) :
    ∃ D : Function.locallyFinsupp ℂ ℤ,
      (∀ z, D z = if 0 < valDivisor (deriv F) 0 z ∧
        ∀ a ∈ S, valDivisor F (a : WithTop ℂ) z = 0 then 1 else 0) ∧
        ∀ r, reducedZeroDerivAvoid F S r = D.logCounting r :=
  ⟨reducedZeroDerivAvoidDivisor F S, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Divisor representation for `zeroDerivAvoid`. -/
theorem exists_divisor_zeroDerivAvoid (F : ℂ → ℂ) (S : Finset ℂ) :
    ∃ D : Function.locallyFinsupp ℂ ℤ,
      (∀ z, D z = if 0 < valDivisor (deriv F) 0 z ∧
        ∀ a ∈ S, valDivisor F (a : WithTop ℂ) z = 0 then valDivisor (deriv F) 0 z else 0) ∧
        ∀ r, zeroDerivAvoid F S r = D.logCounting r :=
  ⟨zeroDerivAvoidDivisor F S, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem reducedZeroDerivAvoid_nonneg (F : ℂ → ℂ) (S : Finset ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedZeroDerivAvoid F S r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ by
    change 0 ≤ reducedZeroDerivAvoidDivisor F S z
    rw [reducedZeroDerivAvoidDivisor_apply]; split_ifs <;> norm_num) hr

theorem zeroDerivAvoid_nonneg (F : ℂ → ℂ) (S : Finset ℂ) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ zeroDerivAvoid F S r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ by
    change 0 ≤ zeroDerivAvoidDivisor F S z
    rw [zeroDerivAvoidDivisor_apply]; split_ifs with h <;> [exact h.1.le; exact le_rfl]) hr

theorem reducedZeroDerivAvoid_le_zeroDerivAvoid (F : ℂ → ℂ) (S : Finset ℂ) {r : ℝ}
    (hr : 1 ≤ r) : reducedZeroDerivAvoid F S r ≤ zeroDerivAvoid F S r := by
  rw [reducedZeroDerivAvoid, zeroDerivAvoid]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [reducedZeroDerivAvoidDivisor_apply, zeroDerivAvoidDivisor_apply]
  split_ifs with h <;> [omega; exact le_rfl]

theorem reducedZeroDerivAvoid_mono_set (F : ℂ → ℂ) {S₁ S₂ : Finset ℂ} (hS : S₁ ⊆ S₂)
    {r : ℝ} (hr : 1 ≤ r) : reducedZeroDerivAvoid F S₂ r ≤ reducedZeroDerivAvoid F S₁ r := by
  rw [reducedZeroDerivAvoid, reducedZeroDerivAvoid]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [reducedZeroDerivAvoidDivisor_apply]
  split_ifs with h₂ h₁ h₁ <;>
    first | exact le_rfl | exact absurd ⟨h₂.1, fun a ha ↦ h₂.2 a (hS ha)⟩ h₁ | norm_num

theorem zeroDerivAvoid_mono_set (F : ℂ → ℂ) {S₁ S₂ : Finset ℂ} (hS : S₁ ⊆ S₂) {r : ℝ}
    (hr : 1 ≤ r) : zeroDerivAvoid F S₂ r ≤ zeroDerivAvoid F S₁ r := by
  rw [zeroDerivAvoid, zeroDerivAvoid]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [zeroDerivAvoidDivisor_apply]
  split_ifs with h₂ h₁ h₁ <;>
    first | exact le_rfl | exact absurd ⟨h₂.1, fun a ha ↦ h₂.2 a (hS ha)⟩ h₁ | exact h₁.1.le

theorem reducedZeroDerivAvoid_congr_codiscrete {F G : ℂ → ℂ} (hFG : F =ᶠ[codiscrete ℂ] G)
    (S : Finset ℂ) (r : ℝ) : reducedZeroDerivAvoid F S r = reducedZeroDerivAvoid G S r := by
  have hd : deriv F =ᶠ[codiscrete ℂ] deriv G := by
    simpa [iteratedDeriv_one] using iteratedDeriv_congr_codiscrete hFG 1
  have hdiv : reducedZeroDerivAvoidDivisor F S = reducedZeroDerivAvoidDivisor G S := by
    ext z; simp only [reducedZeroDerivAvoidDivisor_apply, valDivisor_congr_codiscrete hFG,
      valDivisor_congr_codiscrete hd]
  rw [reducedZeroDerivAvoid, reducedZeroDerivAvoid, hdiv]

theorem zeroDerivAvoid_congr_codiscrete {F G : ℂ → ℂ} (hFG : F =ᶠ[codiscrete ℂ] G)
    (S : Finset ℂ) (r : ℝ) : zeroDerivAvoid F S r = zeroDerivAvoid G S r := by
  have hd : deriv F =ᶠ[codiscrete ℂ] deriv G := by
    simpa [iteratedDeriv_one] using iteratedDeriv_congr_codiscrete hFG 1
  have hdiv : zeroDerivAvoidDivisor F S = zeroDerivAvoidDivisor G S := by
    ext z; simp only [zeroDerivAvoidDivisor_apply, valDivisor_congr_codiscrete hFG,
      valDivisor_congr_codiscrete hd]
  rw [zeroDerivAvoid, zeroDerivAvoid, hdiv]

/-- Exact ramification identity expressing `N_0(r, 0; F' | F ∉ S)` in terms of
`N(r, 0; F')` and the excess multiplicities at values in `S`. -/
theorem zeroDerivAvoid_eq_logCounting_deriv_sub {F : ℂ → ℂ} (hF : IsNonconstantMeromorphic F)
    (S : Finset ℂ) (r : ℝ) :
    zeroDerivAvoid F S r =
      logCounting (deriv F) 0 r -
        ∑ a ∈ S,
          (logCounting F (a : WithTop ℂ) r - truncatedLogCounting F (a : WithTop ℂ) r) := by
  classical
  have hdiv : zeroDerivAvoidDivisor F S =
      valDivisor (deriv F) 0 -
        ∑ a ∈ S, (valDivisor F (a : WithTop ℂ) - (valDivisor F (a : WithTop ℂ)).truncate₁) := by
    ext z
    simp only [zeroDerivAvoidDivisor_apply, Function.locallyFinsuppWithin.coe_sub,
      Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
      Function.locallyFinsuppWithin.truncate_apply, Pi.sub_apply]
    by_cases hex : ∃ a ∈ S, 0 < valDivisor F (a : WithTop ℂ) z
    · obtain ⟨a₀, ha₀, ha₀_pos⟩ := hex
      have hfalse : ¬ (0 < valDivisor (deriv F) 0 z ∧
          ∀ a ∈ S, valDivisor F (a : WithTop ℂ) z = 0) :=
        fun h ↦ by have := h.2 a₀ ha₀; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfalse)]
      set g : ℂ → ℂ := fun w ↦ F w - a₀
      have hg : Meromorphic g := hF.meromorphic.fun_sub (Meromorphic.const a₀)
      have hdiv_g : valDivisor F (a₀ : WithTop ℂ) z = (divisor g univ)⁺ z := by
        rw [valDivisor_coe]
      lift meromorphicOrderAt g z to ℤ using hF.meromorphicOrderAt_sub_ne_top a₀ z with m hm
      have hm1 : 1 ≤ m := by
        rw [hdiv_g, Function.locallyFinsuppWithin.posPart_apply,
          divisor_apply hg.meromorphicOn (mem_univ z), ← hm, WithTop.untop₀_coe, posPart_def]
          at ha₀_pos
        change 0 < max m 0 at ha₀_pos; omega
      have hother : ∀ a ∈ S, a ≠ a₀ →
          valDivisor F (a : WithTop ℂ) z - min (valDivisor F (a : WithTop ℂ) z) 1 = 0 := by
        intro a _ hne
        have hsum : (fun w ↦ F w - a) = g + fun _ ↦ a₀ - a := by ext w; simp [g]
        have hord_c : meromorphicOrderAt (fun _ : ℂ ↦ a₀ - a) z = 0 := by
          rw [meromorphicOrderAt_const, ite_eq_right_iff]
          exact fun h ↦ absurd (sub_eq_zero.mp h).symm hne
        have hord_a : meromorphicOrderAt (fun w ↦ F w - a) z = 0 := by
          rw [hsum, meromorphicOrderAt_add_eq_right_of_lt (hg z)
            (by rw [hord_c, ← hm]; exact_mod_cast (by omega : 0 < m)), hord_c]
        have hdiv0 : valDivisor F (a : WithTop ℂ) z = 0 := by
          rw [valDivisor_coe, Function.locallyFinsuppWithin.posPart_apply,
            divisor_apply (hF.meromorphic.fun_sub (Meromorphic.const a)).meromorphicOn
              (mem_univ z), hord_a, WithTop.untop₀_zero]; simp
        rw [hdiv0]; simp
      rw [Finset.sum_eq_single a₀ (fun a ha hne ↦ hother a ha hne) (fun h ↦ absurd ha₀ h)]
      have hval_a₀ : valDivisor F (a₀ : WithTop ℂ) z = m := by
        rw [hdiv_g, Function.locallyFinsuppWithin.posPart_apply,
          divisor_apply hg.meromorphicOn (mem_univ z), ← hm, WithTop.untop₀_coe, posPart_def]
        omega
      have hdg_eq : deriv g = deriv F := by ext w; exact deriv_sub_const a₀
      have hdg_ord : meromorphicOrderAt (deriv F) z = ((m - 1 : ℤ) : WithTop ℤ) := by
        rw [← hdg_eq]
        exact meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hm.symm
      have hdf_val : valDivisor (deriv F) 0 z = m - 1 := by
        rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
          divisor_apply hF.meromorphic.deriv.meromorphicOn (mem_univ z), hdg_ord,
          WithTop.untop₀_coe, posPart_def]; omega
      rw [hval_a₀, hdf_val]; omega
    · push Not at hex
      have hzero : ∀ a ∈ S, valDivisor F (a : WithTop ℂ) z = 0 := fun a ha ↦
        le_antisymm (hex a ha) (valDivisor_apply_nonneg F _ z)
      have hsum0 : ∑ a ∈ S, (valDivisor F (a : WithTop ℂ) z -
          min (valDivisor F (a : WithTop ℂ) z) 1) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by rw [hzero a ha]; simp
      rw [hsum0, sub_zero]
      have hnn := valDivisor_apply_nonneg (deriv F) 0 z
      split_ifs with h
      · rfl
      · have hle : valDivisor (deriv F) 0 z ≤ 0 := not_lt.mp fun hpos ↦ h ⟨hpos, hzero⟩
        exact (le_antisymm hle hnn).symm
  rw [zeroDerivAvoid, hdiv, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
  simp only [map_sub, Pi.sub_apply, logCounting_valDivisor, truncatedLogCounting_valDivisor]

/-- Bound `N_0(r, 0; F' | F ≠ 0) ≤ N(r, 0; F'/F)` for Lemma 2.12 (`main.tex:257-259`). -/
theorem zeroDerivAvoid_singleton_zero_le_logCounting_logDeriv_zero {F : ℂ → ℂ}
    (hF : IsNonconstantMeromorphic F) {r : ℝ} (hr : 1 ≤ r) :
    zeroDerivAvoid F {0} r ≤ logCounting (logDeriv F) 0 r := by
  rw [zeroDerivAvoid, ← logCounting_valDivisor]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [zeroDerivAvoidDivisor_apply, Finset.mem_singleton, forall_eq, WithTop.coe_zero]
  split_ifs with h
  · have hpos : 0 < valDivisor (deriv F) 0 z := h.1
    have hF0 : valDivisor F 0 z = 0 := h.2
    have hnn_ord : 0 ≤ meromorphicOrderAt F z := by
      by_contra! hneg
      obtain ⟨n, hn_neg, hn_eq, _⟩ := meromorphicOrderAt_iteratedDeriv_of_lt_zero hneg 1
      have hord_d : meromorphicOrderAt (deriv F) z = ((n - 1 : ℤ) : WithTop ℤ) :=
        meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hn_neg.ne) hn_eq
      have hval0 : valDivisor (deriv F) 0 z = 0 := by
        rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
          divisor_apply hF.meromorphic.deriv.meromorphicOn (mem_univ z), hord_d,
          WithTop.untop₀_coe, posPart_def]; omega
      omega
    have hle_ord : meromorphicOrderAt F z ≤ 0 := by
      by_contra! hpos_ord
      lift meromorphicOrderAt F z to ℤ using hF.meromorphicOrderAt_ne_top z with n hn
      have hn_pos : 0 < n := by
        exact_mod_cast (by simpa [← hn] using hpos_ord : (0 : WithTop ℤ) < n)
      have hval_pos : 0 < valDivisor F 0 z := by
        rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
          divisor_apply hF.meromorphic.meromorphicOn (mem_univ z), ← hn,
          WithTop.untop₀_coe, posPart_def]; omega
      omega
    have hord_zero : meromorphicOrderAt F z = 0 := le_antisymm hle_ord hnn_ord
    have hord_log : meromorphicOrderAt (logDeriv F) z = meromorphicOrderAt (deriv F) z := by
      rw [logDeriv, meromorphicOrderAt_div (hF.meromorphic.deriv z) (hF.meromorphic z),
        hord_zero, sub_zero]
    rw [valDivisor_zero, valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
      Function.locallyFinsuppWithin.posPart_apply,
      divisor_apply hF.meromorphic.logDeriv.meromorphicOn (mem_univ z),
      divisor_apply hF.meromorphic.deriv.meromorphicOn (mem_univ z), hord_log]
  · exact valDivisor_apply_nonneg (logDeriv F) 0 z

/-- Bound `N(r, ∞; F'/F) ≤ N̄(r, ∞; F) + N̄(r, 0; F)` for Lemma 2.12 (`main.tex:257-259`). -/
theorem logCounting_logDeriv_top_le {F : ℂ → ℂ} (hF : IsNonconstantMeromorphic F)
    {r : ℝ} (hr : 1 ≤ r) :
    logCounting (logDeriv F) ⊤ r ≤ truncatedLogCounting F ⊤ r + truncatedLogCounting F 0 r := by
  rw [← logCounting_valDivisor, ← truncatedLogCounting_valDivisor F ⊤,
    ← truncatedLogCounting_valDivisor F 0, ← Pi.add_apply, ← map_add]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.truncate_apply, valDivisor_top, valDivisor_zero]
  by_cases hord : meromorphicOrderAt F z = 0
  · have hnn := meromorphicOrderAt_logDeriv_nonneg (hF.meromorphic z) hord
    have hneg_log : (divisor (logDeriv F) univ)⁻ z = 0 := by
      rw [Function.locallyFinsuppWithin.negPart_apply,
        divisor_apply hF.meromorphic.logDeriv.meromorphicOn (mem_univ z), negPart_def]
      have : 0 ≤ (meromorphicOrderAt (logDeriv F) z).untop₀ := WithTop.untop₀_nonneg.mpr hnn
      omega
    rw [hneg_log]
    exact add_nonneg (le_min (negPart_nonneg (divisor F univ) z) zero_le_one)
      (le_min (posPart_nonneg (divisor F univ) z) zero_le_one)
  · have hlog_ord : meromorphicOrderAt (logDeriv F) z = -1 :=
      meromorphicOrderAt_logDeriv_eq_neg_one hord (hF.meromorphicOrderAt_ne_top z)
    have hneg_log : (divisor (logDeriv F) univ)⁻ z = 1 := by
      rw [Function.locallyFinsuppWithin.negPart_apply,
        divisor_apply hF.meromorphic.logDeriv.meromorphicOn (mem_univ z), hlog_ord]
      norm_num [negPart_def]
    rw [hneg_log]
    lift meromorphicOrderAt F z to ℤ using hF.meromorphicOrderAt_ne_top z with n hn
    have hn0 : n ≠ 0 := fun h ↦ hord (by simp [h])
    have hdivF : divisor F univ z = n := by
      rw [divisor_apply hF.meromorphic.meromorphicOn (mem_univ z), ← hn, WithTop.untop₀_coe]
    rw [Function.locallyFinsuppWithin.negPart_apply,
      Function.locallyFinsuppWithin.posPart_apply, hdivF]
    simp only [negPart_def, posPart_def]
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · change min (max (-n) 0) 1 + min (max n 0) 1 ≥ 1; omega
    · exact absurd rfl hn0
    · change min (max (-n) 0) 1 + min (max n 0) 1 ≥ 1; omega

end Papers.arxiv_1608_02228
