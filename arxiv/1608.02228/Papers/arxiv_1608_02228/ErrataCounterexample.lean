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
public import Papers.arxiv_1608_02228.SharingDefs
public import Papers.arxiv_1608_02228.DiffPolynomials
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated
public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic

import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrability.PosLog

/-!
# Counterexample to the Literal Statement of Lemma 2.11 (`arXiv:1608.02228v2`)

Constructs explicit non-constant rational functions `exF(z) = 1 + (z - 1)⁻²` and
`exG(z) = 1 + (z + 1)⁻²` refuting the literal statement of Lemma 2.11 (`main.tex:249-254`).

## Main declarations

* `Papers.arxiv_1608_02228.exF`, `Papers.arxiv_1608_02228.exG`
* `Papers.arxiv_1608_02228.exF_isNonconstantMeromorphic`,
  `Papers.arxiv_1608_02228.exG_isNonconstantMeromorphic`
* `Papers.arxiv_1608_02228.exF_exG_sharesWeighted_one`,
  `Papers.arxiv_1608_02228.exF_exG_truncatedLogCounting_top_eq`
* `Papers.arxiv_1608_02228.reducedCountingGe_exF_zero_two`,
  `Papers.arxiv_1608_02228.reducedCountingGe_exG_zero_two`,
  `Papers.arxiv_1608_02228.reducedZeroDerivAvoid_exF_eq_zero`,
  `Papers.arxiv_1608_02228.reducedZeroDerivAvoid_exG_eq_zero`,
  `Papers.arxiv_1608_02228.reducedCountingLeft_exF_exG_one`,
  `Papers.arxiv_1608_02228.reducedCountingLeft_exG_exF_one`
* `Papers.arxiv_1608_02228.auxH_exF_exG_not_codiscrete_zero`,
  `Papers.arxiv_1608_02228.logCounting_auxH_exF_exG_top`,
  `Papers.arxiv_1608_02228.characteristic_exF_top_le`
* `Papers.arxiv_1608_02228.lemma_2_11_literal_false`

## Source correspondence

* `main.tex` (`arXiv:1608.02228v2`):
  - Refutes the literal statement of Lemma 2.11 (`main.tex:249-254`).

## Formalization notes

Lemma 2.11 (`main.tex:249-254`) omits the unshared pole terms
`N̄_L(r, ∞; F) + N̄_L(r, ∞; G)` (assuming only `N̄(r, F) = N̄(r, G)` rather than pole sharing);
this discrepancy is proved in `lemma_2_11_literal_false` and repaired in `LemmasShared.lean`.
See `README.md`.
-/

public section

open Filter MeasureTheory MeromorphicOn Real Set Topology ValueDistribution
open scoped ENNReal

namespace Papers.arxiv_1608_02228

/-! ### Counterexample Construction `exF` and `exG` -/

/-- Explicit meromorphic counterexample function `F(z) = 1 + (z - 1)⁻²`. -/
noncomputable def exF (z : ℂ) : ℂ := 1 + ((z - 1) ^ 2)⁻¹

/-- Definitional formula for `exF`. -/
theorem exF_def : exF = fun z ↦ 1 + ((z - 1) ^ 2)⁻¹ := by rfl

/-- Pointwise evaluation formula for `exF`. -/
@[simp]
theorem exF_apply (z : ℂ) : exF z = 1 + ((z - 1) ^ 2)⁻¹ := by rfl

/-- Explicit meromorphic counterexample function `G(z) = 1 + (z + 1)⁻²`. -/
noncomputable def exG (z : ℂ) : ℂ := 1 + ((z + 1) ^ 2)⁻¹

/-- Definitional formula for `exG`. -/
theorem exG_def : exG = fun z ↦ 1 + ((z + 1) ^ 2)⁻¹ := by rfl

/-- Pointwise evaluation formula for `exG`. -/
@[simp]
theorem exG_apply (z : ℂ) : exG z = 1 + ((z + 1) ^ 2)⁻¹ := by rfl

/-! ### Unified Helpers for `z ↦ 1 + (z - c)⁻²` -/

private noncomputable def shiftedInvSq (c z : ℂ) : ℂ := 1 + ((z - c) ^ 2)⁻¹

private lemma exF_eq_shiftedInvSq : exF = shiftedInvSq 1 := rfl

private lemma exG_eq_shiftedInvSq : exG = shiftedInvSq (-1) := by
  ext z; simp [shiftedInvSq, sub_neg_eq_add]

private lemma meromorphic_sub_const (c : ℂ) : Meromorphic (fun w : ℂ ↦ w - c) :=
  fun _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt

private lemma meromorphicOrderAt_sub_const_ne_top (c z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ w - c) z ≠ ⊤ := by
  by_cases hzc : z = c
  · subst hzc; rw [meromorphicOrderAt_id_sub_const]; exact WithTop.coe_ne_top
  · have han : AnalyticAt ℂ (fun w : ℂ ↦ w - c) z := analyticAt_id.sub analyticAt_const
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hzc)]
    exact WithTop.coe_ne_top

private lemma meromorphic_shiftedInvSq (c : ℂ) : Meromorphic (shiftedInvSq c) :=
  (Meromorphic.const 1).fun_add ((meromorphic_sub_const c).fun_pow).inv

private lemma meromorphicOrderAt_shiftedInvSq_sub_one_at (c : ℂ) :
    meromorphicOrderAt (fun w ↦ shiftedInvSq c w - 1) c = ((-2 : ℤ) : WithTop ℤ) := by
  have heq : (fun w ↦ shiftedInvSq c w - 1) = ((· - c) ^ 2)⁻¹ := by
    ext w; simp [shiftedInvSq]
  rw [heq, meromorphicOrderAt_inv, meromorphicOrderAt_pow_id_sub_const]
  simp

private lemma meromorphicOrderAt_shiftedInvSq_sub_one_ne {c z : ℂ} (hzc : z ≠ c) :
    meromorphicOrderAt (fun w ↦ shiftedInvSq c w - 1) z = 0 := by
  have heq : (fun w ↦ shiftedInvSq c w - 1) = fun w ↦ ((w - c) ^ 2)⁻¹ := by
    ext w; simp [shiftedInvSq]
  rw [heq]
  have hsub : AnalyticAt ℂ (fun w ↦ w - c) z := analyticAt_id.sub analyticAt_const
  have hne : (z - c) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hzc)
  have han : AnalyticAt ℂ (fun w ↦ ((w - c) ^ 2)⁻¹) z := (hsub.pow 2).inv hne
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (inv_ne_zero hne)]
  rfl

private lemma meromorphicOrderAt_shiftedInvSq_at_center (c : ℂ) :
    meromorphicOrderAt (shiftedInvSq c) c = ((-2 : ℤ) : WithTop ℤ) := by
  have heq : shiftedInvSq c = (fun _ ↦ (1 : ℂ)) + fun w ↦ ((w - c) ^ 2)⁻¹ := by
    ext w; rfl
  have hsub : (fun w ↦ shiftedInvSq c w - 1) = fun w ↦ ((w - c) ^ 2)⁻¹ := by
    ext w; simp [shiftedInvSq]
  have hord : meromorphicOrderAt (fun w ↦ ((w - c) ^ 2)⁻¹) c = ((-2 : ℤ) : WithTop ℤ) := by
    rw [← hsub]; exact meromorphicOrderAt_shiftedInvSq_sub_one_at c
  have hlt : meromorphicOrderAt (fun w ↦ ((w - c) ^ 2)⁻¹) c <
      meromorphicOrderAt (fun _ : ℂ ↦ (1 : ℂ)) c := by
    rw [hord, meromorphicOrderAt_const, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
    exact_mod_cast (by norm_num : (-2 : ℤ) < 0)
  rw [heq, meromorphicOrderAt_add_eq_right_of_lt analyticAt_const.meromorphicAt hlt, hord]

private lemma isNonconstantMeromorphic_shiftedInvSq (c : ℂ) :
    IsNonconstantMeromorphic (shiftedInvSq c) := by
  rw [isNonconstantMeromorphic_def]
  refine ⟨meromorphic_shiftedInvSq c, ?_⟩
  rintro ⟨w, hw⟩
  have hnhds : shiftedInvSq c =ᶠ[𝓝[≠] c] fun _ ↦ w :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp hw c
  have hord := meromorphicOrderAt_congr hnhds
  rw [meromorphicOrderAt_shiftedInvSq_at_center c, meromorphicOrderAt_const] at hord
  split_ifs at hord with h0
  · exact WithTop.coe_ne_top hord
  · exact absurd (WithTop.coe_injective hord) (by norm_num)

private lemma valDivisor_shiftedInvSq_one (c z : ℂ) : valDivisor (shiftedInvSq c) 1 z = 0 := by
  have hm : Meromorphic (fun w ↦ shiftedInvSq c w - 1) :=
    (meromorphic_shiftedInvSq c).fun_sub (Meromorphic.const 1)
  change valDivisor (shiftedInvSq c) ((1 : ℂ) : WithTop ℂ) z = 0
  rw [valDivisor_coe, Function.locallyFinsuppWithin.posPart_apply,
    divisor_apply hm.meromorphicOn (mem_univ z)]
  by_cases hzc : z = c
  · subst hzc
    rw [meromorphicOrderAt_shiftedInvSq_sub_one_at z, WithTop.untop₀_coe]
    simp
  · rw [meromorphicOrderAt_shiftedInvSq_sub_one_ne hzc, WithTop.untop₀_zero]
    simp

private lemma compl_singleton_mem_codiscrete (c : ℂ) : ({c}ᶜ : Set ℂ) ∈ codiscrete ℂ := by
  rw [mem_codiscrete_iff_forall_mem_nhdsNE]
  intro w
  by_cases hwc : w = c
  · subst hwc; exact self_mem_nhdsWithin
  · exact mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hwc)

private lemma divisor_sub_const_univ (c : ℂ) :
    divisor (fun w : ℂ ↦ w - c) univ = Function.locallyFinsuppWithin.single c (1 : ℤ) := by
  ext z
  by_cases hzc : z = c
  · subst hzc
    rw [Function.locallyFinsuppWithin.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      divisor_sub_const_self (mem_univ z)]
  · rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hzc),
      divisor_sub_const_of_ne hzc]

private lemma valDivisor_shiftedInvSq_top (c : ℂ) :
    valDivisor (shiftedInvSq c) ⊤ = Function.locallyFinsuppWithin.single c (2 : ℤ) := by
  have heq : shiftedInvSq c = (fun _ : ℂ ↦ (1 : ℂ)) + fun w ↦ ((w - c) ^ 2)⁻¹ := by
    ext w; rfl
  have hm2 : MeromorphicOn (fun w : ℂ ↦ ((w - c) ^ 2)⁻¹) univ :=
    ((meromorphic_sub_const c).fun_pow).inv.meromorphicOn
  rw [valDivisor_top, heq,
    negPart_divisor_add_of_analyticNhdOn_left analyticOnNhd_const hm2,
    divisor_fun_inv, divisor_fun_pow (meromorphic_sub_const c).meromorphicOn 2,
    divisor_sub_const_univ c]
  ext z
  rw [Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.coe_neg,
    Pi.neg_apply, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
    Function.locallyFinsuppWithin.single_apply, Function.locallyFinsuppWithin.single_apply]
  split_ifs <;> simp

private lemma hasDerivAt_shiftedInvSq {c z : ℂ} (hzc : z ≠ c) :
    HasDerivAt (shiftedInvSq c) (-2 * ((z - c) ^ 3)⁻¹) z := by
  have hsub : z - c ≠ 0 := sub_ne_zero.mpr hzc
  have h1 : HasDerivAt (fun _ : ℂ ↦ (1 : ℂ)) 0 z := hasDerivAt_const z 1
  have h2 : HasDerivAt (fun w : ℂ ↦ (w - c) ^ 2) (2 * (z - c) ^ 1 * 1) z :=
    ((hasDerivAt_id z).sub_const c).pow 2
  have h3 : HasDerivAt (fun w : ℂ ↦ ((w - c) ^ 2)⁻¹)
      (-(2 * (z - c) ^ 1 * 1) / ((z - c) ^ 2) ^ 2) z :=
    h2.inv (pow_ne_zero 2 hsub)
  refine (h1.add h3).congr_deriv ?_
  field_simp [hsub]
  ring

private lemma deriv_shiftedInvSq_eq_codiscrete (c : ℂ) :
    deriv (shiftedInvSq c) =ᶠ[codiscrete ℂ] fun z ↦ -2 * ((z - c) ^ 3)⁻¹ := by
  filter_upwards [compl_singleton_mem_codiscrete c] with z hz
  exact (hasDerivAt_shiftedInvSq hz).deriv

private lemma valDivisor_deriv_shiftedInvSq_zero (c z : ℂ) :
    valDivisor (deriv (shiftedInvSq c)) 0 z = 0 := by
  rw [valDivisor_congr_codiscrete (deriv_shiftedInvSq_eq_codiscrete c) 0, valDivisor_zero]
  have hsmul : (fun w : ℂ ↦ -2 * ((w - c) ^ 3)⁻¹) =
      (-2 : ℂ) • fun w : ℂ ↦ ((w - c) ^ 3)⁻¹ := by
    ext w; simp
  rw [Function.locallyFinsuppWithin.posPart_apply, hsmul,
    divisor_const_smul (by norm_num : (-2 : ℂ) ≠ 0), divisor_fun_inv,
    divisor_fun_pow (meromorphic_sub_const c).meromorphicOn 3, divisor_sub_const_univ c,
    Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply,
    Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul,
    Function.locallyFinsuppWithin.single_apply]
  split_ifs <;> simp

private lemma valDivisor_shiftedInvSq_zero_le_one (c z : ℂ) :
    valDivisor (shiftedInvSq c) 0 z ≤ 1 := by
  have hm := meromorphic_shiftedInvSq c
  by_cases hzc : z = c
  · subst hzc
    rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
      divisor_apply hm.meromorphicOn (mem_univ z), meromorphicOrderAt_shiftedInvSq_at_center z,
      WithTop.untop₀_coe]
    simp
  · by_contra! hgt
    have hntop : meromorphicOrderAt (shiftedInvSq c) z ≠ ⊤ :=
      (isNonconstantMeromorphic_shiftedInvSq c).meromorphicOrderAt_ne_top z
    lift meromorphicOrderAt (shiftedInvSq c) z to ℤ using hntop with n hn
    have hn2 : 2 ≤ n := by
      rw [valDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
        divisor_apply hm.meromorphicOn (mem_univ z), ← hn, WithTop.untop₀_coe, posPart_def] at hgt
      change 1 < max n 0 at hgt; omega
    have hord_d : meromorphicOrderAt (deriv (shiftedInvSq c)) z = ((n - 1 : ℤ) : WithTop ℤ) :=
      meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hn.symm
    have hpos_d : 0 < meromorphicOrderAt (deriv (shiftedInvSq c)) z := by
      rw [hord_d]; exact_mod_cast (by omega : (0 : ℤ) < n - 1)
    have htend0 : Tendsto (deriv (shiftedInvSq c)) (𝓝[≠] z) (𝓝 0) :=
      tendsto_zero_of_meromorphicOrderAt_pos hpos_d
    have han_d : AnalyticAt ℂ (fun w ↦ -2 * ((w - c) ^ 3)⁻¹) z :=
      analyticAt_const.mul (((analyticAt_id.sub analyticAt_const).pow 3).inv
        (pow_ne_zero 3 (sub_ne_zero.mpr hzc)))
    have hcongr_d : deriv (shiftedInvSq c) =ᶠ[𝓝[≠] z] fun w ↦ -2 * ((w - c) ^ 3)⁻¹ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hzc)] with w hw
      exact (hasDerivAt_shiftedInvSq hw).deriv
    have htend_val : Tendsto (deriv (shiftedInvSq c)) (𝓝[≠] z) (𝓝 (-2 * ((z - c) ^ 3)⁻¹)) :=
      han_d.continuousAt.continuousWithinAt.tendsto.congr' hcongr_d.symm
    have heq0 : (-2 : ℂ) * ((z - c) ^ 3)⁻¹ = 0 := tendsto_nhds_unique htend_val htend0
    exact mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr hzc))) heq0

private lemma reducedCountingGe_shiftedInvSq_zero_two (c : ℂ) (r : ℝ) :
    reducedCountingGe (shiftedInvSq c) 0 2 r = 0 := by
  obtain ⟨D, hD, hlog⟩ := exists_divisor_reducedCountingGe_two (shiftedInvSq c) 0
  have hD0 : D = 0 := by
    ext z
    rw [hD z, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
    have hle := valDivisor_shiftedInvSq_zero_le_one c z
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hlog, hD0, map_zero, Pi.zero_apply]

private lemma reducedZeroDerivAvoid_shiftedInvSq_eq_zero (c : ℂ) (S : Finset ℂ) (r : ℝ) :
    reducedZeroDerivAvoid (shiftedInvSq c) S r = 0 := by
  obtain ⟨D, hD, hlog⟩ := exists_divisor_reducedZeroDerivAvoid (shiftedInvSq c) S
  have hD0 : D = 0 := by
    ext z; rw [hD z, valDivisor_deriv_shiftedInvSq_zero c z]
    simp
  rw [hlog, hD0, map_zero, Pi.zero_apply]

/-! ### Properties of `exF` and `exG` -/

/-- `exF` is non-constant meromorphic on `ℂ`. -/
theorem exF_isNonconstantMeromorphic : IsNonconstantMeromorphic exF := by
  rw [exF_eq_shiftedInvSq]; exact isNonconstantMeromorphic_shiftedInvSq 1

/-- `exG` is non-constant meromorphic on `ℂ`. -/
theorem exG_isNonconstantMeromorphic : IsNonconstantMeromorphic exG := by
  rw [exG_eq_shiftedInvSq]; exact isNonconstantMeromorphic_shiftedInvSq (-1)

/-- `exF` and `exG` omit `1` everywhere, hence share `1` with every weight `l : ℕ∞`. -/
theorem exF_exG_sharesWeighted_one (l : ℕ∞) : SharesWeighted exF exG 1 l := by
  rw [exF_eq_shiftedInvSq, exG_eq_shiftedInvSq, sharesWeighted_def, sharesWeightedOn_def]
  intro z _
  rw [valDivisor_shiftedInvSq_one 1 z, valDivisor_shiftedInvSq_one (-1) z]

/-- Exact formula `N̄(r, ∞; exF) = log r` for `1 ≤ r`. -/
theorem truncatedLogCounting_exF_top {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting exF ⊤ r = Real.log r := by
  rw [exF_eq_shiftedInvSq, ← truncatedLogCounting_valDivisor, valDivisor_shiftedInvSq_top 1]
  have htr : (Function.locallyFinsuppWithin.single (1 : ℂ) (2 : ℤ)).truncate₁ =
      Function.locallyFinsuppWithin.single (1 : ℂ) (1 : ℤ) := by
    ext z
    simp only [Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.single_apply]
    split_ifs <;> omega
  rw [htr, Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const (by simpa using hr)]
  simp

/-- Exact formula `N̄(r, ∞; exG) = log r` for `1 ≤ r`. -/
theorem truncatedLogCounting_exG_top {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting exG ⊤ r = Real.log r := by
  rw [exG_eq_shiftedInvSq, ← truncatedLogCounting_valDivisor, valDivisor_shiftedInvSq_top (-1)]
  have htr : (Function.locallyFinsuppWithin.single (-1 : ℂ) (2 : ℤ)).truncate₁ =
      Function.locallyFinsuppWithin.single (-1 : ℂ) (1 : ℤ) := by
    ext z
    simp only [Function.locallyFinsuppWithin.truncate_apply,
      Function.locallyFinsuppWithin.single_apply]
    split_ifs <;> omega
  rw [htr, Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const (by simpa using hr)]
  simp

/-- `N̄(r, ∞; exF) = N̄(r, ∞; exG)` for all `1 ≤ r`. -/
theorem exF_exG_truncatedLogCounting_top_eq {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting exF ⊤ r = truncatedLogCounting exG ⊤ r := by
  rw [truncatedLogCounting_exF_top hr, truncatedLogCounting_exG_top hr]

/-- `N̄(r, 0; exF | ≥ 2) = 0`. -/
theorem reducedCountingGe_exF_zero_two (r : ℝ) : reducedCountingGe exF 0 2 r = 0 := by
  rw [exF_eq_shiftedInvSq]; exact reducedCountingGe_shiftedInvSq_zero_two 1 r

/-- `N̄(r, 0; exG | ≥ 2) = 0`. -/
theorem reducedCountingGe_exG_zero_two (r : ℝ) : reducedCountingGe exG 0 2 r = 0 := by
  rw [exG_eq_shiftedInvSq]; exact reducedCountingGe_shiftedInvSq_zero_two (-1) r

/-- `N̄_0(r, 0; exF' | exF ∉ S) = 0` for any avoidance set `S`. -/
theorem reducedZeroDerivAvoid_exF_eq_zero (S : Finset ℂ) (r : ℝ) :
    reducedZeroDerivAvoid exF S r = 0 := by
  rw [exF_eq_shiftedInvSq]; exact reducedZeroDerivAvoid_shiftedInvSq_eq_zero 1 S r

/-- `N̄_0(r, 0; exG' | exG ∉ S) = 0` for any avoidance set `S`. -/
theorem reducedZeroDerivAvoid_exG_eq_zero (S : Finset ℂ) (r : ℝ) :
    reducedZeroDerivAvoid exG S r = 0 := by
  rw [exG_eq_shiftedInvSq]; exact reducedZeroDerivAvoid_shiftedInvSq_eq_zero (-1) S r

/-- `N̄_L(r, 1; exF) = 0` relative to `exG`. -/
theorem reducedCountingLeft_exF_exG_one (r : ℝ) : reducedCountingLeft exF exG 1 r = 0 := by
  obtain ⟨D, hD, hlog⟩ := exists_divisor_reducedCountingLeft exF exG 1
  have hD0 : D = 0 := by
    ext z; rw [hD z, exF_eq_shiftedInvSq, exG_eq_shiftedInvSq,
      valDivisor_shiftedInvSq_one 1 z, valDivisor_shiftedInvSq_one (-1) z]
    simp
  rw [hlog, hD0, map_zero, Pi.zero_apply]

/-- `N̄_L(r, 1; exG) = 0` relative to `exF`. -/
theorem reducedCountingLeft_exG_exF_one (r : ℝ) : reducedCountingLeft exG exF 1 r = 0 := by
  obtain ⟨D, hD, hlog⟩ := exists_divisor_reducedCountingLeft exG exF 1
  have hD0 : D = 0 := by
    ext z; rw [hD z, exF_eq_shiftedInvSq, exG_eq_shiftedInvSq,
      valDivisor_shiftedInvSq_one 1 z, valDivisor_shiftedInvSq_one (-1) z]
    simp
  rw [hlog, hD0, map_zero, Pi.zero_apply]

/-! ### Explicit Evaluation of `auxH exF exG` and Growth Bound for `exF` -/

private lemma hasDerivAt_deriv_shiftedInvSq {c z : ℂ} (hzc : z ≠ c) :
    HasDerivAt (deriv (shiftedInvSq c)) (6 * ((z - c) ^ 4)⁻¹) z := by
  have hsub : z - c ≠ 0 := sub_ne_zero.mpr hzc
  have h1 : HasDerivAt (fun w : ℂ ↦ (w - c) ^ 3) (3 * (z - c) ^ 2 * 1) z :=
    ((hasDerivAt_id z).sub_const c).pow 3
  have h2 : HasDerivAt (fun w : ℂ ↦ -2 * ((w - c) ^ 3)⁻¹)
      (-2 * (-(3 * (z - c) ^ 2 * 1) / ((z - c) ^ 3) ^ 2)) z :=
    (h1.inv (pow_ne_zero 3 hsub)).const_mul (-2)
  have hcongr : deriv (shiftedInvSq c) =ᶠ[𝓝 z] fun w ↦ -2 * ((w - c) ^ 3)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hzc] with w hw
    exact (hasDerivAt_shiftedInvSq hw).deriv
  refine (h2.congr_of_eventuallyEq hcongr).congr_deriv ?_
  field_simp [hsub]
  ring

private lemma auxH_term_shiftedInvSq {c z : ℂ} (hzc : z ≠ c) :
    deriv (deriv (shiftedInvSq c)) z / deriv (shiftedInvSq c) z -
      2 * deriv (shiftedInvSq c) z / (shiftedInvSq c z - 1) = (z - c)⁻¹ := by
  have hsub : z - c ≠ 0 := sub_ne_zero.mpr hzc
  rw [(hasDerivAt_deriv_shiftedInvSq hzc).deriv, (hasDerivAt_shiftedInvSq hzc).deriv]
  simp only [shiftedInvSq, add_sub_cancel_left]
  field_simp [hsub]
  ring

private lemma auxH_exF_exG_eq_codiscrete :
    auxH exF exG =ᶠ[codiscrete ℂ] fun z ↦ 2 * ((z - 1) * (z - (-1)))⁻¹ := by
  filter_upwards [compl_singleton_mem_codiscrete 1, compl_singleton_mem_codiscrete (-1)] with
    z hz1 hzm1
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hzm1' : z - (-1) ≠ 0 := sub_ne_zero.mpr hzm1
  rw [auxH_apply, exF_eq_shiftedInvSq, exG_eq_shiftedInvSq,
    auxH_term_shiftedInvSq hz1, auxH_term_shiftedInvSq hzm1]
  field_simp [hz1', hzm1']
  ring

/-- `auxH exF exG` is not codiscretely zero on `ℂ`. -/
theorem auxH_exF_exG_not_codiscrete_zero : ¬ auxH exF exG =ᶠ[codiscrete ℂ] 0 := by
  intro h0
  have heq : (fun z : ℂ ↦ 2 * ((z - 1) * (z - (-1)))⁻¹) =ᶠ[codiscrete ℂ] 0 :=
    auxH_exF_exG_eq_codiscrete.symm.trans h0
  have hnhds : (fun z : ℂ ↦ 2 * ((z - 1) * (z - (-1)))⁻¹) =ᶠ[𝓝[≠] (2 : ℂ)] (0 : ℂ → ℂ) :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp heq 2
  have hcont : ContinuousAt (fun z : ℂ ↦ 2 * ((z - 1) * (z - (-1)))⁻¹) 2 :=
    continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).mul
      (continuousAt_id.sub continuousAt_const)).inv₀ (by norm_num))
  have h2 : (2 : ℂ) * (((2 : ℂ) - 1) * ((2 : ℂ) - (-1)))⁻¹ = 0 :=
    tendsto_nhds_unique hcont.continuousWithinAt.tendsto (tendsto_const_nhds.congr' hnhds.symm)
  norm_num at h2

/-- Exact pole counting function `N(r, ∞; auxH exF exG) = 2 * log r` for `1 ≤ r`. -/
theorem logCounting_auxH_exF_exG_top {r : ℝ} (hr : 1 ≤ r) :
    logCounting (auxH exF exG) ⊤ r = 2 * Real.log r := by
  have hdiv : valDivisor (auxH exF exG) ⊤ =
      Function.locallyFinsuppWithin.single (1 : ℂ) (1 : ℤ) +
        Function.locallyFinsuppWithin.single (-1 : ℂ) (1 : ℤ) := by
    rw [valDivisor_congr_codiscrete auxH_exF_exG_eq_codiscrete ⊤, valDivisor_top]
    have hsmul : (fun z : ℂ ↦ 2 * ((z - 1) * (z - (-1)))⁻¹) =
        (2 : ℂ) • fun z : ℂ ↦ ((z - 1) * (z - (-1)))⁻¹ := by
      ext z; simp
    have hmul : (divisor (fun z : ℂ ↦ (z - 1) * (z - (-1))) univ) =
        divisor (fun z : ℂ ↦ z - 1) univ + divisor (fun z : ℂ ↦ z - (-1)) univ :=
      divisor_fun_mul (meromorphic_sub_const 1).meromorphicOn
        (meromorphic_sub_const (-1)).meromorphicOn
        (fun z _ ↦ meromorphicOrderAt_sub_const_ne_top 1 z)
        (fun z _ ↦ meromorphicOrderAt_sub_const_ne_top (-1) z)
    rw [hsmul, divisor_const_smul (by norm_num : (2 : ℂ) ≠ 0), divisor_fun_inv, hmul,
      divisor_sub_const_univ 1, divisor_sub_const_univ (-1)]
    ext z
    rw [Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.coe_neg,
      Pi.neg_apply, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.single_apply, Function.locallyFinsuppWithin.single_apply]
    split_ifs <;> simp
  rw [← logCounting_valDivisor, hdiv, map_add, Pi.add_apply,
    Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const (by simpa using hr),
    Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const (by simpa using hr)]
  simp; ring

/-- Growth bound `T(r, exF) ≤ 2 * log r + log 2` for `2 ≤ r`. -/
theorem characteristic_exF_top_le {r : ℝ} (hr : 2 ≤ r) :
    characteristic exF ⊤ r ≤ 2 * Real.log r + Real.log 2 := by
  have hr1 : 1 ≤ r := by linarith
  have hlog : logCounting exF ⊤ r = 2 * Real.log r := by
    rw [exF_eq_shiftedInvSq, ← logCounting_valDivisor, valDivisor_shiftedInvSq_top 1,
      Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const (by simpa using hr1)]
    simp
  have hprox : proximity exF ⊤ r ≤ Real.log 2 := by
    rw [proximity_top]
    have hint : CircleIntegrable (fun z ↦ log⁺ ‖exF z‖) 0 r :=
      MeromorphicOn.circleIntegrable_posLog_norm fun z _ ↦
        exF_isNonconstantMeromorphic.meromorphic z
    refine Real.circleAverage_mono_on_of_le_circle hint fun z hz ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right, abs_of_nonneg (by linarith)] at hz
    have hnorm1 : 1 ≤ ‖z - 1‖ := by
      have htri : ‖z‖ - ‖(1 : ℂ)‖ ≤ ‖z - 1‖ := norm_sub_norm_le z 1
      simp only [norm_one, hz] at htri
      linarith
    have hnorm2 : ‖((z - 1) ^ 2)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_pow, inv_le_one_iff₀]
      right; exact one_le_pow₀ hnorm1
    have hnormF : ‖exF z‖ ≤ 2 := by
      rw [exF_apply]
      calc ‖(1 : ℂ) + ((z - 1) ^ 2)⁻¹‖
          ≤ ‖(1 : ℂ)‖ + ‖((z - 1) ^ 2)⁻¹‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add (by simp) hnorm2
        _ = 2 := by norm_num
    have hpos : log⁺ ‖exF z‖ ≤ log⁺ (2 : ℝ) :=
      Real.posLog_le_posLog (by linarith [norm_nonneg (exF z)]) hnormF
    rwa [Real.posLog_eq_log (by norm_num : (1 : ℝ) ≤ |(2 : ℝ)|)] at hpos
  rw [characteristic, Pi.add_apply, hlog]
  linarith

/-- Refutes the literal statement of Lemma 2.11 (`main.tex:249-254`):
there exist non-constant meromorphic `F`, `G` sharing `(1, l)` for any `l : ℕ∞`, with
`N̄(r, ∞; F) = N̄(r, ∞; G)` for `r ≥ 1` and `H ≢ 0`, such that the claimed upper bound on
`N(r, ∞; H)` fails on arbitrarily large radii outside every finite-measure exceptional set. -/
theorem lemma_2_11_literal_false (l : ℕ∞) :
    ∃ F G : ℂ → ℂ, IsNonconstantMeromorphic F ∧ IsNonconstantMeromorphic G ∧
      SharesWeighted F G 1 l ∧
      (∀ r : ℝ, 1 ≤ r → truncatedLogCounting F ⊤ r = truncatedLogCounting G ⊤ r) ∧
      ¬ auxH F G =ᶠ[codiscrete ℂ] 0 ∧
      ∀ S : ℝ → ℝ, IsFiniteMeasureSmallError F S →
        ¬ ∀ᶠ r in atTop,
          logCounting (auxH F G) ⊤ r ≤
            truncatedLogCounting F ⊤ r + reducedCountingGe F 0 2 r +
              reducedCountingGe G 0 2 r + reducedZeroDerivAvoid F {0, 1} r +
              reducedZeroDerivAvoid G {0, 1} r + reducedCountingLeft F G 1 r +
              reducedCountingLeft G F 1 r + S r := by
  refine ⟨exF, exG, exF_isNonconstantMeromorphic, exG_isNonconstantMeromorphic,
    exF_exG_sharesWeighted_one l, fun r hr ↦ exF_exG_truncatedLogCounting_top_eq hr,
    auxH_exF_exG_not_codiscrete_zero, ?_⟩
  intro S hS hbound
  obtain ⟨E, _, _, hEt, hbd⟩ := (isFiniteMeasureSmallError_def exF S).mp hS
  have hdens : HasZeroUpperDensity E := hasZeroUpperDensity_of_measure_ne_top hEt.ne
  obtain ⟨r, hrE, hr2, hSbd, hineq⟩ :=
    (hdens.frequently_notMem.and_eventually
      ((eventually_ge_atTop (2 : ℝ)).and
        ((hbd (1 / 4) (by norm_num)).and hbound))).exists
  have hr1 : 1 ≤ r := by linarith
  have hS_le : S r ≤ (1 / 4 : ℝ) * characteristic exF ⊤ r :=
    (le_abs_self (S r)).trans (hSbd hrE)
  have hT_le : characteristic exF ⊤ r ≤ 2 * Real.log r + Real.log 2 :=
    characteristic_exF_top_le hr2
  have hH_eq : logCounting (auxH exF exG) ⊤ r = 2 * Real.log r :=
    logCounting_auxH_exF_exG_top hr1
  have hF_eq : truncatedLogCounting exF ⊤ r = Real.log r :=
    truncatedLogCounting_exF_top hr1
  rw [hH_eq, hF_eq, reducedCountingGe_exF_zero_two, reducedCountingGe_exG_zero_two,
    reducedZeroDerivAvoid_exF_eq_zero, reducedZeroDerivAvoid_exG_eq_zero,
    reducedCountingLeft_exF_exG_one, reducedCountingLeft_exG_exF_one] at hineq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr2
  linarith

end Papers.arxiv_1608_02228
