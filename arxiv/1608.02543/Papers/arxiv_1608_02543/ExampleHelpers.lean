module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty, "On
   the Generalizations of Br\"{u}ck Conjecture", arXiv:1608.02543,
   https://arxiv.org/abs/1608.02543, DOI: https://doi.org/10.4134/CKMS.2016.31.2.311. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_1608_02543.CountingDefs
public import Papers.arxiv_1608_02543.DiffPolyDefs

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.Counting
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Shared Meromorphic, Divisor, Sharing, and Growth Helpers for Examples and Refutations

Provides reusable private/internal paper helpers for checking non-constancy, divisor bounds,
CM/IM value sharing, small-coefficient differential polynomials, and verifying or refuting
inequality `(1.9)` across Examples 1.1–1.15 and the Section 1–2 refutations.

## Main declarations

* `meromorphic_of_analyticOnNhd`, `meromorphic_cexp`, `not_eventuallyEq_zero_of_analyticAt_ne_zero`,
  `eq_of_eventuallyEq_codiscrete_const`, `meromorphicOrderAt_eq_of_codiscrete`,
  `not_eventuallyEq_codiscrete_zero_of_ne_top`, `codiscrete_ne_zero_of_ne_top`,
  `nonConstantMeromorphic_of_values`, `divisor_eq_zero_of_analyticOnNhd_ne_zero`,
  `divisor_negPart_eq_zero_of_analyticOnNhd`, `divisor_neg_univ`,
  `filterDivisor_eq_zero_of_pointwise`, `characteristic_neg_top`,
  `logCounting_zero_eq_zero_of_divisor_le`, `card_subset_le_logCounting_zero`.
* `shareValueCM_of_eventuallyEq`, `shareValueCM_of_mul_unit`, `shareSmallFunCM_of_eventuallyEq`,
  `shareValueIM_const_mul_sq`.
* `constPolyHom`, `constPolyHom_apply`, `isSmallCoeffDiffPoly_of_map_const`,
  `codiscrete_div_eq_one_of_eq`.
* `exists_frequently_mem_diff_of_infinite_measure`, `not_ineq_1_9_of_bounds`,
  `ineq_1_9_of_zero_lhs`.

## Source correspondence

* Supports `main.tex` (Examples 1.1–1.15 and Theorem 1.1 /
  Remark 1.1 / Lemma 2.8 refutations).
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02543

/-- An everywhere-analytic function is meromorphic on `ℂ`. -/
theorem meromorphic_of_analyticOnNhd {g : ℂ → ℂ} (han : AnalyticOnNhd ℂ g univ) :
    Meromorphic g := fun z ↦ (han z (mem_univ z)).meromorphicAt

/-- `Complex.exp` is meromorphic on `ℂ`. -/
theorem meromorphic_cexp : Meromorphic Complex.exp :=
  fun z ↦ (Complex.differentiable_exp.analyticAt z).meromorphicAt

/-- If `g` is analytic nonzero at `z₀`, then `g` is not codiscretely 0. -/
theorem not_eventuallyEq_zero_of_analyticAt_ne_zero {g : ℂ → ℂ}
    {z₀ : ℂ} (han : AnalyticAt ℂ g z₀) (hz₀ : g z₀ ≠ 0) : ¬ (g =ᶠ[codiscrete ℂ] 0) := by
  intro h0
  have htop : meromorphicOrderAt g z₀ = ⊤ := by
    rw [meromorphicOrderAt_congr (h0.filter_mono (nhdsNE_le_codiscrete z₀))]
    simp
  have hord : meromorphicOrderAt g z₀ = (0 : ℤ) := by
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hz₀]
    simp
  rw [hord] at htop
  exact WithTop.coe_ne_top htop

/-- A function codiscretely equal to a constant equals it at every continuity point. -/
theorem eq_of_eventuallyEq_codiscrete_const {g : ℂ → ℂ} {c : ℂ}
    (hgc : g =ᶠ[codiscrete ℂ] fun _ ↦ c) {z₀ : ℂ} (hcont : ContinuousAt g z₀) :
    g z₀ = c := by
  have hlim1 : Tendsto g (𝓝[≠] z₀) (𝓝 (g z₀)) := hcont.continuousWithinAt
  have hlim2 : Tendsto g (𝓝[≠] z₀) (𝓝 c) :=
    tendsto_const_nhds.congr' (hgc.filter_mono (nhdsNE_le_codiscrete z₀)).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- Equality codiscretely on `ℂ` preserves `meromorphicOrderAt`. -/
theorem meromorphicOrderAt_eq_of_codiscrete {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g)
    (z : ℂ) : meromorphicOrderAt f z = meromorphicOrderAt g z :=
  meromorphicOrderAt_congr (h.filter_mono (nhdsNE_le_codiscrete z))

/-- A meromorphic function of finite order at some point is not codiscretely zero. -/
theorem not_eventuallyEq_codiscrete_zero_of_ne_top {f : ℂ → ℂ} {z : ℂ}
    (hz : meromorphicOrderAt f z ≠ ⊤) : ¬ (f =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
  hz (by rw [meromorphicOrderAt_eq_of_codiscrete h0 z]; simp)

/-- A globally meromorphic function of finite order at a point is codiscretely nonzero. -/
theorem codiscrete_ne_zero_of_ne_top {f : ℂ → ℂ} (hf : Meromorphic f) {z : ℂ}
    (hz : meromorphicOrderAt f z ≠ ⊤) : ∀ᶠ w in codiscrete ℂ, f w ≠ 0 := by
  have hne : ∀ u ∈ (univ : Set ℂ), meromorphicOrderAt f u ≠ ⊤ := fun u _ ↦
    hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ z) (mem_univ u) hz
  exact hf.meromorphicOn.codiscreteWithin_setOfPred_ne_zero hne

/-- A meromorphic function taking two distinct values at analytic points is non-constant. -/
theorem nonConstantMeromorphic_of_values {f : ℂ → ℂ} (hf : Meromorphic f) {z₁ z₂ : ℂ}
    (h₁ : AnalyticAt ℂ f z₁) (h₂ : AnalyticAt ℂ f z₂) (hne : f z₁ ≠ f z₂) :
    NonConstantMeromorphic f := by
  rw [nonConstantMeromorphic_def]
  refine ⟨hf, ?_⟩
  rintro ⟨w, hw⟩
  by_cases h1w : f z₁ = w
  · have h2w : f z₂ - w ≠ 0 := sub_ne_zero.mpr (h1w ▸ hne.symm)
    have ha : AnalyticAt ℂ (fun z ↦ f z - w) z₂ := h₂.sub analyticAt_const
    have hord : meromorphicOrderAt (fun z ↦ f z - w) z₂ = 0 := by
      rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr h2w]
      simp
    exact not_eventuallyEq_codiscrete_zero_of_ne_top
      (show meromorphicOrderAt (fun z ↦ f z - w) z₂ ≠ ⊤ by simp [hord])
      (hw.mono fun z hz ↦ by simp [hz])
  · have h1w' : f z₁ - w ≠ 0 := sub_ne_zero.mpr h1w
    have ha : AnalyticAt ℂ (fun z ↦ f z - w) z₁ := h₁.sub analyticAt_const
    have hord : meromorphicOrderAt (fun z ↦ f z - w) z₁ = 0 := by
      rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr h1w']
      simp
    exact not_eventuallyEq_codiscrete_zero_of_ne_top
      (show meromorphicOrderAt (fun z ↦ f z - w) z₁ ≠ ⊤ by simp [hord])
      (hw.mono fun z hz ↦ by simp [hz])

/-- Nowhere-vanishing analytic functions on `ℂ` have zero divisor. -/
theorem divisor_eq_zero_of_analyticOnNhd_ne_zero {g : ℂ → ℂ}
    (han : AnalyticOnNhd ℂ g univ) (hne : ∀ z, g z ≠ 0) : divisor g univ = 0 := by
  ext z
  simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  rw [han.divisor_apply (mem_univ z), (han z (mem_univ z)).analyticOrderAt_eq_zero.mpr (hne z)]
  simp

/-- Everywhere analytic functions on `ℂ` have zero pole divisor. -/
theorem divisor_negPart_eq_zero_of_analyticOnNhd {g : ℂ → ℂ}
    (han : AnalyticOnNhd ℂ g univ) : (divisor g univ)⁻ = 0 := by
  rw [negPart_eq_zero]
  intro z
  change (0 : ℤ) ≤ divisor g univ z
  rw [han.divisor_apply (mem_univ z)]
  cases analyticOrderAt g z <;> simp

/-- Negating a function preserves its divisor on `ℂ`. -/
theorem divisor_neg_univ (g : ℂ → ℂ) : divisor (-g) univ = divisor g univ := by
  ext z
  by_cases hm : MeromorphicOn g univ
  · rw [divisor_apply hm.neg (mem_univ z), divisor_apply hm (mem_univ z), ← meromorphicOrderAt_neg]
  · have hnm : ¬ MeromorphicOn (-g) univ := fun h ↦ hm (by simpa using h.neg)
    simp [hm, hnm]

/-- Filtering a divisor on a pointwise-zero predicate yields `0`. -/
theorem filterDivisor_eq_zero_of_pointwise {D : Function.locallyFinsupp ℂ ℤ}
    {P : ℂ → Prop} (h : ∀ z, P z → D z = 0) : filterDivisor D P = 0 := by
  ext z
  classical
  simp only [filterDivisor_apply, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  split_ifs with hp
  · exact h z hp
  · rfl

/-- Negating a function preserves `characteristic · ⊤ r`. -/
theorem characteristic_neg_top (g : ℂ → ℂ) (r : ℝ) :
    characteristic (-g) ⊤ r = characteristic g ⊤ r := by
  have hprox : proximity (-g) ⊤ r = proximity g ⊤ r := by
    simp only [proximity_top, Pi.neg_apply, norm_neg]
  have hcnt : ValueDistribution.logCounting (-g) ⊤ r = ValueDistribution.logCounting g ⊤ r := by
    simp only [ValueDistribution.logCounting_top, divisor_neg_univ]
  change proximity (-g) ⊤ r + ValueDistribution.logCounting (-g) ⊤ r =
    proximity g ⊤ r + ValueDistribution.logCounting g ⊤ r
  rw [hprox, hcnt]

/-- Functions with non-positive divisor have zero zero-counting function. -/
theorem logCounting_zero_eq_zero_of_divisor_le {f : ℂ → ℂ} (hdiv : divisor f univ ≤ 0)
    (r : ℝ) : ValueDistribution.logCounting f 0 r = 0 := by
  rw [ValueDistribution.logCounting_zero, posPart_eq_zero.mpr hdiv, map_zero, Pi.zero_apply]

/-- Jensen lower bound for `logCounting g 0 r` from a finite set `s ⊆ closedBall 0 ρ` of zeros. -/
theorem card_subset_le_logCounting_zero {g : ℂ → ℂ}
    {ρ r : ℝ} (hρ : 1 ≤ ρ) (hρr : ρ < r) {s : Finset ℂ}
    (hs_ball : ∀ z ∈ s, ‖z‖ ≤ ρ) (hs_pos : ∀ z ∈ s, 1 ≤ divisor g univ z) :
    (s.card : ℝ) * Real.log (r / ρ) ≤ ValueDistribution.logCounting g 0 r := by
  classical
  let D : Function.locallyFinsupp ℂ ℤ := (divisor g univ)⁺
  have hD : 0 ≤ D := posPart_nonneg _
  have hmain := Function.locallyFinsuppWithin.sum_toClosedBall_le_logCounting hD hρ hρr
  have hD_eq : D.logCounting r = ValueDistribution.logCounting g 0 r := by
    rw [ValueDistribution.logCounting_zero]
  rw [hD_eq] at hmain
  have hfin := (D.toClosedBall ρ).finiteSupport (isCompact_closedBall (0 : ℂ) |ρ|)
  let t : Finset ℂ := hfin.toFinset ∪ s
  have hsupp : Function.support (fun z ↦ (D.toClosedBall ρ z : ℝ)) ⊆ t := by
    intro z hz
    rw [Function.mem_support, Int.cast_ne_zero] at hz
    exact Finset.mem_coe.mpr (Finset.mem_union_left s (hfin.mem_toFinset.mpr hz))
  have hsum_eq : (∑ᶠ z, (D.toClosedBall ρ z : ℝ)) = ∑ z ∈ t, (D.toClosedBall ρ z : ℝ) :=
    finsum_eq_sum_of_support_subset _ hsupp
  have hcard_le : (s.card : ℝ) ≤ ∑ z ∈ t, (D.toClosedBall ρ z : ℝ) := by
    calc (s.card : ℝ) = ∑ _z ∈ s, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ s, (D.toClosedBall ρ z : ℝ) := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        have hmem : z ∈ closedBall (0 : ℂ) |ρ| := by
          rw [mem_closedBall_zero_iff, abs_of_pos (zero_lt_one.trans_le hρ)]
          exact hs_ball z hz
        rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hmem]
        have h1 : (1 : ℤ) ≤ D z := by
          have hle := hs_pos z hz
          rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def]
          omega
        exact_mod_cast h1
      _ ≤ ∑ z ∈ t, (D.toClosedBall ρ z : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right) fun z _ _ ↦ ?_
        have hnn : 0 ≤ D.toClosedBall ρ z := by
          simpa using Function.locallyFinsuppWithin.le_def.1
            (map_nonneg (Function.locallyFinsuppWithin.toClosedBall ρ) hD) z
        exact Int.cast_nonneg hnn
  have hlog_nn : 0 ≤ Real.log (r / ρ) :=
    Real.log_nonneg ((one_le_div (zero_lt_one.trans_le hρ)).mpr hρr.le)
  exact ((mul_le_mul_of_nonneg_right hcard_le hlog_nn).trans_eq (by rw [hsum_eq])).trans hmain

/-- Two functions codiscretely equal on `ℂ` share every value `a : WithTop ℂ` CM. -/
theorem shareValueCM_of_eventuallyEq {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g)
    (a : WithTop ℂ) : ShareValueCM a f g := by
  rw [shareValueCM_iff]
  intro z
  cases a with
  | top =>
    simp only [valMult_top, poleMultiplicity_def,
      divisor_congr_codiscreteWithin h isOpen_univ]
  | coe a₀ =>
    have h' : (fun w ↦ f w - a₀) =ᶠ[codiscrete ℂ] fun w ↦ g w - a₀ :=
      h.mono fun w hw ↦ by simp [hw]
    simp only [valMult_coe, zeroMultiplicity_def,
      divisor_congr_codiscreteWithin h' isOpen_univ]

/-- If `Q - a = u * (P - a)` with `u` everywhere analytic and nonvanishing, `P, Q` share `a` CM. -/
theorem shareValueCM_of_mul_unit {a : ℂ} {P Q u : ℂ → ℂ}
    (hPm : Meromorphic P) (hQm : Meromorphic Q) (hu : AnalyticOnNhd ℂ u univ)
    (hu_ne : ∀ z, u z ≠ 0) (heq : ∀ z, Q z - a = u z * (P z - a)) :
    ShareValueCM (a : WithTop ℂ) P Q := by
  rw [shareValueCM_iff]
  intro z
  simp only [valMult_coe, zeroMultiplicity_def]
  have hQsub : (fun w ↦ Q w - a) = u * fun w ↦ P w - a := funext heq
  have hu_ord : meromorphicOrderAt u z = 0 := by
    rw [(hu z (mem_univ z)).meromorphicOrderAt_eq,
      (hu z (mem_univ z)).analyticOrderAt_eq_zero.mpr (hu_ne z)]
    simp
  have hP_mero : Meromorphic (fun w ↦ P w - a) := fun w ↦
    (hPm w).sub analyticAt_const.meromorphicAt
  have hQ_mero : Meromorphic (fun w ↦ Q w - a) := fun w ↦
    (hQm w).sub analyticAt_const.meromorphicAt
  have hord : meromorphicOrderAt (fun w ↦ Q w - a) z =
      meromorphicOrderAt (fun w ↦ P w - a) z := by
    rw [hQsub]
    change meromorphicOrderAt (u * (P - fun _ ↦ a)) z = meromorphicOrderAt (P - fun _ ↦ a) z
    rw [meromorphicOrderAt_mul (hu z (mem_univ z)).meromorphicAt
      ((hPm.sub (Meromorphic.const a)) z), hu_ord, zero_add]
  rw [divisor_apply hP_mero.meromorphicOn (mem_univ z),
    divisor_apply hQ_mero.meromorphicOn (mem_univ z), hord]

/-- Codiscretely equal functions share every small function `a` CM. -/
theorem shareSmallFunCM_of_eventuallyEq {a f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g) :
    ShareSmallFunCM a f g := by
  rw [shareSmallFunCM_def]
  exact shareValueCM_of_eventuallyEq (h.mono fun w hw ↦ by simp [hw]) 0

/-- Sharing `a` IM when `f₁ - a =ᶠ g` and `f₂ - a =ᶠ c * g^2` (`c ≠ 0`). -/
theorem shareValueIM_const_mul_sq {a c : ℂ} {f₁ f₂ g : ℂ → ℂ} (hc : c ≠ 0)
    (hg : Meromorphic g) (h₁ : (fun z ↦ f₁ z - a) =ᶠ[codiscrete ℂ] g)
    (h₂ : (fun z ↦ f₂ z - a) =ᶠ[codiscrete ℂ] fun z ↦ c * g z ^ 2) :
    ShareValueIM (a : WithTop ℂ) f₁ f₂ := by
  rw [shareValueIM_iff]
  intro z
  simp only [valMult_coe, zeroMultiplicity_def]
  have hd1 : divisor (fun w ↦ f₁ w - a) univ = divisor g univ :=
    divisor_congr_codiscreteWithin h₁ isOpen_univ
  have hd2 : divisor (fun w ↦ f₂ w - a) univ = divisor (fun w ↦ c * g w ^ 2) univ :=
    divisor_congr_codiscreteWithin h₂ isOpen_univ
  have hm2 : Meromorphic (fun w ↦ c * g w ^ 2) := fun w ↦
    (analyticAt_const.meromorphicAt).mul ((hg w).pow 2)
  rw [hd1, hd2, divisor_apply hg.meromorphicOn (mem_univ z),
    divisor_apply hm2.meromorphicOn (mem_univ z)]
  have hord_c : meromorphicOrderAt (fun _ : ℂ ↦ c) z = 0 := by
    rw [(analyticAt_const (v := c)).meromorphicOrderAt_eq,
      (analyticAt_const (v := c)).analyticOrderAt_eq_zero.mpr hc]
    simp
  have hord : meromorphicOrderAt (fun w ↦ c * g w ^ 2) z = 2 * meromorphicOrderAt g z := by
    change meromorphicOrderAt ((fun _ : ℂ ↦ c) * g ^ 2) z = _
    rw [meromorphicOrderAt_mul (analyticAt_const.meromorphicAt) ((hg z).pow 2), hord_c,
      zero_add, meromorphicOrderAt_pow (hg z)]
    simp
  rw [hord]
  cases hgz : meromorphicOrderAt g z with
  | top =>
    have htop2 : (2 : WithTop ℤ) * ⊤ = ⊤ := WithTop.mul_top (by norm_num)
    simp [htop2]
  | coe n =>
    have hmul : (2 : WithTop ℤ) * (n : WithTop ℤ) = ((2 * n : ℤ) : WithTop ℤ) := by
      norm_cast
    rw [hmul]
    simp only [WithTop.untop₀_coe]
    constructor <;> intro hn <;> omega

/-- Ring homomorphism embedding constants `ℂ` into function coefficients `ℂ → ℂ`. -/
@[expose] noncomputable def constPolyHom : ℂ →+* (ℂ → ℂ) :=
  RingHom.pi fun _ ↦ RingHom.id ℂ

@[simp]
theorem constPolyHom_apply (c z : ℂ) : constPolyHom c z = c := rfl

/-- Constant-coefficient differential polynomials satisfy `IsSmallCoeffDiffPoly` for any
non-constant meromorphic `f`. -/
theorem isSmallCoeffDiffPoly_of_map_const {k : ℕ} {f : ℂ → ℂ}
    (hf : NonConstantMeromorphic f) {P₀ : MvPolynomial (Fin (k + 1)) ℂ}
    (hP : MvPolynomial.map constPolyHom P₀ ≠ 0) :
    IsSmallCoeffDiffPoly f (MvPolynomial.map constPolyHom P₀) := by
  rw [isSmallCoeffDiffPoly_iff]
  refine ⟨hP, fun d hd ↦ ?_⟩
  have hcoeff : (MvPolynomial.map constPolyHom P₀).coeff d = fun _ ↦ P₀.coeff d := by
    ext z
    rw [MvPolynomial.coeff_map, constPolyHom_apply]
  have hd0 : P₀.coeff d ≠ 0 := by
    intro h0
    rw [MvPolynomial.mem_support_iff, hcoeff, h0] at hd
    exact hd rfl
  rw [hcoeff]
  refine ⟨Meromorphic.const _, ?_, ?_⟩
  · have han0 : AnalyticAt ℂ (fun _ : ℂ ↦ P₀.coeff d) 0 := analyticAt_const
    have hord : meromorphicOrderAt (fun _ : ℂ ↦ P₀.coeff d) 0 = 0 := by
      rw [han0.meromorphicOrderAt_eq, han0.analyticOrderAt_eq_zero.mpr hd0]
      simp
    exact not_eventuallyEq_codiscrete_zero_of_ne_top (z := 0) (by rw [hord]; simp)
  · simp only [characteristic_const]
    exact IsSmallErrorMeas.of_const
      (ValueDistribution.tendsto_characteristic_top_atTop hf.meromorphic hf.2)
      (Real.posLog ‖P₀.coeff d‖)

/-- When `P =ᶠ Q` codiscretely and `P - a` has finite order at some point,
`(Q - a) / (P - a) =ᶠ 1`. -/
theorem codiscrete_div_eq_one_of_eq {P Q a : ℂ → ℂ} (hP : Meromorphic P) (ha : Meromorphic a)
    {z : ℂ} (hPa : meromorphicOrderAt (fun w ↦ P w - a w) z ≠ ⊤)
    (heq : P =ᶠ[codiscrete ℂ] Q) :
    (fun w ↦ (Q w - a w) / (P w - a w)) =ᶠ[codiscrete ℂ] fun _ ↦ 1 := by
  have hne := codiscrete_ne_zero_of_ne_top (hP.sub ha) hPa
  filter_upwards [heq, hne] with w hw hnz
  change (P - a) w ≠ 0 at hnz
  simp only [Pi.sub_apply] at hnz
  rw [hw] at hnz ⊢
  rw [div_self hnz]

/-- Any set of infinite linear measure intersects the complement of any finite-measure set
frequently at `atTop`. -/
theorem exists_frequently_mem_diff_of_infinite_measure {I E : Set ℝ}
    (hI : HasInfiniteLinearMeasure I) (hE : volume E < ⊤) :
    ∃ᶠ r : ℝ in atTop, r ∈ I ∧ r ∉ E := by
  rw [hasInfiniteLinearMeasure_def] at hI
  rw [frequently_atTop]
  intro R₀
  by_contra! hnot
  have hsub : I \ E ⊆ Icc 0 (max R₀ 0) := by
    intro r ⟨hrI, hrE⟩
    refine ⟨(hI.1 hrI).le, ?_⟩
    by_contra! hgt
    exact hrE (hnot r ((le_max_left R₀ 0).trans hgt.le) hrI)
  have hfin : volume (I \ E) < ⊤ := (measure_mono hsub).trans_lt (by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top)
  have hle : volume I ≤ volume (I \ E) + volume E :=
    (measure_mono (by intro x hx; by_cases hxE : x ∈ E <;> simp [hx, hxE])).trans
      (measure_union_le _ _)
  have hlt : volume I < ⊤ := hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hfin, hE⟩)
  exact hlt.ne hI.2

/-- Disproves inequality `(1.9)` when `4 N̄(r, ∞; f) ≥ 4 r / π - O(log r)` while
`T(r, Q) ≤ 4 r / π + O(1)`. -/
theorem not_ineq_1_9_of_bounds {f Q PdivA : ℂ → ℂ}
    (hf_lower : ∀ r : ℝ, 1 ≤ r →
      r / Real.pi - Real.log r - 1 / Real.pi ≤ truncatedLogCounting f ⊤ r)
    (hQ_upper : ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → characteristic Q ⊤ r ≤ 4 * r / Real.pi + C) :
    ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Set ℝ, HasInfiniteLinearMeasure I →
      ∀ S : ℝ → ℝ, IsSmallErrorMeas Q S →
        ¬ ∀ r ∈ I,
          4 * truncatedLogCounting f ⊤ r +
            truncatedOrderCounting 2 Q 0 r +
            2 * truncatedLogCounting Q 0 r +
            truncatedLogCounting (deriv PdivA) 0 r +
            reducedCountingNeVal (deriv PdivA) PdivA 0 0 r <
            lam * characteristic Q ⊤ r + S r := by
  intro lam hlam I hI S hS hineq
  obtain ⟨C, hC⟩ := hQ_upper
  set C' := max C 0
  set ε : ℝ := (1 - lam) / 2
  set μ : ℝ := lam + ε
  have hε : 0 < ε := by dsimp [ε]; linarith [hlam.2]
  have hμ_pos : 0 < μ := by dsimp [μ, ε]; linarith [hlam.1, hlam.2]
  have hμ_lt : μ < 1 := by dsimp [μ, ε]; linarith [hlam.2]
  set δ : ℝ := 4 * (1 - μ) / Real.pi
  have hδ : 0 < δ := div_pos (mul_pos (by norm_num) (sub_pos.mpr hμ_lt)) Real.pi_pos
  rw [isSmallErrorMeas_def] at hS
  obtain ⟨E, _, hE_lt, hS_bd⟩ := hS
  have hlog : ∀ᶠ r : ℝ in atTop, 4 * Real.log r ≤ (δ / 2) * r := by
    have hlim := ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 8))
    filter_upwards [hlim, eventually_gt_atTop (0 : ℝ)] with r hr hpos
    simp only [rpow_one] at hr
    have h1 := (div_lt_iff₀ hpos).mp hr
    linarith
  have hlin : ∀ᶠ r : ℝ in atTop, 4 / Real.pi + μ * C' < (δ / 2) * r := by
    have hlim : Tendsto (fun r : ℝ ↦ (δ / 2) * r) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    exact hlim.eventually_gt_atTop _
  have hev := (eventually_ge_atTop (1 : ℝ)).and
    ((hS_bd ε hε).and (hlog.and hlin))
  obtain ⟨r, ⟨hrI, hrE⟩, hr1, hrS, hrlog, hrlin⟩ :=
    ((exists_frequently_mem_diff_of_infinite_measure hI hE_lt).and_eventually hev).exists
  have h_ineq := hineq r hrI
  have h_nn1 : 0 ≤ truncatedOrderCounting 2 Q 0 r := truncatedOrderCounting_nonneg hr1
  have h_nn2 : 0 ≤ truncatedLogCounting Q 0 r := truncatedLogCounting_nonneg hr1
  have h_nn3 : 0 ≤ truncatedLogCounting (deriv PdivA) 0 r := truncatedLogCounting_nonneg hr1
  have h_nn4 : 0 ≤ reducedCountingNeVal (deriv PdivA) PdivA 0 0 r := by
    rw [reducedCountingNeVal_def]
    exact Function.locallyFinsuppWithin.logCounting_truncate_nonneg
      (filterDivisor_nonneg (valDivisor_nonneg _ _) _) hr1
  have hLHS : 4 * r / Real.pi - 4 * Real.log r - 4 / Real.pi ≤
      4 * truncatedLogCounting f ⊤ r +
        truncatedOrderCounting 2 Q 0 r +
        2 * truncatedLogCounting Q 0 r +
        truncatedLogCounting (deriv PdivA) 0 r +
        reducedCountingNeVal (deriv PdivA) PdivA 0 0 r := by
    have h4a : 4 * (r / Real.pi) = 4 * r / Real.pi := by ring
    have h4b : 4 * (1 / Real.pi) = 4 / Real.pi := by ring
    linarith [hf_lower r hr1, h4a, h4b]
  have hSr : S r ≤ ε * characteristic Q ⊤ r := (abs_le.mp (hrS hrE)).2
  have hTQ : characteristic Q ⊤ r ≤ 4 * r / Real.pi + C' :=
    (hC r hr1).trans (by linarith [le_max_left C 0])
  have hRHS : lam * characteristic Q ⊤ r + S r ≤ μ * (4 * r / Real.pi + C') := by
    calc lam * characteristic Q ⊤ r + S r
        ≤ μ * characteristic Q ⊤ r := by dsimp [μ]; linarith
      _ ≤ μ * (4 * r / Real.pi + C') := mul_le_mul_of_nonneg_left hTQ hμ_pos.le
  have hcomb : 4 * r / Real.pi - 4 * Real.log r - 4 / Real.pi < μ * (4 * r / Real.pi + C') :=
    hLHS.trans_lt (h_ineq.trans_le hRHS)
  have hδr : δ * r = 4 * r / Real.pi - μ * (4 * r / Real.pi) := by
    dsimp [δ]; ring
  have hexp : μ * (4 * r / Real.pi + C') = μ * (4 * r / Real.pi) + μ * C' := by ring
  have hhalf : (δ / 2) * r + (δ / 2) * r = δ * r := by ring
  linarith [hcomb, hδr, hrlog, hrlin, hexp, hhalf]

/-- Establishes inequality `(1.9)` (with `λ = 1 / 2`, `S = 0`) when `f` is entire and `Q`,
`deriv PdivA` are nonvanishing entire functions with `0 < characteristic Q ⊤ r` on `I`. -/
theorem ineq_1_9_of_zero_lhs {f Q PdivA : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f univ)
    (hQ_an : AnalyticOnNhd ℂ Q univ) (hQ_ne : ∀ z : ℂ, Q z ≠ 0)
    (hP_an : AnalyticOnNhd ℂ (deriv PdivA) univ) (hP_ne : ∀ z : ℂ, deriv PdivA z ≠ 0)
    {I : Set ℝ} (hI_pos : ∀ r ∈ I, 0 < characteristic Q ⊤ r) :
    ∀ r ∈ I,
      4 * truncatedLogCounting f ⊤ r +
        truncatedOrderCounting 2 Q 0 r +
        2 * truncatedLogCounting Q 0 r +
        truncatedLogCounting (deriv PdivA) 0 r +
        reducedCountingNeVal (deriv PdivA) PdivA 0 0 r <
        (1 / 2 : ℝ) * characteristic Q ⊤ r + (0 : ℝ) := by
  intro r hr
  have h1 : truncatedLogCounting f ⊤ r = 0 := by
    rw [truncatedLogCounting_top, divisor_negPart_eq_zero_of_analyticOnNhd hf_an,
      Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_zero,
      map_zero, Pi.zero_apply]
  have hQ_div : divisor Q univ = 0 := divisor_eq_zero_of_analyticOnNhd_ne_zero hQ_an hQ_ne
  have h2 : truncatedOrderCounting 2 Q 0 r = 0 := by
    rw [truncatedOrderCounting_def, valDivisor_zero, hQ_div, posPart_zero,
      Function.locallyFinsuppWithin.truncate_zero, map_zero, Pi.zero_apply]
  have h3 : truncatedLogCounting Q 0 r = 0 := by
    rw [truncatedLogCounting_zero, hQ_div, posPart_zero,
      Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_zero,
      map_zero, Pi.zero_apply]
  have hP_div : divisor (deriv PdivA) univ = 0 :=
    divisor_eq_zero_of_analyticOnNhd_ne_zero hP_an hP_ne
  have h4 : truncatedLogCounting (deriv PdivA) 0 r = 0 := by
    rw [truncatedLogCounting_zero, hP_div, posPart_zero,
      Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_zero,
      map_zero, Pi.zero_apply]
  have h5 : reducedCountingNeVal (deriv PdivA) PdivA 0 0 r = 0 := by
    rw [reducedCountingNeVal_def, valDivisor_zero, hP_div, posPart_zero,
      filterDivisor_eq_zero_of_pointwise (fun _ _ ↦ rfl),
      Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_zero,
      map_zero, Pi.zero_apply]
  rw [h1, h2, h3, h4, h5]
  linarith [hI_pos r hr]

end Papers.arxiv_1608_02543
