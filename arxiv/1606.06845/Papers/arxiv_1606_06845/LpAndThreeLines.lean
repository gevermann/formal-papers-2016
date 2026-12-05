module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Papers.arxiv_1606_06845.LogConvexAndMeans

import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Dyadic $L^p$-Interpolation Refinements and Hadamard Three-Lines Inequalities

This module formalizes Subsection 3.3 ("Some $L^p$ inequalities") of Mohammad Sababheh, *Means
refinements via convexity* (`arXiv:1606.06845v1`):

1. **Log-convexity, dyadic refinements, and reversals of $L^p$ norms**: for `0 < p < r` and
   `f ∈ L^p(μ) ∩ L^r(μ)` on any measure space, both `t ↦ ‖f‖_{1 / t}` on `[r⁻¹, p⁻¹]` and
   `t ↦ ‖f‖_t ^ t` on `[p, r]` are logarithmically convex, yielding `N`-term multiplicative
   interpolation refinements, `N = 1` harmonic-midpoint bounds, and two-step reversed chains.
2. **Hadamard three-lines log-convexity, strip-boundedness sharpness, and one-term bounds**: for a
   bounded holomorphic function on the unit vertical strip continuous on its closure,
   `x ↦ ⨆ y : ℝ, ‖φ (x + y * I)‖` is logarithmically convex on `[0, 1]` and satisfies one-term
   upper and lower midpoint bounds; omitting strip boundedness fails for
   `z ↦ exp (cos (π * (z - 1 / 2)))`.

## Main declarations

* $L^p$ log-convexity & interpolation: `logConvexOn_lpNorm_inv`,
  `logConvexOn_lpNorm_rpow`, `lpNorm_interpolation_le`,
  `lpNorm_multiplicative_refinement`,
  `lpNorm_refinement_one_ge_harmonic`,
  `lpNorm_refinement_one_le_harmonic`,
  `lpNorm_multiplicative_reverse_ge_harmonic`,
  `lpNorm_multiplicative_reverse_le_harmonic`.
* Hadamard three-lines theory: `iSup_norm_add_mul_I_eq_sSupNormIm`,
  `hadamard_three_lines_logConvexOn`,
  `exists_unbounded_strip_three_lines_counterexample`,
  `hadamard_three_lines_le_of_le_half`, `hadamard_three_lines_ge_of_le_half`,
  `hadamard_three_lines_le_of_half_le`, `hadamard_three_lines_ge_of_half_le`.
* Intended-domain non-vacuity witnesses: `nonvacuity_lpNorm_refinements_volume`,
  `nonvacuity_hadamard_three_lines_exp`.

## Source correspondence

Read against `arXiv:1606.06845v1` (`arxiv.tex`), Subsection 3.3 (lines 647--689):
* Classical $L^p$ interpolation & log-convexity (lines 648--650, 656, 671):
  `logConvexOn_lpNorm_inv`, `logConvexOn_lpNorm_rpow`,
  `lpNorm_interpolation_le`.
* Proposition 3.9 (`\label{first_prop_Lp}`, lines 651--661):
  `lpNorm_multiplicative_refinement`,
  `lpNorm_refinement_one_ge_harmonic`,
  `lpNorm_refinement_one_le_harmonic`.
* Proposition 3.10 (`\label{second_prop_Lp}`, lines 664--670):
  `lpNorm_multiplicative_reverse_ge_harmonic`,
  `lpNorm_multiplicative_reverse_le_harmonic`.
* Lemma 3.11 (`\label{three_lines_lemma}`, lines 676--678) & Proposition 3.12 (lines 682--686):
  `hadamard_three_lines_logConvexOn`,
  `exists_unbounded_strip_three_lines_counterexample`,
  `hadamard_three_lines_le_of_le_half`, `hadamard_three_lines_ge_of_le_half`,
  `hadamard_three_lines_le_of_half_le`, `hadamard_three_lines_ge_of_half_le`.

## Formalization Notes

* **Lemma 3.11 (`\label{three_lines_lemma}`, lines 676--678) and Proposition 3.12
  (lines 682--686)**: Both omit boundedness (or Phragmén--Lindelöf growth control) on the closed
  strip `{z ∈ ℂ : 0 ≤ Re z ≤ 1}`, which is refuted by `φ(z) = exp (cos (π * (z - 1 / 2)))`
  (`exists_unbounded_strip_three_lines_counterexample`). Adding
  `BddAbove ((norm ∘ φ) '' HadamardThreeLines.verticalClosedStrip 0 1)` yields all stated bounds.
* Note on Proposition 3.10 (line 668): `A_j(1 - 2ν) = A_j(2 - 2ν)` by `1`-periodicity of `A_j`
  (`sababhehWeight_one_sub_two_mul_eq`).
-/

public section

namespace Papers.arxiv_1606_06845

open Convex MeasureTheory Set
open scoped ENNReal NNReal

section LpRefinements

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}

private lemma memLp_of_mem_Icc_inv {p r t : ℝ} (hp : 0 < p) (hpr : p < r)
    (ht : t ∈ Icc r⁻¹ p⁻¹) {f : X → E}
    (hfp : MemLp f (ENNReal.ofReal p) μ) (hfr : MemLp f (ENNReal.ofReal r) μ) :
    MemLp f (ENNReal.ofReal t⁻¹) μ := by
  have hr : 0 < r := hp.trans hpr
  have ht_pos : 0 < t := lt_of_lt_of_le (inv_pos.mpr hr) ht.1
  exact hfp.of_le_of_le hfr (ENNReal.ofReal_pos.mpr hp).ne'
    (ENNReal.ofReal_le_ofReal ((le_inv_comm₀ ht_pos hp).mp ht.2))
    (ENNReal.ofReal_le_ofReal ((inv_le_comm₀ hr ht_pos).mp ht.1))

private lemma lpNorm_pos_of_mem_Icc_inv {p r t : ℝ} (hp : 0 < p) (hpr : p < r)
    (ht : t ∈ Icc r⁻¹ p⁻¹) {f : X → E}
    (hfp : MemLp f (ENNReal.ofReal p) μ) (hfr : MemLp f (ENNReal.ofReal r) μ)
    (hf0 : ¬ f =ᵐ[μ] 0) :
    0 < lpNorm f (ENNReal.ofReal t⁻¹) μ := by
  have ht_pos : 0 < t := lt_of_lt_of_le (inv_pos.mpr (hp.trans hpr)) ht.1
  have hmem := memLp_of_mem_Icc_inv hp hpr ht hfp hfr
  have hp_ne : ENNReal.ofReal t⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr ht_pos)).ne'
  exact lpNorm_nonneg.lt_of_ne' fun heq ↦ hf0 ((lpNorm_eq_zero hmem hp_ne).mp heq)

private lemma lpNorm_eq_zero_of_ae_zero {f : X → E} (hf0 : f =ᵐ[μ] 0) (q : ℝ≥0∞) :
    lpNorm f q μ = 0 := by
  rw [← toReal_eLpNorm, eLpNorm_congr_ae hf0, eLpNorm_zero, ENNReal.toReal_zero]

/-- For `0 < p < r` and `f ∈ L^p(μ) ∩ L^r(μ)`, `t ↦ lpNorm f (ENNReal.ofReal t⁻¹) μ` is
logarithmically convex on `[r⁻¹, p⁻¹]`. -/
theorem logConvexOn_lpNorm_inv {p r : ℝ} (hp : 0 < p) (hpr : p < r) {f : X → E}
    (hfp : MemLp f (ENNReal.ofReal p) μ) (hfr : MemLp f (ENNReal.ofReal r) μ) :
    LogConvexOn (Icc r⁻¹ p⁻¹) (fun t : ℝ ↦ lpNorm f (ENNReal.ofReal t⁻¹) μ) := by
  have hr : 0 < r := hp.trans hpr
  refine ⟨convex_Icc r⁻¹ p⁻¹, fun _ _ ↦ lpNorm_nonneg, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (inv_pos.mpr hr) ht₁.1
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le (inv_pos.mpr hr) ht₂.1
  have hcomb_pos : 0 < a • t₁ + b • t₂ :=
    lt_of_lt_of_le (inv_pos.mpr hr) (convex_Icc r⁻¹ p⁻¹ ht₁ ht₂ ha hb hab).1
  have hf₁ := memLp_of_mem_Icc_inv hp hpr ht₁ hfp hfr
  have hf₂ := memLp_of_mem_Icc_inv hp hpr ht₂ hfp hfr
  have hinv_eq : (ENNReal.ofReal (a • t₁ + b • t₂)⁻¹)⁻¹ =
      ENNReal.ofReal (1 - b) * (ENNReal.ofReal t₁⁻¹)⁻¹ +
        ENNReal.ofReal b * (ENNReal.ofReal t₂⁻¹)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hcomb_pos, ENNReal.ofReal_inv_of_pos ht₁_pos,
      ENNReal.ofReal_inv_of_pos ht₂_pos, inv_inv, inv_inv, inv_inv, show 1 - b = a by linarith,
      smul_eq_mul, smul_eq_mul, ENNReal.ofReal_add (mul_nonneg ha ht₁_pos.le)
        (mul_nonneg hb ht₂_pos.le), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  have heLp := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := f) (μ := μ)
    (θ := b) ⟨hb, by linarith⟩ hinv_eq
  have hne_top : eLpNorm f (ENNReal.ofReal t₁⁻¹) μ ^ (1 - b) *
      eLpNorm f (ENNReal.ofReal t₂⁻¹) μ ^ b ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hf₁.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hb hf₂.eLpNorm_ne_top)
  have hreal := ENNReal.toReal_mono hne_top heLp
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eLpNorm,
    show 1 - b = a by linarith] using hreal

/-- For `0 < p < r` and `f ∈ L^p(μ) ∩ L^r(μ)`, `t ↦ lpNorm f (ENNReal.ofReal t) μ ^ t` is
logarithmically convex on `[p, r]`. -/
theorem logConvexOn_lpNorm_rpow {p r : ℝ} (hp : 0 < p) (hpr : p < r) {f : X → E}
    (hfp : MemLp f (ENNReal.ofReal p) μ) (hfr : MemLp f (ENNReal.ofReal r) μ) :
    LogConvexOn (Icc p r) (fun t : ℝ ↦ lpNorm f (ENNReal.ofReal t) μ ^ t) := by
  have hinv := logConvexOn_lpNorm_inv hp hpr hfp hfr
  refine logConvexOn_iff_forall_pos.mpr ⟨convex_Icc p r,
    fun t _ ↦ Real.rpow_nonneg lpNorm_nonneg t, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hp ht₁.1
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le hp ht₂.1
  set t : ℝ := a • t₁ + b • t₂
  have ht_pos : 0 < t := lt_of_lt_of_le hp (convex_Icc p r ht₁ ht₂ ha.le hb.le hab).1
  have hcomb : (a * t₁ / t) • t₁⁻¹ + (b * t₂ / t) • t₂⁻¹ = t⁻¹ := by
    simp only [smul_eq_mul]
    have ht₁_ne := ht₁_pos.ne'; have ht₂_ne := ht₂_pos.ne'; have ht_ne := ht_pos.ne'
    calc a * t₁ / t * t₁⁻¹ + b * t₂ / t * t₂⁻¹ = (a + b) / t := by field_simp
      _ = t⁻¹ := by rw [hab, one_div]
  have hbase := hinv.apply_le ⟨inv_anti₀ ht₁_pos ht₁.2, inv_anti₀ hp ht₁.1⟩
    ⟨inv_anti₀ ht₂_pos ht₂.2, inv_anti₀ hp ht₂.1⟩
    (div_nonneg (mul_nonneg ha.le ht₁_pos.le) ht_pos.le)
    (div_nonneg (mul_nonneg hb.le ht₂_pos.le) ht_pos.le)
    (by rw [← add_div]; exact div_self ht_pos.ne')
  rw [hcomb, inv_inv, inv_inv, inv_inv] at hbase
  have hrpow := Real.rpow_le_rpow lpNorm_nonneg hbase ht_pos.le
  rwa [Real.mul_rpow (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _),
    ← Real.rpow_mul lpNorm_nonneg, ← Real.rpow_mul lpNorm_nonneg,
    div_mul_cancel₀ _ ht_pos.ne', div_mul_cancel₀ _ ht_pos.ne',
    mul_comm a t₁, mul_comm b t₂, Real.rpow_mul lpNorm_nonneg, Real.rpow_mul lpNorm_nonneg] at hrpow

private lemma interp_param_bounds {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r) :
    let ν := (q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)
    0 < ν ∧ ν < 1 ∧ ((1 - ν) * r⁻¹ + ν * p⁻¹)⁻¹ = q := by
  have hden : 0 < p⁻¹ - r⁻¹ := sub_pos.mpr (inv_strictAnti₀ hp (hpq.trans hqr))
  have hrq : r⁻¹ < q⁻¹ := inv_strictAnti₀ (hp.trans hpq) hqr
  have hqp : q⁻¹ < p⁻¹ := inv_strictAnti₀ hp hpq
  refine ⟨div_pos (sub_pos.mpr hrq) hden, (div_lt_one hden).mpr (sub_lt_sub_right hqp r⁻¹), ?_⟩
  have hcomb : (1 - (q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)) * r⁻¹ +
      ((q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)) * p⁻¹ = q⁻¹ := by
    calc (1 - (q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)) * r⁻¹ + ((q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)) * p⁻¹
        = r⁻¹ + ((q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)) * (p⁻¹ - r⁻¹) := by ring
      _ = q⁻¹ := by rw [div_mul_cancel₀ _ hden.ne']; ring
  rw [hcomb, inv_inv]

/-- Classical $L^p$ norm interpolation on `0 < p < q < r` for `f ∈ L^p(μ) ∩ L^r(μ)`. -/
theorem lpNorm_interpolation_le {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    {f : X → E} (hfp : MemLp f (ENNReal.ofReal p) μ) (hfr : MemLp f (ENNReal.ofReal r) μ) :
    MemLp f (ENNReal.ofReal q) μ ∧
      lpNorm f (ENNReal.ofReal q) μ ≤
        lpNorm f (ENNReal.ofReal p) μ ^ ((q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)) *
          lpNorm f (ENNReal.ofReal r) μ ^ (1 - (q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)) := by
  refine ⟨hfp.of_le_of_le hfr (ENNReal.ofReal_pos.mpr hp).ne'
    (ENNReal.ofReal_le_ofReal hpq.le) (ENNReal.ofReal_le_ofReal hqr.le), ?_⟩
  obtain ⟨hν0, hν1, hq_eq⟩ := interp_param_bounds hp hpq hqr
  have hrp : r⁻¹ ≤ p⁻¹ := (inv_strictAnti₀ hp (hpq.trans hqr)).le
  have hle := (logConvexOn_lpNorm_inv hp (hpq.trans hqr) hfp hfr).apply_one_sub_mul_add_mul_le
    ⟨le_rfl, hrp⟩ ⟨hrp, le_rfl⟩ hν0.le hν1.le
  rwa [hq_eq, inv_inv, inv_inv, mul_comm] at hle

/-- `N`-term multiplicative dyadic refinement of $L^p$ norm interpolation for `0 < p < q < r`. -/
theorem lpNorm_multiplicative_refinement {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    {f : X → E} (hfp : MemLp f (ENNReal.ofReal p) μ) (hfr : MemLp f (ENNReal.ofReal r) μ)
    (N : ℕ) :
    let ν := (q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)
    lpNorm f (ENNReal.ofReal q) μ *
        ∏ j ∈ Finset.Icc 1 N,
          (lpNorm f (ENNReal.ofReal (sababhehNodeX j ν r⁻¹ p⁻¹)⁻¹) μ *
              lpNorm f (ENNReal.ofReal (sababhehNodeY j ν r⁻¹ p⁻¹)⁻¹) μ /
            lpNorm f (ENNReal.ofReal (sababhehNodeZ j ν r⁻¹ p⁻¹)⁻¹) μ ^ 2) ^
            sababhehWeight j ν ≤
      lpNorm f (ENNReal.ofReal p) μ ^ ν * lpNorm f (ENNReal.ofReal r) μ ^ (1 - ν) := by
  intro ν
  by_cases hf0 : f =ᵐ[μ] 0
  · rw [lpNorm_eq_zero_of_ae_zero hf0, zero_mul]
    exact mul_nonneg (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _)
  · obtain ⟨hν0, hν1, hq_eq⟩ := interp_param_bounds hp hpq hqr
    have hrp : r⁻¹ ≤ p⁻¹ := (inv_strictAnti₀ hp (hpq.trans hqr)).le
    have href := logConvex_multiplicative_refinement hrp
      (logConvexOn_lpNorm_inv hp (hpq.trans hqr) hfp hfr)
      (fun t ht ↦ lpNorm_pos_of_mem_Icc_inv hp (hpq.trans hqr) ht hfp hfr hf0)
      N (ν := ν) ⟨hν0.le, hν1.le⟩
    rwa [hq_eq, inv_inv, inv_inv, mul_comm (lpNorm f (ENNReal.ofReal r) μ ^ (1 - ν))] at href

private lemma harmonic_midpoint_inv {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    (r⁻¹ + p⁻¹) / 2 = (p + r) / (2 * p * r) ∧
      ((r⁻¹ + p⁻¹) / 2)⁻¹ = 2 * p * r / (p + r) := by
  have hp0 := hp.ne'; have hr0 := hr.ne'
  have h1 : (r⁻¹ + p⁻¹) / 2 = (p + r) / (2 * p * r) := by field_simp
  exact ⟨h1, by rw [h1, inv_div]⟩

private lemma nu_le_half_of_ge_harmonic {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (hq_ge : 2 * p * r / (p + r) ≤ q) :
    (q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹) ≤ 1 / 2 := by
  have hr : 0 < r := hp.trans (hpq.trans hqr)
  have hq_inv : q⁻¹ ≤ (r⁻¹ + p⁻¹) / 2 := by
    have h := inv_anti₀ (by positivity : 0 < 2 * p * r / (p + r)) hq_ge
    rwa [← (harmonic_midpoint_inv hp hr).2, inv_inv] at h
  rw [div_le_div_iff₀ (sub_pos.mpr (inv_strictAnti₀ hp (hpq.trans hqr))) two_pos]; linarith

private lemma half_le_nu_of_le_harmonic {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (hq_le : q ≤ 2 * p * r / (p + r)) :
    1 / 2 ≤ (q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹) := by
  have hq : 0 < q := hp.trans hpq
  have hr : 0 < r := hq.trans hqr
  have hq_inv : (r⁻¹ + p⁻¹) / 2 ≤ q⁻¹ := by
    have h := inv_anti₀ hq hq_le
    rwa [← (harmonic_midpoint_inv hp hr).2, inv_inv] at h
  rw [div_le_div_iff₀ two_pos (sub_pos.mpr (inv_strictAnti₀ hp (hpq.trans hqr)))]; linarith

/-- One-term $L^p$ interpolation refinement on `2 * p * r / (p + r) ≤ q < r` (`0 < ν ≤ 1 / 2`). -/
theorem lpNorm_refinement_one_ge_harmonic {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (hq_ge : 2 * p * r / (p + r) ≤ q) {f : X → E}
    (hfp : MemLp f (ENNReal.ofReal p) μ) (hfr : MemLp f (ENNReal.ofReal r) μ) :
    let ν := (q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)
    lpNorm f (ENNReal.ofReal q) μ ≤
        lpNorm f (ENNReal.ofReal r) μ ^ (1 - 2 * ν) *
          lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ ^ (2 * ν) ∧
      lpNorm f (ENNReal.ofReal r) μ ^ (1 - 2 * ν) *
          lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ ^ (2 * ν) ≤
        lpNorm f (ENNReal.ofReal p) μ ^ ν * lpNorm f (ENNReal.ofReal r) μ ^ (1 - ν) := by
  intro ν
  have hr : 0 < r := hp.trans (hpq.trans hqr)
  have hrp : r⁻¹ ≤ p⁻¹ := (inv_strictAnti₀ hp (hpq.trans hqr)).le
  obtain ⟨hν0, _, hq_eq⟩ := interp_param_bounds hp hpq hqr
  have hν_half : ν ≤ 1 / 2 := nu_le_half_of_ge_harmonic hp hpq hqr hq_ge
  have hlc := logConvexOn_lpNorm_inv hp (hpq.trans hqr) hfp hfr
  set m : ℝ := (r⁻¹ + p⁻¹) / 2
  have hm_mem : m ∈ Icc r⁻¹ p⁻¹ := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hm_inv : m⁻¹ = 2 * p * r / (p + r) := (harmonic_midpoint_inv hp hr).2
  constructor
  · have h1 := hlc.apply_one_sub_mul_add_mul_le (t := 2 * ν) ⟨le_rfl, hrp⟩ hm_mem
      (by linarith) (by linarith)
    have hpt : ((1 - 2 * ν) * r⁻¹ + 2 * ν * m)⁻¹ = q := by
      rw [show (1 - 2 * ν) * r⁻¹ + 2 * ν * m = (1 - ν) * r⁻¹ + ν * p⁻¹ by simp only [m]; ring]
      exact hq_eq
    rwa [hpt, inv_inv, hm_inv] at h1
  · have hmid := hlc.apply_one_sub_mul_add_mul_le (t := 1 / 2) ⟨le_rfl, hrp⟩ ⟨hrp, le_rfl⟩
      (by norm_num) (by norm_num)
    rw [show (1 - (1 : ℝ) / 2) * r⁻¹ + 1 / 2 * p⁻¹ = m by simp only [m]; ring,
      inv_inv, inv_inv, hm_inv, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hmid
    have hrpow := Real.rpow_le_rpow lpNorm_nonneg hmid (by linarith : 0 ≤ 2 * ν)
    rw [Real.mul_rpow (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _),
      ← Real.rpow_mul lpNorm_nonneg, ← Real.rpow_mul lpNorm_nonneg,
      show (1 : ℝ) / 2 * (2 * ν) = ν by ring] at hrpow
    calc lpNorm f (ENNReal.ofReal r) μ ^ (1 - 2 * ν) *
            lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ ^ (2 * ν)
        ≤ lpNorm f (ENNReal.ofReal r) μ ^ (1 - 2 * ν) *
            (lpNorm f (ENNReal.ofReal r) μ ^ ν * lpNorm f (ENNReal.ofReal p) μ ^ ν) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg lpNorm_nonneg _)
      _ = lpNorm f (ENNReal.ofReal p) μ ^ ν * lpNorm f (ENNReal.ofReal r) μ ^ (1 - ν) := by
          rw [← mul_assoc, ← Real.rpow_add_of_nonneg lpNorm_nonneg (by linarith) hν0.le,
            show 1 - 2 * ν + ν = 1 - ν by ring, mul_comm]

/-- One-term $L^p$ interpolation refinement on `p < q ≤ 2 * p * r / (p + r)` (`1 / 2 ≤ ν < 1`). -/
theorem lpNorm_refinement_one_le_harmonic {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (hq_le : q ≤ 2 * p * r / (p + r)) {f : X → E}
    (hfp : MemLp f (ENNReal.ofReal p) μ) (hfr : MemLp f (ENNReal.ofReal r) μ) :
    let ν := (q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)
    lpNorm f (ENNReal.ofReal q) μ ≤
        lpNorm f (ENNReal.ofReal p) μ ^ (2 * ν - 1) *
          lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ ^ (2 - 2 * ν) ∧
      lpNorm f (ENNReal.ofReal p) μ ^ (2 * ν - 1) *
          lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ ^ (2 - 2 * ν) ≤
        lpNorm f (ENNReal.ofReal p) μ ^ ν * lpNorm f (ENNReal.ofReal r) μ ^ (1 - ν) := by
  intro ν
  have hr : 0 < r := hp.trans (hpq.trans hqr)
  have hrp : r⁻¹ ≤ p⁻¹ := (inv_strictAnti₀ hp (hpq.trans hqr)).le
  obtain ⟨_, hν1, hq_eq⟩ := interp_param_bounds hp hpq hqr
  have hν_half : 1 / 2 ≤ ν := half_le_nu_of_le_harmonic hp hpq hqr hq_le
  have hlc := logConvexOn_lpNorm_inv hp (hpq.trans hqr) hfp hfr
  set m : ℝ := (r⁻¹ + p⁻¹) / 2
  have hm_mem : m ∈ Icc r⁻¹ p⁻¹ := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hm_inv : m⁻¹ = 2 * p * r / (p + r) := (harmonic_midpoint_inv hp hr).2
  constructor
  · have h1 := hlc.apply_one_sub_mul_add_mul_le (t := 2 * ν - 1) hm_mem ⟨hrp, le_rfl⟩
      (by linarith) (by linarith)
    have hpt : ((1 - (2 * ν - 1)) * m + (2 * ν - 1) * p⁻¹)⁻¹ = q := by
      rw [show (1 - (2 * ν - 1)) * m + (2 * ν - 1) * p⁻¹ = (1 - ν) * r⁻¹ + ν * p⁻¹ by
        simp only [m]; ring]
      exact hq_eq
    rwa [hpt, hm_inv, inv_inv, show 1 - (2 * ν - 1) = 2 - 2 * ν by ring, mul_comm] at h1
  · have hmid := hlc.apply_one_sub_mul_add_mul_le (t := 1 / 2) ⟨le_rfl, hrp⟩ ⟨hrp, le_rfl⟩
      (by norm_num) (by norm_num)
    rw [show (1 - (1 : ℝ) / 2) * r⁻¹ + 1 / 2 * p⁻¹ = m by simp only [m]; ring,
      inv_inv, inv_inv, hm_inv, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hmid
    have hrpow := Real.rpow_le_rpow lpNorm_nonneg hmid (by linarith : 0 ≤ 2 - 2 * ν)
    rw [Real.mul_rpow (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _),
      ← Real.rpow_mul lpNorm_nonneg, ← Real.rpow_mul lpNorm_nonneg,
      show (1 : ℝ) / 2 * (2 - 2 * ν) = 1 - ν by ring] at hrpow
    calc lpNorm f (ENNReal.ofReal p) μ ^ (2 * ν - 1) *
            lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ ^ (2 - 2 * ν)
        ≤ lpNorm f (ENNReal.ofReal p) μ ^ (2 * ν - 1) *
            (lpNorm f (ENNReal.ofReal r) μ ^ (1 - ν) * lpNorm f (ENNReal.ofReal p) μ ^ (1 - ν)) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg lpNorm_nonneg _)
      _ = (lpNorm f (ENNReal.ofReal p) μ ^ (2 * ν - 1) *
            lpNorm f (ENNReal.ofReal p) μ ^ (1 - ν)) *
            lpNorm f (ENNReal.ofReal r) μ ^ (1 - ν) := by ring
      _ = lpNorm f (ENNReal.ofReal p) μ ^ ν * lpNorm f (ENNReal.ofReal r) μ ^ (1 - ν) := by
          rw [← Real.rpow_add_of_nonneg lpNorm_nonneg (by linarith) (by linarith),
            show 2 * ν - 1 + (1 - ν) = ν by ring]

private lemma one_le_prod_logConvex_ratio {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hlc : LogConvexOn (Icc a b) h) (hpos : ∀ t ∈ Icc a b, 0 < h t) (N : ℕ) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) :
    1 ≤ ∏ j ∈ Finset.Icc 1 N,
      (h (sababhehNodeX j μ a b) * h (sababhehNodeY j μ a b) /
        h (sababhehNodeZ j μ a b) ^ 2) ^ sababhehWeight j μ := by
  refine Finset.prod_induction _ (1 ≤ ·) (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rcases eq_or_lt_of_le hμ.2 with rfl | hμ1
  · rw [sababhehWeight_one hj1, Real.rpow_zero]
  · have hx := sababhehNodeX_mem_Icc (j := j) hab hμ.1 hμ1
    have hy := sababhehNodeY_mem_Icc (j := j) hab hμ.1 hμ1
    have hz := sababhehNodeZ_mem_Icc hj1 hab hμ.1 hμ1
    have hmid := hlc.apply_one_sub_mul_add_mul_le (t := 1 / 2) hx hy (by norm_num) (by norm_num)
    rw [show (1 - (1 : ℝ) / 2) * sababhehNodeX j μ a b +
          1 / 2 * sababhehNodeY j μ a b = sababhehNodeZ j μ a b by
        rw [sababhehNodeZ_eq_midpoint hj1]; ring,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hmid
    have hsq := pow_le_pow_left₀ (hlc.nonneg hz) hmid 2
    rw [mul_pow, Real.sq_sqrt (hlc.nonneg hx), Real.sq_sqrt (hlc.nonneg hy)] at hsq
    exact Real.one_le_rpow ((one_le_div (sq_pos_of_pos (hpos _ hz))).mpr hsq)
      (sababhehWeight_nonneg hj1 μ)

/-- Two-step multiplicative reversed $L^p$ norm interpolation on `2 * p * r / (p + r) ≤ q < r`. -/
theorem lpNorm_multiplicative_reverse_ge_harmonic {p q r : ℝ} (hp : 0 < p) (hpq : p < q)
    (hqr : q < r) (hq_ge : 2 * p * r / (p + r) ≤ q) {f : X → E}
    (hfp : MemLp f (ENNReal.ofReal p) μ) (hfr : MemLp f (ENNReal.ofReal r) μ) (N : ℕ) :
    let ν := (q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)
    let m := (p + r) / (2 * p * r)
    lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ ^ (2 - 2 * ν) *
        lpNorm f (ENNReal.ofReal p) μ ^ (2 * ν - 1) ≤
      lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ ^ (2 - 2 * ν) *
        lpNorm f (ENNReal.ofReal p) μ ^ (2 * ν - 1) *
        ∏ j ∈ Finset.Icc 1 N,
          (lpNorm f (ENNReal.ofReal (sababhehNodeX j (1 - 2 * ν) m p⁻¹)⁻¹) μ *
              lpNorm f (ENNReal.ofReal (sababhehNodeY j (1 - 2 * ν) m p⁻¹)⁻¹) μ /
            lpNorm f (ENNReal.ofReal (sababhehNodeZ j (1 - 2 * ν) m p⁻¹)⁻¹) μ ^ 2) ^
            sababhehWeight j (1 - 2 * ν) ∧
      lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ ^ (2 - 2 * ν) *
        lpNorm f (ENNReal.ofReal p) μ ^ (2 * ν - 1) *
        ∏ j ∈ Finset.Icc 1 N,
          (lpNorm f (ENNReal.ofReal (sababhehNodeX j (1 - 2 * ν) m p⁻¹)⁻¹) μ *
              lpNorm f (ENNReal.ofReal (sababhehNodeY j (1 - 2 * ν) m p⁻¹)⁻¹) μ /
            lpNorm f (ENNReal.ofReal (sababhehNodeZ j (1 - 2 * ν) m p⁻¹)⁻¹) μ ^ 2) ^
            sababhehWeight j (1 - 2 * ν) ≤
        lpNorm f (ENNReal.ofReal q) μ := by
  intro ν m
  obtain ⟨hν0, _, hq_eq⟩ := interp_param_bounds hp hpq hqr
  have hν_half : ν ≤ 1 / 2 := nu_le_half_of_ge_harmonic hp hpq hqr hq_ge
  by_cases hf0 : f =ᵐ[μ] 0
  · simp only [lpNorm_eq_zero_of_ae_zero hf0, Real.zero_rpow (by linarith : 2 - 2 * ν ≠ 0),
      zero_mul, le_rfl, and_self]
  · have hr : 0 < r := hp.trans (hpq.trans hqr)
    have hrp : r⁻¹ ≤ p⁻¹ := (inv_strictAnti₀ hp (hpq.trans hqr)).le
    have hlc := logConvexOn_lpNorm_inv hp (hpq.trans hqr) hfp hfr
    have hpos : ∀ t ∈ Icc r⁻¹ p⁻¹, 0 < lpNorm f (ENNReal.ofReal t⁻¹) μ := fun t ht ↦
      lpNorm_pos_of_mem_Icc_inv hp (hpq.trans hqr) ht hfp hfr hf0
    obtain ⟨hm_eq, hm_inv⟩ := harmonic_midpoint_inv hp hr
    have hm_val : (r⁻¹ + p⁻¹) / 2 = m := hm_eq
    have hmb : m ≤ p⁻¹ := by rw [← hm_val]; linarith
    have hlc_mb := hlc.subset (Icc_subset_Icc_left (by rw [← hm_val]; linarith)) (convex_Icc m p⁻¹)
    have hpos_mb : ∀ t ∈ Icc m p⁻¹, 0 < lpNorm f (ENNReal.ofReal t⁻¹) μ := fun t ht ↦
      hpos t ⟨by rw [← hm_val] at ht; linarith [ht.1], ht.2⟩
    constructor
    · exact le_mul_of_one_le_right
        (mul_nonneg (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _))
        (one_le_prod_logConvex_ratio hmb hlc_mb hpos_mb N ⟨by linarith, by linarith⟩)
    · have hrev := logConvex_multiplicative_reverse_le_half hrp hlc hpos N ⟨hν0.le, hν_half⟩
      rw [hq_eq, hm_inv, hm_val, inv_inv, inv_inv,
        sababhehWeight_one_of_le_half ⟨hν0.le, hν_half⟩] at hrev
      set u : ℝ := lpNorm f (ENNReal.ofReal r) μ
      set v : ℝ := lpNorm f (ENNReal.ofReal p) μ
      set w : ℝ := lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ
      have hu : 0 < u := by simpa only [inv_inv] using hpos r⁻¹ ⟨le_rfl, hrp⟩
      have hv : 0 < v := by simpa only [inv_inv] using hpos p⁻¹ ⟨hrp, le_rfl⟩
      have hm_Icc : (r⁻¹ + p⁻¹) / 2 ∈ Icc r⁻¹ p⁻¹ := ⟨by linarith, by linarith⟩
      have hw : 0 < w := by simpa only [hm_inv] using hpos _ hm_Icc
      have hc_pos : 0 < (u * v / w ^ 2) ^ (1 - ν) :=
        Real.rpow_pos_of_pos (div_pos (mul_pos hu hv) (sq_pos_of_pos hw)) (1 - ν)
      refine le_of_mul_le_mul_right ?_ hc_pos
      have hident : w ^ (2 - 2 * ν) * v ^ (2 * ν - 1) *
          (u * v / w ^ 2) ^ (1 - ν) = u ^ (1 - ν) * v ^ ν := by
        have hw_ne : w ^ (2 - 2 * ν) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
        rw [Real.div_rpow (mul_nonneg hu.le hv.le) (sq_nonneg w),
          Real.mul_rpow hu.le hv.le, ← Real.rpow_natCast w 2, ← Real.rpow_mul hw.le,
          show ((2 : ℕ) : ℝ) * (1 - ν) = 2 - 2 * ν by push_cast; ring]
        calc w ^ (2 - 2 * ν) * v ^ (2 * ν - 1) * (u ^ (1 - ν) * v ^ (1 - ν) / w ^ (2 - 2 * ν))
            = u ^ (1 - ν) * (v ^ (2 * ν - 1) * v ^ (1 - ν)) *
                (w ^ (2 - 2 * ν) / w ^ (2 - 2 * ν)) := by ring
          _ = u ^ (1 - ν) * v ^ ν := by
              rw [div_self hw_ne, mul_one, ← Real.rpow_add hv,
                show 2 * ν - 1 + (1 - ν) = ν by ring]
      set P : ℝ := ∏ j ∈ Finset.Icc 1 N,
        (lpNorm f (ENNReal.ofReal (sababhehNodeX j (1 - 2 * ν) m p⁻¹)⁻¹) μ *
            lpNorm f (ENNReal.ofReal (sababhehNodeY j (1 - 2 * ν) m p⁻¹)⁻¹) μ /
          lpNorm f (ENNReal.ofReal (sababhehNodeZ j (1 - 2 * ν) m p⁻¹)⁻¹) μ ^ 2) ^
          sababhehWeight j (1 - 2 * ν)
      calc (w ^ (2 - 2 * ν) * v ^ (2 * ν - 1) * P) * (u * v / w ^ 2) ^ (1 - ν)
          = (w ^ (2 - 2 * ν) * v ^ (2 * ν - 1) * (u * v / w ^ 2) ^ (1 - ν)) * P := by ring
        _ = u ^ (1 - ν) * v ^ ν * P := by rw [hident]
        _ ≤ lpNorm f (ENNReal.ofReal q) μ * (u * v / w ^ 2) ^ (1 - ν) := hrev

/-- Two-step multiplicative reversed $L^p$ norm interpolation on `p < q ≤ 2 * p * r / (p + r)`. -/
theorem lpNorm_multiplicative_reverse_le_harmonic {p q r : ℝ} (hp : 0 < p) (hpq : p < q)
    (hqr : q < r) (hq_le : q ≤ 2 * p * r / (p + r)) {f : X → E}
    (hfp : MemLp f (ENNReal.ofReal p) μ) (hfr : MemLp f (ENNReal.ofReal r) μ) (N : ℕ) :
    let ν := (q⁻¹ - r⁻¹) / (p⁻¹ - r⁻¹)
    let m := (p + r) / (2 * p * r)
    lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ ^ (2 * ν) *
        lpNorm f (ENNReal.ofReal r) μ ^ (1 - 2 * ν) ≤
      lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ ^ (2 * ν) *
        lpNorm f (ENNReal.ofReal r) μ ^ (1 - 2 * ν) *
        ∏ j ∈ Finset.Icc 1 N,
          (lpNorm f (ENNReal.ofReal (sababhehNodeX j (2 - 2 * ν) r⁻¹ m)⁻¹) μ *
              lpNorm f (ENNReal.ofReal (sababhehNodeY j (2 - 2 * ν) r⁻¹ m)⁻¹) μ /
            lpNorm f (ENNReal.ofReal (sababhehNodeZ j (2 - 2 * ν) r⁻¹ m)⁻¹) μ ^ 2) ^
            sababhehWeight j (1 - 2 * ν) ∧
      lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ ^ (2 * ν) *
        lpNorm f (ENNReal.ofReal r) μ ^ (1 - 2 * ν) *
        ∏ j ∈ Finset.Icc 1 N,
          (lpNorm f (ENNReal.ofReal (sababhehNodeX j (2 - 2 * ν) r⁻¹ m)⁻¹) μ *
              lpNorm f (ENNReal.ofReal (sababhehNodeY j (2 - 2 * ν) r⁻¹ m)⁻¹) μ /
            lpNorm f (ENNReal.ofReal (sababhehNodeZ j (2 - 2 * ν) r⁻¹ m)⁻¹) μ ^ 2) ^
            sababhehWeight j (1 - 2 * ν) ≤
        lpNorm f (ENNReal.ofReal q) μ := by
  intro ν m
  obtain ⟨_, hν1, hq_eq⟩ := interp_param_bounds hp hpq hqr
  have hν_half : 1 / 2 ≤ ν := half_le_nu_of_le_harmonic hp hpq hqr hq_le
  by_cases hf0 : f =ᵐ[μ] 0
  · simp only [lpNorm_eq_zero_of_ae_zero hf0, Real.zero_rpow (by linarith : 2 * ν ≠ 0),
      zero_mul, le_rfl, and_self]
  · have hr : 0 < r := hp.trans (hpq.trans hqr)
    have hrp : r⁻¹ ≤ p⁻¹ := (inv_strictAnti₀ hp (hpq.trans hqr)).le
    have hlc := logConvexOn_lpNorm_inv hp (hpq.trans hqr) hfp hfr
    have hpos : ∀ t ∈ Icc r⁻¹ p⁻¹, 0 < lpNorm f (ENNReal.ofReal t⁻¹) μ := fun t ht ↦
      lpNorm_pos_of_mem_Icc_inv hp (hpq.trans hqr) ht hfp hfr hf0
    obtain ⟨hm_eq, hm_inv⟩ := harmonic_midpoint_inv hp hr
    have hm_val : (r⁻¹ + p⁻¹) / 2 = m := hm_eq
    have hrm : r⁻¹ ≤ m := by rw [← hm_val]; linarith
    have hlc_rm := hlc.subset (Icc_subset_Icc_right (by rw [← hm_val]; linarith)) (convex_Icc r⁻¹ m)
    have hpos_rm : ∀ t ∈ Icc r⁻¹ m, 0 < lpNorm f (ENNReal.ofReal t⁻¹) μ := fun t ht ↦
      hpos t ⟨ht.1, by rw [← hm_val] at ht; linarith [ht.2]⟩
    have hprod_eq : ∏ j ∈ Finset.Icc 1 N,
        (lpNorm f (ENNReal.ofReal (sababhehNodeX j (2 - 2 * ν) r⁻¹ m)⁻¹) μ *
            lpNorm f (ENNReal.ofReal (sababhehNodeY j (2 - 2 * ν) r⁻¹ m)⁻¹) μ /
          lpNorm f (ENNReal.ofReal (sababhehNodeZ j (2 - 2 * ν) r⁻¹ m)⁻¹) μ ^ 2) ^
          sababhehWeight j (1 - 2 * ν) =
        ∏ j ∈ Finset.Icc 1 N,
          (lpNorm f (ENNReal.ofReal (sababhehNodeX j (2 - 2 * ν) r⁻¹ m)⁻¹) μ *
              lpNorm f (ENNReal.ofReal (sababhehNodeY j (2 - 2 * ν) r⁻¹ m)⁻¹) μ /
            lpNorm f (ENNReal.ofReal (sababhehNodeZ j (2 - 2 * ν) r⁻¹ m)⁻¹) μ ^ 2) ^
            sababhehWeight j (2 - 2 * ν) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [sababhehWeight_one_sub_two_mul_eq (Finset.mem_Icc.mp hj).1 ν]
    rw [hprod_eq]
    constructor
    · exact le_mul_of_one_le_right
        (mul_nonneg (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _))
        (one_le_prod_logConvex_ratio hrm hlc_rm hpos_rm N ⟨by linarith, by linarith⟩)
    · have hrev := logConvex_multiplicative_reverse_half_le hrp hlc hpos N ⟨hν_half, hν1.le⟩
      rw [hq_eq, hm_inv, hm_val, inv_inv, inv_inv,
        sababhehWeight_one_of_half_le ⟨hν_half, hν1.le⟩, sub_sub_cancel] at hrev
      set u : ℝ := lpNorm f (ENNReal.ofReal r) μ
      set v : ℝ := lpNorm f (ENNReal.ofReal p) μ
      set w : ℝ := lpNorm f (ENNReal.ofReal (2 * p * r / (p + r))) μ
      have hu : 0 < u := by simpa only [inv_inv] using hpos r⁻¹ ⟨le_rfl, hrp⟩
      have hv : 0 < v := by simpa only [inv_inv] using hpos p⁻¹ ⟨hrp, le_rfl⟩
      have hm_Icc : (r⁻¹ + p⁻¹) / 2 ∈ Icc r⁻¹ p⁻¹ := ⟨by linarith, by linarith⟩
      have hw : 0 < w := by simpa only [hm_inv] using hpos _ hm_Icc
      have hc_pos : 0 < (u * v / w ^ 2) ^ ν :=
        Real.rpow_pos_of_pos (div_pos (mul_pos hu hv) (sq_pos_of_pos hw)) ν
      refine le_of_mul_le_mul_right ?_ hc_pos
      have hident : w ^ (2 * ν) * u ^ (1 - 2 * ν) * (u * v / w ^ 2) ^ ν =
          u ^ (1 - ν) * v ^ ν := by
        have hw_ne : w ^ (2 * ν) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
        rw [Real.div_rpow (mul_nonneg hu.le hv.le) (sq_nonneg w),
          Real.mul_rpow hu.le hv.le, ← Real.rpow_natCast w 2, ← Real.rpow_mul hw.le,
          show ((2 : ℕ) : ℝ) * ν = 2 * ν by push_cast; ring]
        calc w ^ (2 * ν) * u ^ (1 - 2 * ν) * (u ^ ν * v ^ ν / w ^ (2 * ν))
            = (u ^ (1 - 2 * ν) * u ^ ν) * v ^ ν * (w ^ (2 * ν) / w ^ (2 * ν)) := by ring
          _ = u ^ (1 - ν) * v ^ ν := by
              rw [div_self hw_ne, mul_one, ← Real.rpow_add hu,
                show 1 - 2 * ν + ν = 1 - ν by ring]
      set P : ℝ := ∏ j ∈ Finset.Icc 1 N,
        (lpNorm f (ENNReal.ofReal (sababhehNodeX j (2 - 2 * ν) r⁻¹ m)⁻¹) μ *
            lpNorm f (ENNReal.ofReal (sababhehNodeY j (2 - 2 * ν) r⁻¹ m)⁻¹) μ /
          lpNorm f (ENNReal.ofReal (sababhehNodeZ j (2 - 2 * ν) r⁻¹ m)⁻¹) μ ^ 2) ^
          sababhehWeight j (2 - 2 * ν)
      calc (w ^ (2 * ν) * u ^ (1 - 2 * ν) * P) * (u * v / w ^ 2) ^ ν
          = (w ^ (2 * ν) * u ^ (1 - 2 * ν) * (u * v / w ^ 2) ^ ν) * P := by ring
        _ = u ^ (1 - ν) * v ^ ν * P := by rw [hident]
        _ ≤ lpNorm f (ENNReal.ofReal q) μ * (u * v / w ^ 2) ^ ν := hrev

end LpRefinements

open Complex

/-- Identifies `⨆ y : ℝ, ‖φ (x + y * I)‖` with `Complex.HadamardThreeLines.sSupNormIm φ x`. -/
theorem iSup_norm_add_mul_I_eq_sSupNormIm {E : Type*} [NormedAddCommGroup E]
    (φ : ℂ → E) (x : ℝ) :
    (⨆ y : ℝ, ‖φ ((x : ℂ) + (y : ℂ) * I)‖) = HadamardThreeLines.sSupNormIm φ x := by
  rw [iSup, HadamardThreeLines.sSupNormIm]
  congr 1; ext v
  simp only [mem_range, mem_image, Function.comp_apply, mem_preimage, mem_singleton_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨(x : ℂ) + (y : ℂ) * I, by simp, hy⟩,
    fun ⟨z, hz1, hz2⟩ ↦ ⟨z.im, by rw [← hz1, re_add_im]; exact hz2⟩⟩

private lemma sSupNormIm_interp_le {φ : ℂ → ℂ}
    (hd : DiffContOnCl ℂ φ (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ φ) '' HadamardThreeLines.verticalClosedStrip 0 1))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Icc (0 : ℝ) 1) (hx₁₂ : x₁ < x₂)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    HadamardThreeLines.sSupNormIm φ (a • x₁ + b • x₂) ≤
      HadamardThreeLines.sSupNormIm φ x₁ ^ a * HadamardThreeLines.sSupNormIm φ x₂ ^ b := by
  have hsub_open : HadamardThreeLines.verticalStrip x₁ x₂ ⊆
      HadamardThreeLines.verticalStrip 0 1 := preimage_mono (Ioo_subset_Ioo hx₁.1 hx₂.2)
  have hd_sub : DiffContOnCl ℂ φ (HadamardThreeLines.verticalStrip x₁ x₂) :=
    ⟨hd.1.mono hsub_open, hd.2.mono (closure_mono hsub_open)⟩
  have hB_sub : BddAbove ((norm ∘ φ) '' HadamardThreeLines.verticalClosedStrip x₁ x₂) :=
    hB.mono (image_mono (preimage_mono (Icc_subset_Icc hx₁.1 hx₂.2)))
  have ha_edge : ∀ z ∈ re ⁻¹' {x₁}, ‖φ z‖ ≤ HadamardThreeLines.sSupNormIm φ x₁ := fun z hz ↦ by
    have hz_cl : z ∈ HadamardThreeLines.verticalClosedStrip 0 1 := by
      simpa only [HadamardThreeLines.verticalClosedStrip, mem_preimage,
        mem_singleton_iff.mp hz] using hx₁
    simpa only [mem_singleton_iff.mp hz] using HadamardThreeLines.norm_le_sSupNormIm φ z hz_cl hB
  have hb_edge : ∀ z ∈ re ⁻¹' {x₂}, ‖φ z‖ ≤ HadamardThreeLines.sSupNormIm φ x₂ := fun z hz ↦ by
    have hz_cl : z ∈ HadamardThreeLines.verticalClosedStrip 0 1 := by
      simpa only [HadamardThreeLines.verticalClosedStrip, mem_preimage,
        mem_singleton_iff.mp hz] using hx₂
    simpa only [mem_singleton_iff.mp hz] using HadamardThreeLines.norm_le_sSupNormIm φ z hz_cl hB
  set x : ℝ := a • x₁ + b • x₂
  have hx_mem : x ∈ Icc x₁ x₂ :=
    convex_Icc x₁ x₂ ⟨le_rfl, hx₁₂.le⟩ ⟨hx₁₂.le, le_rfl⟩ ha.le hb.le hab
  rw [HadamardThreeLines.sSupNormIm]
  refine csSup_le ⟨‖φ x‖, x, by simp, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz_re : z.re = x := hz
  have hz_cl : z ∈ HadamardThreeLines.verticalClosedStrip x₁ x₂ := by
    simpa only [HadamardThreeLines.verticalClosedStrip, mem_preimage, hz_re] using hx_mem
  have hbound := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    hx₁₂ hz_cl hd_sub hB_sub ha_edge hb_edge
  have hexp_b : (z.re - x₁) / (x₂ - x₁) = b := by
    rw [hz_re]; simp only [x, smul_eq_mul]
    have hnum : a * x₁ + b * x₂ - x₁ = b * (x₂ - x₁) := by linear_combination hab * x₁
    rw [hnum, mul_div_cancel_right₀ b (sub_ne_zero.mpr hx₁₂.ne')]
  rw [hexp_b, show 1 - b = a by linarith] at hbound
  exact hbound

/-- **Hadamard three-lines log-convexity** on `[0, 1]` for a bounded function analytic on the open
unit strip and continuous on its closure. -/
theorem hadamard_three_lines_logConvexOn {φ : ℂ → ℂ}
    (hd : DiffContOnCl ℂ φ (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ φ) '' HadamardThreeLines.verticalClosedStrip 0 1)) :
    LogConvexOn (Icc (0 : ℝ) 1) (fun x : ℝ ↦ ⨆ y : ℝ, ‖φ (x + y * I)‖) := by
  simp_rw [iSup_norm_add_mul_I_eq_sSupNormIm]
  refine logConvexOn_iff_forall_pos.mpr ⟨convex_Icc 0 1,
    fun x _ ↦ HadamardThreeLines.sSupNormIm_nonneg φ x, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact sSupNormIm_interp_le hd hB hx₁ hx₂ hlt ha hb hab
  · rw [show a • x₁ + b • x₁ = (a + b) • x₁ from (add_smul a b x₁).symm, hab, one_smul]
    rcases (HadamardThreeLines.sSupNormIm_nonneg φ x₁).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow ha.ne', zero_mul]
    · rw [← Real.rpow_add hpos, hab, Real.rpow_one]
  · rw [add_comm (a • x₁) (b • x₂), mul_comm]
    exact sSupNormIm_interp_le hd hB hx₂ hx₁ hgt hb ha (add_comm a b ▸ hab)

/-- Counterexample showing that strip boundedness cannot be omitted in the Hadamard three-lines
theorem: `φ(z) = exp (cos (π * (z - 1 / 2)))` is entire and has norm `1` on `Re z = 0` and
`Re z = 1`, while `‖φ(1 / 2)‖ > 1` and `y ↦ ‖φ(1 / 2 + i y)‖` is unbounded above. -/
theorem exists_unbounded_strip_three_lines_counterexample :
    ∃ φ : ℂ → ℂ, Differentiable ℂ φ ∧
      (∀ y : ℝ, ‖φ ((0 : ℝ) + y * I)‖ = 1) ∧
      (∀ y : ℝ, ‖φ ((1 : ℝ) + y * I)‖ = 1) ∧
      1 < ‖φ ((1 / 2 : ℝ) : ℂ)‖ ∧
      ¬ BddAbove ((fun y : ℝ ↦ ‖φ ((1 / 2 : ℝ) + y * I)‖) '' univ) ∧
      (⨆ y : ℝ, (‖φ ((1 / 2 : ℝ) + y * I)‖ₑ : ℝ≥0∞)) = ⊤ := by
  let φ : ℂ → ℂ := fun z ↦ exp (cos ((Real.pi : ℂ) * (z - 1 / 2)))
  have hdiff : Differentiable ℂ φ := by unfold φ; fun_prop
  have hedge0 : ∀ y : ℝ, ‖φ ((0 : ℝ) + y * I)‖ = 1 := fun y ↦ by
    have harg : (Real.pi : ℂ) * (((0 : ℝ) + y * I) - 1 / 2) =
        (-(Real.pi / 2) : ℝ) + ((Real.pi * y : ℝ) : ℂ) * I := by push_cast; ring
    have hcos : cos ((-(Real.pi / 2) : ℝ) + ((Real.pi * y : ℝ) : ℂ) * I) =
        ((Real.sinh (Real.pi * y) : ℝ) : ℂ) * I := by
      rw [cos_add_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh,
        Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]; push_cast; ring
    dsimp only [φ]; rw [harg, hcos, norm_exp_ofReal_mul_I]
  have hedge1 : ∀ y : ℝ, ‖φ ((1 : ℝ) + y * I)‖ = 1 := fun y ↦ by
    have harg : (Real.pi : ℂ) * (((1 : ℝ) + y * I) - 1 / 2) =
        ((Real.pi / 2 : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * I := by push_cast; ring
    have hcos : cos (((Real.pi / 2 : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * I) =
        ((-Real.sinh (Real.pi * y) : ℝ) : ℂ) * I := by
      rw [cos_add_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
    dsimp only [φ]; rw [harg, hcos, norm_exp_ofReal_mul_I]
  have hmid_val : ∀ y : ℝ, ‖φ ((1 / 2 : ℝ) + y * I)‖ = Real.exp (Real.cosh (Real.pi * y)) := by
    intro y
    have harg : (Real.pi : ℂ) * (((1 / 2 : ℝ) + y * I) - 1 / 2) =
        ((Real.pi * y : ℝ) : ℂ) * I := by push_cast; ring
    dsimp only [φ]; rw [harg, cos_mul_I, ← ofReal_cosh, norm_exp_ofReal]
  have hmid_gt : 1 < ‖φ ((1 / 2 : ℝ) : ℂ)‖ := by
    have h0 := hmid_val 0
    simp only [ofReal_zero, zero_mul, add_zero, mul_zero, Real.cosh_zero] at h0
    rw [h0]; exact Real.one_lt_exp_iff.mpr one_pos
  have hunbdd : ¬ BddAbove ((fun y : ℝ ↦ ‖φ ((1 / 2 : ℝ) + y * I)‖) '' univ) := by
    rintro ⟨M, hM⟩
    let y : ℝ := 2 * (max 0 M + 1) / Real.pi
    have hle : ‖φ ((1 / 2 : ℝ) + y * I)‖ ≤ M := hM ⟨y, mem_univ y, rfl⟩
    rw [hmid_val y] at hle
    have hpy : Real.pi * y = 2 * (max 0 M + 1) := mul_div_cancel₀ _ Real.pi_pos.ne'
    have hcosh : max 0 M + 1 ≤ Real.cosh (Real.pi * y) := by
      rw [Real.cosh_eq, hpy]
      have h1 := Real.add_one_le_exp (2 * (max 0 M + 1))
      have h2 := (Real.exp_pos (-(2 * (max 0 M + 1)))).le
      linarith
    have hexp := Real.add_one_le_exp (Real.cosh (Real.pi * y))
    linarith [le_max_right 0 M]
  have htop : (⨆ y : ℝ, (‖φ ((1 / 2 : ℝ) + y * I)‖ₑ : ℝ≥0∞)) = ⊤ := by
    by_contra hne_top
    apply hunbdd
    refine ⟨(⨆ y : ℝ, (‖φ ((1 / 2 : ℝ) + y * I)‖ₑ : ℝ≥0∞)).toReal, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hne_top (le_iSup _ y)
  exact ⟨φ, hdiff, hedge0, hedge1, hmid_gt, hunbdd, htop⟩

private lemma logConvexOn_Icc_le_of_le_half {f : ℝ → ℝ} (hf : LogConvexOn (Icc (0 : ℝ) 1) f)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    f x ≤ f 0 ^ (1 - 2 * x) * f (1 / 2) ^ (2 * x) := by
  have h := hf.apply_one_sub_mul_add_mul_le (x := 0) (y := 1 / 2) (t := 2 * x)
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by linarith [hx.1]) (by linarith [hx.2])
  rwa [show (1 - 2 * x) * 0 + 2 * x * (1 / 2) = x by ring] at h

private lemma logConvexOn_Icc_ge_of_le_half {f : ℝ → ℝ} (hf : LogConvexOn (Icc (0 : ℝ) 1) f)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    f 1 ^ (2 * x - 1) * f (1 / 2) ^ (2 - 2 * x) ≤ f x := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · norm_num
  · rcases (hf.nonneg h1_mem).eq_or_lt with hf1_zero | hf1_pos
    · have hmid := hf.apply_le h0_mem h1_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 by
          simp only [smul_eq_mul]; norm_num,
        ← hf1_zero, Real.zero_rpow (by norm_num), mul_zero] at hmid
      rw [le_antisymm hmid (hf.nonneg hhalf_mem), Real.zero_rpow (by linarith : 2 - 2 * x ≠ 0),
        mul_zero]
      exact hf.nonneg hx_mem
    · have hd_pos : 0 < 2 - 2 * x := by linarith
      have hd_ne : 2 - 2 * x ≠ 0 := hd_pos.ne'
      have hw_sum : 1 / (2 - 2 * x) + (1 - 2 * x) / (2 - 2 * x) = 1 := by
        rw [← add_div, show 1 + (1 - 2 * x) = 2 - 2 * x by ring, div_self hd_ne]
      have hcomb : (1 / (2 - 2 * x)) • x + ((1 - 2 * x) / (2 - 2 * x)) • (1 : ℝ) = 1 / 2 := by
        simp only [smul_eq_mul]
        calc 1 / (2 - 2 * x) * x + (1 - 2 * x) / (2 - 2 * x) * 1
            = (1 - x) / (2 - 2 * x) := by ring
          _ = 1 / 2 := by
              rw [show 2 - 2 * x = 2 * (1 - x) by ring, div_mul_eq_div_div_swap,
                div_self (by linarith), one_div]
      have hmid := hf.apply_le hx_mem h1_mem (by positivity)
        (div_nonneg (by linarith) hd_pos.le) hw_sum
      rw [hcomb] at hmid
      have hrpow := Real.rpow_le_rpow (hf.nonneg hhalf_mem) hmid hd_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg (hf.nonneg hx_mem) _)
          (Real.rpow_nonneg hf1_pos.le _),
        ← Real.rpow_mul (hf.nonneg hx_mem), ← Real.rpow_mul hf1_pos.le,
        one_div_mul_cancel hd_ne, div_mul_cancel₀ _ hd_ne, Real.rpow_one] at hrpow
      calc f 1 ^ (2 * x - 1) * f (1 / 2) ^ (2 - 2 * x)
          ≤ f 1 ^ (2 * x - 1) * (f x * f 1 ^ (1 - 2 * x)) :=
            mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hf1_pos.le _)
        _ = f x * (f 1 ^ (2 * x - 1) * f 1 ^ (1 - 2 * x)) := by ring
        _ = f x := by
            rw [← Real.rpow_add hf1_pos, show 2 * x - 1 + (1 - 2 * x) = 0 by ring,
              Real.rpow_zero, mul_one]

/-- One-term Hadamard three-lines upper refinement on `[0, 1 / 2]`. -/
theorem hadamard_three_lines_le_of_le_half {φ : ℂ → ℂ}
    (hd : DiffContOnCl ℂ φ (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ φ) '' HadamardThreeLines.verticalClosedStrip 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    (⨆ y : ℝ, ‖φ (x + y * I)‖) ≤
      (⨆ y : ℝ, ‖φ ((0 : ℝ) + y * I)‖) ^ (1 - 2 * x) *
        (⨆ y : ℝ, ‖φ ((1 / 2 : ℝ) + y * I)‖) ^ (2 * x) :=
  logConvexOn_Icc_le_of_le_half (hadamard_three_lines_logConvexOn hd hB) hx

/-- One-term Hadamard three-lines lower reversal on `[0, 1 / 2]`. -/
theorem hadamard_three_lines_ge_of_le_half {φ : ℂ → ℂ}
    (hd : DiffContOnCl ℂ φ (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ φ) '' HadamardThreeLines.verticalClosedStrip 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    (⨆ y : ℝ, ‖φ ((1 : ℝ) + y * I)‖) ^ (2 * x - 1) *
        (⨆ y : ℝ, ‖φ ((1 / 2 : ℝ) + y * I)‖) ^ (2 - 2 * x) ≤
      (⨆ y : ℝ, ‖φ (x + y * I)‖) :=
  logConvexOn_Icc_ge_of_le_half (hadamard_three_lines_logConvexOn hd hB) hx

/-- One-term Hadamard three-lines upper refinement on `[1 / 2, 1]`. -/
theorem hadamard_three_lines_le_of_half_le {φ : ℂ → ℂ}
    (hd : DiffContOnCl ℂ φ (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ φ) '' HadamardThreeLines.verticalClosedStrip 0 1))
    {x : ℝ} (hx : x ∈ Icc ((1 : ℝ) / 2) 1) :
    (⨆ y : ℝ, ‖φ (x + y * I)‖) ≤
      (⨆ y : ℝ, ‖φ ((1 : ℝ) + y * I)‖) ^ (2 * x - 1) *
        (⨆ y : ℝ, ‖φ ((1 / 2 : ℝ) + y * I)‖) ^ (2 - 2 * x) := by
  have hflip := (hadamard_three_lines_logConvexOn hd hB).comp_affine_Icc
    (a := 1) (b := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  have h := logConvexOn_Icc_le_of_le_half hflip (x := 1 - x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa only [mul_zero, add_zero, mul_one, sub_zero, sub_sub_cancel,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show 2 * (1 - x) = 2 - 2 * x by ring,
    show 1 - (2 - 2 * x) = 2 * x - 1 by ring] using h

/-- One-term Hadamard three-lines lower reversal on `[1 / 2, 1]`. -/
theorem hadamard_three_lines_ge_of_half_le {φ : ℂ → ℂ}
    (hd : DiffContOnCl ℂ φ (HadamardThreeLines.verticalStrip 0 1))
    (hB : BddAbove ((norm ∘ φ) '' HadamardThreeLines.verticalClosedStrip 0 1))
    {x : ℝ} (hx : x ∈ Icc ((1 : ℝ) / 2) 1) :
    (⨆ y : ℝ, ‖φ ((0 : ℝ) + y * I)‖) ^ (1 - 2 * x) *
        (⨆ y : ℝ, ‖φ ((1 / 2 : ℝ) + y * I)‖) ^ (2 * x) ≤
      (⨆ y : ℝ, ‖φ (x + y * I)‖) := by
  have hflip := (hadamard_three_lines_logConvexOn hd hB).comp_affine_Icc
    (a := 1) (b := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  have h := logConvexOn_Icc_ge_of_le_half hflip (x := 1 - x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa only [mul_zero, add_zero, sub_self, zero_mul, sub_sub_cancel, mul_one,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show 2 * (1 - x) - 1 = 1 - 2 * x by ring,
    show 2 - 2 * (1 - x) = 2 * x by ring] using h

/-! ### Intended-domain non-vacuity witnesses -/

/-- Joint intended-domain non-vacuity witness for the $L^p$ interpolation refinements on
`(ℝ, volume)`: the indicator function of `(0, 1)` belongs to `L¹ ∩ L³`, has positive `L^{3/2}`
norm, and satisfies `lpNorm_multiplicative_refinement` at `p = 1`, `q = 3 / 2`, `r = 3`, `N = 2`. -/
theorem nonvacuity_lpNorm_refinements_volume :
    ∃ f : ℝ → ℝ,
      MemLp f (ENNReal.ofReal 1) volume ∧
      MemLp f (ENNReal.ofReal 3) volume ∧
      0 < lpNorm f (ENNReal.ofReal (3 / 2)) volume ∧
      ∀ N : ℕ,
        let ν := (((3 / 2 : ℝ))⁻¹ - (3 : ℝ)⁻¹) / ((1 : ℝ)⁻¹ - (3 : ℝ)⁻¹)
        lpNorm f (ENNReal.ofReal (3 / 2)) volume *
            ∏ j ∈ Finset.Icc 1 N,
              (lpNorm f (ENNReal.ofReal (sababhehNodeX j ν (3 : ℝ)⁻¹ (1 : ℝ)⁻¹)⁻¹) volume *
                  lpNorm f (ENNReal.ofReal (sababhehNodeY j ν (3 : ℝ)⁻¹ (1 : ℝ)⁻¹)⁻¹) volume /
                lpNorm f (ENNReal.ofReal (sababhehNodeZ j ν (3 : ℝ)⁻¹ (1 : ℝ)⁻¹)⁻¹) volume ^ 2) ^
                sababhehWeight j ν ≤
          lpNorm f (ENNReal.ofReal 1) volume ^ ν *
            lpNorm f (ENNReal.ofReal 3) volume ^ (1 - ν) := by
  have hs : NullMeasurableSet (Ioo (0 : ℝ) 1) volume :=
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1)).nullMeasurableSet
  have hvol : volume (Ioo (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Ioo]
  have hf1 : MemLp (indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal 1) volume :=
    memLp_indicator_const (ENNReal.ofReal 1) hs (1 : ℝ) (Or.inr hvol)
  have hf3 : MemLp (indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal 3) volume :=
    memLp_indicator_const (ENNReal.ofReal 3) hs (1 : ℝ) (Or.inr hvol)
  have hf_ne : ¬ indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) =ᵐ[volume] 0 := by
    intro h0
    have hmeas : volume {x : ℝ | indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) x ≠ 0} = 0 :=
      ae_iff.mp h0
    have hset : {x : ℝ | indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) x ≠ 0} = Ioo (0 : ℝ) 1 := by
      ext x; simp [indicator_apply]
    rw [hset, Real.volume_Ioo] at hmeas
    simp at hmeas
  have hpos :
      0 < lpNorm (indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal (3 / 2)) volume := by
    simpa only [inv_inv] using lpNorm_pos_of_mem_Icc_inv (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 3) (t := (3 / 2 : ℝ)⁻¹) ⟨by norm_num, by norm_num⟩ hf1 hf3 hf_ne
  exact ⟨indicator (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)), hf1, hf3, hpos, fun N ↦
    lpNorm_multiplicative_refinement (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 3) hf1 hf3 N⟩

/-- Joint intended-domain non-vacuity witness for the Hadamard three-lines inequalities on the
unit vertical strip: `φ(z) = exp (2 * z)` is analytic and bounded on `{0 ≤ Re z ≤ 1}` with
strictly positive supremum norms and satisfies both one-term strip refinements. -/
theorem nonvacuity_hadamard_three_lines_exp :
    ∃ φ : ℂ → ℂ,
      DiffContOnCl ℂ φ (HadamardThreeLines.verticalStrip 0 1) ∧
      BddAbove ((norm ∘ φ) '' HadamardThreeLines.verticalClosedStrip 0 1) ∧
      0 < (⨆ y : ℝ, ‖φ ((1 / 4 : ℝ) + y * I)‖) ∧
      (⨆ y : ℝ, ‖φ ((1 / 4 : ℝ) + y * I)‖) ≤
        (⨆ y : ℝ, ‖φ ((0 : ℝ) + y * I)‖) ^ (1 - 2 * ((1 : ℝ) / 4)) *
          (⨆ y : ℝ, ‖φ ((1 / 2 : ℝ) + y * I)‖) ^ (2 * ((1 : ℝ) / 4)) ∧
      (⨆ y : ℝ, ‖φ ((3 / 4 : ℝ) + y * I)‖) ≤
        (⨆ y : ℝ, ‖φ ((1 : ℝ) + y * I)‖) ^ (2 * ((3 : ℝ) / 4) - 1) *
          (⨆ y : ℝ, ‖φ ((1 / 2 : ℝ) + y * I)‖) ^ (2 - 2 * ((3 : ℝ) / 4)) := by
  let φ : ℂ → ℂ := fun z ↦ exp (2 * z)
  have hd : DiffContOnCl ℂ φ (HadamardThreeLines.verticalStrip 0 1) :=
    ((differentiable_id.const_mul (2 : ℂ)).cexp).diffContOnCl
  have hB : BddAbove ((norm ∘ φ) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨Real.exp 2, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖exp (2 * z)‖ ≤ Real.exp 2
    rw [norm_exp]
    have hre : (2 * z).re = 2 * z.re := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr (by linarith [hz.2])
  have hpos : 0 < ⨆ y : ℝ, ‖φ ((1 / 4 : ℝ) + y * I)‖ := by
    have hbdd_line : BddAbove (range fun y : ℝ ↦ ‖φ ((1 / 4 : ℝ) + y * I)‖) := by
      refine ⟨Real.exp 2, ?_⟩
      rintro _ ⟨y, rfl⟩
      change ‖exp (2 * ((1 / 4 : ℝ) + y * I))‖ ≤ Real.exp 2
      rw [norm_exp]
      have hre : (2 * (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re = 1 / 2 := by simp; norm_num
      rw [hre]
      exact Real.exp_le_exp.mpr (by norm_num)
    have h0 : 0 < ‖φ ((1 / 4 : ℝ) + (0 : ℝ) * I)‖ := by
      change 0 < ‖exp (2 * ((1 / 4 : ℝ) + (0 : ℝ) * I))‖
      rw [norm_exp]
      exact Real.exp_pos _
    exact lt_of_lt_of_le h0 (le_ciSup hbdd_line 0)
  exact ⟨φ, hd, hB, hpos,
    hadamard_three_lines_le_of_le_half hd hB ⟨by norm_num, by norm_num⟩,
    hadamard_three_lines_le_of_half_le hd hB ⟨by norm_num, by norm_num⟩⟩

end Papers.arxiv_1606_06845
