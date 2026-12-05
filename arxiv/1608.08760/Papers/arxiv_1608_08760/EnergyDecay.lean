module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mounir Balti and Ramzi May, "Asymptotic for a semilinear hyperbolic equation with asymptotically
vanishing damping term, convex potential, and integrable source", arXiv:1608.08760v2,
https://arxiv.org/abs/1608.08760. Original paper copyright (c) 2016 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1608_08760.EnergyBounds
public import Papers.arxiv_1608_08760.EnergyDecayZero

import PaperLib.Analysis.ODE.LebesgueGronwall
import PaperLib.Analysis.ODE.QuasiFejer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Energy Decay and Dissipation (`arXiv:1608.08760v2`, Proposition 2.1)

Formalization of Proposition 2.1 (`\label{pr1}`) from Balti and May (`arXiv:1608.08760v2`, §2,
lines 265–481): for any `ν ∈ [0, 1 + α)`, if `(1 + t)^{\nu / 2} g ∈ L¹([0, ∞); H)` and either
`u ∈ L^\infty([0, ∞); H)` or `(1 + t)^{\nu + α} |g|^2 ∈ L¹([0, ∞))`, then
`\int_0^\infty (1 + t)^{\nu - α} |u'(t)|^2 dt < \infty` and `\mathcal{E}(t) = o(t^{-\nu})` as
`t → ∞`.

## Main declarations

- `energy_decay_and_dissipation`: full Proposition 2.1 (`\label{pr1}`) for `ν ∈ [0, 1 + α)`.

## Source correspondence

- `main.tex` (§2, Proposition 2.1 `\label{pr1}`, lines 265–481):
  - `energy_decay_and_dissipation` (`0 ≤ ν < 1 + α`, combining `energy_decay_and_dissipation_zero`
    and `0 < ν < 1 + α`).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped InnerProductSpace

namespace Papers.arxiv_1608_08760

section Helpers

private lemma ae_restrict_Ioi_of_uIoc {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), P t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ᵐ t, t ∈ uIoc a b → P t := by
  rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
  exact ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ lt_of_le_of_lt ha ht.1) h

private lemma intervalIntegral_mono_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hae : ∀ᵐ s ∂volume.restrict (Ioc a b), f s ≤ g s) :
    ∫ s in a..b, f s ≤ ∫ s in a..b, g s := by
  refine intervalIntegral.integral_mono_ae_restrict hab hf hg ?_
  rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma intervalIntegrable_continuousOn_mul_integrableOn {f g : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : IntegrableOn g (Ici 0)) :
    IntervalIntegrable (fun s ↦ f s * g s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hsub : Ioc a b ⊆ Ici 0 := Ioc_subset_Icc_self.trans fun _ hs ↦ ha.trans hs.1
  refine Integrable.mono' ((hg.mono_set hsub).norm.const_mul (max M 0)) ?_ ?_
  · exact ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
      (hg.mono_set hsub).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hM s (Ioc_subset_Icc_self hs)).trans (le_max_left M 0)) (norm_nonneg (g s))

private lemma continuousOn_one_add_rpow (r : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun t : ℝ ↦ (1 + t) ^ r) (Ici a) :=
  ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn fun t ht ↦
    Or.inl (by dsimp; linarith [ha, mem_Ici.mp ht])

private lemma nonneg_of_ae_nonneg_continuousOn {f : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b) (hf : ContinuousOn f (Icc a b))
    (hae : ∀ᵐ r ∂volume.restrict (Ioo a b), 0 ≤ f r) : 0 ≤ f t := by
  by_contra hlt
  push Not at hlt
  have hnh := (hf.continuousWithinAt ht).preimage_mem_nhdsWithin (Iio_mem_nhds hlt)
  obtain ⟨δ, _, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hnh
  let a' : ℝ := max a (t - δ / 2)
  let b' : ℝ := min b (t + δ / 2)
  have ha'b' : a' < b' := by
    simp only [a', b', lt_min_iff, max_lt_iff]
    refine ⟨⟨hab, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  have hsub_Ioo : Ioo a' b' ⊆ Ioo a b :=
    Ioo_subset_Ioo (le_max_left a _) (min_le_left b _)
  have hsub_ball : Ioo a' b' ⊆ ball t δ ∩ Icc a b := fun r hr ↦ by
    refine ⟨?_, (le_max_left a _).trans hr.1.le, hr.2.le.trans (min_le_left b _)⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    have h1 : t - δ / 2 < r := (le_max_right a _).trans_lt hr.1
    have h2 : r < t + δ / 2 := hr.2.trans_le (min_le_right b _)
    constructor <;> linarith
  have hmeas_pos : 0 < (volume.restrict (Ioo a b)) (Ioo a' b') := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_Ioo, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha'b')
  have hex_pt : ∃ r ∈ Ioo a' b', 0 ≤ f r := by
    by_contra hnone
    push Not at hnone
    have hnull : volume.restrict (Ioo a b) (Ioo a' b') = 0 := by
      refine measure_mono_null (fun r hr ↦ ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq, not_le]
      exact hnone r hr
    exact hmeas_pos.ne' hnull
  obtain ⟨r, hr, _⟩ := hex_pt
  linarith [show f r < 0 from hδ (hsub_ball hr)]

private lemma complete_square_neg_add_le {a b x : ℝ} (ha : 0 < a) :
    -a * x ^ 2 + b * x ≤ b ^ 2 / (4 * a) := by
  have hsq : 0 ≤ (Real.sqrt a * x - b / (2 * Real.sqrt a)) ^ 2 := sq_nonneg _
  have hne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hid : (Real.sqrt a * x - b / (2 * Real.sqrt a)) ^ 2 =
      a * x ^ 2 - b * x + b ^ 2 / (4 * a) := by
    field_simp [hne, ha.ne']
    rw [Real.sq_sqrt ha.le]
    ring
  linarith

private lemma not_integrableOn_inv_one_add (T : ℝ) (hT : 0 ≤ T) :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 + t)⁻¹) (Ici T) := by
  intro hint
  have hlim : Tendsto (fun R : ℝ ↦ ∫ t in T..R, (1 + t)⁻¹) atTop
      (𝓝 (∫ t in Ioi T, (1 + t)⁻¹)) :=
    intervalIntegral_tendsto_integral_Ioi T (hint.mono_set Ioi_subset_Ici_self) tendsto_id
  have hlog : ∀ R ≥ T, ∫ t in T..R, (1 + t)⁻¹ = Real.log (1 + R) - Real.log (1 + T) := by
    intro R hTR
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Real.log (1 + t))
      (fun s hs ↦ ?_) ?_
    · rw [uIcc_of_le hTR] at hs
      have hpos : 0 < 1 + s := by linarith [hT, hs.1]
      simpa only [one_mul, div_eq_inv_mul, mul_one] using
        ((hasDerivAt_id' s).const_add 1).log hpos.ne'
    · refine ContinuousOn.intervalIntegrable_of_Icc hTR ?_
      exact ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
        fun s hs ↦ by linarith [hT, hs.1]
  have hlog_top : Tendsto (fun R : ℝ ↦ Real.log (1 + R) - Real.log (1 + T)) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)).atTop_add
      tendsto_const_nhds
  have hlim' : Tendsto (fun R : ℝ ↦ Real.log (1 + R) - Real.log (1 + T)) atTop
      (𝓝 (∫ t in Ioi T, (1 + t)⁻¹)) :=
    hlim.congr' (by filter_upwards [eventually_ge_atTop T] with R hR; exact hlog R hR)
  exact not_tendsto_atTop_of_tendsto_nhds hlim' hlog_top

private lemma tendsto_rpow_sub_one_mul_zero {c r : ℝ} (hr : r < 0) :
    Tendsto (fun t : ℝ ↦ c * (1 + t) ^ r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 + t) ^ r) atTop (𝓝 0) := by
    have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa only [Function.comp_def, id_eq, neg_neg] using hcomp
  simpa only [mul_zero] using h1.const_mul c

end Helpers

/-! ### 1. Positive Case `0 < ν < 1 + α` and Proposition 2.1 (`\label{pr1}`) -/

section PositiveCase

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma exists_thresholds_pos {γ γ' : ℝ → ℝ} {K t0 α ν : ℝ}
    (hγ : IsDamping γ γ' K t0 α) (hν_pos : 0 < ν) (hν_lt : ν < 1 + α) :
    let μ : ℝ := ν * K * (1 + α - ν) / 2
    0 < μ ∧ ∃ t1 t2 t3 t4 : ℝ,
      t0 ≤ t1 ∧ t1 ≤ t2 ∧ t2 ≤ t3 ∧ t3 ≤ t4 ∧
      (∀ t ≥ t1, (3 / 2 : ℝ) * (ν * (1 + t) ^ (ν - 1)) ≤ (1 / 2 : ℝ) * (1 + t) ^ ν * γ t) ∧
      (∀ t ≥ t2, K / 2 ≤ K - (ν - 1) * (1 + t) ^ (α - 1)) ∧
      (∀ t ≥ t3, (2 * ν / K) * (1 + t) ^ (α - 1) ≤ 1 / 4) ∧
      (∀ t ≥ t4, -(ν * (ν - 1) * (ν - 2) * (1 + t) ^ (ν - 3)) -
        ν * K * (1 + α - ν) * (1 + t) ^ (ν - 2 - α) ≤ -μ * (1 + t) ^ (ν - 2 - α)) := by
  let μ : ℝ := ν * K * (1 + α - ν) / 2
  have hμ_pos : 0 < μ := by
    have h1 : 0 < 1 + α - ν := sub_pos.mpr hν_lt
    have hK := hγ.K_pos
    positivity
  have hα_sub_1 : α - 1 < 0 := by linarith [hγ.alpha_lt_one]
  have ht1_ex : ∃ t1 ≥ t0, ∀ t ≥ t1,
      (3 / 2 : ℝ) * (ν * (1 + t) ^ (ν - 1)) ≤ (1 / 2 : ℝ) * (1 + t) ^ ν * γ t := by
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((tendsto_rpow_sub_one_mul_zero (c := (3 / 2 : ℝ) * ν) hα_sub_1).eventually
        (gt_mem_nhds (by have hK := hγ.K_pos; positivity : (0 : ℝ) < K / 2)))
    refine ⟨max t0 T, le_max_left _ _, fun t ht ↦ ?_⟩
    have h1t : 0 < 1 + t := by linarith [hγ.t0_nonneg, le_max_left t0 T]
    have hmul := mul_le_mul_of_nonneg_right (hT t ((le_max_right t0 T).trans ht)).le
      (Real.rpow_nonneg h1t.le (ν - α))
    have hpow1 : (1 + t) ^ (α - 1) * (1 + t) ^ (ν - α) = (1 + t) ^ (ν - 1) := by
      rw [← Real.rpow_add h1t]; congr 1; ring
    have hpow2 : (1 + t) ^ ν * (1 + t) ^ (-α) = (1 + t) ^ (ν - α) := by
      rw [← Real.rpow_add h1t, sub_eq_add_neg]
    have hγ_lb : K * (1 + t) ^ (-α) ≤ γ t := by
      simpa only [Real.rpow_neg h1t.le, div_eq_mul_inv] using
        hγ.lower_bound ((le_max_left t0 T).trans ht)
    have hγ_mul : (1 / 2 : ℝ) * (K * (1 + t) ^ (ν - α)) ≤ (1 / 2 : ℝ) * (1 + t) ^ ν * γ t := by
      have hfac := mul_le_mul_of_nonneg_left hγ_lb
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg h1t.le ν))
      calc (1 / 2 : ℝ) * (K * (1 + t) ^ (ν - α))
          = (1 / 2 : ℝ) * (1 + t) ^ ν * (K * (1 + t) ^ (-α)) := by rw [← hpow2]; ring
        _ ≤ (1 / 2 : ℝ) * (1 + t) ^ ν * γ t := hfac
    calc (3 / 2 : ℝ) * (ν * (1 + t) ^ (ν - 1))
        = ((3 / 2 : ℝ) * ν * (1 + t) ^ (α - 1)) * (1 + t) ^ (ν - α) := by rw [← hpow1]; ring
      _ ≤ (K / 2) * (1 + t) ^ (ν - α) := hmul
      _ = (1 / 2 : ℝ) * (K * (1 + t) ^ (ν - α)) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 + t) ^ ν * γ t := hγ_mul
  obtain ⟨t1, ht1_t0, ht1⟩ := ht1_ex
  have ht1_nn : 0 ≤ t1 := hγ.t0_nonneg.trans ht1_t0
  have ht2_ex : ∃ t2 ≥ t1, ∀ t ≥ t2, K / 2 ≤ K - (ν - 1) * (1 + t) ^ (α - 1) := by
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((tendsto_rpow_sub_one_mul_zero (c := |ν - 1|) hα_sub_1).eventually
        (gt_mem_nhds (by have hK := hγ.K_pos; positivity : (0 : ℝ) < K / 2)))
    refine ⟨max t1 T, le_max_left _ _, fun t ht ↦ ?_⟩
    have h1 : (ν - 1) * (1 + t) ^ (α - 1) ≤ |ν - 1| * (1 + t) ^ (α - 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.rpow_nonneg (by linarith [ht1_nn, le_max_left t1 T]) _)
    linarith [(hT t ((le_max_right t1 T).trans ht)).le]
  obtain ⟨t2, ht2_t1, ht2⟩ := ht2_ex
  have ht3_ex : ∃ t3 ≥ t2, ∀ t ≥ t3, (2 * ν / K) * (1 + t) ^ (α - 1) ≤ 1 / 4 := by
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((tendsto_rpow_sub_one_mul_zero (c := 2 * ν / K) hα_sub_1).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    exact ⟨max t2 T, le_max_left _ _, fun t ht ↦ (hT t ((le_max_right t2 T).trans ht)).le⟩
  obtain ⟨t3, ht3_t2, ht3⟩ := ht3_ex
  have ht3_nn : 0 ≤ t3 := ht1_nn.trans (ht2_t1.trans ht3_t2)
  have ht4_ex : ∃ t4 ≥ t3, ∀ t ≥ t4,
      -(ν * (ν - 1) * (ν - 2) * (1 + t) ^ (ν - 3)) -
        ν * K * (1 + α - ν) * (1 + t) ^ (ν - 2 - α) ≤ -μ * (1 + t) ^ (ν - 2 - α) := by
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((tendsto_rpow_sub_one_mul_zero (c := |ν * (ν - 1) * (ν - 2)|) hα_sub_1).eventually
        (gt_mem_nhds hμ_pos))
    refine ⟨max t3 T, le_max_left _ _, fun t ht ↦ ?_⟩
    have h1t : 0 < 1 + t := by linarith [ht3_nn, le_max_left t3 T]
    have hpow_eq : (1 + t) ^ (α - 1) * (1 + t) ^ (ν - 2 - α) = (1 + t) ^ (ν - 3) := by
      rw [← Real.rpow_add h1t]; congr 1; ring
    have h1 : -(ν * (ν - 1) * (ν - 2)) * (1 + t) ^ (ν - 3) ≤
        |ν * (ν - 1) * (ν - 2)| * (1 + t) ^ (ν - 3) :=
      mul_le_mul_of_nonneg_right (neg_le_abs _) (Real.rpow_nonneg h1t.le _)
    have h2 : |ν * (ν - 1) * (ν - 2)| * (1 + t) ^ (ν - 3) ≤ μ * (1 + t) ^ (ν - 2 - α) := by
      rw [← hpow_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hT t ((le_max_right t3 T).trans ht)).le
        (Real.rpow_nonneg h1t.le _)
    dsimp only [μ] at *; linarith
  obtain ⟨t4, ht4_t3, ht4⟩ := ht4_ex
  exact ⟨hμ_pos, t1, t2, t3, t4, ht1_t0, ht2_t1, ht3_t2, ht4_t3, ht1, ht2, ht3, ht4⟩

private lemma at_le_quarter_lamE {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ}
    {K t0 α ν t2 t3 : ℝ} {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ}
    {u : ℝ → V} (hγ : IsDamping γ γ' K t0 α)
    (hne : (argMinSet (potential A F)).Nonempty)
    (hν_pos : 0 < ν) {u_bar : V}
    (ht0_2 : t0 ≤ t2) (ht2_3 : t2 ≤ t3)
    (ht2 : ∀ t ≥ t2, K / 2 ≤ K - (ν - 1) * (1 + t) ^ (α - 1))
    (ht3 : ∀ t ≥ t3, (2 * ν / K) * (1 + t) ^ (α - 1) ≤ 1 / 4) :
    let lam' : ℝ → ℝ := fun t ↦ ν * (1 + t) ^ (ν - 1)
    let lam'' : ℝ → ℝ := fun t ↦ ν * (ν - 1) * (1 + t) ^ (ν - 2)
    let p : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2
    let p' : ℝ → ℝ := fun t ↦ ⟪solVelH ι u t, ι (u t - u_bar)⟫_ℝ
    ∀ t ≥ t3, -(lam' t * p' t) + lam'' t * p t - lam' t * γ t * p t ≤
      (1 / 4 : ℝ) * (1 + t) ^ ν * energyFn ι A F u t := by
  intro lam' lam'' p p' t ht
  have ht2_nn : 0 ≤ t2 := hγ.t0_nonneg.trans ht0_2
  have ht3_nn : 0 ≤ t3 := ht2_nn.trans ht2_3
  have ht_nn : 0 ≤ t := ht3_nn.trans ht
  have ht_t2 : t2 ≤ t := ht2_3.trans ht
  have ht_t0 : t0 ≤ t := ht0_2.trans ht_t2
  have h1t : 0 < 1 + t := by linarith
  have hp_sqrt : Real.sqrt (2 * p t) = ‖ι (u t - u_bar)‖ := by
    dsimp only [p]
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
      Real.sqrt_sq (norm_nonneg _)]
  have hvel_le : ‖solVelH ι u t‖ ≤ Real.sqrt (2 * energyFn ι A F u t) :=
    norm_solVelH_le_sqrt_two_energyFn hne u t
  have hp'_bound : -(lam' t * p' t) ≤
      2 * lam' t * Real.sqrt (energyFn ι A F u t) * Real.sqrt (p t) := by
    have hlam'_nn : 0 ≤ lam' t := mul_nonneg hν_pos.le (Real.rpow_nonneg h1t.le _)
    have hcs : -p' t ≤ ‖solVelH ι u t‖ * ‖ι (u t - u_bar)‖ := by
      dsimp only [p']; exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hsqrt_p : ‖ι (u t - u_bar)‖ = Real.sqrt 2 * Real.sqrt (p t) := by
      rw [← hp_sqrt, Real.sqrt_mul (by norm_num)]
    have hsqrt_E : Real.sqrt (2 * energyFn ι A F u t) =
        Real.sqrt 2 * Real.sqrt (energyFn ι A F u t) := Real.sqrt_mul (by norm_num) _
    have h2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hstep : -p' t ≤ 2 * Real.sqrt (energyFn ι A F u t) * Real.sqrt (p t) := by
      calc -p' t ≤ ‖solVelH ι u t‖ * ‖ι (u t - u_bar)‖ := hcs
        _ ≤ Real.sqrt (2 * energyFn ι A F u t) * ‖ι (u t - u_bar)‖ :=
            mul_le_mul_of_nonneg_right hvel_le (norm_nonneg _)
        _ = (Real.sqrt 2 * Real.sqrt (energyFn ι A F u t)) * (Real.sqrt 2 * Real.sqrt (p t)) := by
            rw [hsqrt_E, hsqrt_p]
        _ = 2 * Real.sqrt (energyFn ι A F u t) * Real.sqrt (p t) := by
            calc (Real.sqrt 2 * Real.sqrt (energyFn ι A F u t)) * (Real.sqrt 2 * Real.sqrt (p t))
                = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (energyFn ι A F u t) *
                    Real.sqrt (p t) := by ring
              _ = 2 * Real.sqrt (energyFn ι A F u t) * Real.sqrt (p t) := by rw [h2_sq]
    calc -(lam' t * p' t) = lam' t * (-p' t) := by ring
      _ ≤ lam' t * (2 * Real.sqrt (energyFn ι A F u t) * Real.sqrt (p t)) :=
          mul_le_mul_of_nonneg_left hstep hlam'_nn
      _ = 2 * lam' t * Real.sqrt (energyFn ι A F u t) * Real.sqrt (p t) := by ring
  have h_p_coef : lam'' t * p t - lam' t * γ t * p t ≤
      -(ν * K / 2 * (1 + t) ^ (ν - α - 1)) * p t := by
    have hp_nn : 0 ≤ p t := mul_nonneg (by positivity) (sq_nonneg _)
    have hγ_lb : K * (1 + t) ^ (-α) ≤ γ t := by
      simpa only [Real.rpow_neg h1t.le, div_eq_mul_inv] using hγ.lower_bound ht_t0
    have hpow_1 : (1 + t) ^ (ν - 2) = (1 + t) ^ (α - 1) * (1 + t) ^ (ν - α - 1) := by
      rw [← Real.rpow_add h1t]; congr 1; ring
    have hpow_2 : (1 + t) ^ (ν - 1) * (1 + t) ^ (-α) = (1 + t) ^ (ν - α - 1) := by
      rw [← Real.rpow_add h1t]; congr 1; ring
    have h_ineq : lam'' t - lam' t * γ t ≤ -(ν * K / 2 * (1 + t) ^ (ν - α - 1)) := by
      have hht2 := ht2 t ht_t2
      have h1 : lam'' t - lam' t * γ t ≤
          ν * (ν - 1) * (1 + t) ^ (ν - 2) - ν * (1 + t) ^ (ν - 1) * (K * (1 + t) ^ (-α)) := by
        have hpos_l : 0 ≤ ν * (1 + t) ^ (ν - 1) := mul_nonneg hν_pos.le (Real.rpow_nonneg h1t.le _)
        dsimp only [lam'', lam']
        nlinarith [mul_le_mul_of_nonneg_left hγ_lb hpos_l]
      have h2 : ν * (ν - 1) * (1 + t) ^ (ν - 2) - ν * (1 + t) ^ (ν - 1) * (K * (1 + t) ^ (-α)) =
          -(ν * (K - (ν - 1) * (1 + t) ^ (α - 1)) * (1 + t) ^ (ν - α - 1)) := by
        rw [hpow_1, ← hpow_2]; ring
      have h3 : ν * (K / 2) * (1 + t) ^ (ν - α - 1) ≤
          ν * (K - (ν - 1) * (1 + t) ^ (α - 1)) * (1 + t) ^ (ν - α - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hht2 hν_pos.le)
          (Real.rpow_nonneg h1t.le _)
      linarith
    calc lam'' t * p t - lam' t * γ t * p t = (lam'' t - lam' t * γ t) * p t := by ring
      _ ≤ -(ν * K / 2 * (1 + t) ^ (ν - α - 1)) * p t := mul_le_mul_of_nonneg_right h_ineq hp_nn
  have h_quad := complete_square_neg_add_le
    (a := ν * K / 2 * (1 + t) ^ (ν - α - 1))
    (b := 2 * lam' t * Real.sqrt (energyFn ι A F u t))
    (x := Real.sqrt (p t))
    (by have hK := hγ.K_pos; positivity)
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (sq_nonneg _))] at h_quad
  have h_rhs_eq : (2 * lam' t * Real.sqrt (energyFn ι A F u t)) ^ 2 /
      (4 * (ν * K / 2 * (1 + t) ^ (ν - α - 1))) =
      (2 * ν / K) * (1 + t) ^ (α - 1) * (1 + t) ^ ν * energyFn ι A F u t := by
    have hE_sq : Real.sqrt (energyFn ι A F u t) ^ 2 = energyFn ι A F u t :=
      Real.sq_sqrt (energyFn_nonneg hne u t)
    have hpow_3 : ((1 + t) ^ (ν - 1)) ^ 2 =
        (1 + t) ^ (ν - α - 1) * (1 + t) ^ (α - 1) * (1 + t) ^ ν := by
      rw [← Real.rpow_natCast ((1 + t) ^ (ν - 1)) 2, ← Real.rpow_mul h1t.le,
        ← Real.rpow_add h1t, ← Real.rpow_add h1t]
      congr 1; ring
    have hne_den : (1 + t) ^ (ν - α - 1) ≠ 0 := (Real.rpow_pos_of_pos h1t _).ne'
    dsimp only [lam']
    rw [mul_pow, mul_pow, mul_pow, hE_sq, hpow_3]
    field_simp [hne_den, hγ.K_pos.ne', hν_pos.ne']; ring
  have h_final : (2 * ν / K) * (1 + t) ^ (α - 1) * (1 + t) ^ ν * energyFn ι A F u t ≤
      (1 / 4 : ℝ) * (1 + t) ^ ν * energyFn ι A F u t := by
    have hnn : 0 ≤ (1 + t) ^ ν * energyFn ι A F u t :=
      mul_nonneg (Real.rpow_nonneg h1t.le _) (energyFn_nonneg hne u t)
    calc (2 * ν / K) * (1 + t) ^ (α - 1) * (1 + t) ^ ν * energyFn ι A F u t
        = ((2 * ν / K) * (1 + t) ^ (α - 1)) * ((1 + t) ^ ν * energyFn ι A F u t) := by ring
      _ ≤ (1 / 4 : ℝ) * ((1 + t) ^ ν * energyFn ι A F u t) :=
          mul_le_mul_of_nonneg_right (ht3 t ht) hnn
      _ = (1 / 4 : ℝ) * (1 + t) ^ ν * energyFn ι A F u t := by ring
  dsimp only [p] at hp'_bound h_p_coef ⊢
  linarith [hp'_bound, h_p_coef, h_quad, h_rhs_eq, h_final]

private lemma bt_bddAbove {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ}
    {K t0 α ν t1 t4 μ : ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hsol : IsEnergySolutionClass ι u u' u'')
    (hν_pos : 0 < ν) (hν_lt : ν < 1 + α) (hμ_pos : 0 < μ)
    (ht0_1 : t0 ≤ t1) (ht1_4 : t1 ≤ t4)
    (hg_l1_0 : IntegrableOn g (Ici 0))
    (hg_norm_w : IntegrableOn (fun t ↦ (1 + t) ^ (ν / 2) * ‖g t‖) (Ici 0))
    (hH_or_L2 : (∃ M : ℝ, ∀ t ≥ 0, ‖ι (u t)‖ ≤ M) ∨
      IntegrableOn (fun t ↦ (1 + t) ^ (ν + α) * ‖g t‖ ^ 2) (Ici 0))
    (u_bar : V)
    (ht4 : ∀ t ≥ t4, -(ν * (ν - 1) * (ν - 2) * (1 + t) ^ (ν - 3)) -
      ν * K * (1 + α - ν) * (1 + t) ^ (ν - 2 - α) ≤ -μ * (1 + t) ^ (ν - 2 - α)) :
    let lam' : ℝ → ℝ := fun t ↦ ν * (1 + t) ^ (ν - 1)
    let lam'' : ℝ → ℝ := fun t ↦ ν * (ν - 1) * (1 + t) ^ (ν - 2)
    let lam''' : ℝ → ℝ := fun t ↦ ν * (ν - 1) * (ν - 2) * (1 + t) ^ (ν - 3)
    let p : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2
    ∃ MB : ℝ, ∀ t ≥ t4,
      ∫ s in t1..t, (-lam''' s + (lam'' s * γ s + lam' s * γ' s)) * p s +
        lam' s * (‖g s‖ * Real.sqrt (2 * p s)) ≤ MB := by
  intro lam' lam'' lam''' p
  have := hsol.completeSpace_V
  have := hsol.completeSpace_H
  have ht1_nn : 0 ≤ t1 := hγ.t0_nonneg.trans ht0_1
  have ht4_t0 : t0 ≤ t4 := ht0_1.trans ht1_4
  have ht4_nn : 0 ≤ t4 := ht1_nn.trans ht1_4
  have hp_w11 := hsol.isLocallyW11On_half_norm_sub_sq u_bar
  have hlam'_w11 : IsLocallyW11On lam' lam'' := by
    simpa only [show (ν - 1 - 1 : ℝ) = ν - 2 by ring] using
      isLocallyW11On_const_mul_one_add_rpow ν (ν - 1)
  have hlam'γ_w11 : IsLocallyW11On (fun t ↦ lam' t * γ t) (fun t ↦ lam'' t * γ t + lam' t * γ' t) :=
    hlam'_w11.mul_real hγ.w11
  have hB_int : ∀ a b, t1 ≤ a → a ≤ b → IntervalIntegrable (fun s ↦
      (-lam''' s + (lam'' s * γ s + lam' s * γ' s)) * p s +
        lam' s * (‖g s‖ * Real.sqrt (2 * p s))) volume a b := by
    intro a b ha hab
    have ha_nn : 0 ≤ a := ht1_nn.trans ha
    have hp_sub : ContinuousOn p (Icc a b) :=
      hp_w11.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha_nn))
    have hA1 : IntervalIntegrable (fun s ↦ -lam''' s * p s) volume a b := by
      have hc : ContinuousOn (fun s ↦ -lam''' s * p s) (Icc a b) :=
        ((((continuousOn_one_add_rpow (ν - 3) ha_nn).mono Icc_subset_Ici_self).const_mul
          (-(ν * (ν - 1) * (ν - 2)))).mul hp_sub).congr fun s _ ↦ by
            dsimp only [lam''', Pi.mul_apply]; ring
      exact hc.intervalIntegrable_of_Icc hab
    have hA2 : IntervalIntegrable (fun s ↦ (lam'' s * γ s + lam' s * γ' s) * p s) volume a b :=
      (hlam'γ_w11.intervalIntegrable ha_nn (ha_nn.trans hab)).mul_continuousOn
        (uIcc_of_le hab ▸ hp_sub)
    have h2 : IntervalIntegrable (fun s ↦ lam' s * (‖g s‖ * Real.sqrt (2 * p s))) volume a b := by
      have hcont_fac : ContinuousOn (fun s ↦ lam' s * Real.sqrt (2 * p s)) (Icc a b) :=
        ((((continuousOn_one_add_rpow (ν - 1) ha_nn).mono Icc_subset_Ici_self).const_mul ν).mul
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hp_sub)))
      exact (intervalIntegrable_continuousOn_mul_integrableOn ha_nn hab hcont_fac
        hg_l1_0.norm).congr fun _ _ ↦ by ring
    exact ((hA1.add hA2).congr fun _ _ ↦ by ring).add h2
  have hae_B_neg : ∀ t ≥ t4, ∀ᵐ s ∂volume.restrict (Ioc t4 t),
      (-lam''' s + (lam'' s * γ s + lam' s * γ' s)) * p s ≤ -μ * (1 + s) ^ (ν - 2 - α) * p s := by
    intro t _
    have hae_γ := ae_restrict_of_ae_restrict_of_subset
      (show Ioc t4 t ⊆ Ioi t0 from fun _ h ↦ lt_of_le_of_lt ht4_t0 h.1) hγ.ae_deriv_formula
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_γ] with s hs hγs
    have hs_t4 : t4 ≤ s := hs.1.le
    have h1s : 0 < 1 + s := by linarith [ht4_nn, hs_t4]
    have hp_nn : 0 ≤ p s := mul_nonneg (by positivity) (sq_nonneg _)
    have hγ'_le : lam' s * γ' s ≤ -α * ν * (1 + s) ^ (ν - 2) * γ s := by
      have hγ'_bd : (1 + s) ^ α * γ' s ≤ -α * (1 + s) ^ (α - 1) * γ s := by linarith
      have hmul := mul_le_mul_of_nonneg_left hγ'_bd
        (mul_nonneg hν_pos.le (Real.rpow_nonneg h1s.le (ν - 1 - α)))
      have h1 : ν * (1 + s) ^ (ν - 1 - α) * ((1 + s) ^ α * γ' s) = lam' s * γ' s := by
        calc ν * (1 + s) ^ (ν - 1 - α) * ((1 + s) ^ α * γ' s)
            = ν * ((1 + s) ^ (ν - 1 - α) * (1 + s) ^ α) * γ' s := by ring
          _ = lam' s * γ' s := by
              dsimp only [lam']
              rw [← Real.rpow_add h1s, sub_add_cancel]
      have h2 : ν * (1 + s) ^ (ν - 1 - α) * (-α * (1 + s) ^ (α - 1) * γ s) =
          -α * ν * (1 + s) ^ (ν - 2) * γ s := by
        calc ν * (1 + s) ^ (ν - 1 - α) * (-α * (1 + s) ^ (α - 1) * γ s)
            = -α * ν * ((1 + s) ^ (ν - 1 - α) * (1 + s) ^ (α - 1)) * γ s := by ring
          _ = -α * ν * (1 + s) ^ (ν - 2) * γ s := by
              rw [← Real.rpow_add h1s]; congr 3; ring
      linarith
    have h_term : lam'' s * γ s + lam' s * γ' s ≤ -ν * K * (1 + α - ν) * (1 + s) ^ (ν - 2 - α) := by
      have hγ_lb : K * (1 + s) ^ (-α) ≤ γ s := by
        simpa only [Real.rpow_neg h1s.le, div_eq_mul_inv] using hγ.lower_bound (ht4_t0.trans hs_t4)
      have hpos_coef : 0 ≤ ν * (1 + α - ν) * (1 + s) ^ (ν - 2) :=
        mul_nonneg (mul_nonneg hν_pos.le (by linarith)) (Real.rpow_nonneg h1s.le _)
      have h1 : lam'' s * γ s + lam' s * γ' s ≤ -(ν * (1 + α - ν) * (1 + s) ^ (ν - 2)) * γ s := by
        dsimp only [lam'']; linarith
      have h2 : -(ν * (1 + α - ν) * (1 + s) ^ (ν - 2)) * γ s ≤
          -(ν * (1 + α - ν) * (1 + s) ^ (ν - 2)) * (K * (1 + s) ^ (-α)) :=
        mul_le_mul_of_nonpos_left hγ_lb (neg_nonpos.mpr hpos_coef)
      have h3 : -(ν * (1 + α - ν) * (1 + s) ^ (ν - 2)) * (K * (1 + s) ^ (-α)) =
          -ν * K * (1 + α - ν) * (1 + s) ^ (ν - 2 - α) := by
        calc -(ν * (1 + α - ν) * (1 + s) ^ (ν - 2)) * (K * (1 + s) ^ (-α))
            = -ν * K * (1 + α - ν) * ((1 + s) ^ (ν - 2) * (1 + s) ^ (-α)) := by ring
          _ = -ν * K * (1 + α - ν) * (1 + s) ^ (ν - 2 - α) := by
              rw [← Real.rpow_add h1s]
              congr 2
      linarith
    exact mul_le_mul_of_nonneg_right (by linarith [ht4 s hs_t4]) hp_nn
  let B_t : ℝ → ℝ := fun t ↦
    ∫ s in t1..t, (-lam''' s + (lam'' s * γ s + lam' s * γ' s)) * p s +
      lam' s * (‖g s‖ * Real.sqrt (2 * p s))
  rcases hH_or_L2 with ⟨MH, hMH⟩ | hg_l2
  · refine ⟨B_t t4 + ν * (max (MH + ‖ι u_bar‖) 0) *
        ∫ s in Ici (0 : ℝ), (1 + s) ^ (ν / 2) * ‖g s‖, fun t ht ↦ ?_⟩
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      (hB_int t1 t4 le_rfl ht1_4) (hB_int t4 t ht1_4 ht)
    have hae_bd : ∀ᵐ s ∂volume.restrict (Ioc t4 t),
        (-lam''' s + (lam'' s * γ s + lam' s * γ' s)) * p s +
          lam' s * (‖g s‖ * Real.sqrt (2 * p s)) ≤
        ν * (max (MH + ‖ι u_bar‖) 0) * ((1 + s) ^ (ν / 2) * ‖g s‖) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_B_neg t ht] with s hs hneg
      have hs_nn : 0 ≤ s := ht4_nn.trans hs.1.le
      have h1s : 1 ≤ 1 + s := by linarith
      have hp_nn : 0 ≤ p s := mul_nonneg (by positivity) (sq_nonneg _)
      have hneg0 : -μ * (1 + s) ^ (ν - 2 - α) * p s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ_pos.le)
            (Real.rpow_nonneg (by linarith) _)) hp_nn
      have hp_sqrt : Real.sqrt (2 * p s) ≤ max (MH + ‖ι u_bar‖) 0 := by
        have hsqrt_eq : Real.sqrt (2 * p s) = ‖ι (u s - u_bar)‖ := by
          dsimp only [p]
          rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
            Real.sqrt_sq (norm_nonneg _)]
        rw [hsqrt_eq]
        calc ‖ι (u s - u_bar)‖ = ‖ι (u s) - ι u_bar‖ := by rw [map_sub]
          _ ≤ ‖ι (u s)‖ + ‖ι u_bar‖ := norm_sub_le _ _
          _ ≤ MH + ‖ι u_bar‖ := by gcongr; exact hMH s hs_nn
          _ ≤ max (MH + ‖ι u_bar‖) 0 := le_max_left _ _
      have hpow_le : (1 + s) ^ (ν - 1) ≤ (1 + s) ^ (ν / 2) :=
        Real.rpow_le_rpow_of_exponent_le h1s (by linarith [hγ.alpha_lt_one])
      have hlam'_nn : 0 ≤ lam' s := mul_nonneg hν_pos.le (Real.rpow_nonneg (by linarith) _)
      have h_g_term : lam' s * (‖g s‖ * Real.sqrt (2 * p s)) ≤
          ν * (max (MH + ‖ι u_bar‖) 0) * ((1 + s) ^ (ν / 2) * ‖g s‖) := by
        calc lam' s * (‖g s‖ * Real.sqrt (2 * p s))
            ≤ lam' s * (‖g s‖ * max (MH + ‖ι u_bar‖) 0) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_sqrt (norm_nonneg _))
                  hlam'_nn
          _ = ν * (max (MH + ‖ι u_bar‖) 0) * ((1 + s) ^ (ν - 1) * ‖g s‖) := by
                dsimp only [lam']; ring
          _ ≤ ν * (max (MH + ‖ι u_bar‖) 0) * ((1 + s) ^ (ν / 2) * ‖g s‖) := by gcongr
      linarith
    have hint_rhs : IntervalIntegrable (fun s ↦
        ν * (max (MH + ‖ι u_bar‖) 0) * ((1 + s) ^ (ν / 2) * ‖g s‖)) volume t4 t :=
      intervalIntegrable_continuousOn_mul_integrableOn ht4_nn ht
        (continuousOn_const (c := ν * (max (MH + ‖ι u_bar‖) 0))) hg_norm_w
    have h_int_le : ∫ s in t4..t, (-lam''' s + (lam'' s * γ s + lam' s * γ' s)) * p s +
          lam' s * (‖g s‖ * Real.sqrt (2 * p s)) ≤
        ν * (max (MH + ‖ι u_bar‖) 0) * ∫ s in Ici (0 : ℝ), (1 + s) ^ (ν / 2) * ‖g s‖ := by
      refine (intervalIntegral_mono_Ioc ht (hB_int t4 t ht1_4 ht) hint_rhs hae_bd).trans ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact setIntegral_mono_set hg_norm_w
        ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _))
        (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr ht4_nn))).eventuallySubset
    dsimp only [B_t] at *; linarith
  · refine ⟨B_t t4 + (ν ^ 2 / (2 * μ)) * ∫ s in Ici (0 : ℝ), (1 + s) ^ (ν + α) * ‖g s‖ ^ 2,
        fun t ht ↦ ?_⟩
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      (hB_int t1 t4 le_rfl ht1_4) (hB_int t4 t ht1_4 ht)
    have hae_bd : ∀ᵐ s ∂volume.restrict (Ioc t4 t),
        (-lam''' s + (lam'' s * γ s + lam' s * γ' s)) * p s +
          lam' s * (‖g s‖ * Real.sqrt (2 * p s)) ≤
        (ν ^ 2 / (2 * μ)) * ((1 + s) ^ (ν + α) * ‖g s‖ ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_B_neg t ht] with s hs hneg
      have h1s : 0 < 1 + s := by linarith [ht4_nn, hs.1.le]
      have hp_nn : 0 ≤ p s := mul_nonneg (by positivity) (sq_nonneg _)
      have h_quad := complete_square_neg_add_le
        (a := μ * (1 + s) ^ (ν - 2 - α))
        (b := lam' s * ‖g s‖ * Real.sqrt 2)
        (x := Real.sqrt (p s))
        (mul_pos hμ_pos (Real.rpow_pos_of_pos h1s _))
      rw [Real.sq_sqrt hp_nn] at h_quad
      have hsqrt_2p : lam' s * (‖g s‖ * Real.sqrt (2 * p s)) =
          lam' s * ‖g s‖ * Real.sqrt 2 * Real.sqrt (p s) := by
        rw [Real.sqrt_mul (by norm_num)]; ring
      have hrhs_eq : (lam' s * ‖g s‖ * Real.sqrt 2) ^ 2 / (4 * (μ * (1 + s) ^ (ν - 2 - α))) =
          (ν ^ 2 / (2 * μ)) * ((1 + s) ^ (ν + α) * ‖g s‖ ^ 2) := by
        have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hpow : ((1 + s) ^ (ν - 1)) ^ 2 =
            (1 + s) ^ (ν - 2 - α) * (1 + s) ^ (ν + α) := by
          rw [← Real.rpow_natCast ((1 + s) ^ (ν - 1)) 2, ← Real.rpow_mul h1s.le,
            ← Real.rpow_add h1s]
          congr 1; ring
        have hpow_ne : (1 + s) ^ (ν - 2 - α) ≠ 0 := (Real.rpow_pos_of_pos h1s _).ne'
        dsimp only [lam']
        rw [mul_pow, mul_pow, mul_pow, h2_sq, hpow]
        field_simp [hpow_ne, hμ_pos.ne']
        ring
      rw [hsqrt_2p]; linarith
    have hint_rhs : IntervalIntegrable (fun s ↦
        (ν ^ 2 / (2 * μ)) * ((1 + s) ^ (ν + α) * ‖g s‖ ^ 2)) volume t4 t :=
      intervalIntegrable_continuousOn_mul_integrableOn ht4_nn ht
        (continuousOn_const (c := ν ^ 2 / (2 * μ))) hg_l2
    have h_int_le : ∫ s in t4..t, (-lam''' s + (lam'' s * γ s + lam' s * γ' s)) * p s +
          lam' s * (‖g s‖ * Real.sqrt (2 * p s)) ≤
        (ν ^ 2 / (2 * μ)) * ∫ s in Ici (0 : ℝ), (1 + s) ^ (ν + α) * ‖g s‖ ^ 2 := by
      refine (intervalIntegral_mono_Ioc ht (hB_int t4 t ht1_4 ht) hint_rhs hae_bd).trans ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact setIntegral_mono_set hg_l2
        ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (sq_nonneg _))
        (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr ht4_nn))).eventuallySubset
    dsimp only [B_t] at *; linarith

private lemma master_integral_ineq_pos {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ}
    {K t0 α ν t1 t3 t4 MB : ℝ} {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty) {u_bar : V}
    (hu_bar : u_bar ∈ argMinSet (potential A F))
    (hν_pos : 0 < ν) (ht0_1 : t0 ≤ t1) (ht1_3 : t1 ≤ t3) (ht3_4 : t3 ≤ t4)
    (hg_l1_0 : IntegrableOn g (Ici 0))
    (hg_norm_w : IntegrableOn (fun t ↦ (1 + t) ^ (ν / 2) * ‖g t‖) (Ici 0))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'')
    (ht1 : ∀ t ≥ t1, (3 / 2 : ℝ) * (ν * (1 + t) ^ (ν - 1)) ≤ (1 / 2 : ℝ) * (1 + t) ^ ν * γ t)
    (hAt_le : ∀ t ≥ t3,
      -(ν * (1 + t) ^ (ν - 1) * ⟪solVelH ι u t, ι (u t - u_bar)⟫_ℝ) +
        ν * (ν - 1) * (1 + t) ^ (ν - 2) * ((1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2) -
        ν * (1 + t) ^ (ν - 1) * γ t * ((1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2) ≤
      (1 / 4 : ℝ) * (1 + t) ^ ν * energyFn ι A F u t)
    (hMB : ∀ t ≥ t4,
      ∫ s in t1..t, (-(ν * (ν - 1) * (ν - 2) * (1 + s) ^ (ν - 3)) +
        (ν * (ν - 1) * (1 + s) ^ (ν - 2) * γ s + ν * (1 + s) ^ (ν - 1) * γ' s)) *
          ((1 / 2 : ℝ) * ‖ι (u s - u_bar)‖ ^ 2) +
        ν * (1 + s) ^ (ν - 1) * (‖g s‖ * Real.sqrt (2 * ((1 / 2 : ℝ) * ‖ι (u s - u_bar)‖ ^ 2))) ≤
      MB) :
    ∃ C1 ≥ (0 : ℝ), ∀ t ≥ t4,
      (1 / 2 : ℝ) * (∫ s in t1..t, ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s) +
        (1 / 4 : ℝ) * ((1 + t) ^ ν * energyFn ι A F u t) ≤
      C1 + ∫ s in t1..t, ((1 + s) ^ (ν / 2) * ‖g s‖) * ((1 + s) ^ ν * energyFn ι A F u s) := by
  have := hsol.energySolutionClass.completeSpace_V
  have := hsol.energySolutionClass.completeSpace_H
  have ht1_nn : 0 ≤ t1 := hγ.t0_nonneg.trans ht0_1
  have ht1_4 : t1 ≤ t4 := ht1_3.trans ht3_4
  let p : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2
  let p' : ℝ → ℝ := fun t ↦ ⟪solVelH ι u t, ι (u t - u_bar)⟫_ℝ
  have hp_w11 := hsol.energySolutionClass.isLocallyW11On_half_norm_sub_sq u_bar
  have hp'_w11 := hsol.energySolutionClass.isLocallyW11On_inner_vel_sub u_bar
  have hE_w11 := hsol.isLocallyW11On_energyFn hA.symm hF hγ.w11.continuousOn
    (fun _ _ ↦ hg_l1_0.mono_set (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))
  let lam : ℝ → ℝ → ℝ := fun r t ↦ (1 + t) ^ r
  let lam' : ℝ → ℝ := fun t ↦ ν * (1 + t) ^ (ν - 1)
  let lam'' : ℝ → ℝ := fun t ↦ ν * (ν - 1) * (1 + t) ^ (ν - 2)
  let lam''' : ℝ → ℝ := fun t ↦ ν * (ν - 1) * (ν - 2) * (1 + t) ^ (ν - 3)
  have hlam'_w11 : IsLocallyW11On lam' lam'' := by
    simpa only [show (ν - 1 - 1 : ℝ) = ν - 2 by ring] using
      isLocallyW11On_const_mul_one_add_rpow ν (ν - 1)
  have hlam''_w11 : IsLocallyW11On lam'' lam''' := by
    simpa only [show (ν - 2 - 1 : ℝ) = ν - 3 by ring] using
      isLocallyW11On_const_mul_one_add_rpow (ν * (ν - 1)) (ν - 2)
  have hlamE_w11 := (isLocallyW11On_one_add_rpow ν).mul_real hE_w11
  have hlam'γ_w11 := hlam'_w11.mul_real hγ.w11
  let C0 : ℝ := (1 / 2 : ℝ) * lam ν t1 * energyFn ι A F u t1 + lam' t1 * p' t1 -
    lam'' t1 * p t1 + lam' t1 * γ t1 * p t1
  let IG1 : ℝ := ∫ s in Ici (0 : ℝ), (1 + s) ^ (ν / 2) * ‖g s‖
  let C1 : ℝ := max (C0 + MB + IG1) 0
  refine ⟨C1, le_max_right _ _, fun t ht ↦ ?_⟩
  have ht_t1 : t1 ≤ t := ht1_4.trans ht
  have ht_t3 : t3 ≤ t := ht3_4.trans ht
  have ht_nn : 0 ≤ t := ht1_nn.trans ht_t1
  have hae_ineq : ∀ᵐ s ∂volume.restrict (Ioc t1 t),
      (1 / 2 : ℝ) * (lam' s * energyFn ι A F u s) +
        (1 / 2 : ℝ) * (lam' s * energyFn ι A F u s +
          lam ν s * (-γ s * ‖solVelH ι u s‖ ^ 2 + ⟪g s, solVelH ι u s⟫_ℝ)) ≤
      -(lam' s * deriv p' s) - lam' s * (γ s * p' s) +
        lam' s * (‖g s‖ * Real.sqrt (2 * p s)) +
        ((1 + s) ^ (ν / 2) * ‖g s‖) * (1 + lam ν s * energyFn ι A F u s) := by
    have hae_H := ae_restrict_of_ae_restrict_of_subset
      (show Ioc t1 t ⊆ Ioi 0 from fun _ h ↦ lt_of_le_of_lt ht1_nn h.1)
      (hsol.ae_p_second_deriv_le hA.symm hA.nonneg hF hu_bar)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_H] with s hs hHs
    have hs_t1 : t1 ≤ s := hs.1.le
    have h1s : 0 < 1 + s := by linarith [ht1_nn, hs_t1]
    have hlam'_nn : 0 ≤ lam' s := mul_nonneg hν_pos.le (Real.rpow_nonneg h1s.le _)
    have hlam_nn : 0 ≤ lam ν s := Real.rpow_nonneg h1s.le _
    have hHH := mul_le_mul_of_nonneg_right (ht1 s hs_t1) (sq_nonneg ‖solVelH ι u s‖)
    have hvel_le : ‖solVelH ι u s‖ ≤ Real.sqrt (2 * energyFn ι A F u s) :=
      norm_solVelH_le_sqrt_two_energyFn hne u s
    have h_sqrt_E : Real.sqrt (2 * lam ν s * energyFn ι A F u s) ≤
        2 * (1 + lam ν s * energyFn ι A F u s) := by
      have hnn : 0 ≤ lam ν s * energyFn ι A F u s :=
        mul_nonneg hlam_nn (energyFn_nonneg hne u s)
      have hsq : 2 * lam ν s * energyFn ι A F u s ≤
          (2 * (1 + lam ν s * energyFn ι A F u s)) ^ 2 := by
        nlinarith [sq_nonneg (lam ν s * energyFn ι A F u s)]
      simpa only [Real.sqrt_sq (by linarith [hnn] : 0 ≤ 2 * (1 + lam ν s * energyFn ι A F u s))]
        using Real.sqrt_le_sqrt hsq
    have h_g_vel : lam ν s * ⟪g s, solVelH ι u s⟫_ℝ ≤
        2 * ((1 + s) ^ (ν / 2) * ‖g s‖) * (1 + lam ν s * energyFn ι A F u s) := by
      have hcs := real_inner_le_norm (g s) (solVelH ι u s)
      have hsqrt_lam : lam ν s = (1 + s) ^ (ν / 2) * (1 + s) ^ (ν / 2) := by
        dsimp only [lam]; rw [← Real.rpow_add h1s]; congr 1; ring
      have hprod : lam ν s * Real.sqrt (2 * energyFn ι A F u s) =
          (1 + s) ^ (ν / 2) * Real.sqrt (2 * lam ν s * energyFn ι A F u s) := by
        have h1 : ((1 + s) ^ (ν / 2)) ^ 2 * (2 * energyFn ι A F u s) =
            2 * lam ν s * energyFn ι A F u s := by
          rw [sq, ← hsqrt_lam]; ring
        calc lam ν s * Real.sqrt (2 * energyFn ι A F u s)
            = (1 + s) ^ (ν / 2) * ((1 + s) ^ (ν / 2) * Real.sqrt (2 * energyFn ι A F u s)) := by
                rw [← mul_assoc, ← hsqrt_lam]
          _ = (1 + s) ^ (ν / 2) * Real.sqrt (2 * lam ν s * energyFn ι A F u s) := by
                rw [← Real.sqrt_sq (Real.rpow_nonneg h1s.le (ν / 2)),
                  ← Real.sqrt_mul (sq_nonneg _), h1]
      calc lam ν s * ⟪g s, solVelH ι u s⟫_ℝ
          ≤ lam ν s * (‖g s‖ * ‖solVelH ι u s‖) := mul_le_mul_of_nonneg_left hcs hlam_nn
        _ ≤ lam ν s * (‖g s‖ * Real.sqrt (2 * energyFn ι A F u s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvel_le (norm_nonneg _)) hlam_nn
        _ = ‖g s‖ * (lam ν s * Real.sqrt (2 * energyFn ι A F u s)) := by ring
        _ = ‖g s‖ * ((1 + s) ^ (ν / 2) * Real.sqrt (2 * lam ν s * energyFn ι A F u s)) := by
            rw [hprod]
        _ = (1 + s) ^ (ν / 2) * ‖g s‖ * Real.sqrt (2 * lam ν s * energyFn ι A F u s) := by ring
        _ ≤ (1 + s) ^ (ν / 2) * ‖g s‖ * (2 * (1 + lam ν s * energyFn ι A F u s)) :=
            mul_le_mul_of_nonneg_left h_sqrt_E (by positivity)
        _ = 2 * ((1 + s) ^ (ν / 2) * ‖g s‖) * (1 + lam ν s * energyFn ι A F u s) := by ring
    have hH_mul := mul_le_mul_of_nonneg_left hHs hlam'_nn
    dsimp only [p, p', lam] at *; linarith
  have hlamE_ftc : ∫ s in t1..t, (lam' s * energyFn ι A F u s +
      lam ν s * (-γ s * ‖solVelH ι u s‖ ^ 2 + ⟪g s, solVelH ι u s⟫_ℝ)) =
      lam ν t * energyFn ι A F u t - lam ν t1 * energyFn ι A F u t1 :=
    hlamE_w11.integral_eq_sub ht1_nn ht_nn
  have hlam'p''_ibp : ∫ s in t1..t, lam' s * deriv p' s =
      lam' t * p' t - lam' t1 * p' t1 - (lam'' t * p t - lam'' t1 * p t1) +
        ∫ s in t1..t, lam''' s * p s := by
    have hlam'ac := hlam'_w11.absolutelyContinuousOnInterval ht1_nn ht_t1
    have hlam''ac := hlam''_w11.absolutelyContinuousOnInterval ht1_nn ht_t1
    have h1 := hlam'ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hp'_w11.absolutelyContinuousOnInterval ht1_nn ht_t1)
      (ae_restrict_Ioi_of_uIoc hlam'_w11.ae_hasDerivAt ht1_nn ht_t1)
      (ae_restrict_Ioi_of_uIoc hp'_w11.ae_hasDerivAt ht1_nn ht_t1)
    have h2 := hlam''ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hp_w11.absolutelyContinuousOnInterval ht1_nn ht_t1)
      (ae_restrict_Ioi_of_uIoc hlam''_w11.ae_hasDerivAt ht1_nn ht_t1)
      (ae_restrict_Ioi_of_uIoc hp_w11.ae_hasDerivAt ht1_nn ht_t1)
    have hcongr1 : ∫ s in t1..t, lam' s * deriv p' s =
        ∫ s in t1..t, lam' s * (⟪u'' s, ι (u s - u_bar)⟫_ℝ + ‖solVelH ι u s‖ ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_restrict_Ioi_of_uIoc hp'_w11.ae_deriv_eq ht1_nn ht_t1] with s hs hmem
      rw [hs hmem]
    rw [hcongr1, h1, show (∫ s in t1..t, lam'' s * p' s) =
        ∫ s in t1..t, lam'' s * ⟪solVelH ι u s, ι (u s - u_bar)⟫_ℝ from rfl, h2]
    ring
  have hlam'γp'_ibp : ∫ s in t1..t, lam' s * (γ s * p' s) =
      lam' t * γ t * p t - lam' t1 * γ t1 * p t1 -
        ∫ s in t1..t, (lam'' s * γ s + lam' s * γ' s) * p s := by
    have hlam'γac := hlam'γ_w11.absolutelyContinuousOnInterval ht1_nn ht_t1
    have h3 := hlam'γac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hp_w11.absolutelyContinuousOnInterval ht1_nn ht_t1)
      (ae_restrict_Ioi_of_uIoc hlam'γ_w11.ae_hasDerivAt ht1_nn ht_t1)
      (ae_restrict_Ioi_of_uIoc hp_w11.ae_hasDerivAt ht1_nn ht_t1)
    have hmul_assoc : ∫ s in t1..t, lam' s * (γ s * p' s) =
        ∫ s in t1..t, (lam' s * γ s) * ⟪solVelH ι u s, ι (u s - u_bar)⟫_ℝ :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hmul_assoc, h3]
  have hsub_t1t : Icc t1 t ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht1_nn)
  have hlam_sub : ContinuousOn (lam ν) (Icc t1 t) :=
    (continuousOn_one_add_rpow ν ht1_nn).mono Icc_subset_Ici_self
  have hlam'_sub : ContinuousOn lam' (Icc t1 t) :=
    ((continuousOn_one_add_rpow (ν - 1) ht1_nn).mono Icc_subset_Ici_self).const_mul ν
  have hE_sub : ContinuousOn (energyFn ι A F u) (Icc t1 t) := hE_w11.continuousOn.mono hsub_t1t
  have hp_sub : ContinuousOn p (Icc t1 t) := hp_w11.continuousOn.mono hsub_t1t
  have hp'_sub : ContinuousOn p' (Icc t1 t) := hp'_w11.continuousOn.mono hsub_t1t
  have hγ_sub : ContinuousOn γ (Icc t1 t) := hγ.w11.continuousOn.mono hsub_t1t
  have h1_int : IntervalIntegrable (fun s ↦ lam' s * energyFn ι A F u s) volume t1 t :=
    (hlam'_sub.mul hE_sub).intervalIntegrable_of_Icc ht_t1
  have h2_int : IntervalIntegrable (fun s ↦ lam' s * energyFn ι A F u s +
      lam ν s * (-γ s * ‖solVelH ι u s‖ ^ 2 + ⟪g s, solVelH ι u s⟫_ℝ)) volume t1 t :=
    hlamE_w11.intervalIntegrable ht1_nn ht_nn
  have h_wp'' : IntervalIntegrable (fun s ↦ lam' s * deriv p' s) volume t1 t := by
    have h_weak := (hp'_w11.intervalIntegrable ht1_nn ht_nn).continuousOn_mul
      (uIcc_of_le ht_t1 ▸ hlam'_sub)
    refine IntervalIntegrable.congr_ae h_weak ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_restrict_Ioi_of_uIoc hp'_w11.ae_deriv_eq ht1_nn ht_t1] with s hs hmem
    exact (congrArg (lam' s * ·) (hs hmem)).symm
  have h_wγp' : IntervalIntegrable (fun s ↦ lam' s * (γ s * p' s)) volume t1 t :=
    (hlam'_sub.mul (hγ_sub.mul hp'_sub)).intervalIntegrable_of_Icc ht_t1
  have h_wg : IntervalIntegrable (fun s ↦ lam' s * (‖g s‖ * Real.sqrt (2 * p s))) volume t1 t :=
    (intervalIntegrable_continuousOn_mul_integrableOn ht1_nn ht_t1
      (hlam'_sub.mul (Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_const (c := (2 : ℝ))).mul hp_sub)))
      hg_l1_0.norm).congr fun _ _ ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply]; ring
  have h_lg1 : IntervalIntegrable (fun s ↦ (1 + s) ^ (ν / 2) * ‖g s‖) volume t1 t :=
    (intervalIntegrable_continuousOn_mul_integrableOn ht1_nn ht_t1
      (continuousOn_const (c := (1 : ℝ))) hg_norm_w).congr fun _ _ ↦ by ring
  have h_lg2 : IntervalIntegrable (fun s ↦
      ((1 + s) ^ (ν / 2) * ‖g s‖) * (lam ν s * energyFn ι A F u s)) volume t1 t :=
    (intervalIntegrable_continuousOn_mul_integrableOn ht1_nn ht_t1 (hlam_sub.mul hE_sub)
      hg_norm_w).congr fun _ _ ↦ by dsimp only [Pi.mul_apply]; ring
  have h_lg_sum : IntervalIntegrable (fun s ↦
      ((1 + s) ^ (ν / 2) * ‖g s‖) * (1 + lam ν s * energyFn ι A F u s)) volume t1 t :=
    (h_lg1.add h_lg2).congr fun _ _ ↦ by ring
  have h_wp''_neg : IntervalIntegrable (fun s ↦ -(lam' s * deriv p' s)) volume t1 t := h_wp''.neg
  have hmono := intervalIntegral_mono_Ioc ht_t1
    ((h1_int.const_mul (1 / 2 : ℝ)).add (h2_int.const_mul (1 / 2 : ℝ)))
    (((h_wp''_neg.sub h_wγp').add h_wg).add h_lg_sum) hae_ineq
  have hneg_wp'' : ∫ s in t1..t, -(lam' s * deriv p' s) = -(∫ s in t1..t, lam' s * deriv p' s) :=
    intervalIntegral.integral_neg (f := fun s ↦ lam' s * deriv p' s)
  rw [intervalIntegral.integral_add (h1_int.const_mul (1 / 2 : ℝ)) (h2_int.const_mul (1 / 2 : ℝ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hlamE_ftc,
    intervalIntegral.integral_add ((h_wp''_neg.sub h_wγp').add h_wg) h_lg_sum,
    intervalIntegral.integral_add (h_wp''_neg.sub h_wγp') h_wg,
    intervalIntegral.integral_sub h_wp''_neg h_wγp', hneg_wp'',
    hlam'p''_ibp, hlam'γp'_ibp] at hmono
  have h_lg_eq : ∫ s in t1..t, ((1 + s) ^ (ν / 2) * ‖g s‖) * (1 + lam ν s * energyFn ι A F u s) =
      (∫ s in t1..t, (1 + s) ^ (ν / 2) * ‖g s‖) +
        ∫ s in t1..t, ((1 + s) ^ (ν / 2) * ‖g s‖) * (lam ν s * energyFn ι A F u s) := by
    rw [← intervalIntegral.integral_add h_lg1 h_lg2]
    refine intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [h_lg_eq] at hmono
  have h_lam3p : IntervalIntegrable (fun s ↦ lam''' s * p s) volume t1 t :=
    ((((continuousOn_one_add_rpow (ν - 3) ht1_nn).mono Icc_subset_Ici_self).const_mul
      (ν * (ν - 1) * (ν - 2))).mul hp_sub).intervalIntegrable_of_Icc ht_t1
  have h_lamγp : IntervalIntegrable (fun s ↦ (lam'' s * γ s + lam' s * γ' s) * p s)
      volume t1 t :=
    (hlam'γ_w11.intervalIntegrable ht1_nn ht_nn).mul_continuousOn (uIcc_of_le ht_t1 ▸ hp_sub)
  have hBt_eq : ∫ s in t1..t, (-lam''' s + (lam'' s * γ s + lam' s * γ' s)) * p s +
        lam' s * (‖g s‖ * Real.sqrt (2 * p s)) =
      -(∫ s in t1..t, lam''' s * p s) +
        (∫ s in t1..t, (lam'' s * γ s + lam' s * γ' s) * p s) +
        ∫ s in t1..t, lam' s * (‖g s‖ * Real.sqrt (2 * p s)) := by
    have h1 : ∫ s in t1..t, (-lam''' s + (lam'' s * γ s + lam' s * γ' s)) * p s =
        (∫ s in t1..t, (lam'' s * γ s + lam' s * γ' s) * p s) -
          ∫ s in t1..t, lam''' s * p s := by
      rw [← intervalIntegral.integral_sub h_lamγp h_lam3p]
      refine intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [intervalIntegral.integral_add ((h_lamγp.sub h_lam3p).congr fun _ _ ↦ by ring) h_wg, h1]
    ring
  have h_IG1 : ∫ s in t1..t, (1 + s) ^ (ν / 2) * ‖g s‖ ≤ IG1 := by
    rw [intervalIntegral.integral_of_le ht_t1]
    exact setIntegral_mono_set hg_norm_w
      ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _))
      (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ht1_nn))).eventuallySubset
  have hA_bd := hAt_le t ht_t3
  rw [mul_assoc (1 / 4 : ℝ)] at hA_bd
  have hB_bd := hMB t ht
  have hC1_ge : C0 + MB + IG1 ≤ C1 := le_max_left _ _
  have h_rearr : (1 / 2 : ℝ) * (∫ s in t1..t, lam' s * energyFn ι A F u s) +
      (1 / 2 : ℝ) * (lam ν t * energyFn ι A F u t) ≤
      (1 / 2 : ℝ) * lam ν t1 * energyFn ι A F u t1 + lam' t1 * p' t1 -
        lam'' t1 * p t1 + lam' t1 * γ t1 * p t1 +
      (-(lam' t * p' t) + lam'' t * p t - lam' t * γ t * p t) +
      (-(∫ s in t1..t, lam''' s * p s) +
        (∫ s in t1..t, (lam'' s * γ s + lam' s * γ' s) * p s) +
        ∫ s in t1..t, lam' s * (‖g s‖ * Real.sqrt (2 * p s))) +
      (∫ s in t1..t, (1 + s) ^ (ν / 2) * ‖g s‖) +
      ∫ s in t1..t, ((1 + s) ^ (ν / 2) * ‖g s‖) * (lam ν s * energyFn ι A F u s) := by
    linarith [hmono]
  rw [← hBt_eq] at h_rearr
  dsimp only [lam, lam', lam'', lam''', p, p', C0] at hA_bd hB_bd h_rearr hC1_ge ⊢
  linarith [h_rearr, hA_bd, hB_bd, h_IG1, hC1_ge]

private lemma sup_lam_mul_energyFn_bound {ι : V →L[ℝ] H} {ν t1 t4 C1 : ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ} {g : ℝ → H} {u : ℝ → V}
    (hne : (argMinSet (potential A F)).Nonempty)
    (hν_pos : 0 < ν) (ht1_nn : 0 ≤ t1) (ht1_4 : t1 ≤ t4) (hC1_nn : 0 ≤ C1)
    (hE_cont : ContinuousOn (energyFn ι A F u) (Ici 0))
    (hg_norm_w : IntegrableOn (fun t ↦ (1 + t) ^ (ν / 2) * ‖g t‖) (Ici 0))
    (hmaster : ∀ t ≥ t4,
      (1 / 2 : ℝ) * (∫ s in t1..t, ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s) +
        (1 / 4 : ℝ) * ((1 + t) ^ ν * energyFn ι A F u t) ≤
      C1 + ∫ s in t1..t, ((1 + s) ^ (ν / 2) * ‖g s‖) * ((1 + s) ^ ν * energyFn ι A F u s)) :
    ∃ M_lamE : ℝ, 0 < M_lamE ∧ ∀ t ≥ 0, (1 + t) ^ ν * energyFn ι A F u t ≤ M_lamE := by
  have ht4_nn : 0 ≤ t4 := ht1_nn.trans ht1_4
  let lam : ℝ → ℝ := fun t ↦ (1 + t) ^ ν
  let lam' : ℝ → ℝ := fun t ↦ ν * (1 + t) ^ (ν - 1)
  let IG1 : ℝ := ∫ s in Ici (0 : ℝ), (1 + s) ^ (ν / 2) * ‖g s‖
  let C_gr : ℝ := 4 * (C1 +
    ∫ s in t1..t4, ((1 + s) ^ (ν / 2) * ‖g s‖) * (lam s * energyFn ι A F u s))
  have hC_gr_nn : 0 ≤ C_gr := by
    have h1 : 0 ≤ ∫ s in t1..t4, ((1 + s) ^ (ν / 2) * ‖g s‖) * (lam s * energyFn ι A F u s) :=
      intervalIntegral.integral_nonneg ht1_4 fun s hs ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [ht1_nn, hs.1]) _) (norm_nonneg _))
          (mul_nonneg (Real.rpow_nonneg (by linarith [ht1_nn, hs.1]) _)
            (energyFn_nonneg (ι := ι) hne u s))
    linarith
  let M_tail : ℝ := C_gr * Real.exp (4 * IG1)
  have hM_tail_bound : ∀ t ≥ t4, lam t * energyFn ι A F u t ≤ M_tail := by
    intro t ht
    let T : ℝ := t + 1
    have ht4_T : t4 < T := by linarith
    have h_gron_ineq : ∀ s ∈ Icc t4 T,
        lam s * energyFn ι A F u s ≤
          C_gr + ∫ r in Ioo t4 s,
            (4 * ((1 + r) ^ (ν / 2) * ‖g r‖)) * (lam r * energyFn ι A F u r) := by
      intro s hs
      have hs_t4 : t4 ≤ s := hs.1
      have hm := hmaster s hs_t4
      have h_int_nn : 0 ≤ ∫ r in t1..s, lam' r * energyFn ι A F u r :=
        intervalIntegral.integral_nonneg (ht1_4.trans hs_t4) fun r hr ↦
          mul_nonneg (mul_nonneg hν_pos.le (Real.rpow_nonneg (by linarith [ht1_nn, hr.1]) _))
            (energyFn_nonneg (ι := ι) hne u r)
      have hint_14 : IntervalIntegrable (fun r ↦
          ((1 + r) ^ (ν / 2) * ‖g r‖) * (lam r * energyFn ι A F u r)) volume t1 t4 :=
        (intervalIntegrable_continuousOn_mul_integrableOn ht1_nn ht1_4
          (((continuousOn_one_add_rpow ν ht1_nn).mono Icc_subset_Ici_self).mul
            (hE_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht1_nn))))
          hg_norm_w).congr fun _ _ ↦ by dsimp only [Pi.mul_apply, lam]; ring
      have hint_4s : IntervalIntegrable (fun r ↦
          ((1 + r) ^ (ν / 2) * ‖g r‖) * (lam r * energyFn ι A F u r)) volume t4 s :=
        (intervalIntegrable_continuousOn_mul_integrableOn ht4_nn hs_t4
          (((continuousOn_one_add_rpow ν ht4_nn).mono Icc_subset_Ici_self).mul
            (hE_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht4_nn))))
          hg_norm_w).congr fun _ _ ↦ by dsimp only [Pi.mul_apply, lam]; ring
      have h_adj := intervalIntegral.integral_add_adjacent_intervals hint_14 hint_4s
      rw [← h_adj, intervalIntegral.integral_of_le hs_t4, integral_Ioc_eq_integral_Ioo] at hm
      have h4_mul : ∫ r in Ioo t4 s,
          (4 * ((1 + r) ^ (ν / 2) * ‖g r‖)) * (lam r * energyFn ι A F u r) =
          4 * ∫ r in Ioo t4 s, ((1 + r) ^ (ν / 2) * ‖g r‖) * (lam r * energyFn ι A F u r) := by
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
      rw [h4_mul]; linarith
    have hcont_y : ContinuousOn (fun s ↦ lam s * energyFn ι A F u s) (Icc t4 T) :=
      ((continuousOn_one_add_rpow ν ht4_nn).mono Icc_subset_Ici_self).mul
        (hE_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht4_nn)))
    obtain ⟨MT, hMT⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_y
    have hgron := ae_le_mul_exp_of_ae_le_add_setIntegral
      (y := fun s ↦ lam s * energyFn ι A F u s) hC_gr_nn
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        exact mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (ht4_nn.trans hr.1.le)) ν)
          (energyFn_nonneg (ι := ι) hne u r))
      ⟨max MT 0, by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hnn : 0 ≤ lam r * energyFn ι A F u r :=
          mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (ht4_nn.trans hr.1.le)) ν)
            (energyFn_nonneg (ι := ι) hne u r)
        have hle := hMT r (Ioo_subset_Icc_self hr)
        rw [Real.norm_of_nonneg hnn] at hle
        exact hle.trans (le_max_left MT 0)⟩
      ((hg_norm_w.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ht4_nn)))).const_mul 4)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact h_gron_ineq s (Ioo_subset_Icc_self hs))
    have hae_sub : ∀ᵐ r ∂volume.restrict (Ioo t4 T),
        0 ≤ M_tail - lam r * energyFn ι A F u r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hgron] with r hr hrle
      have hexp_le : ∫ s in Ioo t4 r, max (4 * ((1 + s) ^ (ν / 2) * ‖g s‖)) 0 ≤ 4 * IG1 := by
        have hpos_eq : ∫ s in Ioo t4 r, max (4 * ((1 + s) ^ (ν / 2) * ‖g s‖)) 0 =
            ∫ s in Ioo t4 r, 4 * ((1 + s) ^ (ν / 2) * ‖g s‖) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          exact max_eq_left (mul_nonneg (by norm_num)
            (mul_nonneg (Real.rpow_nonneg (by linarith [ht4_nn, hs.1.le]) _) (norm_nonneg _)))
        rw [hpos_eq, MeasureTheory.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact setIntegral_mono_set hg_norm_w
          ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
            mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _))
          ((Ioo_subset_Ioo_right hr.2.le).trans (Ioo_subset_Icc_self.trans
            (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht4_nn)))).eventuallySubset
      have hle_M : lam r * energyFn ι A F u r ≤ M_tail := by
        calc lam r * energyFn ι A F u r
            ≤ C_gr * Real.exp (∫ s in Ioo t4 r, max (4 * ((1 + s) ^ (ν / 2) * ‖g s‖)) 0) := hrle
          _ ≤ C_gr * Real.exp (4 * IG1) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC_gr_nn
          _ = M_tail := rfl
      linarith
    have hcont_sub : ContinuousOn (fun s ↦ M_tail - lam s * energyFn ι A F u s) (Icc t4 T) :=
      continuousOn_const.sub hcont_y
    have hnn : 0 ≤ M_tail - lam t * energyFn ι A F u t :=
      nonneg_of_ae_nonneg_continuousOn (t := t) ht4_T ⟨ht, by dsimp [T]; linarith⟩
        hcont_sub hae_sub
    linarith
  have hcont_04 : ContinuousOn (fun s ↦ lam s * energyFn ι A F u s) (Icc 0 t4) :=
    ((continuousOn_one_add_rpow ν le_rfl).mono Icc_subset_Ici_self).mul
      (hE_cont.mono Icc_subset_Ici_self)
  obtain ⟨M04, hM04⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_04
  let M_lamE : ℝ := max (max M04 M_tail) 1
  refine ⟨M_lamE, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  rcases le_or_gt t t4 with hle | hgt
  · have hnn : 0 ≤ lam t * energyFn ι A F u t :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (energyFn_nonneg (ι := ι) hne u t)
    have hb := hM04 t ⟨ht, hle⟩
    rw [Real.norm_of_nonneg hnn] at hb
    exact hb.trans ((le_max_left M04 M_tail).trans (le_max_left _ _))
  · exact (hM_tail_bound t hgt.le).trans ((le_max_right M04 M_tail).trans (le_max_left _ _))

private lemma integrableOn_lam'_mul_energyFn {ι : V →L[ℝ] H} {ν t1 t4 C1 M_lamE : ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ} {g : ℝ → H} {u : ℝ → V}
    (hne : (argMinSet (potential A F)).Nonempty)
    (hν_pos : 0 < ν) (ht1_nn : 0 ≤ t1) (ht1_4 : t1 ≤ t4)
    (hE_cont : ContinuousOn (energyFn ι A F u) (Ici 0))
    (hg_norm_w : IntegrableOn (fun t ↦ (1 + t) ^ (ν / 2) * ‖g t‖) (Ici 0))
    (hM_lamE : ∀ t ≥ 0, (1 + t) ^ ν * energyFn ι A F u t ≤ M_lamE)
    (hmaster : ∀ t ≥ t4,
      (1 / 2 : ℝ) * (∫ s in t1..t, ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s) +
        (1 / 4 : ℝ) * ((1 + t) ^ ν * energyFn ι A F u t) ≤
      C1 + ∫ s in t1..t, ((1 + s) ^ (ν / 2) * ‖g s‖) * ((1 + s) ^ ν * energyFn ι A F u s)) :
    IntegrableOn (fun s ↦ ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s) (Ici 0) := by
  let IG1 : ℝ := ∫ s in Ici (0 : ℝ), (1 + s) ^ (ν / 2) * ‖g s‖
  have h_tail_bound : ∀ t ≥ t4, ∫ s in t1..t, ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s ≤
      2 * (C1 + M_lamE * IG1) := by
    intro t ht
    have ht_t1 : t1 ≤ t := ht1_4.trans ht
    have hm := hmaster t ht
    have h_E_nn : 0 ≤ (1 + t) ^ ν * energyFn ι A F u t :=
      mul_nonneg (Real.rpow_nonneg (by linarith [ht1_nn, ht_t1]) _)
        (energyFn_nonneg (ι := ι) hne u t)
    have hint_rhs : IntervalIntegrable (fun s ↦
        ((1 + s) ^ (ν / 2) * ‖g s‖) * ((1 + s) ^ ν * energyFn ι A F u s)) volume t1 t :=
      (intervalIntegrable_continuousOn_mul_integrableOn ht1_nn ht_t1
        (((continuousOn_one_add_rpow ν ht1_nn).mono Icc_subset_Ici_self).mul
          (hE_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht1_nn))))
        hg_norm_w).congr fun _ _ ↦ by dsimp only [Pi.mul_apply]; ring
    have hint_M : IntervalIntegrable (fun s ↦ M_lamE * ((1 + s) ^ (ν / 2) * ‖g s‖)) volume t1 t :=
      intervalIntegrable_continuousOn_mul_integrableOn ht1_nn ht_t1
        (continuousOn_const (c := M_lamE)) hg_norm_w
    have h_int_M : ∫ s in t1..t, ((1 + s) ^ (ν / 2) * ‖g s‖) * ((1 + s) ^ ν * energyFn ι A F u s) ≤
        M_lamE * IG1 := by
      calc ∫ s in t1..t, ((1 + s) ^ (ν / 2) * ‖g s‖) * ((1 + s) ^ ν * energyFn ι A F u s)
          ≤ ∫ s in t1..t, M_lamE * ((1 + s) ^ (ν / 2) * ‖g s‖) := by
            refine intervalIntegral.integral_mono_on ht_t1 hint_rhs hint_M fun s hs ↦ ?_
            have hs_nn : 0 ≤ s := ht1_nn.trans hs.1
            rw [mul_comm ((1 + s) ^ (ν / 2) * ‖g s‖)]
            exact mul_le_mul_of_nonneg_right (hM_lamE s hs_nn) (by positivity)
        _ ≤ M_lamE * IG1 := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht_t1]
            have hM_nn : 0 ≤ M_lamE :=
              (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 0) ν)
                (energyFn_nonneg (ι := ι) hne u 0)).trans (hM_lamE 0 le_rfl)
            refine mul_le_mul_of_nonneg_left ?_ hM_nn
            exact setIntegral_mono_set hg_norm_w
              ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
                mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _))
              (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
                (Ici_subset_Ici.mpr ht1_nn))).eventuallySubset
    linarith
  have h_Ioi : IntegrableOn (fun s ↦ ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s) (Ioi t1) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (2 * (C1 + M_lamE * IG1)) t1
      (fun N : ℕ ↦ ?_) tendsto_natCast_atTop_atTop ?_
    · have h_sub_cont : ContinuousOn (fun s ↦ ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s)
          (Icc t1 (max t1 N)) :=
        (((continuousOn_one_add_rpow (ν - 1) ht1_nn).mono Icc_subset_Ici_self).const_mul ν).mul
          (hE_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht1_nn)))
      exact (h_sub_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set
        (Ioc_subset_Ioc_right (le_max_right _ _))
    · filter_upwards [eventually_ge_atTop (Nat.ceil t4 + 1)] with N hN
      have hNt4 : t4 ≤ (N : ℝ) := (Nat.le_ceil t4).trans (by exact_mod_cast Nat.le_of_succ_le hN)
      have hNt1 : t1 ≤ (N : ℝ) := ht1_4.trans hNt4
      have hnorm_eq : ∫ s in t1..(N : ℝ), ‖ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s‖ =
          ∫ s in t1..(N : ℝ), ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hNt1] at hs
        exact Real.norm_of_nonneg (mul_nonneg
          (mul_nonneg hν_pos.le (Real.rpow_nonneg (by linarith [ht1_nn, hs.1]) _))
          (energyFn_nonneg (ι := ι) hne u s))
      rw [hnorm_eq]
      exact h_tail_bound N hNt4
  have h_0t1 : IntegrableOn (fun s ↦ ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s) (Icc 0 t1) :=
    ((((continuousOn_one_add_rpow (ν - 1) le_rfl).mono Icc_subset_Ici_self).const_mul ν).mul
      (hE_cont.mono Icc_subset_Ici_self)).integrableOn_Icc
  have hunion : Ici (0 : ℝ) ⊆ Icc 0 t1 ∪ Ioi t1 := fun s hs ↦ by
    rcases le_or_gt s t1 with h | h
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr h
  exact (h_0t1.union h_Ioi).mono_set hunion

private lemma rpow_mul_inner_g_vel_le
    {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ}
    (hne : (argMinSet (potential A F)).Nonempty) {u : ℝ → V} {g : ℝ → H}
    {ν M_lamE t : ℝ} (ht_nn : 0 ≤ t) (hM_le : (1 + t) ^ ν * energyFn ι A F u t ≤ M_lamE) :
    (1 + t) ^ ν * ⟪g t, solVelH ι u t⟫_ℝ ≤
      Real.sqrt (2 * M_lamE) * ((1 + t) ^ (ν / 2) * ‖g t‖) := by
  have h1t : 0 < 1 + t := by linarith
  have hlam_nn : 0 ≤ (1 + t) ^ ν := Real.rpow_nonneg h1t.le _
  have hvel_le : ‖solVelH ι u t‖ ≤ Real.sqrt (2 * energyFn ι A F u t) :=
    norm_solVelH_le_sqrt_two_energyFn hne u t
  have hsqrt_lam : (1 + t) ^ ν = (1 + t) ^ (ν / 2) * (1 + t) ^ (ν / 2) := by
    rw [← Real.rpow_add h1t]; congr 1; ring
  have hprod : (1 + t) ^ ν * Real.sqrt (2 * energyFn ι A F u t) =
      (1 + t) ^ (ν / 2) * Real.sqrt (2 * (1 + t) ^ ν * energyFn ι A F u t) := by
    have h1 : ((1 + t) ^ (ν / 2)) ^ 2 * (2 * energyFn ι A F u t) =
        2 * (1 + t) ^ ν * energyFn ι A F u t := by
      rw [sq, ← hsqrt_lam]; ring
    calc (1 + t) ^ ν * Real.sqrt (2 * energyFn ι A F u t)
        = (1 + t) ^ (ν / 2) * ((1 + t) ^ (ν / 2) * Real.sqrt (2 * energyFn ι A F u t)) := by
            rw [← mul_assoc, ← hsqrt_lam]
      _ = (1 + t) ^ (ν / 2) * Real.sqrt (2 * (1 + t) ^ ν * energyFn ι A F u t) := by
            rw [← Real.sqrt_sq (Real.rpow_nonneg h1t.le (ν / 2)),
              ← Real.sqrt_mul (sq_nonneg _), h1]
  have hsqrt_M : Real.sqrt (2 * (1 + t) ^ ν * energyFn ι A F u t) ≤ Real.sqrt (2 * M_lamE) :=
    Real.sqrt_le_sqrt (by linarith)
  calc (1 + t) ^ ν * ⟪g t, solVelH ι u t⟫_ℝ
      ≤ (1 + t) ^ ν * (‖g t‖ * ‖solVelH ι u t‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hlam_nn
    _ ≤ (1 + t) ^ ν * (‖g t‖ * Real.sqrt (2 * energyFn ι A F u t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvel_le (norm_nonneg _)) hlam_nn
    _ = ((1 + t) ^ ν * Real.sqrt (2 * energyFn ι A F u t)) * ‖g t‖ := by ring
    _ = ((1 + t) ^ (ν / 2) * Real.sqrt (2 * (1 + t) ^ ν * energyFn ι A F u t)) * ‖g t‖ := by
        rw [hprod]
    _ = (1 + t) ^ (ν / 2) * ‖g t‖ * Real.sqrt (2 * (1 + t) ^ ν * energyFn ι A F u t) := by ring
    _ ≤ Real.sqrt (2 * M_lamE) * ((1 + t) ^ (ν / 2) * ‖g t‖) := by
        rw [mul_comm (Real.sqrt (2 * M_lamE))]
        exact mul_le_mul_of_nonneg_left hsqrt_M (by positivity)

private lemma tendsto_lam_mul_energyFn_zero {ι : V →L[ℝ] H} {γ : ℝ → ℝ}
    {ν M_lamE : ℝ} {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u : ℝ → V}
    (hne : (argMinSet (potential A F)).Nonempty)
    (hγ_nn : ∀ t ≥ 0, 0 ≤ γ t) (hν_pos : 0 < ν)
    (hlamE_w11 : IsLocallyW11On (fun t ↦ (1 + t) ^ ν * energyFn ι A F u t)
      (fun t ↦ ν * (1 + t) ^ (ν - 1) * energyFn ι A F u t +
        (1 + t) ^ ν * (-γ t * ‖solVelH ι u t‖ ^ 2 + ⟪g t, solVelH ι u t⟫_ℝ)))
    (hg_norm_w : IntegrableOn (fun t ↦ (1 + t) ^ (ν / 2) * ‖g t‖) (Ici 0))
    (hM_lamE : ∀ t ≥ 0, (1 + t) ^ ν * energyFn ι A F u t ≤ M_lamE)
    (h_lam'E_int : IntegrableOn (fun s ↦ ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s) (Ici 0)) :
    Tendsto (fun t ↦ (1 + t) ^ ν * energyFn ι A F u t) atTop (𝓝 0) := by
  have h_lim_m : ∃ m : ℝ, Tendsto (fun t ↦ (1 + t) ^ ν * energyFn ι A F u t) atTop (𝓝 m) := by
    refine ODE.exists_tendsto_of_ae_deriv_le_integrableOn
      (fun a b ha hab ↦ hlamE_w11.absolutelyContinuousOnInterval ha hab)
      ⟨0, by
        rintro _ ⟨t, ht, rfl⟩
        exact mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp ht]) _)
          (energyFn_nonneg (ι := ι) hne u t)⟩
      (h_lam'E_int.add (hg_norm_w.const_mul (Real.sqrt (2 * M_lamE)))) ?_
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    filter_upwards [hlamE_w11.ae_deriv_eq, ae_restrict_mem measurableSet_Ioi] with t hdt ht
    rw [hdt]
    have hγt : 0 ≤ γ t := hγ_nn t ht.le
    have h1t : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
    have hlam_nn : 0 ≤ (1 + t) ^ ν := Real.rpow_nonneg h1t.le _
    have h_g_bound := rpow_mul_inner_g_vel_le hne (u := u) (g := g) ht.le (hM_lamE t ht.le)
    have hneg : (1 + t) ^ ν * (-γ t * ‖solVelH ι u t‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam_nn
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγt) (sq_nonneg _))
    dsimp only [Pi.add_apply]
    rw [mul_add]; linarith
  obtain ⟨m, hm⟩ := h_lim_m
  have hm_nn : 0 ≤ m := ge_of_tendsto hm
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (energyFn_nonneg (ι := ι) hne u t))
  rcases hm_nn.eq_or_lt with rfl | hm_pos
  · exact hm
  · exfalso
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((hm.eventually (lt_mem_nhds (by linarith : m / 2 < m))).and (eventually_ge_atTop (0 : ℝ)))
    have hT_nn : 0 ≤ T := (hT T le_rfl).2
    have h_inv_int : IntegrableOn (fun t : ℝ ↦ (1 + t)⁻¹) (Ici T) := by
      refine ((h_lam'E_int.mono_set (Ici_subset_Ici.mpr hT_nn)).const_mul (ν * (m / 2))⁻¹).mono'
        ?_ ?_
      · exact (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun t ht ↦
          by dsimp; linarith [hT_nn, mem_Ici.mp ht]).aestronglyMeasurable measurableSet_Ici
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        have ht_T : T ≤ t := ht
        have h1t : 0 < 1 + t := by linarith [hT_nn, ht_T]
        have hm_le : m / 2 ≤ (1 + t) ^ ν * energyFn ι A F u t := (hT t ht_T).1.le
        have hpow : (1 + t)⁻¹ * (1 + t) ^ ν = (1 + t) ^ (ν - 1) := by
          rw [← Real.rpow_neg_one (1 + t), ← Real.rpow_add h1t]; congr 1; ring
        have hle1 : (ν * (m / 2)) * (1 + t)⁻¹ ≤ ν * (1 + t) ^ (ν - 1) * energyFn ι A F u t := by
          calc (ν * (m / 2)) * (1 + t)⁻¹
              = ν * (1 + t)⁻¹ * (m / 2) := by ring
            _ ≤ ν * (1 + t)⁻¹ * ((1 + t) ^ ν * energyFn ι A F u t) :=
                mul_le_mul_of_nonneg_left hm_le (by positivity)
            _ = ν * (1 + t) ^ (ν - 1) * energyFn ι A F u t := by
                rw [← mul_assoc, mul_assoc ν (1 + t)⁻¹, hpow]
        have hinv_le : (1 + t)⁻¹ ≤
            (ν * (m / 2))⁻¹ * (ν * (1 + t) ^ (ν - 1) * energyFn ι A F u t) := by
          rw [← inv_mul_cancel_left₀ (by positivity : ν * (m / 2) ≠ 0) (1 + t)⁻¹]
          exact mul_le_mul_of_nonneg_left hle1 (by positivity)
        rw [Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
        exact hinv_le
    exact not_integrableOn_inv_one_add T hT_nn h_inv_int

private lemma integrableOn_dissipation_pos {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ}
    {K t0 α ν M_lamE : ℝ} {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hne : (argMinSet (potential A F)).Nonempty)
    (hsol : IsEnergySolutionClass ι u u' u'')
    (hν_pos : 0 < ν)
    (hlamE_w11 : IsLocallyW11On (fun t ↦ (1 + t) ^ ν * energyFn ι A F u t)
      (fun t ↦ ν * (1 + t) ^ (ν - 1) * energyFn ι A F u t +
        (1 + t) ^ ν * (-γ t * ‖solVelH ι u t‖ ^ 2 + ⟪g t, solVelH ι u t⟫_ℝ)))
    (hg_norm_w : IntegrableOn (fun t ↦ (1 + t) ^ (ν / 2) * ‖g t‖) (Ici 0))
    (hM_lamE : ∀ t ≥ 0, (1 + t) ^ ν * energyFn ι A F u t ≤ M_lamE)
    (h_lam'E_int : IntegrableOn (fun s ↦ ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s) (Ici 0)) :
    IntegrableOn (fun t ↦ (1 + t) ^ (ν - α) * ‖solVelH ι u t‖ ^ 2) (Ici 0) := by
  have hv_cont := hsol.2.1.continuousOn
  set IG1 : ℝ := ∫ s in Ici (0 : ℝ), (1 + s) ^ (ν / 2) * ‖g s‖
  set I_E : ℝ := ∫ s in Ici (0 : ℝ), ν * (1 + s) ^ (ν - 1) * energyFn ι A F u s
  set B_diss : ℝ := energyFn ι A F u 0 + I_E + Real.sqrt (2 * M_lamE) * IG1
  have hγ_int : IntegrableOn (fun t ↦ (1 + t) ^ ν * γ t * ‖solVelH ι u t‖ ^ 2) (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B_diss 0 (fun T : ℕ ↦ ?_)
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun T : ℕ ↦ ?_)
    · have hcont_T : ContinuousOn (fun t ↦ (1 + t) ^ ν * γ t * ‖solVelH ι u t‖ ^ 2) (Icc 0 T) :=
        (((continuousOn_one_add_rpow ν le_rfl).mono Icc_subset_Ici_self).mul
          (hγ.w11.continuousOn.mono Icc_subset_Ici_self)).mul
          ((hv_cont.mono Icc_subset_Ici_self).norm.pow 2)
      exact hcont_T.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      have hftc := hlamE_w11.integral_eq_sub le_rfl hT0
      have hint_tot := hlamE_w11.intervalIntegrable le_rfl hT0
      have hint_E' : IntervalIntegrable
          (fun t ↦ ν * (1 + t) ^ (ν - 1) * energyFn ι A F u t) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0).mpr
          (h_lam'E_int.mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self))
      have hint_diss : IntervalIntegrable
          (fun t ↦ (1 + t) ^ ν * γ t * ‖solVelH ι u t‖ ^ 2) volume 0 T :=
        ((((continuousOn_one_add_rpow ν le_rfl).mono Icc_subset_Ici_self).mul
          (hγ.w11.continuousOn.mono Icc_subset_Ici_self)).mul
          ((hv_cont.mono Icc_subset_Ici_self).norm.pow 2)).intervalIntegrable_of_Icc hT0
      have hint_g : IntervalIntegrable (fun t ↦ (1 + t) ^ ν * ⟪g t, solVelH ι u t⟫_ℝ) volume 0 T :=
        ((hint_tot.sub hint_E').add hint_diss).congr fun _ _ ↦ by ring
      have h_split : (1 + (T : ℝ)) ^ ν * energyFn ι A F u T - energyFn ι A F u 0 =
          (∫ t in (0 : ℝ)..T, ν * (1 + t) ^ (ν - 1) * energyFn ι A F u t) -
            (∫ t in (0 : ℝ)..T, (1 + t) ^ ν * γ t * ‖solVelH ι u t‖ ^ 2) +
            ∫ t in (0 : ℝ)..T, (1 + t) ^ ν * ⟪g t, solVelH ι u t⟫_ℝ := by
        have hsub0 : (1 + (0 : ℝ)) ^ ν * energyFn ι A F u 0 = energyFn ι A F u 0 := by simp
        have hcongr : ∫ t in (0 : ℝ)..T, (ν * (1 + t) ^ (ν - 1) * energyFn ι A F u t +
              (1 + t) ^ ν * (-γ t * ‖solVelH ι u t‖ ^ 2 + ⟪g t, solVelH ι u t⟫_ℝ)) =
            ∫ t in (0 : ℝ)..T, ((ν * (1 + t) ^ (ν - 1) * energyFn ι A F u t -
              (1 + t) ^ ν * γ t * ‖solVelH ι u t‖ ^ 2) +
              (1 + t) ^ ν * ⟪g t, solVelH ι u t⟫_ℝ) :=
          intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [← hsub0, ← hftc, hcongr, intervalIntegral.integral_add (hint_E'.sub hint_diss) hint_g,
          intervalIntegral.integral_sub hint_E' hint_diss]
      have h_E_le : ∫ t in (0 : ℝ)..T, ν * (1 + t) ^ (ν - 1) * energyFn ι A F u t ≤ I_E := by
        rw [intervalIntegral.integral_of_le hT0]
        exact setIntegral_mono_set h_lam'E_int
          ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦ mul_nonneg
            (mul_nonneg hν_pos.le (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _))
            (energyFn_nonneg (ι := ι) hne u s))
          (Ioc_subset_Icc_self.trans Icc_subset_Ici_self).eventuallySubset
      have h_g_le : ∫ t in (0 : ℝ)..T, (1 + t) ^ ν * ⟪g t, solVelH ι u t⟫_ℝ ≤
          Real.sqrt (2 * M_lamE) * IG1 := by
        have hint_rhs : IntervalIntegrable
            (fun t ↦ Real.sqrt (2 * M_lamE) * ((1 + t) ^ (ν / 2) * ‖g t‖)) volume 0 T :=
          intervalIntegrable_continuousOn_mul_integrableOn le_rfl hT0
            (continuousOn_const (c := Real.sqrt (2 * M_lamE))) hg_norm_w
        refine (intervalIntegral.integral_mono_on hT0 hint_g hint_rhs fun t ht ↦ ?_).trans ?_
        · exact rpow_mul_inner_g_vel_le hne (u := u) (g := g) ht.1 (hM_lamE t ht.1)
        · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT0]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          exact setIntegral_mono_set hg_norm_w
            ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
              mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _))
            (Ioc_subset_Icc_self.trans Icc_subset_Ici_self).eventuallySubset
      have hnorm_eq : ∫ t in (0 : ℝ)..T, ‖(1 + t) ^ ν * γ t * ‖solVelH ι u t‖ ^ 2‖ =
          ∫ t in (0 : ℝ)..T, (1 + t) ^ ν * γ t * ‖solVelH ι u t‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hT0] at ht
        exact Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)
          (hγ.nonneg ht.1)) (sq_nonneg _))
      have hT_nn : 0 ≤ (1 + (T : ℝ)) ^ ν * energyFn ι A F u T :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (energyFn_nonneg (ι := ι) hne u T)
      rw [hnorm_eq]; linarith
  have hγ_ici : IntegrableOn (fun t ↦ (1 + t) ^ ν * γ t * ‖solVelH ι u t‖ ^ 2) (Ici 0) :=
    hγ_int.congr_set_ae Ioi_ae_eq_Ici.symm
  have hcont_t0 : ContinuousOn (fun t ↦ (1 + t) ^ (ν - α) * ‖solVelH ι u t‖ ^ 2) (Icc 0 t0) :=
    ((continuousOn_one_add_rpow (ν - α) le_rfl).mono Icc_subset_Ici_self).mul
      ((hv_cont.mono Icc_subset_Ici_self).norm.pow 2)
  have hint_t0 : IntegrableOn (fun t ↦ (1 + t) ^ (ν - α) * ‖solVelH ι u t‖ ^ 2) (Icc 0 t0) :=
    hcont_t0.integrableOn_Icc
  have hint_tail : IntegrableOn (fun t ↦ (1 + t) ^ (ν - α) * ‖solVelH ι u t‖ ^ 2) (Ici t0) := by
    refine ((hγ_ici.mono_set (Ici_subset_Ici.mpr hγ.t0_nonneg)).const_mul K⁻¹).mono' ?_ ?_
    · exact ((continuousOn_one_add_rpow (ν - α) hγ.t0_nonneg).mul
        ((hv_cont.mono (Ici_subset_Ici.mpr hγ.t0_nonneg)).norm.pow 2)).aestronglyMeasurable
          measurableSet_Ici
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht_nn : 0 ≤ t := hγ.t0_nonneg.trans ht
      have h1t : 0 < 1 + t := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1t.le _) (sq_nonneg _))]
      have hlb : K * (1 + t) ^ (-α) ≤ γ t := by
        simpa only [Real.rpow_neg h1t.le, div_eq_mul_inv] using hγ.lower_bound ht
      have hpow : (1 + t) ^ (ν - α) = (1 + t) ^ ν * (1 + t) ^ (-α) := by
        rw [← Real.rpow_add h1t, sub_eq_add_neg]
      have hinv : (1 + t) ^ (ν - α) ≤ K⁻¹ * ((1 + t) ^ ν * γ t) := by
        rw [hpow, ← inv_mul_cancel_left₀ hγ.K_pos.ne' ((1 + t) ^ ν * (1 + t) ^ (-α))]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hγ.K_pos.le)
        calc K * ((1 + t) ^ ν * (1 + t) ^ (-α))
            = (1 + t) ^ ν * (K * (1 + t) ^ (-α)) := by ring
          _ ≤ (1 + t) ^ ν * γ t := mul_le_mul_of_nonneg_left hlb (Real.rpow_nonneg h1t.le _)
      calc (1 + t) ^ (ν - α) * ‖solVelH ι u t‖ ^ 2
          ≤ K⁻¹ * ((1 + t) ^ ν * γ t) * ‖solVelH ι u t‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
        _ = K⁻¹ * ((1 + t) ^ ν * γ t * ‖solVelH ι u t‖ ^ 2) := by ring
  have hunion : Ici (0 : ℝ) ⊆ Icc 0 t0 ∪ Ici t0 := fun t ht ↦ by
    rcases le_or_gt t t0 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h.le
  exact (hint_t0.union hint_tail).mono_set hunion

private lemma energy_decay_and_dissipation_pos {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ}
    {K t0 α ν : ℝ} {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty)
    (hν_pos : 0 < ν) (hν_lt : ν < 1 + α)
    (hg_l1 : IntegrableOn (fun t ↦ (1 + t) ^ (ν / 2) • g t) (Ici 0))
    (hH_or_L2 : (∃ M : ℝ, ∀ t ≥ 0, ‖ι (u t)‖ ≤ M) ∨
      IntegrableOn (fun t ↦ (1 + t) ^ (ν + α) * ‖g t‖ ^ 2) (Ici 0))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    IntegrableOn (fun t ↦ (1 + t) ^ (ν - α) * ‖solVelH ι u t‖ ^ 2) (Ici 0) ∧
      Tendsto (fun t ↦ (1 + t) ^ ν * energyFn ι A F u t) atTop (𝓝 0) := by
  have := hsol.energySolutionClass.completeSpace_V
  have := hsol.energySolutionClass.completeSpace_H
  have hg_norm_w : IntegrableOn (fun t ↦ (1 + t) ^ (ν / 2) * ‖g t‖) (Ici 0) := by
    refine hg_l1.norm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp ht]) _)]
  have hg_l1_0 : IntegrableOn g (Ici 0) := by
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ici 0)) := by
      have hsm : AEStronglyMeasurable (fun t ↦ (1 + t) ^ (-(ν / 2)) •
          ((1 + t) ^ (ν / 2) • g t)) (volume.restrict (Ici 0)) :=
        ((continuousOn_one_add_rpow (-(ν / 2)) le_rfl).aestronglyMeasurable
          measurableSet_Ici).smul hg_l1.aestronglyMeasurable
      refine hsm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have h1t : 0 < 1 + t := by linarith [mem_Ici.mp ht]
      rw [smul_smul, ← Real.rpow_add h1t, neg_add_cancel, Real.rpow_zero, one_smul]
    refine Integrable.mono' hg_norm_w hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have h1t : 1 ≤ 1 + t := by linarith [mem_Ici.mp ht]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow h1t (by linarith))
  have hg_loc : ∀ T > 0, IntegrableOn g (Ioo 0 T) := fun T _ ↦
    hg_l1_0.mono_set (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)
  have hE_w11 := hsol.isLocallyW11On_energyFn hA.symm hF hγ.w11.continuousOn hg_loc
  have hlamE_w11 := (isLocallyW11On_one_add_rpow ν).mul_real hE_w11
  have ⟨u_bar, hu_bar⟩ := hne
  obtain ⟨hμ_pos, t1, t2, t3, t4, ht0_1, ht1_2, ht2_3, ht3_4, ht1, ht2, ht3, ht4⟩ :=
    exists_thresholds_pos hγ hν_pos hν_lt
  have hAt_le := at_le_quarter_lamE (ι := ι) (u := u) (u_bar := u_bar) hγ hne hν_pos
    (ht0_1.trans ht1_2) ht2_3 ht2 ht3
  obtain ⟨MB, hMB⟩ := bt_bddAbove hγ hsol.energySolutionClass hν_pos hν_lt hμ_pos ht0_1
    (ht1_2.trans (ht2_3.trans ht3_4)) hg_l1_0 hg_norm_w hH_or_L2 u_bar ht4
  obtain ⟨C1, hC1_nn, hmaster⟩ := master_integral_ineq_pos hγ hA hF hne hu_bar hν_pos ht0_1
    (ht1_2.trans ht2_3) ht3_4 hg_l1_0 hg_norm_w hsol ht1 hAt_le hMB
  obtain ⟨M_lamE, _, hM_lamE⟩ := sup_lam_mul_energyFn_bound hne hν_pos
    (hγ.t0_nonneg.trans ht0_1) (ht1_2.trans (ht2_3.trans ht3_4)) hC1_nn hE_w11.continuousOn
    hg_norm_w hmaster
  have h_lam'E_int := integrableOn_lam'_mul_energyFn hne hν_pos (hγ.t0_nonneg.trans ht0_1)
    (ht1_2.trans (ht2_3.trans ht3_4)) hE_w11.continuousOn hg_norm_w hM_lamE hmaster
  have hdiss := integrableOn_dissipation_pos hγ hne hsol.energySolutionClass hν_pos
    hlamE_w11 hg_norm_w hM_lamE h_lam'E_int
  have hlim := tendsto_lam_mul_energyFn_zero hne (fun t ht ↦ hγ.nonneg ht) hν_pos
    hlamE_w11 hg_norm_w hM_lamE h_lam'E_int
  exact ⟨hdiss, hlim⟩

/-- Polynomial energy decay and weighted velocity dissipation: for any `ν ∈ [0, 1 + α)`, if
`(1 + t)^{\nu / 2} • g ∈ L¹([0, ∞); H)` and either `ι ∘ u ∈ L^\infty([0, ∞); H)` or
`(1 + t)^{\nu + α} ‖g‖^2 ∈ L¹([0, ∞))`, then
`(1 + t)^{\nu - α} ‖solVelH ι u‖^2 ∈ L¹([0, ∞))` and `(1 + t)^\nu \mathcal{E}(t) → 0` and
`t^\nu \mathcal{E}(t) → 0` as `t → ∞`. -/
theorem energy_decay_and_dissipation {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ}
    {K t0 α ν : ℝ} {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty)
    (hν_nn : 0 ≤ ν) (hν_lt : ν < 1 + α)
    (hg_l1 : IntegrableOn (fun t ↦ (1 + t) ^ (ν / 2) • g t) (Ici 0))
    (hH_or_L2 : (∃ M : ℝ, ∀ t ≥ 0, ‖ι (u t)‖ ≤ M) ∨
      IntegrableOn (fun t ↦ (1 + t) ^ (ν + α) * ‖g t‖ ^ 2) (Ici 0))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    IntegrableOn (fun t ↦ (1 + t) ^ (ν - α) * ‖solVelH ι u t‖ ^ 2) (Ici 0) ∧
      Tendsto (fun t ↦ (1 + t) ^ ν * energyFn ι A F u t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ t ^ ν * energyFn ι A F u t) atTop (𝓝 0) := by
  rcases hν_nn.eq_or_lt with rfl | hν_pos
  · have hg0 : IntegrableOn g (Ici 0) := by
      refine hg_l1.congr (Eventually.of_forall fun t ↦ ?_)
      simp [zero_div, Real.rpow_zero, one_smul]
    obtain ⟨hdiss, hlim⟩ := energy_decay_and_dissipation_zero hγ hA hF hne hg0 hsol
    refine ⟨?_, ?_, ?_⟩
    · refine hdiss.congr (Eventually.of_forall fun t ↦ ?_)
      simp [zero_sub]
    · refine hlim.congr fun t ↦ ?_
      simp [Real.rpow_zero, one_mul]
    · refine hlim.congr fun t ↦ ?_
      simp [Real.rpow_zero, one_mul]
  · obtain ⟨hdiss, hlim⟩ :=
      energy_decay_and_dissipation_pos hγ hA hF hne hν_pos hν_lt hg_l1 hH_or_L2 hsol
    exact ⟨hdiss, hlim, tendsto_rpow_mul_energyFn_of_tendsto_one_add_rpow_mul hν_nn
      (fun t _ ↦ energyFn_nonneg hne u t) hlim⟩

end PositiveCase

end Papers.arxiv_1608_08760

end
