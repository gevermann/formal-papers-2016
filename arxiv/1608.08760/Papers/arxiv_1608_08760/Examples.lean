module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mounir Balti and Ramzi May, "Asymptotic for a semilinear hyperbolic equation with asymptotically
vanishing damping term, convex potential, and integrable source", arXiv:1608.08760v2,
https://arxiv.org/abs/1608.08760. Original paper copyright (c) 2016 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_1608_08760.MainTheorems

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Joint Intended-Domain Realization (`arXiv:1608.08760v2`)

Concrete non-degenerate realization of a dynamic solution to `(E_α)` on the infinite-dimensional
real Hilbert space `L²((0, 1))`, verifying that all standing and local hypotheses of Theorems
1.1–1.4 (`MainTheorems.lean`) are jointly consistent and simultaneously inhabited with nonzero
damping, convex potential, velocity, and source.

## Main declarations

- `mainTheorems_joint_witness`: dynamic trajectory in `L²((0, 1))` witnessing all four main
  theorems (`weak_tendsto_and_energy_decay_of_bddAbove`,
  `bdd_and_weak_tendsto_and_energy_decay_of_integrable`, `tendsto_of_even_potential`,
  `tendsto_of_nonempty_interior_argMinSet`).

## Source correspondence

- `main.tex` (Section 1, Theorems `\label{th1}`–`\label{th4}`,
  lines 158–203): `mainTheorems_joint_witness`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_1608_08760

section JointWitness

private lemma continuousOn_one_add_rpow_witness (r : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (1 + t) ^ r) (Ici 0) :=
  ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn fun t ht ↦
    Or.inl (by dsimp; linarith [mem_Ici.mp ht])

private lemma integrableOn_one_add_rpow_lt_neg_one {r : ℝ} (hr : r < -1) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ r) (Ici 0) := by
  have hr1 : r + 1 < 0 := by linarith
  have hr1_ne : r + 1 ≠ 0 := hr1.ne
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ r) (Ici 0) :=
    continuousOn_one_add_rpow_witness r
  have hIoi : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ r) (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (-(r + 1))⁻¹ 0 (fun N : ℕ ↦ ?_)
      tendsto_natCast_atTop_atTop ?_
    · exact (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards with N
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hnorm_eq : ∫ t in (0 : ℝ)..(N : ℝ), ‖(1 + t) ^ r‖ =
          ∫ t in (0 : ℝ)..(N : ℝ), (1 + t) ^ r := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hN] at ht
        exact Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)
      have hftc : ∫ t in (0 : ℝ)..(N : ℝ), (1 + t) ^ r =
          (1 + (N : ℝ)) ^ (r + 1) / (r + 1) - (1 + (0 : ℝ)) ^ (r + 1) / (r + 1) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s ↦ (1 + s) ^ (r + 1) / (r + 1)) (fun s hs ↦ ?_)
          ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hN)
        rw [uIcc_of_le hN] at hs
        have h1s : 0 < 1 + s := by linarith [hs.1]
        have hd := (((hasDerivAt_id' s).const_add 1).rpow_const (p := r + 1)
          (Or.inl h1s.ne')).div_const (r + 1)
        refine hd.congr_deriv ?_
        rw [one_mul, mul_div_cancel_left₀ _ hr1_ne, add_sub_cancel_right]
      have hN_nn : 0 ≤ (1 + (N : ℝ)) ^ (r + 1) := Real.rpow_nonneg (by linarith) _
      have h1_eq : (1 + (0 : ℝ)) ^ (r + 1) / (r + 1) = -(-(r + 1))⁻¹ := by
        rw [add_zero, Real.one_rpow, one_div, neg_inv, neg_neg]
      have h_nonpos : (1 + (N : ℝ)) ^ (r + 1) / (r + 1) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hN_nn hr1.le
      rw [hnorm_eq, hftc, h1_eq]
      linarith
  exact hIoi.congr_set_ae Ioi_ae_eq_Ici.symm

private lemma witness_hasFDerivAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) :
    HasFDerivAt (fun v : H ↦ (max (‖v‖ - 1) 0) ^ 2)
      ((2 * max (‖x‖ - 1) 0 / ‖x‖) • innerSL ℝ x) x := by
  by_cases hx_lt : ‖x‖ < 1
  · have hmem : ball (0 : H) 1 ∈ 𝓝 x := isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff])
    have hev : (fun v : H ↦ (max (‖v‖ - 1) 0) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with v hv
      rw [mem_ball_zero_iff] at hv
      rw [max_eq_right (by linarith), sq, mul_zero]
    have hzero : 2 * max (‖x‖ - 1) 0 / ‖x‖ = 0 := by
      rw [max_eq_right (by linarith), mul_zero, zero_div]
    rw [hzero, zero_smul]
    exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  · push Not at hx_lt
    rcases hx_lt.eq_or_lt with hx_eq | hx_gt
    · have hzero : 2 * max (‖x‖ - 1) 0 / ‖x‖ = 0 := by
        rw [← hx_eq, sub_self, max_self, mul_zero, zero_div]
      rw [hzero, zero_smul, hasFDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : H) hc] with h hh
      rw [mem_ball_zero_iff] at hh
      have hle : max (‖x + h‖ - 1) 0 ≤ ‖h‖ := by
        refine max_le ?_ (norm_nonneg h)
        have htri := norm_add_le x h
        linarith
      have hsq : (max (‖x + h‖ - 1) 0) ^ 2 ≤ ‖h‖ ^ 2 :=
        pow_le_pow_left₀ (le_max_right _ _) hle 2
      have h0 : (max (‖x‖ - 1) 0) ^ 2 = 0 := by rw [← hx_eq, sub_self, max_self]; norm_num
      rw [h0, sub_zero, zero_apply, sub_zero, Real.norm_of_nonneg (sq_nonneg _)]
      calc (max (‖x + h‖ - 1) 0) ^ 2 ≤ ‖h‖ ^ 2 := hsq
        _ = ‖h‖ * ‖h‖ := sq _
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
    · have hnorm_sq : HasFDerivAt (fun v : H ↦ ‖v‖ ^ 2) (2 • innerSL ℝ x) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have hnorm := hnorm_sq.sqrt (pow_ne_zero 2 (by linarith))
      have hnorm' : HasFDerivAt (fun v : H ↦ ‖v‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
        refine (hnorm.congr_of_eventuallyEq (Eventually.of_forall fun v ↦
          (Real.sqrt_sq (norm_nonneg v)).symm)).congr_fderiv ?_
        rw [Real.sqrt_sq (norm_nonneg x), one_div, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
        congr 1
        norm_num
        field_simp [show ‖x‖ ≠ 0 by linarith]
      have hsub : HasFDerivAt (fun v : H ↦ ‖v‖ - 1) (‖x‖⁻¹ • innerSL ℝ x) x :=
        hnorm'.sub_const 1
      have hsq : HasFDerivAt (fun v : H ↦ (‖v‖ - 1) ^ 2)
          ((2 * (‖x‖ - 1) * ‖x‖⁻¹) • innerSL ℝ x) x := by
        have h := hsub.pow 2
        refine h.congr_fderiv ?_
        ext y
        simp only [smul_apply, smul_eq_mul]
        ring
      have hmem : {v : H | 1 < ‖v‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hx_gt
      have hev : (fun v : H ↦ (max (‖v‖ - 1) 0) ^ 2) =ᶠ[𝓝 x] fun v ↦ (‖v‖ - 1) ^ 2 := by
        filter_upwards [hmem] with v hv
        rw [max_eq_left (by linarith : 0 ≤ ‖v‖ - 1)]
      have hcoef : 2 * max (‖x‖ - 1) 0 / ‖x‖ = 2 * (‖x‖ - 1) * ‖x‖⁻¹ := by
        rw [max_eq_left (by linarith : 0 ≤ ‖x‖ - 1), div_eq_mul_inv]
      rw [hcoef]
      exact hsq.congr_of_eventuallyEq hev

private lemma witness_continuous_f {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Continuous (fun x : H ↦ (2 * max (‖x‖ - 1) 0 / ‖x‖) • innerSL ℝ x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx_lt : ‖x‖ < 1
  · have hmem : ball (0 : H) 1 ∈ 𝓝 x := isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff])
    refine (continuousAt_const (y := (0 : StrongDual ℝ H))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with v hv
    rw [mem_ball_zero_iff] at hv
    rw [max_eq_right (by linarith), mul_zero, zero_div, zero_smul]
  · push Not at hx_lt
    have hnorm_ne : ‖x‖ ≠ 0 := by linarith
    have hcoef : ContinuousAt (fun v : H ↦ 2 * max (‖v‖ - 1) 0 / ‖v‖) x :=
      ((continuousAt_const.mul ((continuousAt_id.norm.sub continuousAt_const).max
        continuousAt_const)).div continuousAt_id.norm hnorm_ne)
    exact hcoef.smul (innerSL ℝ (E := H)).continuous.continuousAt

private lemma witness_isConvexPotential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsConvexPotential (fun x : H ↦ (2 * max (‖x‖ - 1) 0 / ‖x‖) • innerSL ℝ x)
      (fun v : H ↦ (max (‖v‖ - 1) 0) ^ 2) := by
  let f : H → StrongDual ℝ H := fun x ↦ (2 * max (‖x‖ - 1) 0 / ‖x‖) • innerSL ℝ x
  let F : H → ℝ := fun v ↦ (max (‖v‖ - 1) 0) ^ 2
  have hf_cont : Continuous f := witness_continuous_f
  have hF_c1 : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_hasFDerivAt]
    exact ⟨f, hf_cont, fun x ↦ witness_hasFDerivAt x⟩
  have hF_conv : ConvexOn ℝ univ F := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, F]
    have htri : max (‖a • x + b • y‖ - 1) 0 ≤
        a * max (‖x‖ - 1) 0 + b * max (‖y‖ - 1) 0 := by
      have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
        calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
          _ = a * ‖x‖ + b * ‖y‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have h2 : ‖a • x + b • y‖ - 1 ≤ a * (‖x‖ - 1) + b * (‖y‖ - 1) := by linarith
      have h3 : a * (‖x‖ - 1) + b * (‖y‖ - 1) ≤ a * max (‖x‖ - 1) 0 + b * max (‖y‖ - 1) 0 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      exact max_le (h2.trans h3)
        (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    have hsq1 : (max (‖a • x + b • y‖ - 1) 0) ^ 2 ≤
        (a * max (‖x‖ - 1) 0 + b * max (‖y‖ - 1) 0) ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) htri 2
    have hsq2 : (a * max (‖x‖ - 1) 0 + b * max (‖y‖ - 1) 0) ^ 2 ≤
        a * (max (‖x‖ - 1) 0) ^ 2 + b * (max (‖y‖ - 1) 0) ^ 2 := by
      let p := max (‖x‖ - 1) 0
      let q := max (‖y‖ - 1) 0
      have hid : a * p ^ 2 + b * q ^ 2 - (a * p + b * q) ^ 2 = a * b * (p - q) ^ 2 := by
        calc a * p ^ 2 + b * q ^ 2 - (a * p + b * q) ^ 2
            = (a + b) * (a * p ^ 2 + b * q ^ 2) - (a * p + b * q) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (p - q) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (p - q) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    exact hsq1.trans hsq2
  refine ⟨hf_cont, hF_c1, hF_conv, fun u v ↦ ?_⟩
  rw [(witness_hasFDerivAt u).fderiv]

private lemma witness_isDamping :
    IsDamping (fun t : ℝ ↦ (1 + t) ^ (-(1 / 2 : ℝ)))
      (fun t : ℝ ↦ -(1 / 2 : ℝ) * (1 + t) ^ (-(3 / 2 : ℝ))) 1 0 (1 / 2) := by
  refine ⟨by norm_num, by norm_num, zero_lt_one, le_rfl, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · simpa only [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num] using
      isLocallyW11On_one_add_rpow (-(1 / 2 : ℝ))
  · exact Real.rpow_nonneg (by linarith) _
  · have h1t : 0 < 1 + t := by linarith
    rw [one_div, ← Real.rpow_neg h1t.le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hev : (fun s : ℝ ↦ (1 + s) ^ (1 / 2 : ℝ) * (1 + s) ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 t]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_Ioi (a := (-1 : ℝ))).mem_nhds
          (mem_Ioi.mpr (by linarith [mem_Ioi.mp ht]))] with s hs
      have h1s : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
      rw [← Real.rpow_add h1s, add_neg_cancel, Real.rpow_zero]
    rw [hev.deriv_eq, deriv_const]

/-- Joint non-vacuity realization on the infinite-dimensional real Hilbert space `L²((0, 1))`
simultaneously satisfying all hypotheses of Theorems 1.1–1.4 with nontrivial damping, convex
potential, velocity, and source, and witnessing all four theorem conclusions. -/
theorem mainTheorems_joint_witness :
    let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let ι : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)
    let A : Lp ℝ 2 μ →L[ℝ] StrongDual ℝ (Lp ℝ 2 μ) := 0
    let F : Lp ℝ 2 μ → ℝ := fun v ↦ (max (‖v‖ - 1) 0) ^ 2
    let f : Lp ℝ 2 μ → StrongDual ℝ (Lp ℝ 2 μ) :=
      fun x ↦ (2 * max (‖x‖ - 1) 0 / ‖x‖) • innerSL ℝ x
    let γ : ℝ → ℝ := fun t ↦ (1 + t) ^ (-(1 / 2 : ℝ))
    let γ' : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * (1 + t) ^ (-(3 / 2 : ℝ))
    ∃ (e₀ : Lp ℝ 2 μ) (u u' : ℝ → Lp ℝ 2 μ) (u'' g : ℝ → Lp ℝ 2 μ),
      ‖e₀‖ = 1 ∧ ¬ FiniteDimensional ℝ (Lp ℝ 2 μ) ∧
      Function.Injective ι ∧
      IsDamping γ γ' 1 0 (1 / 2) ∧
      IsSemiCoercive ι A ∧
      IsConvexPotential f F ∧
      HasInterpolationP ι ∧
      (∀ v : Lp ℝ 2 μ, potential A F (-v) = potential A F v) ∧
      (interior (argMinSet (potential A F))).Nonempty ∧
      IntegrableOn (fun t ↦ (1 + t) ^ (1 / 2 : ℝ) • g t) (Ici 0) ∧
      IntegrableOn (fun t ↦ (1 + t) ^ (3 * (1 / 2 : ℝ)) * ‖g t‖ ^ 2) (Ici 0) ∧
      IntegrableOn (fun t ↦ (1 + t) ^ (2 * (1 / 2 : ℝ) + 1) * ‖g t‖ ^ 2) (Ici 0) ∧
      (∃ M : ℝ, ∀ t ≥ 0, ‖ι (u t)‖ ≤ M) ∧
      IsDampedHyperbolicSol ι γ A f g u u' u'' ∧
      u' 0 ≠ 0 ∧ g 0 ≠ 0 ∧ γ 0 ≠ 0 ∧
      ((∃ u_inf ∈ argMinSet (potential A F),
        Tendsto (fun t ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (u t)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) u_inf))) ∧
        Tendsto (fun t ↦ (1 + t) ^ (2 * (1 / 2 : ℝ)) * energyFn ι A F u t) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ t ^ (2 * (1 / 2 : ℝ)) * energyFn ι A F u t) atTop (𝓝 0)) ∧
      ((∃ M : ℝ, ∀ t ≥ 0, ‖ι (u t)‖ ≤ M) ∧
        (∃ u_inf ∈ argMinSet (potential A F),
          Tendsto (fun t ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (u t)) atTop
            (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) u_inf))) ∧
        Tendsto (fun t ↦ (1 + t) ^ (2 * (1 / 2 : ℝ)) * energyFn ι A F u t) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ t ^ (2 * (1 / 2 : ℝ)) * energyFn ι A F u t) atTop (𝓝 0)) ∧
      (∃ u_inf ∈ argMinSet (potential A F), Tendsto u atTop (𝓝 u_inf)) ∧
      (∃ u_inf ∈ argMinSet (potential A F), Tendsto u atTop (𝓝 u_inf)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let ι : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)
  let A : Lp ℝ 2 μ →L[ℝ] StrongDual ℝ (Lp ℝ 2 μ) := 0
  let F : Lp ℝ 2 μ → ℝ := fun v ↦ (max (‖v‖ - 1) 0) ^ 2
  let f : Lp ℝ 2 μ → StrongDual ℝ (Lp ℝ 2 μ) :=
    fun x ↦ (2 * max (‖x‖ - 1) 0 / ‖x‖) • innerSL ℝ x
  let γ : ℝ → ℝ := fun t ↦ (1 + t) ^ (-(1 / 2 : ℝ))
  let γ' : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * (1 + t) ^ (-(3 / 2 : ℝ))
  have hμ_Ioo : μ (Ioo (0 : ℝ) 1) = 1 := by
    simp [μ, Measure.restrict_apply measurableSet_Ioo, Real.volume_Ioo]
  let e₀ : Lp ℝ 2 μ :=
    indicatorConstLp 2 (s := Ioo (0 : ℝ) 1) measurableSet_Ioo (by simp [hμ_Ioo]) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Measure.real, hμ_Ioo]
  have h_inf_dim : ¬ FiniteDimensional ℝ (Lp ℝ 2 μ) := by
    intro hfd
    let S : ℕ → Set ℝ := fun n ↦ Ico (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
    have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun _ ↦ measurableSet_Ico
    have hS_sub : ∀ n : ℕ, S n ⊆ Ioo 0 1 := fun n x hx ↦ by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact ⟨h1.trans_le hx.1, hx.2.trans_le h2⟩
    have hS_ne_top : ∀ n : ℕ, μ (S n) ≠ ∞ := fun n ↦ by
      have hle : μ (S n) ≤ μ (Ioo 0 1) := measure_mono (hS_sub n)
      exact (hle.trans_lt (by rw [hμ_Ioo]; exact ENNReal.one_lt_top)).ne
    let v : ℕ → Lp ℝ 2 μ := fun n ↦ indicatorConstLp 2 (hS_meas n) (hS_ne_top n) (1 : ℝ)
    have hv_ne : ∀ n : ℕ, v n ≠ 0 := fun n h0 ↦ by
      have hn : ‖v n‖ = 0 := by rw [h0, norm_zero]
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul] at hn
      have hpos : 0 < μ.real (S n) := by
        rw [Measure.real, show μ = volume.restrict (Ioo (0 : ℝ) 1) from rfl,
          Measure.restrict_apply (hS_meas n), inter_eq_left.mpr (hS_sub n),
          Real.volume_Ico, ENNReal.toReal_ofReal]
        · exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
        · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
      exact (Real.rpow_pos_of_pos hpos _).ne' hn
    have hv_orth : ∀ i j : ℕ, i ≠ j → ⟪v i, v j⟫_ℝ = 0 := fun i j hij ↦ by
      rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
      have hdisj : S i ∩ S j = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Ico, mem_empty_iff_false, iff_false, S]
        rintro ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
        rcases lt_or_gt_of_ne hij with h | h
        · have hij' : (i : ℝ) + 2 ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : i + 2 ≤ j + 1)
          have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) :=
            one_div_le_one_div_of_le (by positivity) hij'
          linarith
        · have hij' : (j : ℝ) + 2 ≤ (i : ℝ) + 1 := by exact_mod_cast (by omega : j + 2 ≤ i + 1)
          have hle : 1 / ((i : ℝ) + 1) ≤ 1 / ((j : ℝ) + 2) :=
            one_div_le_one_div_of_le (by positivity) hij'
          linarith
      simp [hdisj]
    have hli : LinearIndependent ℝ v := linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne hv_orth
    have : ¬ LinearIndependent ℝ v := fun h ↦ by
      let f_emb : Fin (Module.finrank ℝ (Lp ℝ 2 μ) + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
      have hli_sub := h.comp f_emb f_emb.injective
      have hcard' := hli_sub.fintype_card_le_finrank
      simp only [Fintype.card_fin] at hcard'
      omega
    exact this hli
  let φ : ℝ → ℝ := fun t ↦ 1 + (1 + t) ^ (-4 : ℝ)
  let φ' : ℝ → ℝ := fun t ↦ -4 * (1 + t) ^ (-5 : ℝ)
  let φ'' : ℝ → ℝ := fun t ↦ 20 * (1 + t) ^ (-6 : ℝ)
  let u : ℝ → Lp ℝ 2 μ := fun t ↦ φ t • e₀
  let u' : ℝ → Lp ℝ 2 μ := fun t ↦ φ' t • e₀
  let u'' : ℝ → Lp ℝ 2 μ := fun t ↦ φ'' t • e₀
  let g_coef : ℝ → ℝ := fun t ↦
    20 * (1 + t) ^ (-6 : ℝ) - 4 * (1 + t) ^ (-(11 / 2 : ℝ)) + 2 * (1 + t) ^ (-4 : ℝ)
  let g : ℝ → Lp ℝ 2 μ := fun t ↦ g_coef t • e₀
  have hSemi : IsSemiCoercive ι A := by
    rw [isSemiCoercive_iff]
    refine ⟨fun _ _ ↦ rfl, fun _ ↦ le_rfl, 1, 1, zero_le_one, zero_lt_one, fun v ↦ ?_⟩
    simp [ι, A]
  have hConv : IsConvexPotential f F := witness_isConvexPotential
  have hP : HasInterpolationP ι := fun ε hε ↦ ⟨1, zero_lt_one, fun v ↦ by
    have hdual : ‖ι.gelfandDual (ι v)‖ = ‖v‖ := by
      refine le_antisymm ?_ ?_
      · calc ‖ι.gelfandDual (ι v)‖ ≤ ‖ι.gelfandDual‖ * ‖ι v‖ := ι.gelfandDual.le_opNorm _
          _ = ‖ι‖ * ‖ι v‖ := by rw [ι.norm_gelfandDual]
          _ ≤ 1 * ‖v‖ := mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
              fun x ↦ by simp [ι]) le_rfl (norm_nonneg _) zero_le_one
          _ = ‖v‖ := one_mul _
      · rcases eq_or_ne v 0 with rfl | hv_ne
        · simp
        · have hle := (ι.gelfandDual (ι v)).le_opNorm v
          rw [ι.gelfandDual_apply] at hle
          simp only [ι, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, sq,
            Real.norm_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg v))] at hle
          exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv_ne)
    rw [hdual, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _))⟩
  have hEven : ∀ v : Lp ℝ 2 μ, potential A F (-v) = potential A F v := fun v ↦ by
    simp [potential_apply, A, F]
  have hInt_ne : (interior (argMinSet (potential A F))).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨ball (0 : Lp ℝ 2 μ) 1, fun v hv ↦ ?_, isOpen_ball,
      mem_ball_self zero_lt_one⟩⟩
    rw [mem_argMinSet_iff_forall_le]
    intro w
    rw [mem_ball_zero_iff] at hv
    simp only [potential_apply, A, zero_apply, mul_zero, zero_add, F]
    rw [max_eq_right (by linarith), zero_pow (by norm_num)]
    exact sq_nonneg _
  have hφ_w11 : IsLocallyW11On φ φ' := by
    have h1 := (isLocallyW11On_const (1 : ℝ)).add (isLocallyW11On_one_add_rpow (-4 : ℝ))
    have heq : ((fun _ : ℝ ↦ (0 : ℝ)) + fun t : ℝ ↦ (-4 : ℝ) * (1 + t) ^ ((-4 : ℝ) - 1)) = φ' := by
      ext t
      simp only [Pi.add_apply, zero_add, φ', show (-4 : ℝ) - 1 = -5 by norm_num]
    rwa [heq] at h1
  have hφ'_w11 : IsLocallyW11On φ' φ'' := by
    simpa only [φ', φ'', show (-5 : ℝ) - 1 = -6 by norm_num,
      show (-4 : ℝ) * (-5 : ℝ) = 20 by norm_num] using
      isLocallyW11On_const_mul_one_add_rpow (-4 : ℝ) (-5 : ℝ)
  have hu_w11 : IsLocallyW11On u u' :=
    hφ_w11.comp_clm (ContinuousLinearMap.toSpanSingleton ℝ e₀)
  have hu'_w11 : IsLocallyW11On u' u'' :=
    hφ'_w11.comp_clm (ContinuousLinearMap.toSpanSingleton ℝ e₀)
  have hu_vel : ∀ t ≥ 0, solVelH ι u t = u' t := fun t ht ↦ by
    have h := (eq_solVelH_of_isLocallyW11On_ae_eq (ι := ι) hu_w11 hu'_w11.continuousOn
      (Eventually.of_forall fun _ ↦ rfl) ht).symm
    simpa only [ι, ContinuousLinearMap.id_apply] using h
  have hsol : IsDampedHyperbolicSol ι γ A f g u u' u'' := by
    refine ⟨⟨hu_w11, ?_, ?_⟩, ?_⟩
    · exact hu'_w11.congr_on_Ici fun t ht ↦ hu_vel t ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hu_vel t ht.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_nn : 0 ≤ t := ht.le
      have h1t : 0 < 1 + t := by linarith
      have hφ_gt : 1 < φ t := by
        dsimp only [φ]
        linarith [Real.rpow_pos_of_pos h1t (-4 : ℝ)]
      have hnorm_u : ‖u t‖ = φ t := by
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (by linarith), he₀_norm, mul_one]
      have hf_eq : f (u t) = ι.gelfandDual ((2 * (1 + t) ^ (-4 : ℝ)) • e₀) := by
        ext w
        dsimp only [f, u]
        rw [smul_apply, smul_eq_mul, hnorm_u,
          max_eq_left (by linarith : 0 ≤ φ t - 1),
          show φ t - 1 = (1 + t) ^ (-4 : ℝ) by dsimp [φ]; ring,
          innerSL_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial,
          ι.gelfandDual_apply, ContinuousLinearMap.id_apply, inner_smul_left,
          starRingEnd_apply, star_trivial]
        have hφ_ne : φ t ≠ 0 := by linarith
        field_simp [hφ_ne]
      have hγφ : γ t * φ' t = -4 * (1 + t) ^ (-(11 / 2 : ℝ)) := by
        dsimp only [γ, φ']
        have hpow : (1 + t) ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-5 : ℝ) = (1 + t) ^ (-(11 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1t]; congr 1; norm_num
        rw [← mul_assoc, mul_comm ((1 + t) ^ (-(1 / 2 : ℝ))) (-4 : ℝ), mul_assoc, hpow]
      rw [hu_vel t ht_nn, hf_eq, show A (u t) = 0 from zero_apply _, zero_add, ← map_add]
      congr 1
      dsimp only [u'', u', g, g_coef]
      rw [smul_smul, hγφ, ← add_smul, ← add_smul]
      congr 1
      dsimp only [φ'']
      ring
  have hg_coef_le : ∀ t ≥ 0, |g_coef t| ≤ 26 * (1 + t) ^ (-4 : ℝ) := fun t ht ↦ by
    have h1t : 1 ≤ 1 + t := by linarith
    have h6 : (1 + t) ^ (-6 : ℝ) ≤ (1 + t) ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1t (by norm_num)
    have h11 : (1 + t) ^ (-(11 / 2 : ℝ)) ≤ (1 + t) ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1t (by norm_num)
    dsimp only [g_coef]
    calc |20 * (1 + t) ^ (-6 : ℝ) - 4 * (1 + t) ^ (-(11 / 2 : ℝ)) + 2 * (1 + t) ^ (-4 : ℝ)|
        ≤ |20 * (1 + t) ^ (-6 : ℝ) - 4 * (1 + t) ^ (-(11 / 2 : ℝ))| +
            |2 * (1 + t) ^ (-4 : ℝ)| := abs_add_le _ _
      _ ≤ |20 * (1 + t) ^ (-6 : ℝ)| + |4 * (1 + t) ^ (-(11 / 2 : ℝ))| +
            |2 * (1 + t) ^ (-4 : ℝ)| := add_le_add (abs_sub _ _) le_rfl
      _ = 20 * (1 + t) ^ (-6 : ℝ) + 4 * (1 + t) ^ (-(11 / 2 : ℝ)) + 2 * (1 + t) ^ (-4 : ℝ) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
            abs_of_nonneg (by positivity)]
      _ ≤ 20 * (1 + t) ^ (-4 : ℝ) + 4 * (1 + t) ^ (-4 : ℝ) + 2 * (1 + t) ^ (-4 : ℝ) := by
          gcongr
      _ = 26 * (1 + t) ^ (-4 : ℝ) := by ring
  have hg_cont : ContinuousOn g (Ici 0) := by
    have hgc : ContinuousOn g_coef (Ici 0) :=
      (((continuousOn_one_add_rpow_witness (-6)).const_mul 20).sub
        ((continuousOn_one_add_rpow_witness (-(11 / 2 : ℝ))).const_mul 4)).add
        ((continuousOn_one_add_rpow_witness (-4)).const_mul 2)
    exact hgc.smul continuousOn_const
  have hg1 : IntegrableOn (fun t ↦ (1 + t) ^ (1 / 2 : ℝ) • g t) (Ici 0) := by
    have hint := (integrableOn_one_add_rpow_lt_neg_one (r := -(7 / 2 : ℝ)) (by norm_num)).const_mul
      26
    refine hint.mono'
      (((continuousOn_one_add_rpow_witness (1 / 2)).smul hg_cont).aestronglyMeasurable
        measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have h1t : 0 < 1 + t := by linarith [mem_Ici.mp ht]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h1t.le _), norm_smul, he₀_norm, mul_one,
      Real.norm_eq_abs]
    calc (1 + t) ^ (1 / 2 : ℝ) * |g_coef t|
        ≤ (1 + t) ^ (1 / 2 : ℝ) * (26 * (1 + t) ^ (-4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hg_coef_le t ht) (Real.rpow_nonneg h1t.le _)
      _ = 26 * ((1 + t) ^ (1 / 2 : ℝ) * (1 + t) ^ (-4 : ℝ)) := by ring
      _ = 26 * (1 + t) ^ (-(7 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1t]; congr 2; norm_num
  have hg2_2α1 : IntegrableOn (fun t ↦ (1 + t) ^ (2 * (1 / 2 : ℝ) + 1) * ‖g t‖ ^ 2) (Ici 0) := by
    have hint := (integrableOn_one_add_rpow_lt_neg_one (r := -6) (by norm_num)).const_mul (26 ^ 2)
    refine hint.mono' ((((continuousOn_one_add_rpow_witness (2 * (1 / 2 : ℝ) + 1)).mul
        (hg_cont.norm.pow 2)).aestronglyMeasurable measurableSet_Ici)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have h1t : 0 < 1 + t := by linarith [mem_Ici.mp ht]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1t.le _) (sq_nonneg _))]
    have hnorm_g : ‖g t‖ = |g_coef t| := by
      dsimp only [g]; rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    rw [hnorm_g]
    have hsq : |g_coef t| ^ 2 ≤ 26 ^ 2 * (1 + t) ^ (-8 : ℝ) := by
      calc |g_coef t| ^ 2 ≤ (26 * (1 + t) ^ (-4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hg_coef_le t ht) 2
        _ = 26 ^ 2 * ((1 + t) ^ (-4 : ℝ)) ^ 2 := by ring
        _ = 26 ^ 2 * (1 + t) ^ (-8 : ℝ) := by
            rw [← Real.rpow_natCast ((1 + t) ^ (-4 : ℝ)) 2, ← Real.rpow_mul h1t.le]; norm_num
    calc (1 + t) ^ (2 * (1 / 2 : ℝ) + 1) * |g_coef t| ^ 2
        ≤ (1 + t) ^ (2 * (1 / 2 : ℝ) + 1) * (26 ^ 2 * (1 + t) ^ (-8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg h1t.le _)
      _ = 26 ^ 2 * ((1 + t) ^ (2 * (1 / 2 : ℝ) + 1) * (1 + t) ^ (-8 : ℝ)) := by ring
      _ = 26 ^ 2 * (1 + t) ^ (-6 : ℝ) := by
          rw [← Real.rpow_add h1t]; congr 2; norm_num
  have hg2_3α : IntegrableOn (fun t ↦ (1 + t) ^ (3 * (1 / 2 : ℝ)) * ‖g t‖ ^ 2) (Ici 0) := by
    have hint := (integrableOn_one_add_rpow_lt_neg_one (r := -(13 / 2 : ℝ)) (by norm_num)).const_mul
      (26 ^ 2)
    refine hint.mono' ((((continuousOn_one_add_rpow_witness (3 * (1 / 2 : ℝ))).mul
        (hg_cont.norm.pow 2)).aestronglyMeasurable measurableSet_Ici)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have h1t : 0 < 1 + t := by linarith [mem_Ici.mp ht]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1t.le _) (sq_nonneg _))]
    have hnorm_g : ‖g t‖ = |g_coef t| := by
      dsimp only [g]; rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    rw [hnorm_g]
    have hsq : |g_coef t| ^ 2 ≤ 26 ^ 2 * (1 + t) ^ (-8 : ℝ) := by
      calc |g_coef t| ^ 2 ≤ (26 * (1 + t) ^ (-4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hg_coef_le t ht) 2
        _ = 26 ^ 2 * ((1 + t) ^ (-4 : ℝ)) ^ 2 := by ring
        _ = 26 ^ 2 * (1 + t) ^ (-8 : ℝ) := by
            rw [← Real.rpow_natCast ((1 + t) ^ (-4 : ℝ)) 2, ← Real.rpow_mul h1t.le]; norm_num
    calc (1 + t) ^ (3 * (1 / 2 : ℝ)) * |g_coef t| ^ 2
        ≤ (1 + t) ^ (3 * (1 / 2 : ℝ)) * (26 ^ 2 * (1 + t) ^ (-8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg h1t.le _)
      _ = 26 ^ 2 * ((1 + t) ^ (3 * (1 / 2 : ℝ)) * (1 + t) ^ (-8 : ℝ)) := by ring
      _ = 26 ^ 2 * (1 + t) ^ (-(13 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1t]; congr 2; norm_num
  have hH_bdd : ∃ M : ℝ, ∀ t ≥ 0, ‖ι (u t)‖ ≤ M := ⟨2, fun t ht ↦ by
    have h1t : 1 ≤ 1 + t := by linarith
    have hpow : (1 + t) ^ (-4 : ℝ) ≤ 1 := by
      rw [show (-4 : ℝ) = -(4 : ℝ) by norm_num, Real.rpow_neg (by linarith), inv_le_one_iff₀]
      right; exact Real.one_le_rpow h1t (by norm_num)
    have hpow_nn : 0 ≤ (1 + t) ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith) _
    dsimp only [ι, ContinuousLinearMap.id_apply, u, φ]
    rw [norm_smul, Real.norm_of_nonneg (by linarith), he₀_norm, mul_one]
    linarith⟩
  have hu'0 : u' 0 ≠ 0 := fun h0 ↦ by
    have hn : ‖u' 0‖ = 0 := by rw [h0, norm_zero]
    dsimp only [u', φ'] at hn
    rw [norm_smul, he₀_norm, mul_one] at hn
    norm_num at hn
  have hg0 : g 0 ≠ 0 := fun h0 ↦ by
    have hn : ‖g 0‖ = 0 := by rw [h0, norm_zero]
    dsimp only [g, g_coef] at hn
    rw [norm_smul, he₀_norm, mul_one] at hn
    norm_num at hn
  have hγ0 : γ 0 ≠ 0 := by norm_num [γ]
  have h_th1 := weak_tendsto_and_energy_decay_of_bddAbove Function.injective_id witness_isDamping
    hSemi hConv ⟨_, interior_subset hInt_ne.some_mem⟩ hg1 hH_bdd hsol
  have h_th2 := bdd_and_weak_tendsto_and_energy_decay_of_integrable Function.injective_id
    witness_isDamping hSemi hConv ⟨_, interior_subset hInt_ne.some_mem⟩ hg1 hg2_3α hsol
  have h_th3 := tendsto_of_even_potential Function.injective_id witness_isDamping hSemi
    hConv hEven hg1 hg2_2α1 hsol
  have h_th4 := tendsto_of_nonempty_interior_argMinSet Function.injective_id
    witness_isDamping hSemi hConv hInt_ne hg1 hH_bdd hsol
  exact ⟨e₀, u, u', u'', g, he₀_norm, h_inf_dim, Function.injective_id, witness_isDamping,
    hSemi, hConv, hP, hEven, hInt_ne, hg1, hg2_3α, hg2_2α1, hH_bdd, hsol, hu'0, hg0, hγ0,
    h_th1, h_th2, h_th3, h_th4⟩

end JointWitness

end Papers.arxiv_1608_08760

end
