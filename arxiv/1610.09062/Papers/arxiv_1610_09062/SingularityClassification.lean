module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huyuan Chen, Feng Zhou, "Isolated
   singularities of positive solutions for Choquard equations in sublinear case",
   arXiv:1610.09062, https://arxiv.org/abs/1610.09062. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_09062.Classification
public import Papers.arxiv_1610_09062.Defs
public import Papers.arxiv_1610_09062.GreenPotential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_1610_09062.BrezisLionsHelpers
import Papers.arxiv_1610_09062.GreenKernel
import Papers.arxiv_1610_09062.Nonexistence
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.RadialPrimitive
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Singularity Classification Preliminaries (Lemma 3.1 & Punctured Helmholtz `L¹_loc`)

This module establishes the Section 3.1 local-integrability and exterior-decay ingredients
(Lemma 3.1, Eq. (3.3)) for Huyuan Chen and Feng Zhou, *"Isolated
singularities of positive solutions for Choquard equations in sublinear case"*, `arXiv:1610.09062`,
in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Theorem 1.2
is proved in `ClassificationTheorems.lean`.

## Main declarations

* `tendsto_rieszPotentialReal_cocompact_of_integrable`: decay of `I_α[u^p](x)` as `‖x‖ → ∞` when
  `u(x) → 0` and `u^p ∈ L¹(ℝ^N)`.
* `locallyIntegrable_of_punctured_helmholtz_nonneg`: local `L¹` integrability of `u` and `f` near an
  isolated singularity for nonnegative solutions of `-Δ u + u = f` on `ℝ^N \ {0}`.
* `locallyIntegrable_and_bdd_far_nonlinearity`,
  `locallyIntegrable_and_bdd_far_nonlinearity_of_integrable`: Lemma 3.1 (Eq. (3.3)), proving
  `u ∈ L¹_loc(ℝ^N)`, `I_α[u^p] u^q ∈ L¹_loc(ℝ^N) ∩ L^∞(ℝ^N \ B_1(0))`, and
  `I_α[u^p](x) → 0` at infinity.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Lemma 3.1, Eq. (3.3)):
  `tendsto_rieszPotentialReal_cocompact_of_integrable`,
  `locallyIntegrable_of_punctured_helmholtz_nonneg`,
  `locallyIntegrable_and_bdd_far_nonlinearity`,
  `locallyIntegrable_and_bdd_far_nonlinearity_of_integrable`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace

section RieszDecayAtInfinityL1

private lemma ae_ne_zeroSC {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

private lemma ae_nonneg_rpowSC {N : ℕ} (hN : 0 < N) (p : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ u y ^ p :=
  (ae_ne_zeroSC hN).mono fun y hy ↦ Real.rpow_nonneg (hnn y hy) p

private lemma tendsto_setIntegral_compl_closedBall_of_integrable {N : ℕ} (_hN : 3 ≤ N)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_nn : ∀ᵐ y ∂volume, 0 ≤ g y)
    (hg_int : Integrable g volume) :
    Tendsto (fun n : ℕ ↦
      ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) ((n : ℝ) + 2))ᶜ, g y)
      atTop (𝓝 0) := by
  classical
  have h_eq : ∀ n : ℕ,
      ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) ((n : ℝ) + 2))ᶜ, g y =
      ∫ y, ((closedBall (0 : EuclideanSpace ℝ (Fin N)) ((n : ℝ) + 2))ᶜ).indicator g y :=
    fun n ↦ (integral_indicator isClosed_closedBall.measurableSet.compl).symm
  simp_rw [h_eq]
  rw [← integral_zero (EuclideanSpace ℝ (Fin N)) ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence (bound := g)
    (fun n ↦ hg_int.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet.compl)
    hg_int (fun n ↦ hg_nn.mono fun y hy ↦ ?_) ?_
  · have hnn_ind :
        0 ≤ ((closedBall (0 : EuclideanSpace ℝ (Fin N)) ((n : ℝ) + 2))ᶜ).indicator g y :=
      Set.indicator_nonneg (fun _ _ ↦ hy) y
    rw [Real.norm_of_nonneg hnn_ind]
    by_cases hyc : y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin N)) ((n : ℝ) + 2))ᶜ
    · simp [hyc]
    · simp [hyc, hy]
  · filter_upwards with y
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt ‖y‖
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
    have hmem : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ((n : ℝ) + 2) := by
      rw [mem_closedBall_zero_iff]
      have : ‖y‖ < (n : ℝ) := lt_of_lt_of_le hn₀ (by exact_mod_cast hn)
      linarith
    simp [hmem]

private lemma isRieszIntegrableAt_of_ball_bdd_of_integrableSC {N : ℕ}
    {α r M : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_int : Integrable g volume)
    (x : EuclideanSpace ℝ (Fin N))
    (hg_near : ∀ᵐ y ∂volume.restrict (ball x r), |g y| ≤ M) :
    IsRieszIntegrableAt α g x := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  rw [isRieszIntegrableAt_iff]
  have hk_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (α - (N : ℝ))) volume :=
    (continuous_const.sub continuous_id).norm.measurable.pow_const _ |>.aestronglyMeasurable
  have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖x - y‖ ^ (α - (N : ℝ)) * g y) (ball x r) volume := by
    have hint_k := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume)
      (s := α - (N : ℝ)) (by rw [hfin]; linarith) x (R := r)
    refine (hint_k.mul_const M).mono' (hk_meas.restrict.mul hg_int.aestronglyMeasurable.restrict) ?_
    filter_upwards [hg_near] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg (norm_nonneg _) _)
  have h2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖x - y‖ ^ (α - (N : ℝ)) * g y) (ball x r)ᶜ volume := by
    refine (hg_int.integrableOn.norm.const_mul (r ^ (α - (N : ℝ)))).mono'
      (hk_meas.restrict.mul hg_int.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hxy_ge : r ≤ ‖x - y‖ := by
      have h := hy; rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at h
      rwa [norm_sub_rev] at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hr hxy_ge (by linarith)) (abs_nonneg _)
  rw [← integrableOn_univ, ← union_compl_self (ball x r)]
  exact h1.union h2

/-- Decay at infinity of `I_α[u^p](x)` when `u(x) → 0` as `‖x‖ → ∞` and `u^p ∈ L¹(ℝ^N)`. -/
theorem tendsto_rieszPotentialReal_cocompact_of_integrable {N : ℕ} {α p : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp : 0 < p) (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (_hu_cont : ContinuousOn u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (hup_int : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume)
    (hu_tend : Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0)) :
    Tendsto (rieszPotentialReal α (fun y ↦ u y ^ p))
      (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
  have hNpos : 0 < N := by omega
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])
  rw [tendsto_cocompact_iff_forall_norm_le]
  intro ε hε
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_setIntegral_compl_closedBall_of_integrable hN (ae_nonneg_rpowSC hNpos p hnn) hup_int)
    (ε / 3) (by positivity)
  let R₁ : ℝ := (n₁ : ℝ) + 2
  have hR₁_tail : ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R₁)ᶜ, u y ^ p < ε / 3 := by
    have h0 : |∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R₁)ᶜ, u y ^ p| < ε / 3 := by
      simpa [R₁, Real.dist_eq, sub_zero] using hn₁ n₁ le_rfl
    have hnn_int : 0 ≤ ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R₁)ᶜ, u y ^ p :=
      setIntegral_nonneg_of_ae (ae_nonneg_rpowSC hNpos p hnn)
    rwa [abs_of_nonneg hnn_int] at h0
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_pos : 0 < V₁ := TauCeti.volume_real_unitBall_pos N
  let C_ball : ℝ := (N : ℝ) * V₁ / α
  have hC_ball : 0 < C_ball := by positivity
  let δ : ℝ := (ε / (3 * C_ball)) ^ (1 / p)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨R₂, hR₂_pos, hR₂⟩ := tendsto_cocompact_iff_forall_norm_le.mp hu_tend δ hδ_pos
  have hup_far : ∀ y : EuclideanSpace ℝ (Fin N), R₂ ≤ ‖y‖ → u y ^ p ≤ ε / (3 * C_ball) := by
    intro y hy
    have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR₂_pos hy)
    have hlt : u y < δ := (abs_lt.mp (by simpa using hR₂ y hy)).2
    calc u y ^ p ≤ δ ^ p := Real.rpow_le_rpow (hnn y hy0) hlt.le hp.le
      _ = ε / (3 * C_ball) := by
          dsimp [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  let M₁ : ℝ := ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin N)) R₁, u y ^ p
  have hM₁_nn : 0 ≤ M₁ := setIntegral_nonneg_of_ae (ae_nonneg_rpowSC hNpos p hnn)
  have ht1 : Tendsto (fun r : ℝ ↦ (r / 2) ^ (α - (N : ℝ)) * M₁) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (r / 2) ^ (-((N : ℝ) - α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < (N : ℝ) - α)).comp
        (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹))
    simpa [sub_eq_add_neg, neg_sub] using h1.mul_const M₁
  obtain ⟨R₃, hR₃⟩ := Metric.tendsto_atTop.mp ht1 (ε / 3) (by positivity)
  refine ⟨max (2 * R₁) (max (R₂ + 2) (max R₃ 4)), by positivity, fun x hx ↦ ?_⟩
  have hx2R₁ : 2 * R₁ ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hxR₂ : R₂ + 2 ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxR₃ : R₃ ≤ ‖x‖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hx4 : 4 ≤ ‖x‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hint_x : IsRieszIntegrableAt α (fun y ↦ u y ^ p) x := by
    refine isRieszIntegrableAt_of_ball_bdd_of_integrableSC (M := ε / (3 * C_ball))
      hα₀ hαN zero_lt_one hup_int x ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_ne_zeroSC hNpos)] with y hy hy0
    have hxy : ‖y - x‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy
    rw [norm_sub_rev] at hxy
    have hy_ge : R₂ ≤ ‖y‖ := by
      have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; linarith
    rw [abs_of_nonneg (Real.rpow_nonneg (hnn y hy0) _)]
    exact hup_far y hy_ge
  rw [isRieszIntegrableAt_iff] at hint_x
  let S₁ : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 R₁
  let S₂ : Set (EuclideanSpace ℝ (Fin N)) := ball x 1
  let S₃ : Set (EuclideanSpace ℝ (Fin N)) := (S₁ ∪ S₂)ᶜ
  have hS₁_m : MeasurableSet S₁ := measurableSet_closedBall
  have hS₂_m : MeasurableSet S₂ := measurableSet_ball
  have hS₃_m : MeasurableSet S₃ := (hS₁_m.union hS₂_m).compl
  have hdisj12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
    have h1 : ‖y‖ ≤ R₁ := mem_closedBall_zero_iff.mp hy1
    have h2 : ‖y - x‖ < 1 := mem_ball_iff_norm.mp hy2
    rw [norm_sub_rev] at h2
    have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this
    linarith [show 2 ≤ R₁ by dsimp [R₁]; linarith]
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := disjoint_compl_right
  have hsplit : rieszPotentialReal α (fun y ↦ u y ^ p) x =
      (∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p) +
      (∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p) +
      (∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p) := by
    rw [rieszPotentialReal_def, ← setIntegral_univ, ← union_compl_self (S₁ ∪ S₂),
      setIntegral_union hdisj123 hS₃_m hint_x.integrableOn hint_x.integrableOn,
      setIntegral_union hdisj12 hS₂_m hint_x.integrableOn hint_x.integrableOn]
  have hI₁ : ∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p < ε / 3 := by
    have hle : ∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p ≤
        (‖x‖ / 2) ^ (α - (N : ℝ)) * M₁ := by
      calc ∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p
          ≤ ∫ y in S₁, (‖x‖ / 2) ^ (α - (N : ℝ)) * u y ^ p := by
            refine setIntegral_mono_ae_restrict hint_x.integrableOn
              ((hup_int.integrableOn).const_mul _) ?_
            filter_upwards [ae_restrict_mem hS₁_m, ae_restrict_of_ae (ae_ne_zeroSC hNpos)] with
              y hy hy0
            have hyR : ‖y‖ ≤ R₁ := mem_closedBall_zero_iff.mp hy
            have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
              have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; linarith
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (by positivity) hxy_ge (by linarith))
              (Real.rpow_nonneg (hnn y hy0) _)
        _ = (‖x‖ / 2) ^ (α - (N : ℝ)) * M₁ := integral_const_mul _ _
    have h0 := hR₃ ‖x‖ hxR₃
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hM₁_nn)] at h0
    linarith
  have hI₂ : ∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p ≤ ε / 3 := by
    have hint_k2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖x - y‖ ^ (α - (N : ℝ))) S₂ volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
        (by rw [hfin]; linarith) x (R := 1)
    calc ∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p
        ≤ ∫ y in S₂, (ε / (3 * C_ball)) * ‖x - y‖ ^ (α - (N : ℝ)) := by
          refine setIntegral_mono_ae_restrict hint_x.integrableOn (hint_k2.const_mul _) ?_
          filter_upwards [ae_restrict_mem hS₂_m] with y hy
          have hxy : ‖y - x‖ < 1 := mem_ball_iff_norm.mp hy
          rw [norm_sub_rev] at hxy
          have hy_ge : R₂ ≤ ‖y‖ := by
            have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; linarith
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hup_far y hy_ge) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = (ε / (3 * C_ball)) * ∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) := integral_const_mul _ _
      _ = ε / 3 := by
          rw [TauCeti.integral_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
            (by rw [hfin]; linarith) zero_le_one x, hfin, Real.one_rpow,
            show (N : ℝ) + (α - (N : ℝ)) = α by ring]
          change (ε / (3 * ((N : ℝ) * V₁ / α))) * ((N : ℝ) * V₁ * (1 / α)) = ε / 3
          field_simp [hV₁_pos.ne', hα₀.ne', (show (N : ℝ) ≠ 0 by positivity)]
  have hI₃ : ∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p < ε / 3 := by
    have hsub3 : S₃ ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R₁)ᶜ :=
      compl_subset_compl.mpr Set.subset_union_left
    have hle : ∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p ≤ ∫ y in S₃, u y ^ p := by
      refine setIntegral_mono_ae_restrict hint_x.integrableOn hup_int.integrableOn ?_
      filter_upwards [ae_restrict_mem hS₃_m, ae_restrict_of_ae (ae_ne_zeroSC hNpos)] with y hy hy0
      have hxy1 : 1 ≤ ‖x - y‖ := by
        have h : y ∉ S₂ := fun hmem ↦ hy (Or.inr hmem)
        rw [mem_ball_iff_norm, norm_sub_rev, not_lt] at h; exact h
      have hk1 : ‖x - y‖ ^ (α - (N : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hxy1 (by linarith)
      exact mul_le_of_le_one_left (Real.rpow_nonneg (hnn y hy0) _) hk1
    have hle2 : ∫ y in S₃, u y ^ p ≤
        ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R₁)ᶜ, u y ^ p :=
      setIntegral_mono_set hup_int.integrableOn
        (ae_restrict_of_ae (ae_nonneg_rpowSC hNpos p hnn)) hsub3.eventuallySubset
    linarith
  have hnonneg : 0 ≤ rieszPotentialReal α (fun y ↦ u y ^ p) x :=
    rieszPotentialReal_nonneg_of_ae (ae_nonneg_rpowSC hNpos p hnn)
  rw [sub_zero, abs_of_nonneg hnonneg, hsplit]
  linarith

end RieszDecayAtInfinityL1

section PuncturedHelmholtzL1Loc

private lemma instNontrivialSC {N : ℕ} (hN : 0 < N) : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hN])

private lemma norm_smul_sphereSC {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ = s := by
  rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs]

private lemma smul_sphere_ne_zeroSC {N : ℕ} {s : ℝ} (hs : 0 < s)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    s • (θ : EuclideanSpace ℝ (Fin N)) ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_smul_sphereSC hs.le θ).symm ▸ hs.ne')

private lemma continuous_mul_cutoffSC {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {g χ : EuclideanSpace ℝ (Fin N) → ℝ} (hg : ContinuousOn g Ω) (hχ : Continuous χ)
    (hχΩ : tsupport χ ⊆ Ω) : Continuous (fun x ↦ g x * χ x) := by
  rw [← continuousOn_univ]
  have hc1 : ContinuousOn (fun x ↦ g x * χ x) Ω := hg.mul hχ.continuousOn
  have hc2 : ContinuousOn (fun x ↦ g x * χ x) (tsupport χ)ᶜ :=
    (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hun : (Ω : Set (EuclideanSpace ℝ (Fin N))) ∪ (tsupport χ)ᶜ = univ :=
    eq_univ_iff_forall.mpr fun x ↦ by
      classical
      exact if hx : x ∈ tsupport χ then Or.inl (hχΩ hx) else Or.inr hx
  rw [← hun]; exact hc1.union_of_isOpen hc2 Ω.isOpen (isClosed_tsupport χ).isOpen_compl

private lemma intervalIntegral_le_of_sub_nonnegSC {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hf : ContinuousOn f (Icc a c)) (hnn : ∀ x ∈ Icc a c, 0 ≤ f x) :
    (∫ x in a..b, f x ≤ ∫ x in a..c, f x) ∧ (∫ x in b..c, f x ≤ ∫ x in a..c, f x) := by
  have hi1 := (hf.mono (Icc_subset_Icc_right hbc)).intervalIntegrable_of_Icc hab (μ := volume)
  have hi2 := (hf.mono (Icc_subset_Icc_left hab)).intervalIntegrable_of_Icc hbc (μ := volume)
  have hsp := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hn1 := intervalIntegral.integral_nonneg (μ := volume) hab
    fun x hx ↦ hnn x (Icc_subset_Icc_right hbc hx)
  have hn2 := intervalIntegral.integral_nonneg (μ := volume) hbc
    fun x hx ↦ hnn x (Icc_subset_Icc_left hab hx)
  exact ⟨by linarith, by linarith⟩

private def sphereMeanSC {N : ℕ} (w : EuclideanSpace ℝ (Fin N) → ℝ) (r : ℝ) : ℝ :=
  ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, w (r • (θ : EuclideanSpace ℝ (Fin N)))
    ∂volume.toSphere

private lemma sphereMeanSC_nonneg {N : ℕ} {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ w x) {r : ℝ} (hr : 0 < r) :
    0 ≤ sphereMeanSC w r :=
  integral_nonneg fun θ ↦ hw _ (smul_sphere_ne_zeroSC hr θ)

private lemma continuousOn_sphereMeanSC {N : ℕ} (hN : 3 ≤ N)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : ContinuousOn w ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N)))) :
    ContinuousOn (sphereMeanSC w) (Ioi 0) := by
  have := instNontrivialSC (show 0 < N by omega)
  intro r₀ (hr₀ : 0 < r₀)
  let a : ℝ := r₀ / 2; let b : ℝ := r₀ + 1
  have ha : 0 < a := half_pos hr₀
  let K : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 b \ ball 0 a
  have hK_sub : K ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun y hy ↦
    mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
      have h1 : a ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hy.2
      linarith))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall 0 b).diff isOpen_ball).exists_bound_of_continuousOn
    (hw.mono hK_sub)
  have hcont_on : ContinuousOn (sphereMeanSC w) (Ioo a b) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ M)
      (fun r hr ↦ ?_)
      (fun r hr ↦ ae_of_all _ fun θ ↦ hM _ ⟨mem_closedBall_zero_iff.mpr
        ((norm_smul_sphereSC (ha.trans hr.1).le θ).symm ▸ hr.2.le), by
        simpa [mem_ball, dist_zero_right, not_lt, norm_smul_sphereSC (ha.trans hr.1).le θ] using
          hr.1.le⟩)
      (integrable_const M)
      (ae_of_all _ fun θ ↦ ?_)
    · have hc : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
          r • (θ : EuclideanSpace ℝ (Fin N))) :=
        (continuous_const_smul r).comp continuous_subtype_val
      exact (hw.comp_continuous hc fun θ ↦
        mem_compl_singleton_iff.mpr (smul_sphere_ne_zeroSC (ha.trans hr.1) θ)).aestronglyMeasurable
    · have hray : Continuous (fun s : ℝ ↦ s • (θ : EuclideanSpace ℝ (Fin N))) :=
        continuous_id.smul continuous_const
      exact hw.comp hray.continuousOn fun s (hs : s ∈ Ioo a b) ↦
        mem_compl_singleton_iff.mpr (smul_sphere_ne_zeroSC (ha.trans hs.1) θ)
  exact (hcont_on.continuousAt (Ioo_mem_nhds (by dsimp [a]; linarith)
    (by dsimp [b]; linarith))).continuousWithinAt

private lemma exists_contDiffOn_sphereMeanSC {N : ℕ} (hN : 3 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N)))) :
    ContDiffOn ℝ 2 (sphereMeanSC u) (Ioi 0) := by
  have := instNontrivialSC (show 0 < N by omega)
  let g₁ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ :=
    fun r θ ↦ fderiv ℝ u (r • (θ : EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N))
  let g₂ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ :=
    fun r θ ↦ fderiv ℝ (fderiv ℝ u) (r • (θ : EuclideanSpace ℝ (Fin N)))
      (θ : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin N))
  have hu1_cd : ContDiffOn ℝ 1 (fderiv ℝ u) ({0}ᶜ) :=
    hu_cd.fderiv_of_isOpen isOpen_compl_singleton (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hu1_cont : ContinuousOn (fderiv ℝ u) ({0}ᶜ) := hu1_cd.continuousOn
  have hu2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ u)) ({0}ᶜ) :=
    (hu1_cd.fderiv_of_isOpen isOpen_compl_singleton
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hg_cont : ∀ r₀ ∈ Ioi (0 : ℝ), ∃ a b : ℝ, 0 < a ∧ a < r₀ ∧ r₀ < b ∧
      ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
        (∀ r ∈ Ioo a b, ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          ‖u (r • (θ : EuclideanSpace ℝ (Fin N)))‖ ≤ M₀ ∧ ‖g₁ r θ‖ ≤ M₁ ∧ ‖g₂ r θ‖ ≤ M₂) ∧
        (∀ r ∈ Ioo a b, ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          HasDerivAt (fun s ↦ u (s • (θ : EuclideanSpace ℝ (Fin N)))) (g₁ r θ) r ∧
          HasDerivAt (fun s ↦ g₁ s θ) (g₂ r θ) r) := by
    intro r₀ (hr₀ : 0 < r₀)
    let a : ℝ := r₀ / 2; let b : ℝ := r₀ + 1
    have ha : 0 < a := half_pos hr₀
    let K : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 b \ ball 0 a
    have hK_sub : K ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun y hy ↦
      mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
        have h1 : a ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hy.2
        linarith))
    have hK_cp : IsCompact K := (isCompact_closedBall 0 b).diff (isOpen_ball (x := 0) (ε := a))
    obtain ⟨C₀, hC₀⟩ := hK_cp.exists_bound_of_continuousOn (hu_cd.continuousOn.mono hK_sub)
    obtain ⟨C₁, hC₁⟩ := hK_cp.exists_bound_of_continuousOn (hu1_cont.mono hK_sub)
    let F₂ : EuclideanSpace ℝ (Fin N) × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ :=
      fun p ↦ fderiv ℝ (fderiv ℝ u) p.1 (p.2 : EuclideanSpace ℝ (Fin N))
        (p.2 : EuclideanSpace ℝ (Fin N))
    have hF₂_cont : ContinuousOn F₂ (K ×ˢ Set.univ) := by
      have hp1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
          fderiv ℝ (fderiv ℝ u) p.1) (K ×ˢ Set.univ) :=
        (hu2_cont.mono hK_sub).comp continuousOn_fst (fun _ hp ↦ hp.1)
      have hp2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
          (p.2 : EuclideanSpace ℝ (Fin N))) (K ×ˢ Set.univ) :=
        (continuous_subtype_val.comp continuous_snd).continuousOn
      exact (hp1.clm_apply hp2).clm_apply hp2
    obtain ⟨C₂, hC₂⟩ := (hK_cp.prod isCompact_univ).exists_bound_of_continuousOn hF₂_cont
    refine ⟨a, b, ha, by dsimp [a]; linarith, by dsimp [b]; linarith,
      max C₀ 0, max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
      fun r hr θ ↦ ?_, fun r hr θ ↦ ?_⟩
    · have hθ : ‖(θ : EuclideanSpace ℝ (Fin N))‖ = 1 := norm_eq_of_mem_sphere θ
      have hn := norm_smul_sphereSC (ha.trans hr.1).le θ
      have hmem : r • (θ : EuclideanSpace ℝ (Fin N)) ∈ K :=
        ⟨mem_closedBall_zero_iff.mpr (by rw [hn]; exact hr.2.le),
          by simpa [mem_ball, dist_zero_right, not_lt, hn] using hr.1.le⟩
      refine ⟨(hC₀ _ hmem).trans (le_max_left _ _), ?_, ?_⟩
      · calc ‖g₁ r θ‖ ≤ ‖fderiv ℝ u (r • (θ : EuclideanSpace ℝ (Fin N)))‖ *
              ‖(θ : EuclideanSpace ℝ (Fin N))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ max C₁ 0 := by
              rw [hθ, mul_one]; exact (hC₁ _ hmem).trans (le_max_left _ _)
      · exact (hC₂ (r • (θ : EuclideanSpace ℝ (Fin N)), θ)
          ⟨hmem, Set.mem_univ θ⟩).trans (le_max_left _ _)
    · have hne := smul_sphere_ne_zeroSC (ha.trans hr.1) θ
      have hray : HasDerivAt (fun s : ℝ ↦ s • (θ : EuclideanSpace ℝ (Fin N)))
          (θ : EuclideanSpace ℝ (Fin N)) r := by
        simpa using (hasDerivAt_id r).smul_const (θ : EuclideanSpace ℝ (Fin N))
      have hd1 := ((hu_cd.differentiableOn (by simp)).differentiableAt
        (isOpen_compl_singleton.mem_nhds hne)).hasFDerivAt.comp_hasDerivAt r hray
      have hd2 := ((hu1_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds hne)).hasFDerivAt.comp_hasDerivAt r hray
      exact ⟨hd1, by simpa [g₁, g₂] using
        (hd2.clm_apply (hasDerivAt_const r (θ : EuclideanSpace ℝ (Fin N))))⟩
  have hu_meas : ∀ {r : ℝ}, 0 < r → AEStronglyMeasurable
      (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        u (r • (θ : EuclideanSpace ℝ (Fin N)))) volume.toSphere := fun hr ↦
    (hu_cd.continuousOn.comp_continuous ((continuous_const_smul _).comp continuous_subtype_val)
      fun θ ↦ mem_compl_singleton_iff.mpr (smul_sphere_ne_zeroSC hr θ)).aestronglyMeasurable
  have hg1_meas : ∀ {r : ℝ}, 0 < r → AEStronglyMeasurable (g₁ r) volume.toSphere := fun hr ↦
    ((continuous_fst.clm_apply continuous_snd).comp
      ((hu1_cont.comp_continuous ((continuous_const_smul _).comp continuous_subtype_val)
        fun θ ↦ mem_compl_singleton_iff.mpr (smul_sphere_ne_zeroSC hr θ)).prodMk
        continuous_subtype_val)).aestronglyMeasurable
  have hg2_meas : ∀ {r : ℝ}, 0 < r → AEStronglyMeasurable (g₂ r) volume.toSphere := fun hr ↦
    ((continuous_fst.clm_apply continuous_snd).comp
      ((((continuous_fst.clm_apply continuous_snd).comp
        ((hu2_cont.comp_continuous ((continuous_const_smul _).comp continuous_subtype_val)
          fun θ ↦ mem_compl_singleton_iff.mpr (smul_sphere_ne_zeroSC hr θ)).prodMk
          continuous_subtype_val))).prodMk continuous_subtype_val)).aestronglyMeasurable
  have hd1_all : ∀ r₀ ∈ Ioi (0 : ℝ), HasDerivAt (sphereMeanSC u)
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, g₁ r₀ θ ∂volume.toSphere) r₀ := by
    intro r₀ hr₀
    obtain ⟨a, b, ha, har₀, hr₀b, M₀, M₁, _, _, _, _, hbnd, hder⟩ := hg_cont r₀ hr₀
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) ↦
        u (r • (θ : EuclideanSpace ℝ (Fin N))))
      (Ioo_mem_nhds har₀ hr₀b)
      (Filter.mem_of_superset (Ioo_mem_nhds har₀ hr₀b) fun r hr ↦ hu_meas (ha.trans hr.1))
      ((integrable_const M₀).mono' (hu_meas hr₀)
        (ae_of_all _ fun θ ↦ (hbnd r₀ ⟨har₀, hr₀b⟩ θ).1))
      (hg1_meas hr₀) (ae_of_all _ fun θ r hr ↦ (hbnd r hr θ).2.1) (integrable_const M₁)
      (ae_of_all _ fun θ r hr ↦ (hder r hr θ).1)).2
  have hd2_all : ∀ r₀ ∈ Ioi (0 : ℝ),
      HasDerivAt (fun r ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        g₁ r θ ∂volume.toSphere)
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, g₂ r₀ θ ∂volume.toSphere) r₀ ∧
      ContinuousAt (fun r ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        g₂ r θ ∂volume.toSphere) r₀ := by
    intro r₀ hr₀
    obtain ⟨a, b, ha, har₀, hr₀b, _, M₁, M₂, _, _, _, hbnd, hder⟩ := hg_cont r₀ hr₀
    have hd2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := g₁)
      (Ioo_mem_nhds har₀ hr₀b)
      (Filter.mem_of_superset (Ioo_mem_nhds har₀ hr₀b) fun r hr ↦ hg1_meas (ha.trans hr.1))
      ((integrable_const M₁).mono' (hg1_meas hr₀)
        (ae_of_all _ fun θ ↦ (hbnd r₀ ⟨har₀, hr₀b⟩ θ).2.1))
      (hg2_meas hr₀) (ae_of_all _ fun θ r hr ↦ (hbnd r hr θ).2.2) (integrable_const M₂)
      (ae_of_all _ fun θ r hr ↦ (hder r hr θ).2)).2
    have hcont_on : ContinuousOn (fun r ↦ ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        g₂ r θ ∂volume.toSphere) (Ioo a b) :=
      continuousOn_of_dominated (bound := fun _ ↦ M₂) (fun r hr ↦ hg2_meas (ha.trans hr.1))
        (fun r hr ↦ ae_of_all _ fun θ ↦ (hbnd r hr θ).2.2) (integrable_const M₂)
        (ae_of_all _ fun θ x hx ↦ by
          have hray : ContinuousOn (fun s : ℝ ↦ s • (θ : EuclideanSpace ℝ (Fin N))) (Ioo a b) :=
            (continuous_id.smul continuous_const).continuousOn
          have hu2_ray : ContinuousOn (fun s ↦ fderiv ℝ (fderiv ℝ u)
              (s • (θ : EuclideanSpace ℝ (Fin N)))) (Ioo a b) :=
            hu2_cont.comp hray fun s hs ↦ mem_compl_singleton_iff.mpr
              (smul_sphere_ne_zeroSC (ha.trans hs.1) θ)
          have hθc : ContinuousOn (fun _ : ℝ ↦ (θ : EuclideanSpace ℝ (Fin N))) (Ioo a b) :=
            continuousOn_const
          exact ((hu2_ray.clm_apply hθc).clm_apply hθc).continuousWithinAt hx)
    exact ⟨hd2, hcont_on.continuousAt (Ioo_mem_nhds har₀ hr₀b)⟩
  let G₁ : ℝ → ℝ := fun r ↦
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, g₁ r θ ∂volume.toSphere
  have hG₁_cd : ContDiffOn ℝ 1 G₁ (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1) by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun r hr ↦ (hd2_all r hr).1.differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), contDiffOn_zero.mpr fun r hr ↦ ?_⟩
    exact ((hd2_all r hr).2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun s hs ↦ (hd2_all s hs).1.deriv)
      ).continuousWithinAt
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1) by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun r hr ↦ (hd1_all r hr).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), hG₁_cd.congr fun r hr ↦ (hd1_all r hr).deriv⟩

private lemma radial_ode_sphereMeanSC {N : ℕ} (hN : 3 ≤ N)
    {u f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (hf_cont : ContinuousOn f ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (h_pde : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → -Δ u x + u x = f x) :
    ∀ s ∈ Ioi (0 : ℝ),
      -deriv (fun r : ℝ ↦ r ^ (N - 1) * deriv (sphereMeanSC u) r) s +
        s ^ (N - 1) * sphereMeanSC u s = s ^ (N - 1) * sphereMeanSC f s := by
  have hNpos : 0 < N := by omega
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  have := instNontrivialSC hNpos
  let Φ : ℝ → ℝ := sphereMeanSC u; let Ψ : ℝ → ℝ := sphereMeanSC f
  let W : ℝ → ℝ := fun r ↦ r ^ (N - 1) * deriv Φ r
  have hΦ_cd : ContDiffOn ℝ 2 Φ (Ioi 0) := exists_contDiffOn_sphereMeanSC hN hu_cd
  have hΦ1_cd : ContDiffOn ℝ 1 (deriv Φ) (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1) by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hΦ_cd; exact hΦ_cd.2.2
  have hW_cd : ContDiffOn ℝ 1 W (Ioi 0) := (contDiffOn_id.pow (N - 1)).mul hΦ1_cd
  have hW_deriv_cont : ContinuousOn (deriv W) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1) by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hW_cd; exact contDiffOn_zero.mp hW_cd.2.2
  have hΦ_cont : ContinuousOn Φ (Ioi 0) := hΦ_cd.continuousOn
  have hΨ_cont : ContinuousOn Ψ (Ioi 0) := continuousOn_sphereMeanSC hN hf_cont
  let g : ℝ → ℝ := fun s ↦ -deriv W s + s ^ (N - 1) * Φ s - s ^ (N - 1) * Ψ s
  have hg_cont : ContinuousOn g (Ioi 0) :=
    hW_deriv_cont.neg.add ((continuousOn_id.pow (N - 1)).mul hΦ_cont) |>.sub
      ((continuousOn_id.pow (N - 1)).mul hΨ_cont)
  have hae : g =ᵐ[volume.restrict (Ioi 0)] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' isOpen_Ioi.measurableSet]
    refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg_cont.locallyIntegrableOn isOpen_Ioi.measurableSet) fun φ hφ hφc hφs ↦ ?_
    simp_rw [smul_eq_mul]
    rcases Set.eq_empty_or_nonempty (tsupport φ) with hE | hNE
    · have hφ0 : φ = 0 := funext fun s ↦
        image_eq_zero_of_notMem_tsupport (by rw [hE]; exact notMem_empty s)
      simp [hφ0]
    · obtain ⟨r_min, hr_min_mem, hr_min⟩ := hφc.isCompact.exists_isMinOn hNE continuousOn_id
      obtain ⟨r_max, hr_max_mem, hr_max⟩ := hφc.isCompact.exists_isMaxOn hNE continuousOn_id
      have hr_min_pos : 0 < r_min := hφs hr_min_mem
      have hr_le : r_min ≤ r_max := hr_min hr_max_mem
      let a : ℝ := r_min / 2; let b : ℝ := r_max + 1
      have ha : 0 < a := half_pos hr_min_pos
      have hab : a < b := by dsimp [a, b]; linarith
      have hsub_icc : Icc a b ⊆ Ioi (0 : ℝ) := fun s hs ↦ lt_of_lt_of_le ha hs.1
      have hφ_sub_ab : tsupport φ ⊆ Ioo a b := fun s hs ↦
        ⟨lt_of_lt_of_le (by dsimp [a]; linarith) (hr_min hs),
          lt_of_le_of_lt (hr_max hs) (by dsimp [b]; linarith)⟩
      let ρ : ℝ → ℝ := fun t ↦ φ (√t)
      have hρ_cd : ContDiff ℝ ∞ ρ := by simpa [ρ] using Real.contDiff_div_sqrt_pow hφ hφs 0
      have hρ_supp : tsupport ρ ⊆ Icc (r_min ^ 2) (r_max ^ 2) := by
        refine (closure_mono fun t ht ↦ ?_).trans isCompact_Icc.isClosed.closure_eq.subset
        by_cases ht0 : t ≤ 0
        · exfalso; apply ht; dsimp [ρ]; rw [Real.sqrt_eq_zero_of_nonpos ht0]
          exact image_eq_zero_of_notMem_tsupport fun h ↦ (hφs h).ne' rfl
        · push Not at ht0
          have hmem_rm : √t ∈ tsupport φ := subset_tsupport φ ht
          refine ⟨?_, ?_⟩
          · rw [← Real.sq_sqrt ht0.le]; exact sq_le_sq.mpr (by
              rw [abs_of_pos hr_min_pos, abs_of_pos (Real.sqrt_pos.mpr ht0)]; exact hr_min hmem_rm)
          · rw [← Real.sq_sqrt ht0.le]; exact sq_le_sq.mpr (by
              rw [abs_of_pos (hr_min_pos.trans_le hr_le), abs_of_pos (Real.sqrt_pos.mpr ht0)]
              exact hr_max hmem_rm)
      have hρc : HasCompactSupport ρ :=
        isCompact_Icc.of_isClosed_subset (isClosed_tsupport ρ) hρ_supp
      let χ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ρ (‖x‖ ^ 2)
      have hχ_cd : ContDiff ℝ ∞ χ := hρ_cd.comp (contDiff_norm_sq ℝ)
      have hχ_supp : tsupport χ ⊆ closedBall 0 b \ ball 0 a := by
        refine (closure_mono fun x hx ↦ ?_).trans
          ((isCompact_closedBall 0 b).diff isOpen_ball).isClosed.closure_eq.subset
        have hmem := hρ_supp (subset_tsupport ρ hx); rw [mem_Icc] at hmem
        exact ⟨mem_closedBall_zero_iff.mpr
            (by dsimp [b]; nlinarith [norm_nonneg x, hr_min_pos, hr_le]),
          by rw [mem_ball_zero_iff, not_lt]; dsimp [a]; nlinarith [norm_nonneg x, hr_min_pos]⟩
      have hχc : HasCompactSupport χ :=
        ((isCompact_closedBall 0 b).diff isOpen_ball).of_isClosed_subset
          (isClosed_tsupport χ) hχ_supp
      let Ω : Opens (EuclideanSpace ℝ (Fin N)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
      have hχΩ : tsupport χ ⊆ Ω := hχ_supp.trans fun x hx ↦ by
        have h1 : a ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx.2
        exact mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by linarith))
      let χ_test : 𝓓(Ω, ℝ) := ⟨χ, hχ_cd, hχc, hχΩ⟩
      have hgreen : ∫ x, Δ χ x * u x = ∫ x, χ x * Δ u x := by
        simpa only [χ_test, smul_eq_mul, TestFunction.coe_mk] using
          ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) hu_cd χ_test
      have hΔχ : ∀ x : EuclideanSpace ℝ (Fin N),
          Δ χ x = 4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) + 2 * (N : ℝ) * deriv ρ (‖x‖ ^ 2) :=
        fun x ↦ by simpa [χ, hfin] using ((hρ_cd.of_le (by simp)).laplacian_comp_norm_sq x)
      have hint_rn : Integrable (fun x ↦ -Δ χ x * u x + χ x * u x - χ x * f x) volume := by
        have hc1 := continuous_mul_cutoffSC hu_cd.continuousOn
          (hχ_cd.of_le (by simp)).continuous_laplacian (hχΩ.trans' (tsupport_laplacian_subset χ))
        have hc2 := continuous_mul_cutoffSC hu_cd.continuousOn hχ_cd.continuous hχΩ
        have hc3 := continuous_mul_cutoffSC hf_cont hχ_cd.continuous hχΩ
        have hc_glob : Continuous (fun x ↦ -Δ χ x * u x + χ x * u x - χ x * f x) := by
          have hc_eq : (fun x ↦ -Δ χ x * u x + χ x * u x - χ x * f x) =
              fun x ↦ -(u x * Δ χ x) + u x * χ x - f x * χ x :=
            funext fun x ↦ by ring
          rw [hc_eq]
          exact (hc1.neg.add hc2).sub hc3
        have hsupp_all : tsupport (fun x ↦ -Δ χ x * u x + χ x * u x - χ x * f x) ⊆ tsupport χ := by
          refine (closure_mono fun x hx ↦ ?_).trans (isClosed_tsupport _).closure_eq.subset
          by_contra hnot
          apply hx
          simp [image_eq_zero_of_notMem_tsupport hnot,
            image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (tsupport_laplacian_subset χ h))]
        exact hc_glob.integrable_of_hasCompactSupport
          (hχc.of_isClosed_subset (isClosed_tsupport _) hsupp_all)
      have h_id_rn : ∫ x, (-Δ χ x * u x + χ x * u x - χ x * f x) = 0 := by
        have h_pt_eq : ∀ x, (-Δ χ x * u x + χ x * u x - χ x * f x) =
            -(Δ χ x * u x - χ x * Δ u x) := fun x ↦ by
          by_cases hx : x = 0
          · subst hx
            have h1 : χ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hχΩ h) rfl
            have h2 : Δ χ 0 = 0 := image_eq_zero_of_notMem_tsupport
              fun h ↦ (hχΩ (tsupport_laplacian_subset χ h)) rfl
            simp [h1, h2]
          · rw [← h_pde x hx]; ring
        simp_rw [h_pt_eq]; rw [integral_neg]
        have hc_a : Continuous (fun x ↦ Δ χ x * u x) := by
          simpa only [mul_comm] using continuous_mul_cutoffSC hu_cd.continuousOn
            (hχ_cd.of_le (by simp)).continuous_laplacian (hχΩ.trans' (tsupport_laplacian_subset χ))
        have hc_b : Continuous (fun x ↦ χ x * Δ u x) := by
          simpa only [mul_comm] using continuous_mul_cutoffSC
            (hu_cd.continuousOn_laplacian Ω.isOpen) hχ_cd.continuous hχΩ
        rw [integral_sub (hc_a.integrable_of_hasCompactSupport hχc.laplacian.mul_right)
          (hc_b.integrable_of_hasCompactSupport hχc.mul_right), hgreen, sub_self, neg_zero]
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_rn, hfin] at h_id_rn
      let ψ : ℝ → ℝ := fun r ↦ r ^ N * deriv ρ (r ^ 2)
      have hψ_cd : ContDiff ℝ ∞ ψ :=
        (contDiff_id.pow N).mul (((contDiff_infty_iff_deriv.mp hρ_cd).2).comp (contDiff_id.pow 2))
      have h_rad_eq : ∀ s ∈ Ioi (0 : ℝ),
          s ^ (N - 1) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            (-Δ χ (s • (θ : EuclideanSpace ℝ (Fin N))) * u (s • (θ : EuclideanSpace ℝ (Fin N))) +
              χ (s • (θ : EuclideanSpace ℝ (Fin N))) * u (s • (θ : EuclideanSpace ℝ (Fin N))) -
              χ (s • (θ : EuclideanSpace ℝ (Fin N))) * f (s • (θ : EuclideanSpace ℝ (Fin N))))
            ∂volume.toSphere =
          -2 * deriv ψ s * Φ s + s ^ (N - 1) * φ s * Φ s - s ^ (N - 1) * φ s * Ψ s := by
        intro s (hs : 0 < s)
        have hσ_diff : DifferentiableAt ℝ (deriv ρ) (s ^ 2) :=
          ((contDiff_infty_iff_deriv.mp hρ_cd).2.differentiable (by simp)) (s ^ 2)
        have hpow_d := TauCeti.pow_mul_add_eq_two_mul_deriv hNpos.ne' hσ_diff (fun _ _ ↦ rfl) hs
        have hc_u : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
            u (s • (θ : EuclideanSpace ℝ (Fin N)))) :=
          hu_cd.continuousOn.comp_continuous ((continuous_const_smul s).comp continuous_subtype_val)
            fun θ ↦ mem_compl_singleton_iff.mpr (smul_sphere_ne_zeroSC hs θ)
        have hc_f : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
            f (s • (θ : EuclideanSpace ℝ (Fin N)))) :=
          hf_cont.comp_continuous ((continuous_const_smul s).comp continuous_subtype_val)
            fun θ ↦ mem_compl_singleton_iff.mpr (smul_sphere_ne_zeroSC hs θ)
        have hu_int_s : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
            u (s • (θ : EuclideanSpace ℝ (Fin N)))) volume.toSphere :=
          hc_u.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hf_int_s : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
            f (s • (θ : EuclideanSpace ℝ (Fin N)))) volume.toSphere :=
          hc_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have h1 : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
            -Δ χ (s • (θ : EuclideanSpace ℝ (Fin N))) * u (s • (θ : EuclideanSpace ℝ (Fin N))) +
            χ (s • (θ : EuclideanSpace ℝ (Fin N))) * u (s • (θ : EuclideanSpace ℝ (Fin N))) -
            χ (s • (θ : EuclideanSpace ℝ (Fin N))) * f (s • (θ : EuclideanSpace ℝ (Fin N)))) =
            (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
              (-(4 * s ^ 2 * deriv (deriv ρ) (s ^ 2) + 2 * (N : ℝ) * deriv ρ (s ^ 2)) +
                φ s) * u (s • (θ : EuclideanSpace ℝ (Fin N))) -
                φ s * f (s • (θ : EuclideanSpace ℝ (Fin N)))) := funext fun θ ↦ by
          rw [hΔχ, norm_smul_sphereSC hs.le θ]; dsimp [χ]; rw [norm_smul_sphereSC hs.le θ]
          dsimp [ρ]; rw [Real.sqrt_sq hs.le]; ring
        rw [smul_eq_mul, h1, integral_sub (hu_int_s.const_mul _) (hf_int_s.const_mul _),
          integral_const_mul, integral_const_mul]
        dsimp [Φ, Ψ, sphereMeanSC]
        rw [show (fun x ↦ x ^ N * deriv ρ (x ^ 2)) = ψ from rfl] at hpow_d
        have h_ring : s ^ (N - 1) * ((-(4 * s ^ 2 * deriv (deriv ρ) (s ^ 2) +
              2 * (N : ℝ) * deriv ρ (s ^ 2)) + φ s) *
              (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
                u (s • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere) -
              φ s * (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
                f (s • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere)) =
            -(s ^ (N - 1) * (4 * s ^ 2 * deriv (deriv ρ) (s ^ 2) +
              2 * (N : ℝ) * deriv ρ (s ^ 2))) *
              (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
                u (s • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere) +
              s ^ (N - 1) * φ s * (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
                u (s • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere) -
              s ^ (N - 1) * φ s * (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
                f (s • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere) := by ring
        rw [h_ring, hpow_d]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi h_rad_eq] at h_id_rn
      have hψ_out : ∀ s ∈ Ioi (0 : ℝ), s ∉ Ioo a b → ψ s = 0 ∧ deriv ψ s = 0 := by
        intro s (hs0 : 0 < s) hs
        have hnot_mem : s ^ 2 ∉ tsupport ρ := fun hm ↦ by
          have hmem := hρ_supp hm; rw [mem_Icc] at hmem
          rcases not_and_or.mp hs with hle | hge
          · have h1 : s ≤ r_min / 2 := not_lt.mp hle
            nlinarith [hr_min_pos, hs0]
          · have h1 : r_max + 1 ≤ s := not_lt.mp hge
            nlinarith [hr_min_pos, hr_le]
        have h0 : ρ =ᶠ[𝓝 (s ^ 2)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_mem
        have hcont_sq : Continuous (fun r : ℝ ↦ r ^ 2) := continuous_id.pow 2
        have hψ_ev : ψ =ᶠ[𝓝 s] 0 :=
          ((hcont_sq.continuousAt (x := s)).tendsto.eventually h0.eventually_nhds).mono
            fun r (hr : ρ =ᶠ[𝓝 (r ^ 2)] 0) ↦ by simp [ψ, hr.deriv_eq]
        exact ⟨hψ_ev.self_of_nhds, by simpa using hψ_ev.deriv_eq⟩
      have hφ_out : ∀ s : ℝ, s ∉ Ioo a b → φ s = 0 := fun s hs ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hφ_sub_ab hm)
      have hsupp_Ioo : ∀ s ∈ Ioi (0 : ℝ), s ∉ Ioc a b →
          -2 * deriv ψ s * Φ s + s ^ (N - 1) * φ s * Φ s - s ^ (N - 1) * φ s * Ψ s = 0 :=
        fun s hs0 hs ↦ by
          have hnot : s ∉ Ioo a b := fun h ↦ hs ⟨h.1, h.2.le⟩
          simp [(hψ_out s hs0 hnot).2, hφ_out s hnot]
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc a b) measurableSet_Ioi
        (fun s hs ↦ lt_trans ha hs.1)
        (fun s (hs : s ∈ Ioi 0 \ Ioc a b) ↦ hsupp_Ioo s hs.1 hs.2),
        ← intervalIntegral.integral_of_le hab.le] at h_id_rn
      have h_ibp1 : ∫ s in a..b, (-2 * deriv ψ s * Φ s) =
          ∫ s in a..b, 2 * ψ s * deriv Φ s := by
        have h1 : ∀ s ∈ Icc a b,
            HasDerivAt (fun r ↦ -2 * ψ r) (-2 * deriv ψ s) s := fun s _ ↦
          ((hψ_cd.differentiable (by simp) s).hasDerivAt).const_mul (-2)
        have h2 : ∀ s ∈ Icc a b, HasDerivAt Φ (deriv Φ s) s := fun s hs ↦
          ((hΦ_cd.differentiableOn (by simp)).differentiableAt
            (isOpen_Ioi.mem_nhds (hsub_icc hs))).hasDerivAt
        have h3 : ContinuousOn (fun s ↦ -2 * deriv ψ s) (Icc a b) :=
          continuousOn_const.mul ((contDiff_infty_iff_deriv.mp hψ_cd).2.continuous.continuousOn)
        have h4 : ContinuousOn (deriv Φ) (Icc a b) := hΦ1_cd.continuousOn.mono hsub_icc
        have hibp := intervalIntegral.integral_deriv_mul_eq_sub (u := fun r ↦ -2 * ψ r)
          (u' := fun r ↦ -2 * deriv ψ r) (v := Φ) (v' := deriv Φ)
          (fun s hs ↦ h1 s (uIcc_of_le hab.le ▸ hs))
          (fun s hs ↦ h2 s (uIcc_of_le hab.le ▸ hs))
          (h3.intervalIntegrable_of_Icc hab.le) (h4.intervalIntegrable_of_Icc hab.le)
        have hba0 : -2 * ψ b * Φ b - -2 * ψ a * Φ a = 0 := by
          simp [(hψ_out b (ha.trans hab) (fun h ↦ h.2.ne rfl)).1,
            (hψ_out a ha (fun h ↦ h.1.ne rfl)).1]
        rw [hba0] at hibp
        have hibp_add : ∫ x in a..b, (-2 * deriv ψ x * Φ x + -2 * ψ x * deriv Φ x) =
            (∫ x in a..b, -2 * deriv ψ x * Φ x) + ∫ x in a..b, -2 * ψ x * deriv Φ x :=
          intervalIntegral.integral_add
            ((h3.mul (hΦ_cont.mono hsub_icc)).intervalIntegrable_of_Icc hab.le)
            (((continuousOn_const.mul hψ_cd.continuous.continuousOn).mul
              h4).intervalIntegrable_of_Icc hab.le)
        have heq_r : ∫ s in a..b, -2 * ψ s * deriv Φ s =
            -(∫ s in a..b, 2 * ψ s * deriv Φ s) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ ↦ by ring
        rw [hibp_add, heq_r] at hibp; linarith
      have h_ibp2 : ∫ s in a..b, 2 * ψ s * deriv Φ s =
          ∫ s in a..b, φ s * (-deriv W s) := by
        have hpsi_eq : ∀ s ∈ Icc a b, 2 * ψ s * deriv Φ s = (2 * deriv ρ (s ^ 2) * s) * W s :=
          fun s hs ↦ by
            have hs0 : 0 < s := hsub_icc hs
            have : s ^ N = s * s ^ (N - 1) := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hNpos.ne'
              simp [pow_succ']
            dsimp [ψ, W]; rw [this]; ring
        have h1 : ∀ s ∈ Icc a b, HasDerivAt ρ (deriv ρ (s ^ 2)) (s ^ 2) := fun s _ ↦
          ((hρ_cd.differentiable (by simp)).differentiableAt (x := s ^ 2)).hasDerivAt
        have h2 : ∀ s ∈ Icc a b, HasDerivAt (fun r : ℝ ↦ ρ (r ^ 2))
            (2 * deriv ρ (s ^ 2) * s) s := fun s hs ↦
          (HasDerivAt.comp (h₂ := ρ) (h := fun r : ℝ ↦ r ^ 2) s (h1 s hs)
            (hasDerivAt_pow 2 s)).congr_deriv (by simp; ring)
        have h3 : ∀ s ∈ Icc a b, HasDerivAt W (deriv W s) s := fun s hs ↦
          ((hW_cd.differentiableOn one_ne_zero).differentiableAt
            (isOpen_Ioi.mem_nhds (hsub_icc hs))).hasDerivAt
        have hc3 : ContinuousOn (fun s ↦ 2 * deriv ρ (s ^ 2) * s) (Icc a b) :=
          (continuousOn_const.mul (((contDiff_infty_iff_deriv.mp hρ_cd).2.continuous).comp
            (continuous_pow 2)).continuousOn).mul continuousOn_id
        have hc4 : ContinuousOn (deriv W) (Icc a b) := hW_deriv_cont.mono hsub_icc
        have hibp := intervalIntegral.integral_deriv_mul_eq_sub
          (u := fun r ↦ ρ (r ^ 2)) (u' := fun s ↦ 2 * deriv ρ (s ^ 2) * s)
          (v := W) (v' := deriv W)
          (fun s hs ↦ h2 s (uIcc_of_le hab.le ▸ hs))
          (fun s hs ↦ h3 s (uIcc_of_le hab.le ▸ hs))
          (hc3.intervalIntegrable_of_Icc hab.le) (hc4.intervalIntegrable_of_Icc hab.le)
        have hρ_a : ρ (a ^ 2) = 0 := by
          dsimp [ρ]; rw [Real.sqrt_sq ha.le]; exact hφ_out a (fun h ↦ h.1.ne rfl)
        have hρ_b : ρ (b ^ 2) = 0 := by
          dsimp [ρ]; rw [Real.sqrt_sq (ha.trans hab).le]; exact hφ_out b (fun h ↦ h.2.ne rfl)
        rw [hρ_a, hρ_b, zero_mul, zero_mul, sub_zero] at hibp
        have hi_w1 : IntervalIntegrable (fun x ↦ 2 * deriv ρ (x ^ 2) * x * W x) volume a b :=
          (hc3.mul (hW_cd.continuousOn.mono hsub_icc)).intervalIntegrable_of_Icc hab.le
        have hi_w2 : IntervalIntegrable (fun x ↦ ρ (x ^ 2) * deriv W x) volume a b :=
          ((hρ_cd.continuous.comp (continuous_pow 2)).continuousOn.mul hc4
            ).intervalIntegrable_of_Icc hab.le
        rw [intervalIntegral.integral_add hi_w1 hi_w2] at hibp
        rw [intervalIntegral.integral_congr fun s hs ↦ hpsi_eq s (uIcc_of_le hab.le ▸ hs)]
        have hneg : ∫ s in a..b, ρ (s ^ 2) * deriv W s = -(∫ s in a..b, φ s * (-deriv W s)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hab.le] at hs
          dsimp [ρ]; rw [Real.sqrt_sq (ha.le.trans hs.1)]; ring
        rw [hneg] at hibp; linarith
      have hi_a : IntervalIntegrable (fun s ↦ -2 * deriv ψ s * Φ s) volume a b :=
        ((continuousOn_const.mul
          ((contDiff_infty_iff_deriv.mp hψ_cd).2.continuous.continuousOn)).mul
          (hΦ_cont.mono hsub_icc)).intervalIntegrable_of_Icc hab.le
      have hi_b : IntervalIntegrable (fun s ↦ s ^ (N - 1) * φ s * Φ s) volume a b :=
        (((continuousOn_id.pow (N - 1)).mul hφ.continuous.continuousOn).mul
          (hΦ_cont.mono hsub_icc)).intervalIntegrable_of_Icc hab.le
      have hi_c : IntervalIntegrable (fun s ↦ s ^ (N - 1) * φ s * Ψ s) volume a b :=
        (((continuousOn_id.pow (N - 1)).mul hφ.continuous.continuousOn).mul
          (hΨ_cont.mono hsub_icc)).intervalIntegrable_of_Icc hab.le
      rw [intervalIntegral.integral_sub (hi_a.add hi_b) hi_c,
        intervalIntegral.integral_add hi_a hi_b, h_ibp1, h_ibp2] at h_id_rn
      have h_int_eq : ∫ s in a..b, φ s * g s =
          (∫ s in a..b, φ s * (-deriv W s)) + (∫ s in a..b, s ^ (N - 1) * φ s * Φ s) -
            ∫ s in a..b, s ^ (N - 1) * φ s * Ψ s := by
        have hia : IntervalIntegrable (fun s ↦ φ s * (-deriv W s)) volume a b :=
          (hφ.continuous.continuousOn.mul (hW_deriv_cont.mono hsub_icc).neg
            ).intervalIntegrable_of_Icc hab.le
        rw [← intervalIntegral.integral_add hia hi_b,
          ← intervalIntegral.integral_sub (hia.add hi_b) hi_c]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_; dsimp [g]; ring
      have h_tot : ∫ s, φ s * g s = ∫ s in a..b, φ s * g s := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b)
          fun s hs ↦ by simp [hφ_out s (fun h ↦ hs ⟨h.1, h.2.le⟩)],
          intervalIntegral.integral_of_le hab.le]
      rw [h_tot, h_int_eq, h_id_rn]
  intro s hs
  have h0 := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hg_cont continuousOn_const hs
  dsimp [g] at h0; linarith

private lemma locallyIntegrable_of_punctured_sphereMean_boundSC {N : ℕ} (hN : 3 ≤ N)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_cont : ContinuousOn w ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (hw_nn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ w x)
    {r_c B : ℝ} (hr_c : 0 < r_c) (_hB : 0 ≤ B)
    (hbound : ∀ ε : ℝ, 0 < ε → ε < r_c →
      ∫ s in ε..r_c, s ^ (N - 1) * sphereMeanSC w s ≤ B) :
    LocallyIntegrable w volume := by
  have hNpos : 0 < N := by omega
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  have := instNontrivialSC hNpos
  let w₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x = 0 then 0 else w x
  have hw₀_ae : w₀ =ᵐ[volume] w :=
    (ae_ne_zeroSC hNpos).mono fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hw₀_cont : ContinuousOn w₀ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
    hw_cont.congr fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hw₀_meas : Measurable w₀ :=
    measurable_of_restrict_of_restrict_compl (measurableSet_singleton 0) Measurable.of_discrete
      (continuousOn_iff_continuous_domRestrict.mp hw₀_cont).measurable
  have hw₀_nn : ∀ x, 0 ≤ w₀ x := fun x ↦ by
    by_cases hx : x = 0 <;> simp [w₀, hx, hw_nn]
  let ε : ℕ → ℝ := fun n ↦ r_c / ((n : ℝ) + 2)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun n ↦ closedBall 0 r_c \ ball 0 (ε n)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ n : ℕ, ε n < r_c := fun n ↦ div_lt_self hr_c (by linarith)
  have hA_sub : ∀ n : ℕ, A n ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun n x hx ↦ by
    have h1 : ε n ≤ ‖x‖ := by simpa [A, mem_ball_zero_iff, not_lt] using hx.2
    exact mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (lt_of_lt_of_le (hε_pos n) h1).ne')
  have hA_m : ∀ n : ℕ, MeasurableSet (A n) :=
    fun _ ↦ measurableSet_closedBall.diff measurableSet_ball
  have hA_int : ∀ n : ℕ, ∫ x in A n, w₀ x ≤ B := fun n ↦ by
    have hK_cp : IsCompact (A n) := (isCompact_closedBall 0 r_c).diff isOpen_ball
    have hint_n : Integrable ((A n).indicator w₀) volume :=
      ((hw₀_cont.mono (hA_sub n)).integrableOn_compact hK_cp).integrable_indicator (hA_m n)
    have heq_int : ∫ x in A n, w₀ x = ∫ s in ε n..r_c, s ^ (N - 1) * sphereMeanSC w s := by
      rw [← integral_indicator (hA_m n),
        TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_n, hfin]
      have hfun_eq : ∀ s ∈ Ioi (0 : ℝ),
          s ^ (N - 1) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            (A n).indicator w₀ (s • (θ : EuclideanSpace ℝ (Fin N))) ∂volume.toSphere =
          (Icc (ε n) r_c).indicator (fun r ↦ r ^ (N - 1) * sphereMeanSC w r) s := by
        intro s (hs0 : 0 < s)
        by_cases hmem : s ∈ Icc (ε n) r_c
        · rw [Set.indicator_of_mem hmem, smul_eq_mul]
          congr 1; refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
          have hnorm := norm_smul_sphereSC hs0.le θ
          have ha_mem : s • (θ : EuclideanSpace ℝ (Fin N)) ∈ A n :=
            ⟨mem_closedBall_zero_iff.mpr (by rw [hnorm]; exact hmem.2),
              by simpa [mem_ball_zero_iff, not_lt, hnorm] using hmem.1⟩
          dsimp only; rw [Set.indicator_of_mem ha_mem]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (smul_sphere_ne_zeroSC hs0 θ)
        · rw [Set.indicator_of_notMem hmem]
          have h0 : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
              (A n).indicator w₀ (s • (θ : EuclideanSpace ℝ (Fin N))) = 0 := fun θ ↦ by
            apply Set.indicator_of_notMem
            intro hm; apply hmem
            have hnorm := norm_smul_sphereSC hs0.le θ
            exact ⟨by simpa [A, mem_ball_zero_iff, not_lt, hnorm] using hm.2,
              by simpa [A, mem_closedBall_zero_iff, hnorm] using hm.1⟩
          simp [h0]
      rw [setIntegral_congr_fun measurableSet_Ioi hfun_eq, setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_right.mpr (fun s (hs : s ∈ Icc (ε n) r_c) ↦ lt_of_lt_of_le (hε_pos n) hs.1),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hε_lt n).le]
    rw [heq_int]; exact hbound (ε n) (hε_pos n) (hε_lt n)
  have hlin_ball : ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) r_c \ {0},
      ENNReal.ofReal (w₀ x) ≤ ENNReal.ofReal B := by
    let g : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun n x ↦
      (A n).indicator (fun y ↦ ENNReal.ofReal (w₀ y)) x
    have hg_meas : ∀ n, Measurable (g n) := fun n ↦
      (hw₀_meas.ennreal_ofReal).indicator (hA_m n)
    have hg_mono : Monotone g := fun m n hmn x ↦ by
      by_cases hx : x ∈ A m
      · have hx' : x ∈ A n := ⟨hx.1, fun hb ↦ hx.2 (ball_subset_ball (by
          dsimp [ε]; gcongr) hb)⟩
        simp [g, hx, hx']
      · simp [g, hx]
    have hsup : ⨆ n : ℕ, g n =
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) r_c \ {0}).indicator
          (fun y ↦ ENNReal.ofReal (w₀ y)) := by
      ext x
      rw [iSup_apply]
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r_c \ {0}
      · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
        obtain ⟨n₀, hn₀⟩ := exists_nat_gt (r_c / ‖x‖)
        have hmem : x ∈ A n₀ := by
          refine ⟨hx.1, ?_⟩
          rw [mem_ball_zero_iff, not_lt]; dsimp [ε]; rw [div_le_iff₀ (by positivity)]
          have : r_c / ‖x‖ < (n₀ : ℝ) + 2 := lt_of_lt_of_le hn₀ (by linarith)
          calc r_c = ‖x‖ * (r_c / ‖x‖) := by field_simp [hx0.ne']
            _ ≤ ‖x‖ * ((n₀ : ℝ) + 2) := (mul_lt_mul_of_pos_left this hx0).le
        rw [Set.indicator_of_mem hx]
        exact le_antisymm (iSup_le fun n ↦ by
          by_cases hxn : x ∈ A n <;> simp [g, hxn]) (le_iSup_of_le n₀ (by simp [g, hmem]))
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∀ n, g n x = 0 := fun n ↦ by
          by_cases hxn : x ∈ A n
          · exact absurd ⟨hxn.1, hA_sub n hxn⟩ hx
          · simp [g, hxn]
        simp [h0]
    have hsup' : ∀ x,
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) r_c \ {0}).indicator
          (fun y ↦ ENNReal.ofReal (w₀ y)) x = ⨆ n : ℕ, g n x := fun x ↦ by
      rw [← iSup_apply, hsup]
    rw [← lintegral_indicator (measurableSet_closedBall.diff (measurableSet_singleton 0))]
    simp_rw [hsup']
    rw [lintegral_iSup hg_meas hg_mono]
    refine iSup_le fun n ↦ ?_
    have hint_n : IntegrableOn w₀ (A n) volume :=
      (hw₀_cont.mono (hA_sub n)).integrableOn_compact
        ((isCompact_closedBall 0 r_c).diff isOpen_ball)
    rw [lintegral_indicator (hA_m n),
      ← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun x ↦ hw₀_nn x)]
    exact ENNReal.ofReal_le_ofReal (hA_int n)
  have hw₀_cb : IntegrableOn w₀ (closedBall (0 : EuclideanSpace ℝ (Fin N)) r_c) volume := by
    refine ⟨hw₀_meas.aestronglyMeasurable.restrict, ?_⟩
    have hdiff : (closedBall (0 : EuclideanSpace ℝ (Fin N)) r_c \ {0} : Set _) =ᵐ[volume]
        closedBall (0 : EuclideanSpace ℝ (Fin N)) r_c :=
      Filter.eventuallyEqSet_iff.mpr ((ae_ne_zeroSC hNpos).mono fun x hx ↦ by simp [hx])
    rw [HasFiniteIntegral, ← Measure.restrict_congr_set hdiff]
    have heq : (∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) r_c \ {0}, ‖w₀ x‖ₑ) =
        ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) r_c \ {0}, ENNReal.ofReal (w₀ x) :=
      lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hw₀_nn x)]
    rw [heq]; exact hlin_ball.trans_lt ENNReal.ofReal_lt_top
  refine LocallyIntegrable.congr ?_ hw₀_ae
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  let R' : ℝ := max R r_c
  have hK_sub : K ⊆ closedBall 0 r_c ∪ (closedBall 0 R' \ ball 0 r_c) :=
    hKR.trans fun x hx ↦ by
      by_cases hx_rc : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) r_c
      · exact Or.inl (ball_subset_closedBall hx_rc)
      · exact Or.inr ⟨closedBall_subset_closedBall (le_max_left _ _) hx, hx_rc⟩
  have h_ann : IntegrableOn w₀ (closedBall 0 R' \ ball 0 r_c) volume :=
    (hw₀_cont.mono fun x hx ↦ mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
      have h1 : r_c ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx.2
      linarith))).integrableOn_compact ((isCompact_closedBall 0 R').diff isOpen_ball)
  exact (hw₀_cb.union h_ann).mono_set hK_sub

/-- Local `L¹` integrability of `u` and `f` near the origin for nonnegative punctured solutions of
`-Δ u + u = f` on `ℝ^N \ {0}` (`N ≥ 3`) with `u(x) → 0` as `‖x‖ → ∞` and `f ≥ 0` a.e. -/
theorem locallyIntegrable_of_punctured_helmholtz_nonneg {N : ℕ} (hN : 3 ≤ N)
    {u f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (hu_nn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (_hu_tend : Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0))
    (hf_cont : ContinuousOn f ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (hf_nn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ f x)
    (h_pde : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → -Δ u x + u x = f x) :
    LocallyIntegrable u volume ∧ LocallyIntegrable f volume := by
  have hNpos : 0 < N := by omega
  have := instNontrivialSC hNpos
  let Φ : ℝ → ℝ := sphereMeanSC u; let Ψ : ℝ → ℝ := sphereMeanSC f
  let W : ℝ → ℝ := fun r ↦ r ^ (N - 1) * deriv Φ r
  have hΦ_cd : ContDiffOn ℝ 2 Φ (Ioi 0) := exists_contDiffOn_sphereMeanSC hN hu_cd
  have hΦ1_cd : ContDiffOn ℝ 1 (deriv Φ) (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1) by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hΦ_cd; exact hΦ_cd.2.2
  have hW_cd : ContDiffOn ℝ 1 W (Ioi 0) := (contDiffOn_id.pow (N - 1)).mul hΦ1_cd
  have hΦ_cont : ContinuousOn Φ (Ioi 0) := hΦ_cd.continuousOn
  have hΨ_cont : ContinuousOn Ψ (Ioi 0) := continuousOn_sphereMeanSC hN hf_cont
  have hode : ∀ s ∈ Ioi (0 : ℝ),
      deriv W s = s ^ (N - 1) * Φ s - s ^ (N - 1) * Ψ s := fun s hs ↦ by
    have := radial_ode_sphereMeanSC hN hu_cd hf_cont h_pde s hs; linarith
  have hW_int : ∀ a b : ℝ, 0 < a → a ≤ b →
      W b - W a = ∫ s in a..b, (s ^ (N - 1) * Φ s - s ^ (N - 1) * Ψ s) := fun a b ha hab ↦ by
    have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun s hs ↦ lt_of_lt_of_le ha hs.1
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := W) (f' := fun s ↦ s ^ (N - 1) * Φ s - s ^ (N - 1) * Ψ s)
      (fun s hs ↦ by
        have hs0 := hsub (uIcc_of_le hab ▸ hs)
        have hd := ((hW_cd.differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioi.mem_nhds hs0)).hasDerivAt
        rwa [hode s hs0] at hd)
      ((((continuousOn_id.pow (N - 1)).mul hΦ_cont).sub
        ((continuousOn_id.pow (N - 1)).mul hΨ_cont)).mono hsub |>.intervalIntegrable_of_Icc hab
        (μ := volume))).symm
  have hsub_mean_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ Φ s ∧ 0 ≤ Ψ s := fun s hs ↦
    ⟨sphereMeanSC_nonneg hu_nn hs, sphereMeanSC_nonneg hf_nn hs⟩
  have hm_pos : 0 < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  let m : ℝ := (N : ℝ) - 2
  let v : ℝ → ℝ := fun t ↦ Φ (t ^ (-1 / m))
  let a : ℝ → ℝ := fun t ↦ (1 / m ^ 2) * t ^ (-2 - 2 / m)
  have hv_cd : ContDiffOn ℝ 2 v (Ioi 0) :=
    hΦ_cd.comp (contDiffOn_id.rpow_const_of_ne (fun _ ht ↦ (mem_Ioi.mp ht).ne'))
      (fun t (ht : 0 < t) ↦ Real.rpow_pos_of_pos ht _)
  have hv_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ v t := fun t ht ↦
    (hsub_mean_nonneg _ (Real.rpow_pos_of_pos ht _)).1
  have hv_deriv_eq : ∀ t ∈ Ioi (0 : ℝ), deriv v t = -(1 / m) * W (t ^ (-1 / m)) := by
    intro t (ht : 0 < t)
    have hr0 : 0 < t ^ (-1 / m) := Real.rpow_pos_of_pos ht _
    have hΦ_da := ((hΦ_cd.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds hr0)).hasDerivAt
    have hr_da := Real.hasDerivAt_rpow_const (p := -1 / m) (Or.inl ht.ne')
    have hpow_eq : t ^ (-1 / m - 1) = (t ^ (-1 / m)) ^ (N - 1) := by
      rw [← Real.rpow_natCast (t ^ (-1 / m)) (N - 1), ← Real.rpow_mul ht.le]
      congr 1; rw [Nat.cast_sub (by omega), Nat.cast_one]; dsimp [m]
      field_simp [hm_pos.ne']; ring
    rw [show deriv v t = deriv (Φ ∘ fun s ↦ s ^ (-1 / m)) t from rfl,
      (hΦ_da.comp t hr_da).deriv, hpow_eq]
    dsimp [W]; ring
  have hv1_cd : ContDiffOn ℝ 1 (deriv v) (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1) by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hv_cd
    exact hv_cd.2.2
  have hv2_cont : ContinuousOn (deriv (deriv v)) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1) by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hv1_cd
    exact contDiffOn_zero.mp hv1_cd.2.2
  have hv2_eq : ∀ t ∈ Ioi (0 : ℝ), deriv (deriv v) t = a t * (v t - Ψ (t ^ (-1 / m))) := by
    intro t (ht : 0 < t)
    have h_ev : deriv v =ᶠ[𝓝 t] fun s ↦ -(1 / m) * W (s ^ (-1 / m)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) hv_deriv_eq
    have hr0 : 0 < t ^ (-1 / m) := Real.rpow_pos_of_pos ht _
    have hW_da := ((hW_cd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hr0)).hasDerivAt
    have hr_da := Real.hasDerivAt_rpow_const (p := -1 / m) (Or.inl ht.ne')
    have hpow_eq : t ^ (-1 / m - 1) = (t ^ (-1 / m)) ^ (N - 1) := by
      rw [← Real.rpow_natCast (t ^ (-1 / m)) (N - 1), ← Real.rpow_mul ht.le]
      congr 1; rw [Nat.cast_sub (by omega), Nat.cast_one]; dsimp [m]
      field_simp [hm_pos.ne']; ring
    have hpow_2 : ((t ^ (-1 / m)) ^ (N - 1)) * ((t ^ (-1 / m)) ^ (N - 1)) = t ^ (-2 - 2 / m) := by
      rw [← hpow_eq, ← Real.rpow_add ht]; congr 1; dsimp [m]; field_simp [hm_pos.ne']; ring
    rw [h_ev.deriv_eq,
      show (fun s ↦ -(1 / m) * W (s ^ (-1 / m))) = fun s ↦ -(1 / m) * (W ∘ fun r ↦ r ^ (-1 / m)) s
        from rfl, ((hW_da.comp t hr_da).const_mul (-(1 / m))).deriv, hode _ hr0]
    dsimp [a, v]
    calc -(1 / m) * (((t ^ (-1 / m)) ^ (N - 1) * Φ (t ^ (-1 / m)) -
            (t ^ (-1 / m)) ^ (N - 1) * Ψ (t ^ (-1 / m))) * ((-1 / m) * t ^ (-1 / m - 1)))
        = (1 / m ^ 2) * (((t ^ (-1 / m)) ^ (N - 1)) * ((t ^ (-1 / m)) ^ (N - 1))) *
            (Φ (t ^ (-1 / m)) - Ψ (t ^ (-1 / m))) := by rw [← hpow_eq]; ring_nf
      _ = (1 / m ^ 2) * t ^ (-2 - 2 / m) * (Φ (t ^ (-1 / m)) - Ψ (t ^ (-1 / m))) := by
          rw [hpow_2]
  have hv2_le : ∀ t ∈ Ioi (0 : ℝ), deriv (deriv v) t ≤ a t * v t := fun t ht ↦ by
    rw [hv2_eq t ht]
    have ha_nn : 0 ≤ a t := mul_nonneg (by positivity) (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
    have hΨ_nn : 0 ≤ Ψ (t ^ (-1 / m)) := (hsub_mean_nonneg _ (Real.rpow_pos_of_pos ht _)).2
    nlinarith
  have hta_lim : Tendsto (fun R : ℝ ↦ (1 / (2 * m)) * R ^ (-2 / m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ R ^ (-(2 / m))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (div_pos zero_lt_two hm_pos)
    simpa [neg_div] using h1.const_mul (1 / (2 * m))
  obtain ⟨R₀_raw, hR₀_raw⟩ := (Metric.tendsto_atTop.mp hta_lim) (1 / 2) (by norm_num)
  let R₀ : ℝ := max 1 R₀_raw
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hta_int : ∀ T : ℝ, R₀ ≤ T → ∫ s in R₀..T, s * a s ≤ 1 / 2 := fun T hRT ↦ by
    have heq : ∀ s ∈ Icc R₀ T, s * a s = (1 / m ^ 2) * s ^ (-1 - 2 / m) := fun s hs ↦ by
      have hs0 : 0 < s := hR₀_pos.trans_le hs.1
      dsimp [a]
      calc s * ((1 / m ^ 2) * s ^ (-2 - 2 / m))
          = (1 / m ^ 2) * (s ^ (1 : ℝ) * s ^ (-2 - 2 / m)) := by rw [Real.rpow_one]; ring
        _ = (1 / m ^ 2) * s ^ (-1 - 2 / m) := by rw [← Real.rpow_add hs0]; congr 2; ring
    have hval : ∫ s in R₀..T, (1 / m ^ 2) * s ^ (-1 - 2 / m) =
        (1 / (2 * m)) * R₀ ^ (-2 / m) - (1 / (2 * m)) * T ^ (-2 / m) := by
      have hne1 : (-1 - 2 / m : ℝ) ≠ -1 := by linarith [div_pos zero_lt_two hm_pos]
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨hne1, fun hmem ↦ by
          rw [uIcc_of_le hRT, mem_Icc] at hmem; linarith⟩)]
      rw [show (-1 - 2 / m + 1 : ℝ) = -2 / m by ring]; field_simp [hm_pos.ne']; ring
    rw [intervalIntegral.integral_congr (uIcc_of_le hRT ▸ heq), hval]
    have h1 := hR₀_raw R₀ (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg hR₀_pos.le _))] at h1
    have h2 : 0 ≤ (1 / (2 * m)) * T ^ (-2 / m) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hR₀_pos.trans_le hRT).le _)
    linarith
  obtain ⟨t_m, ht_m_mem, ht_m_max⟩ := (isCompact_Icc (a := R₀) (b := 2 * R₀)).exists_isMaxOn
    ⟨2 * R₀, ⟨by linarith, le_rfl⟩⟩
    ((hv_cd.continuousOn.div continuousOn_id (fun s (hs : 0 < s) ↦ hs.ne')).mono
      fun s hs ↦ mem_Ioi.mpr (hR₀_pos.trans_le hs.1))
  let C_v : ℝ := max (v t_m / t_m) (2 * v (2 * R₀) / R₀)
  have hC_v_nn : 0 ≤ C_v := le_trans (div_nonneg (hv_nn t_m (hR₀_pos.trans_le ht_m_mem.1))
    (hR₀_pos.trans_le ht_m_mem.1).le) (le_max_left _ _)
  have hv_lin : ∀ t : ℝ, R₀ ≤ t → v t ≤ C_v * t := by
    intro t₀ ht₀
    let T₀ : ℝ := max t₀ (2 * R₀)
    have hR₀T₀ : R₀ ≤ T₀ := (by linarith : R₀ ≤ 2 * R₀).trans (le_max_right _ _)
    obtain ⟨T, hT_mem, hT_max⟩ := (isCompact_Icc (a := R₀) (b := T₀)).exists_isMaxOn
      ⟨T₀, hR₀T₀, le_rfl⟩
      ((hv_cd.continuousOn.div continuousOn_id (fun s (hs : 0 < s) ↦ hs.ne')).mono
        fun s hs ↦ mem_Ioi.mpr (hR₀_pos.trans_le hs.1))
    have hT_pos : 0 < T := hR₀_pos.trans_le hT_mem.1
    have hv_T_le : v T / T ≤ C_v := by
      by_cases hT2 : T ≤ 2 * R₀
      · exact (ht_m_max ⟨hT_mem.1, hT2⟩).trans (le_max_left _ _)
      · push Not at hT2
        have hda : ∀ s ∈ Icc R₀ T, HasDerivAt v (deriv v s) s := fun s hs ↦
          ((hv_cd.differentiableOn (by simp)).differentiableAt
            (isOpen_Ioi.mem_nhds (hR₀_pos.trans_le hs.1))).hasDerivAt
        obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope v (deriv v)
          (by linarith : R₀ < 2 * R₀)
          (hv_cd.continuousOn.mono fun s hs ↦ hR₀_pos.trans_le hs.1)
          fun s hs ↦ hda s ⟨hs.1.le, hs.2.le.trans hT2.le⟩
        obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope v (deriv v)
          hT2 (hv_cd.continuousOn.mono fun s hs ↦ hR₀_pos.trans_le (by linarith [hs.1]))
          fun s hs ↦ hda s ⟨by linarith [hs.1], hs.2.le⟩
        have hξ12 : ξ₁ ≤ ξ₂ := (hξ₁.2.trans hξ₂.1).le
        have hsub12 : Icc ξ₁ ξ₂ ⊆ Icc R₀ T := fun s hs ↦
          ⟨hξ₁.1.le.trans hs.1, hs.2.trans hξ₂.2.le⟩
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ ((hv1_cd.differentiableOn one_ne_zero).differentiableAt
            (isOpen_Ioi.mem_nhds (hR₀_pos.trans_le
              (hsub12 (uIcc_of_le hξ12 ▸ hs)).1))).hasDerivAt)
          ((hv2_cont.mono fun s hs ↦ hR₀_pos.trans_le (hsub12 hs).1).intervalIntegrable_of_Icc
            hξ12 (μ := volume))
        have hint_le : ∫ s in ξ₁..ξ₂, deriv (deriv v) s ≤
            ∫ s in ξ₁..ξ₂, (v T / T) * (s * a s) :=
          intervalIntegral.integral_mono_on hξ12
            ((hv2_cont.mono fun s hs ↦ hR₀_pos.trans_le (hsub12 hs).1).intervalIntegrable_of_Icc
              hξ12)
            ((continuousOn_const.mul (continuousOn_id.mul (continuousOn_const.mul
              (continuousOn_id.rpow_const fun s hs ↦ Or.inl (hR₀_pos.trans_le
                (hsub12 hs).1).ne')))).intervalIntegrable_of_Icc hξ12)
            fun s hs ↦ by
              have hs_mem := hsub12 hs
              have hvs : v s ≤ (v T / T) * s := by
                have := hT_max ⟨hs_mem.1, hs_mem.2.trans hT_mem.2⟩
                change v s / s ≤ v T / T at this
                rwa [div_le_iff₀ (hR₀_pos.trans_le hs_mem.1)] at this
              have has_nn : 0 ≤ a s := mul_nonneg (by positivity)
                (Real.rpow_nonneg (hR₀_pos.trans_le hs_mem.1).le _)
              calc deriv (deriv v) s ≤ a s * v s := hv2_le s (hR₀_pos.trans_le hs_mem.1)
                _ ≤ a s * ((v T / T) * s) := mul_le_mul_of_nonneg_left hvs has_nn
                _ = (v T / T) * (s * a s) := by ring
        have hsub_int : ∫ s in ξ₁..ξ₂, s * a s ≤ ∫ s in R₀..T, s * a s := by
          have hc : ContinuousOn (fun s ↦ s * a s) (Icc R₀ T) :=
            continuousOn_id.mul (continuousOn_const.mul
              (continuousOn_id.rpow_const fun s hs ↦ Or.inl (hR₀_pos.trans_le hs.1).ne'))
          have hnn : ∀ s ∈ Icc R₀ T, 0 ≤ s * a s := fun s hs ↦
            mul_nonneg (hR₀_pos.trans_le hs.1).le
              (mul_nonneg (by positivity) (Real.rpow_nonneg (hR₀_pos.trans_le hs.1).le _))
          have hle1 := (intervalIntegral_le_of_sub_nonnegSC hξ₁.1.le hξ12
            (hc.mono (Icc_subset_Icc_right hξ₂.2.le))
            (fun s hs ↦ hnn s ⟨hs.1, hs.2.trans hξ₂.2.le⟩)).2
          have hle2 :=
            (intervalIntegral_le_of_sub_nonnegSC (hξ₁.1.le.trans hξ12) hξ₂.2.le hc hnn).1
          exact hle1.trans hle2
        rw [intervalIntegral.integral_const_mul] at hint_le
        have hvT_nn : 0 ≤ v T / T := div_nonneg (hv_nn T hT_pos) hT_pos.le
        have hdiff_d : deriv v ξ₂ - deriv v ξ₁ ≤ (v T / T) / 2 := by
          have := mul_le_mul_of_nonneg_left (hsub_int.trans (hta_int T hT_mem.1)) hvT_nn
          linarith
        have hvR0_nn : 0 ≤ v R₀ := hv_nn R₀ hR₀_pos
        have hξ1_le : deriv v ξ₁ ≤ v (2 * R₀) / R₀ := by
          rw [hξ₁_eq, show 2 * R₀ - R₀ = R₀ by ring]
          exact div_le_div_of_nonneg_right (by linarith) hR₀_pos.le
        have hξ2_le : (v T - v (2 * R₀)) / (T - 2 * R₀) ≤ v (2 * R₀) / R₀ + (v T / T) / 2 := by
          linarith
        have hmul : v T - v (2 * R₀) ≤ (T - 2 * R₀) * (v (2 * R₀) / R₀ + (v T / T) / 2) := by
          rw [mul_comm (T - 2 * R₀)]; exact (div_le_iff₀ (sub_pos.mpr hT2)).mp hξ2_le
        have hvT_eq : v T = (v T / T) * T := (div_mul_cancel₀ _ hT_pos.ne').symm
        have hv2R_nn : 0 ≤ v (2 * R₀) := hv_nn (2 * R₀) (mem_Ioi.mpr (by linarith))
        have h1 : (T - 2 * R₀) * (v (2 * R₀) / R₀) =
            (v (2 * R₀) / R₀) * (T - R₀) - v (2 * R₀) := by
          calc (T - 2 * R₀) * (v (2 * R₀) / R₀)
              = (v (2 * R₀) / R₀) * (T - R₀) - (v (2 * R₀) / R₀) * R₀ := by ring
            _ = (v (2 * R₀) / R₀) * (T - R₀) - v (2 * R₀) := by
                rw [div_mul_cancel₀ _ hR₀_pos.ne']
        have h_alg : (v T / T) * (T / 2 + R₀) ≤ (v (2 * R₀) / R₀) * (T - R₀) := by
          have h_exp : (T - 2 * R₀) * (v (2 * R₀) / R₀ + (v T / T) / 2) =
              (v (2 * R₀) / R₀) * (T - R₀) - v (2 * R₀) +
                ((v T / T) * T / 2 - (v T / T) * R₀) := by
            rw [mul_add, h1]; ring
          linarith
        have h_half1 : (v T / T) * (T / 2) ≤ (v T / T) * (T / 2 + R₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hvT_nn
        have h_half2 : (v (2 * R₀) / R₀) * (T - R₀) ≤ (v (2 * R₀) / R₀) * T :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hv2R_nn hR₀_pos.le)
        have hfin_le : v T / T ≤ 2 * v (2 * R₀) / R₀ := by
          rw [le_div_iff₀ hR₀_pos]
          have : T * (v T / T * R₀) ≤ T * (2 * v (2 * R₀)) := by
            have hT_half : (v T / T * R₀) * T = 2 * ((v T / T) * (T / 2)) * R₀ := by ring
            have hR_half : (2 * v (2 * R₀)) * T = 2 * ((v (2 * R₀) / R₀) * T) * R₀ := by
              field_simp [hR₀_pos.ne']
            linarith [mul_le_mul_of_nonneg_right (h_half1.trans (h_alg.trans h_half2))
              (by positivity : 0 ≤ 2 * R₀)]
          exact le_of_mul_le_mul_left this hT_pos
        exact hfin_le.trans (le_max_right _ _)
    have ht₀_pos : 0 < t₀ := hR₀_pos.trans_le ht₀
    have hle_T : v t₀ / t₀ ≤ v T / T := hT_max ⟨ht₀, le_max_left _ _⟩
    change v t₀ / t₀ ≤ v T / T at hle_T
    exact (div_le_iff₀ ht₀_pos).mp (hle_T.trans hv_T_le)
  have hlow_dv : ∀ t : ℝ, R₀ ≤ t → -(C_v / 2) ≤ deriv v t := fun t ht ↦ by
    have hdiff_le : ∀ T : ℝ, t ≤ T → deriv v T - deriv v t ≤ C_v / 2 := fun T htT ↦ by
      have hsub : Icc t T ⊆ Ioi (0 : ℝ) := fun s hs ↦ hR₀_pos.trans_le (ht.trans hs.1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ ((hv1_cd.differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioi.mem_nhds (hsub (uIcc_of_le htT ▸ hs)))).hasDerivAt)
        ((hv2_cont.mono hsub).intervalIntegrable_of_Icc htT (μ := volume))
      have hmono : ∫ s in t..T, deriv (deriv v) s ≤ ∫ s in t..T, C_v * (s * a s) :=
        intervalIntegral.integral_mono_on htT
          ((hv2_cont.mono hsub).intervalIntegrable_of_Icc htT)
          ((continuousOn_const.mul (continuousOn_id.mul (continuousOn_const.mul
            (continuousOn_id.rpow_const fun s hs ↦ Or.inl (hsub hs).ne')))
            ).intervalIntegrable_of_Icc htT)
          fun s hs ↦ by
            have hsR : R₀ ≤ s := ht.trans hs.1
            have has_nn : 0 ≤ a s := mul_nonneg (by positivity)
              (Real.rpow_nonneg (hR₀_pos.trans_le hsR).le _)
            calc deriv (deriv v) s ≤ a s * v s := hv2_le s (hsub hs)
              _ ≤ a s * (C_v * s) := mul_le_mul_of_nonneg_left (hv_lin s hsR) has_nn
              _ = C_v * (s * a s) := by ring
      have hint_sub : ∫ s in t..T, s * a s ≤ ∫ s in R₀..T, s * a s := by
        have hc : ContinuousOn (fun s ↦ s * a s) (Icc R₀ T) :=
          continuousOn_id.mul (continuousOn_const.mul
            (continuousOn_id.rpow_const fun s hs ↦ Or.inl (hR₀_pos.trans_le hs.1).ne'))
        exact (intervalIntegral_le_of_sub_nonnegSC ht htT hc fun s hs ↦
          mul_nonneg (hR₀_pos.trans_le hs.1).le
            (mul_nonneg (by positivity) (Real.rpow_nonneg (hR₀_pos.trans_le hs.1).le _))).2
      rw [intervalIntegral.integral_const_mul] at hmono
      have := mul_le_mul_of_nonneg_left (hint_sub.trans (hta_int T (ht.trans htT))) hC_v_nn
      linarith
    by_contra hlt; push Not at hlt
    let δ : ℝ := -(deriv v t + C_v / 2)
    have hδ : 0 < δ := neg_pos.mpr (by linarith)
    let T : ℝ := t + (v t + 1) / δ
    have hvt_nn : 0 ≤ v t := hv_nn t (hR₀_pos.trans_le ht)
    have htT : t ≤ T := by dsimp [T]; linarith [div_pos (by linarith : 0 < v t + 1) hδ]
    have hsub : Icc t T ⊆ Ioi (0 : ℝ) := fun s hs ↦ hR₀_pos.trans_le (ht.trans hs.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ ((hv_cd.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds (hsub (uIcc_of_le htT ▸ hs)))).hasDerivAt)
      ((hv1_cd.continuousOn.mono hsub).intervalIntegrable_of_Icc htT (μ := volume))
    have hint_le : ∫ s in t..T, deriv v s ≤ ∫ _ in t..T, (deriv v t + C_v / 2) :=
      intervalIntegral.integral_mono_on htT
        ((hv1_cd.continuousOn.mono hsub).intervalIntegrable_of_Icc htT)
        (continuousOn_const.intervalIntegrable_of_Icc htT)
        fun s hs ↦ by linarith [hdiff_le s hs.1]
    rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hint_le
    have hprod : (T - t) * (deriv v t + C_v / 2) = -(v t + 1) := by
      have : T - t = (v t + 1) / δ := by dsimp [T]; ring
      rw [this, show deriv v t + C_v / 2 = -δ by dsimp [δ]; ring]
      field_simp [hδ.ne']
    have hvT_nn : 0 ≤ v T := hv_nn T (hR₀_pos.trans_le (ht.trans htT))
    linarith
  let r_c : ℝ := R₀ ^ (-1 / m)
  have hr_c : 0 < r_c := Real.rpow_pos_of_pos hR₀_pos _
  have htr_inv : ∀ r : ℝ, 0 < r → r ≤ r_c → R₀ ≤ r ^ (-m) ∧ (r ^ (-m)) ^ (-1 / m) = r :=
    fun r hr hrc ↦ by
      have hr0 : r_c ^ (-m) = R₀ := by
        dsimp [r_c]; rw [← Real.rpow_mul hR₀_pos.le,
          show (-1 / m) * (-m) = 1 by field_simp [hm_pos.ne']; exact div_self hm_pos.ne',
          Real.rpow_one]
      refine ⟨hr0 ▸ Real.rpow_le_rpow_of_nonpos hr hrc (neg_nonpos.mpr hm_pos.le), ?_⟩
      rw [← Real.rpow_mul hr.le,
        show (-m) * (-1 / m) = 1 by field_simp [hm_pos.ne']; exact div_self hm_pos.ne',
        Real.rpow_one]
  have hPhi_bd : ∀ r : ℝ, 0 < r → r ≤ r_c → r ^ (N - 1) * Φ r ≤ C_v * r_c := fun r hr hrc ↦ by
    obtain ⟨htr, hrt⟩ := htr_inv r hr hrc
    have h1 : Φ r ≤ C_v * r ^ (-m) := by simpa [v, hrt] using hv_lin (r ^ (-m)) htr
    have hpow : r ^ (N - 1) * r ^ (-m) = r := by
      rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub (by omega), Nat.cast_one,
        ← Real.rpow_add hr]
      dsimp [m]; rw [show (N : ℝ) - 1 + -((N : ℝ) - 2) = 1 by ring, Real.rpow_one]
    calc r ^ (N - 1) * Φ r ≤ r ^ (N - 1) * (C_v * r ^ (-m)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hr.le _)
      _ = C_v * r := by rw [← mul_assoc, mul_comm (r ^ (N - 1)) C_v, mul_assoc, hpow]
      _ ≤ C_v * r_c := mul_le_mul_of_nonneg_left hrc hC_v_nn
  let M_W : ℝ := m * (C_v / 2)
  have hM_W_nn : 0 ≤ M_W := mul_nonneg hm_pos.le (by positivity)
  have hW_bd : ∀ r : ℝ, 0 < r → r ≤ r_c → W r ≤ M_W := fun r hr hrc ↦ by
    obtain ⟨htr, hrt⟩ := htr_inv r hr hrc
    have hdv := hv_deriv_eq (r ^ (-m)) (Real.rpow_pos_of_pos hr _)
    rw [hrt] at hdv
    have hW_eq : W r = -m * deriv v (r ^ (-m)) := by
      rw [hdv]; calc W r = (m * (1 / m)) * W r := by rw [mul_one_div_cancel hm_pos.ne', one_mul]
        _ = -m * (-(1 / m) * W r) := by ring
    rw [hW_eq]
    have h1 := mul_le_mul_of_nonneg_left (hlow_dv (r ^ (-m)) htr) hm_pos.le
    dsimp [M_W]; linarith
  let B_u : ℝ := C_v * r_c ^ 2
  have hB_u_nn : 0 ≤ B_u := mul_nonneg hC_v_nn (sq_nonneg _)
  have hInt_u : ∀ ε : ℝ, 0 < ε → ε < r_c →
      ∫ s in ε..r_c, s ^ (N - 1) * Φ s ≤ B_u := fun ε hε hεr ↦ by
    have hsub : Icc ε r_c ⊆ Ioi (0 : ℝ) := fun s hs ↦ hε.trans_le hs.1
    calc ∫ s in ε..r_c, s ^ (N - 1) * Φ s
        ≤ ∫ _ in ε..r_c, C_v * r_c :=
          intervalIntegral.integral_mono_on hεr.le
            (((continuousOn_id.pow (N - 1)).mul (hΦ_cont.mono hsub)).intervalIntegrable_of_Icc
              hεr.le)
            (continuousOn_const.intervalIntegrable_of_Icc hεr.le)
            fun s hs ↦ hPhi_bd s (hε.trans_le hs.1) hs.2
      _ = (r_c - ε) * (C_v * r_c) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ r_c * (C_v * r_c) := by gcongr; linarith
      _ = B_u := by dsimp [B_u]; ring
  let B_f : ℝ := B_u + M_W + |W r_c|
  have hB_f_nn : 0 ≤ B_f := by positivity
  have hInt_f : ∀ ε : ℝ, 0 < ε → ε < r_c →
      ∫ s in ε..r_c, s ^ (N - 1) * Ψ s ≤ B_f := fun ε hε hεr ↦ by
    have hsub : Icc ε r_c ⊆ Ioi (0 : ℝ) := fun s hs ↦ hε.trans_le hs.1
    have h1 := hW_int ε r_c hε hεr.le
    have hi1 : IntervalIntegrable (fun s ↦ s ^ (N - 1) * Φ s) volume ε r_c :=
      ((continuousOn_id.pow (N - 1)).mul (hΦ_cont.mono hsub)).intervalIntegrable_of_Icc hεr.le
    have hi2 : IntervalIntegrable (fun s ↦ s ^ (N - 1) * Ψ s) volume ε r_c :=
      ((continuousOn_id.pow (N - 1)).mul (hΨ_cont.mono hsub)).intervalIntegrable_of_Icc hεr.le
    rw [intervalIntegral.integral_sub hi1 hi2] at h1
    have hWε := hW_bd ε hε hεr.le
    have hWr := (abs_le.mp (le_rfl : |W r_c| ≤ |W r_c|)).1
    have hIu := hInt_u ε hε hεr
    dsimp [B_f]; linarith
  exact ⟨locallyIntegrable_of_punctured_sphereMean_boundSC hN hu_cd.continuousOn hu_nn hr_c
      hB_u_nn hInt_u,
    locallyIntegrable_of_punctured_sphereMean_boundSC hN hf_cont hf_nn hr_c hB_f_nn hInt_f⟩

end PuncturedHelmholtzL1Loc

section Lemma31

private lemma locallyIntegrable_and_bdd_far_nonlinearity_aux {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (_hα₀ : 0 < α) (_hαN : α < (N : ℝ))
    (_hp : 0 < p) (hq₀ : 0 < q) (_hq₁ : q < 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (htend : Tendsto (rieszPotentialReal α (fun y ↦ u y ^ p))
      (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0)) :
    LocallyIntegrable u volume ∧
      Tendsto (rieszPotentialReal α (fun y ↦ u y ^ p))
        (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) ∧
      LocallyIntegrable (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) volume ∧
      ∃ M > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ →
        rieszPotentialReal α (fun z ↦ u z ^ p) x * u x ^ q ≤ M := by
  have hNpos : 0 < N := by omega
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
  have hf_cont : ContinuousOn f ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
    ((hu.contDiffOn.continuousOn_laplacian isOpen_compl_singleton).neg.add
      hu.contDiffOn.continuousOn).congr fun x (hx : x ≠ 0) ↦ (hu.eq hx).symm
  have hf_nn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ f x := fun x hx ↦
    mul_nonneg (rieszPotentialReal_nonneg_of_ae (ae_nonneg_rpowSC hNpos p hnn))
      (Real.rpow_nonneg (hnn x hx) q)
  obtain ⟨hu_loc, hf_loc⟩ := locallyIntegrable_of_punctured_helmholtz_nonneg hN hu.contDiffOn
    hnn hu.tendsto_zero hf_cont hf_nn (fun x hx ↦ hu.eq hx)
  obtain ⟨R₁, _, hR₁⟩ := tendsto_cocompact_iff_forall_norm_le.mp htend 1 zero_lt_one
  obtain ⟨R₂, _, hR₂⟩ := tendsto_cocompact_iff_forall_norm_le.mp hu.tendsto_zero 1 zero_lt_one
  let R : ℝ := max (max R₁ R₂) 2
  let K : Set (EuclideanSpace ℝ (Fin N)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin N)) R \ ball 0 1
  have hK_sub : K ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun x hx ↦
    mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
      have h1 : 1 ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx.2
      linarith))
  obtain ⟨C_K, hC_K⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).diff
    (isOpen_ball (x := 0) (ε := 1))).exists_bound_of_continuousOn (hf_cont.mono hK_sub)
  refine ⟨hu_loc, htend, hf_loc, max 1 C_K, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x hx1 ↦ ?_⟩
  by_cases hxR : ‖x‖ ≤ R
  · have hmem : x ∈ K := ⟨mem_closedBall_zero_iff.mpr hxR,
      by simpa [mem_ball_zero_iff, not_lt] using hx1.le⟩
    have hbd : f x ≤ C_K := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC_K x hmem)
    exact hbd.trans (le_max_right 1 C_K)
  · push Not at hxR
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hI : rieszPotentialReal α (fun z ↦ u z ^ p) x ≤ 1 := by
      have := hR₁ x ((le_max_left R₁ R₂).trans ((le_max_left _ 2).trans hxR.le))
      rw [sub_zero] at this; exact (le_abs_self _).trans this.le
    have huq : u x ^ q ≤ 1 := by
      have := hR₂ x ((le_max_right R₁ R₂).trans ((le_max_left _ 2).trans hxR.le))
      rw [sub_zero, abs_of_nonneg (hnn x hx_ne)] at this
      exact Real.rpow_le_one (hnn x hx_ne) this.le hq₀.le
    calc f x ≤ 1 * 1 := mul_le_mul hI huq (Real.rpow_nonneg (hnn x hx_ne) q) zero_le_one
      _ = 1 := mul_one 1
      _ ≤ max 1 C_K := le_max_left 1 C_K

/-- Lemma 3.1 (Eq. (3.3)): under exterior polynomial decay
`u^p(x) ≤ c₀ ‖x‖^{-ᾱ}` with `ᾱ ∈ (α, N)`, both `u` and `I_α[u^p] u^q` are locally integrable,
`I_α[u^p](x) → 0` at infinity, and `I_α[u^p] u^q` is bounded on `‖x‖ > 1`. -/
theorem locallyIntegrable_and_bdd_far_nonlinearity {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hup_loc : LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume)
    (hup_dec : ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 < c₀ ∧
      ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → u x ^ p ≤ c₀ * ‖x‖ ^ (-αbar)) :
    LocallyIntegrable u volume ∧
      Tendsto (rieszPotentialReal α (fun y ↦ u y ^ p))
        (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) ∧
      LocallyIntegrable (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) volume ∧
      ∃ M > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ →
        rieszPotentialReal α (fun z ↦ u z ^ p) x * u x ^ q ≤ M := by
  obtain ⟨αbar, c₀, hαbar₀, hαbarN, hc₀, hup_far⟩ := hup_dec
  exact locallyIntegrable_and_bdd_far_nonlinearity_aux hN hα₀ hαN hp hq₀ hq₁ hu hnn
    (tendsto_rieszPotentialReal_cocompact_of_rpow_le hN hα₀ hαN hp hnn hup_loc hαbar₀ hαbarN
      hc₀ hup_far)

/-- `L¹(ℝ^N)` variant of Lemma 3.1 (Eq. (3.3)): when `u^p ∈ L¹(ℝ^N)`, both
`u` and `I_α[u^p] u^q` are locally integrable, `I_α[u^p](x) → 0` at infinity, and `I_α[u^p] u^q` is
bounded on `‖x‖ > 1`. -/
theorem locallyIntegrable_and_bdd_far_nonlinearity_of_integrable {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hup_int : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume) :
    LocallyIntegrable u volume ∧
      Tendsto (rieszPotentialReal α (fun y ↦ u y ^ p))
        (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) ∧
      LocallyIntegrable (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) volume ∧
      ∃ M > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ →
        rieszPotentialReal α (fun z ↦ u z ^ p) x * u x ^ q ≤ M :=
  locallyIntegrable_and_bdd_far_nonlinearity_aux hN hα₀ hαN hp hq₀ hq₁ hu hnn
    (tendsto_rieszPotentialReal_cocompact_of_integrable hN hα₀ hαN hp hnn
      hu.contDiffOn.continuousOn hup_int hu.tendsto_zero)

end Lemma31

end Papers.arxiv_1610_09062
