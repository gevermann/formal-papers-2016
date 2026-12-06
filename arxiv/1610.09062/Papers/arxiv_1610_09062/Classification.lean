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

public import Papers.arxiv_1610_09062.Defs
public import Papers.arxiv_1610_09062.GreenPotential
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Riesz Potential Decay at Infinity for Polynomial Exterior Bounds

This module establishes decay at infinity (`cocompact`) for the Riesz potential `I_α[u^p](x)`
when `u^p ∈ L¹_loc(ℝ^N)` satisfies an exterior polynomial bound `u(y)^p ≤ c₀ ‖y‖^{-ᾱ}` with
`ᾱ ∈ (α, N)` (Lemma 3.1, Eq. (3.3)), supporting Huyuan Chen and Feng Zhou,
*"Isolated singularities of positive solutions for Choquard equations in sublinear case"*,
`arXiv:1610.09062`, in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `tendsto_rieszPotentialReal_cocompact_of_rpow_le`: decay of `I_α[u^p](x)` as `‖x‖ → ∞` when
  `u^p ∈ L¹_loc(ℝ^N)` satisfies `u(y)^p ≤ c₀ ‖y‖^{-ᾱ}` for `‖y‖ > 1` with `ᾱ ∈ (α, N)`.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Lemma 3.1, Eq. (3.3)):
  `tendsto_rieszPotentialReal_cocompact_of_rpow_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set Topology
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace

section RieszDecayAtInfinity

/-- Unit vector along coordinate `0` in `EuclideanSpace ℝ (Fin N)` when `0 < N`. -/
private def unitVec {N : ℕ} (hN : 0 < N) : EuclideanSpace ℝ (Fin N) :=
  EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)

private lemma norm_unitVec {N : ℕ} (hN : 0 < N) : ‖unitVec hN‖ = 1 := by
  simp [unitVec]

private lemma unitVec_ne_zero {N : ℕ} (hN : 0 < N) : unitVec hN ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_unitVec hN, norm_zero] at this
  exact one_ne_zero this

/-- For `N > 0`, `z ≠ 0` holds Lebesgue-almost everywhere on `ℝ^N`. -/
private lemma ae_ne_zero {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

/-- For `N > 0`, a function nonnegative away from `0` satisfies `0 ≤ u y ^ p` a.e. -/
private lemma ae_nonneg_rpow_of_ne_zero {N : ℕ} (hN : 0 < N) (p : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ u y ^ p :=
  (ae_ne_zero hN).mono fun y hy ↦ Real.rpow_nonneg (hnn y hy) p

/-- Pointwise Riesz integrability at `x` when `g` is bounded on `ball x r` (`r > 0`),
`g ∈ L¹_loc(ℝ^N)`, and `|g y| ≤ c₀ ‖y‖^{-ᾱ}` for `‖y‖ > 1` with `ᾱ > α`. -/
private lemma isRieszIntegrableAt_of_ball_bdd_of_rpow_le {N : ℕ} (hN : 3 ≤ N)
    {α αbar c₀ r M : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hαbar₀ : α < αbar) (_hc₀ : 0 ≤ c₀)
    (hr : 0 < r) (_hM : 0 ≤ M)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_loc : LocallyIntegrable g volume)
    (x : EuclideanSpace ℝ (Fin N))
    (hg_near : ∀ᵐ y ∂volume.restrict (ball x r), |g y| ≤ M)
    (hg_far : ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → |g y| ≤ c₀ * ‖y‖ ^ (-αbar)) :
    IsRieszIntegrableAt α g x := by
  have hNpos : 0 < N := by omega
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])
  rw [isRieszIntegrableAt_iff]
  have hk_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (α - (N : ℝ))) volume :=
    (continuous_const.sub continuous_id).norm.measurable.pow_const _ |>.aestronglyMeasurable
  have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖x - y‖ ^ (α - (N : ℝ)) * g y) (ball x r) volume := by
    have hint_k := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume)
      (s := α - (N : ℝ)) (by rw [hfin]; linarith) x (R := r)
    refine (hint_k.mul_const M).mono' (hk_meas.restrict.mul hg_loc.aestronglyMeasurable.restrict) ?_
    filter_upwards [hg_near] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg (norm_nonneg _) _)
  let R₀ : ℝ := max (2 * ‖x‖ + 2) 2
  have h2a : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖x - y‖ ^ (α - (N : ℝ)) * g y) ((ball x r)ᶜ ∩ closedBall 0 R₀) volume := by
    refine (((hg_loc.integrableOn_isCompact (isCompact_closedBall 0 R₀)).mono_set
      Set.inter_subset_right).norm.const_mul (r ^ (α - (N : ℝ)))).mono'
      (hk_meas.restrict.mul hg_loc.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem
      (measurableSet_ball.compl.inter measurableSet_closedBall)] with y hy
    have hxy_ge : r ≤ ‖x - y‖ := by
      have h := hy.1; rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at h
      rwa [norm_sub_rev] at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hr hxy_ge (by linarith)) (abs_nonneg _)
  have h2b : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖x - y‖ ^ (α - (N : ℝ)) * g y) ((ball x r)ᶜ \ closedBall 0 R₀) volume := by
    let C_tail : ℝ := c₀ * (1 / 2 : ℝ) ^ (α - (N : ℝ))
    have hint_t : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖y‖ ^ (α - (N : ℝ) - αbar)) (closedBall 0 R₀)ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := R₀)
        (lt_of_lt_of_le zero_lt_two (le_max_right _ _)), hfin]
      linarith
    have hdom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        C_tail * ‖y‖ ^ (α - (N : ℝ) - αbar)) ((ball x r)ᶜ \ closedBall 0 R₀) volume :=
      (hint_t.mono_set (by intro y hy; exact hy.2)).const_mul C_tail
    refine hdom.mono' (hk_meas.restrict.mul hg_loc.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem
      (measurableSet_ball.compl.diff measurableSet_closedBall)] with y hy
    have hy_gt : R₀ < ‖y‖ := by simpa [mem_closedBall_zero_iff, not_le] using hy.2
    have hy1 : 1 < ‖y‖ :=
      lt_of_le_of_lt ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _)) hy_gt
    have hxy_ge : ‖y‖ / 2 ≤ ‖x - y‖ := by
      have h1 : 2 * ‖x‖ + 2 ≤ ‖y‖ := (le_max_left _ _).trans hy_gt.le
      have h2 := norm_add_le (y - x) x; simp only [sub_add_cancel, norm_sub_rev] at h2; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖x - y‖ ^ (α - (N : ℝ)) * |g y|
        ≤ (‖y‖ / 2) ^ (α - (N : ℝ)) * (c₀ * ‖y‖ ^ (-αbar)) :=
          mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hxy_ge (by linarith))
            (hg_far y hy1) (abs_nonneg _) (by positivity)
      _ = C_tail * (‖y‖ ^ (α - (N : ℝ)) * ‖y‖ ^ (-αbar)) := by
          rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) (by positivity),
            ← one_div]
          dsimp [C_tail]; ring
      _ = C_tail * ‖y‖ ^ (α - (N : ℝ) - αbar) := by
          rw [← Real.rpow_add (by linarith), ← sub_eq_add_neg]
  have hun2 : ((ball x r)ᶜ ∩ closedBall 0 R₀) ∪ ((ball x r)ᶜ \ closedBall 0 R₀) = (ball x r)ᶜ :=
    Set.inter_union_sdiff _ _
  rw [← integrableOn_univ, ← union_compl_self (ball x r), ← hun2]
  exact h1.union (h2a.union h2b)

/-- Pointwise Riesz integrability at `x` when `g` is bounded on `ball x r` (`r > 0`) and
`g ∈ L¹(ℝ^N)`. -/
private lemma isRieszIntegrableAt_of_ball_bdd_of_integrable {N : ℕ}
    {α r M : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r) (_hM : 0 ≤ M)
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

/-- Tail limit `∫_{(closedBall 0 (n + 4))ᶜ} ‖y‖ ^ s dy → 0` as `n → ∞` when `s < -N`. -/
private lemma tendsto_setIntegral_compl_closedBall_norm_rpow {N : ℕ} (hN : 3 ≤ N)
    {s : ℝ} (hs : s < -(N : ℝ)) :
    Tendsto (fun n : ℕ ↦
      ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) ((n : ℝ) + 4))ᶜ, ‖y‖ ^ s)
      atTop (𝓝 0) := by
  have hNpos : 0 < N := by omega
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])
  have hint1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ s)
      (closedBall 0 1)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := 1) zero_lt_one, hfin]
    exact hs
  have h_eq : ∀ n : ℕ,
      ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) ((n : ℝ) + 4))ᶜ, ‖y‖ ^ s =
      ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ,
        ((closedBall (0 : EuclideanSpace ℝ (Fin N)) ((n : ℝ) + 4))ᶜ).indicator
          (fun y ↦ ‖y‖ ^ s) y := fun n ↦ by
    have hsub : (closedBall (0 : EuclideanSpace ℝ (Fin N)) ((n : ℝ) + 4))ᶜ ⊆
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ :=
      compl_subset_compl.mpr (closedBall_subset_closedBall (by linarith))
    rw [setIntegral_indicator isClosed_closedBall.measurableSet.compl,
      Set.inter_eq_right.mpr hsub]
  simp_rw [h_eq]
  rw [← integral_zero (EuclideanSpace ℝ (Fin N)) ℝ (μ := volume.restrict (closedBall 0 1)ᶜ)]
  refine tendsto_integral_of_dominated_convergence
    (bound := fun y ↦ ‖y‖ ^ s)
    (fun n ↦ hint1.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet.compl)
    hint1 (fun n ↦ ae_of_all _ fun y ↦ ?_) ?_
  · rw [Real.norm_of_nonneg
      (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) y)]
    by_cases hy : y ∈ (closedBall (0 : EuclideanSpace ℝ (Fin N)) ((n : ℝ) + 4))ᶜ <;>
      simp [hy, Real.rpow_nonneg (norm_nonneg _) _]
  · filter_upwards with y
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt ‖y‖
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
    have hmem : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ((n : ℝ) + 4) := by
      rw [mem_closedBall_zero_iff]
      have : ‖y‖ < (n : ℝ) := lt_of_lt_of_le hn₀ (by exact_mod_cast hn)
      linarith
    simp [hmem]

/-- Decay at infinity of `I_α[u^p](x)` when `u^p ∈ L¹_loc(ℝ^N)` and `u(y)^p ≤ c₀ ‖y‖^{-ᾱ}` for
`‖y‖ > 1` with `ᾱ ∈ (α, N)`. -/
theorem tendsto_rieszPotentialReal_cocompact_of_rpow_le {N : ℕ} {α p αbar c₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (_hp : 0 < p) (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hup_loc : LocallyIntegrable (fun y ↦ u y ^ p) volume)
    (hαbar₀ : α < αbar) (hαbarN : αbar < (N : ℝ)) (hc₀ : 0 < c₀)
    (hup_far : ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → u y ^ p ≤ c₀ * ‖y‖ ^ (-αbar)) :
    Tendsto (rieszPotentialReal α (fun y ↦ u y ^ p))
      (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
  have hNpos : 0 < N := by omega
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])
  rw [tendsto_cocompact_iff_forall_norm_le]
  intro ε hε
  let C_tail : ℝ := c₀ * (1 / 2 : ℝ) ^ (α - (N : ℝ))
  have hC_tail_pos : 0 < C_tail := by positivity
  have hint_tail1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖y‖ ^ (α - (N : ℝ) - αbar)) (closedBall 0 1)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := 1) zero_lt_one, hfin]
    linarith
  obtain ⟨n_tail, hn_tail⟩ := Metric.tendsto_atTop.mp
    (tendsto_setIntegral_compl_closedBall_norm_rpow hN (s := α - (N : ℝ) - αbar) (by linarith))
    (ε / (4 * C_tail)) (by positivity)
  let R : ℝ := (n_tail : ℝ) + 4
  have hR4 : 4 ≤ R := by dsimp [R]; linarith
  have hR_tail : C_tail *
      ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ, ‖y‖ ^ (α - (N : ℝ) - αbar) <
      ε / 4 := by
    have h0 := hn_tail n_tail le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
      isClosed_closedBall.measurableSet.compl fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at h0
    calc C_tail * ∫ y in (closedBall 0 R)ᶜ, ‖y‖ ^ (α - (N : ℝ) - αbar)
        < C_tail * (ε / (4 * C_tail)) := mul_lt_mul_of_pos_left h0 hC_tail_pos
      _ = ε / 4 := by field_simp [hC_tail_pos.ne']
  let M_R : ℝ := ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin N)) R, u y ^ p
  have hM_R_nn : 0 ≤ M_R := setIntegral_nonneg_of_ae
    ((ae_ne_zero hNpos).mono fun y hy ↦ Real.rpow_nonneg (hnn y hy) p)
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_pos : 0 < V₁ := TauCeti.volume_real_unitBall_pos N
  let C₂ : ℝ := c₀ * ((N : ℝ) * V₁ / α)
  let C₄ : ℝ := c₀ * (2 / 3 : ℝ) ^ (-αbar) * ((N : ℝ) * V₁ * ((3 : ℝ) ^ α / α))
  have ht1 : Tendsto (fun r : ℝ ↦ (r / 2) ^ (α - (N : ℝ)) * M_R) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (r / 2) ^ (-((N : ℝ) - α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < (N : ℝ) - α)).comp
        (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹))
    simpa [sub_eq_add_neg, neg_sub] using h1.mul_const M_R
  have ht2 : Tendsto (fun r : ℝ ↦ C₂ * (r / 2) ^ (-αbar)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (r / 2) ^ (-αbar)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < αbar)).comp
        (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹))
    simpa using h1.const_mul C₂
  have ht4 : Tendsto (fun r : ℝ ↦ C₄ * r ^ (α - αbar)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r ^ (-(αbar - α))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < αbar - α)
    simpa [sub_eq_add_neg, neg_sub] using h1.const_mul C₄
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp ht1 (ε / 4) (by positivity)
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp ht2 (ε / 4) (by positivity)
  obtain ⟨R₄, hR₄⟩ := Metric.tendsto_atTop.mp ht4 (ε / 4) (by positivity)
  refine ⟨max (2 * R) (max R₁ (max R₂ R₄)), by positivity, fun x hx ↦ ?_⟩
  have hx2R : 2 * R ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hxR₁ : R₁ ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxR₂ : R₂ ≤ ‖x‖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxR₄ : R₄ ≤ ‖x‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hx_pos : 0 < ‖x‖ := by linarith
  have hx_sub1_pos : 0 < ‖x‖ - 1 := by linarith
  have hint_x : IsRieszIntegrableAt α (fun y ↦ u y ^ p) x := by
    refine isRieszIntegrableAt_of_ball_bdd_of_rpow_le hN hα₀ hαN hαbar₀ hc₀.le zero_lt_one
      (by positivity : 0 ≤ c₀ * (‖x‖ - 1) ^ (-αbar)) hup_loc x ?_ fun y hy1 ↦ ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (ae_ne_zero hNpos)] with y hy hy0
      have hxy : ‖y - x‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy
      rw [norm_sub_rev] at hxy
      have hy_ge : ‖x‖ - 1 ≤ ‖y‖ := by
        have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; linarith
      rw [abs_of_nonneg (Real.rpow_nonneg (hnn y hy0) _)]
      exact (hup_far y (by linarith)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx_sub1_pos hy_ge (by linarith)) hc₀.le)
    · rw [abs_of_nonneg (Real.rpow_nonneg (hnn y (norm_ne_zero_iff.mp (by linarith))) _)]
      exact hup_far y hy1
  rw [isRieszIntegrableAt_iff] at hint_x
  let S₁ : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 R
  let S₂ : Set (EuclideanSpace ℝ (Fin N)) := ball x 1
  let S₃ : Set (EuclideanSpace ℝ (Fin N)) := (S₁ ∪ S₂)ᶜ ∩ {y | ‖y‖ ≤ 2 * ‖x - y‖}
  let S₄ : Set (EuclideanSpace ℝ (Fin N)) := (S₁ ∪ S₂)ᶜ ∩ {y | 2 * ‖x - y‖ < ‖y‖}
  have hS₁_m : MeasurableSet S₁ := measurableSet_closedBall
  have hS₂_m : MeasurableSet S₂ := measurableSet_ball
  have hS₃_m : MeasurableSet S₃ :=
    (hS₁_m.union hS₂_m).compl.inter (isClosed_le continuous_norm
      (continuous_const.mul (continuous_const.sub continuous_id).norm)).measurableSet
  have hS₄_m : MeasurableSet S₄ :=
    (hS₁_m.union hS₂_m).compl.inter (isOpen_lt
      (continuous_const.mul
        (continuous_const.sub continuous_id).norm) continuous_norm).measurableSet
  have hdisj12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
    have h1 : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy1
    have h2 : ‖y - x‖ < 1 := mem_ball_iff_norm.mp hy2
    rw [norm_sub_rev] at h2
    have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; linarith
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ :=
    disjoint_compl_right.mono_right Set.inter_subset_left
  have hdisj1234 : Disjoint ((S₁ ∪ S₂) ∪ S₃) S₄ := by
    rw [Set.disjoint_union_left]
    refine ⟨disjoint_compl_right.mono_right Set.inter_subset_left,
      Set.disjoint_left.mpr fun y hy3 hy4 ↦ ?_⟩
    have h3 : ‖y‖ ≤ 2 * ‖x - y‖ := hy3.2
    have h4 : 2 * ‖x - y‖ < ‖y‖ := hy4.2
    linarith
  have huniv : ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ = univ := by
    ext y; simp only [S₃, S₄, mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, mem_univ,
      iff_true]
    by_cases h12 : y ∈ S₁ ∪ S₂
    · exact Or.inl (Or.inl h12)
    · by_cases h3 : ‖y‖ ≤ 2 * ‖x - y‖
      · exact Or.inl (Or.inr ⟨h12, h3⟩)
      · exact Or.inr ⟨h12, not_le.mp h3⟩
  have hsplit : rieszPotentialReal α (fun y ↦ u y ^ p) x =
      (∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p) +
      (∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p) +
      (∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p) +
      (∫ y in S₄, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p) := by
    rw [rieszPotentialReal_def, ← setIntegral_univ, ← huniv,
      setIntegral_union hdisj1234 hS₄_m (hint_x.integrableOn) (hint_x.integrableOn),
      setIntegral_union hdisj123 hS₃_m (hint_x.integrableOn) (hint_x.integrableOn),
      setIntegral_union hdisj12 hS₂_m (hint_x.integrableOn) (hint_x.integrableOn)]
  have hI₁ : ∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p < ε / 4 := by
    have hle : ∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p ≤
        (‖x‖ / 2) ^ (α - (N : ℝ)) * M_R := by
      calc ∫ y in S₁, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p
          ≤ ∫ y in S₁, (‖x‖ / 2) ^ (α - (N : ℝ)) * u y ^ p := by
            refine setIntegral_mono_ae_restrict hint_x.integrableOn
              ((hup_loc.integrableOn_isCompact (isCompact_closedBall 0 R)).const_mul _) ?_
            filter_upwards [ae_restrict_mem hS₁_m,
              ae_restrict_of_ae (ae_ne_zero hNpos)] with y hy hy0
            have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
            have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
              have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; linarith
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (by positivity) hxy_ge (by linarith))
              (Real.rpow_nonneg (hnn y hy0) _)
        _ = (‖x‖ / 2) ^ (α - (N : ℝ)) * M_R := integral_const_mul _ _
    have h0 := hR₁ ‖x‖ hxR₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hM_R_nn)] at h0
    linarith
  have hI₂ : ∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p < ε / 4 := by
    have hint_k2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖x - y‖ ^ (α - (N : ℝ))) S₂ volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
        (by rw [hfin]; linarith) x (R := 1)
    have hle : ∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p ≤
        C₂ * (‖x‖ / 2) ^ (-αbar) := by
      calc ∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p
          ≤ ∫ y in S₂, (c₀ * (‖x‖ / 2) ^ (-αbar)) * ‖x - y‖ ^ (α - (N : ℝ)) := by
            refine setIntegral_mono_ae_restrict hint_x.integrableOn (hint_k2.const_mul _) ?_
            filter_upwards [ae_restrict_mem hS₂_m,
              ae_restrict_of_ae (ae_ne_zero hNpos)] with y hy hy0
            have hxy : ‖y - x‖ < 1 := mem_ball_iff_norm.mp hy
            rw [norm_sub_rev] at hxy
            have hy_ge : ‖x‖ / 2 ≤ ‖y‖ := by
              have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; linarith
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right ((hup_far y (by linarith)).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (by positivity) hy_ge (by linarith)) hc₀.le))
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = (c₀ * (‖x‖ / 2) ^ (-αbar)) * ∫ y in S₂, ‖x - y‖ ^ (α - (N : ℝ)) :=
            integral_const_mul _ _
        _ = C₂ * (‖x‖ / 2) ^ (-αbar) := by
            rw [TauCeti.integral_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
              (by rw [hfin]; linarith) zero_le_one x, hfin, Real.one_rpow]
            dsimp [C₂, V₁]; ring
    have h0 := hR₂ ‖x‖ hxR₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    linarith
  have hI₃ : ∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p < ε / 4 := by
    have hsub3 : S₃ ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ :=
      Set.inter_subset_left.trans (compl_subset_compl.mpr Set.subset_union_left)
    have hint_tR : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖y‖ ^ (α - (N : ℝ) - αbar)) (closedBall 0 R)ᶜ volume :=
      hint_tail1.mono_set (compl_subset_compl.mpr (closedBall_subset_closedBall (by linarith)))
    have hle : ∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p ≤
        C_tail * ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R)ᶜ,
          ‖y‖ ^ (α - (N : ℝ) - αbar) := by
      calc ∫ y in S₃, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p
          ≤ ∫ y in S₃, C_tail * ‖y‖ ^ (α - (N : ℝ) - αbar) := by
            refine setIntegral_mono_ae_restrict hint_x.integrableOn
              ((hint_tR.mono_set hsub3).const_mul C_tail) ?_
            filter_upwards [ae_restrict_mem hS₃_m] with y hy
            have hy_gt : R < ‖y‖ := by
              have h := hy.1; rw [mem_compl_iff, mem_union, not_or] at h
              simpa [S₁, mem_closedBall_zero_iff, not_le] using h.1
            have hy1 : 1 < ‖y‖ := by linarith
            have hy2xy : ‖y‖ ≤ 2 * ‖x - y‖ := hy.2
            have hxy_ge : ‖y‖ / 2 ≤ ‖x - y‖ := by linarith
            calc ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p
                ≤ (‖y‖ / 2) ^ (α - (N : ℝ)) * (c₀ * ‖y‖ ^ (-αbar)) :=
                  mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hxy_ge (by linarith))
                    (hup_far y hy1)
                    (Real.rpow_nonneg (hnn y (norm_ne_zero_iff.mp (by linarith))) _)
                    (by positivity)
              _ = C_tail * (‖y‖ ^ (α - (N : ℝ)) * ‖y‖ ^ (-αbar)) := by
                  rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) (by positivity),
                    ← one_div]
                  dsimp [C_tail]; ring
              _ = C_tail * ‖y‖ ^ (α - (N : ℝ) - αbar) := by
                  rw [← Real.rpow_add (by linarith), ← sub_eq_add_neg]
        _ = C_tail * ∫ y in S₃, ‖y‖ ^ (α - (N : ℝ) - αbar) := integral_const_mul _ _
        _ ≤ C_tail * ∫ y in (closedBall 0 R)ᶜ, ‖y‖ ^ (α - (N : ℝ) - αbar) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_tR
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub3.eventuallySubset)
              hC_tail_pos.le
    linarith
  have hI₄ : ∫ y in S₄, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p < ε / 4 := by
    have hsub4 : S₄ ⊆ ball x (3 * ‖x‖) := fun y hy ↦ by
      rw [mem_ball_iff_norm, norm_sub_rev]
      have h1 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        have := norm_add_le x (y - x); rw [add_sub_cancel, norm_sub_rev] at this; exact this
      have h2xy : 2 * ‖x - y‖ < ‖y‖ := hy.2
      have h3 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      linarith
    have hint_k4 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖x - y‖ ^ (α - (N : ℝ))) (ball x (3 * ‖x‖)) volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
        (by rw [hfin]; linarith) x (R := 3 * ‖x‖)
    have hle : ∫ y in S₄, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p ≤ C₄ * ‖x‖ ^ (α - αbar) := by
      calc ∫ y in S₄, ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p
          ≤ ∫ y in S₄, (c₀ * ((2 / 3 : ℝ) * ‖x‖) ^ (-αbar)) * ‖x - y‖ ^ (α - (N : ℝ)) := by
            refine setIntegral_mono_ae_restrict hint_x.integrableOn
              ((hint_k4.mono_set hsub4).const_mul _) ?_
            filter_upwards [ae_restrict_mem hS₄_m] with y hy
            have hy_gt : R < ‖y‖ := by
              have h := hy.1; rw [mem_compl_iff, mem_union, not_or] at h
              simpa [S₁, mem_closedBall_zero_iff, not_le] using h.1
            have hy1 : 1 < ‖y‖ := by linarith
            have h2xy : 2 * ‖x - y‖ < ‖y‖ := hy.2
            have hy_ge : (2 / 3 : ℝ) * ‖x‖ ≤ ‖y‖ := by
              have := norm_add_le (x - y) y; simp only [sub_add_cancel] at this; linarith
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right ((hup_far y hy1).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (by positivity) hy_ge (by linarith)) hc₀.le))
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = (c₀ * ((2 / 3 : ℝ) * ‖x‖) ^ (-αbar)) * ∫ y in S₄, ‖x - y‖ ^ (α - (N : ℝ)) :=
            integral_const_mul _ _
        _ ≤ (c₀ * ((2 / 3 : ℝ) * ‖x‖) ^ (-αbar)) *
              ∫ y in ball x (3 * ‖x‖), ‖x - y‖ ^ (α - (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_k4
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub4.eventuallySubset)
              (by positivity)
        _ = C₄ * ‖x‖ ^ (α - αbar) := by
            rw [TauCeti.integral_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
              (by rw [hfin]; linarith) (by positivity) x, hfin,
              Real.mul_rpow (by norm_num) hx_pos.le, Real.mul_rpow (by norm_num) hx_pos.le]
            have hadd : (N : ℝ) + (α - (N : ℝ)) = α := by ring
            rw [hadd]
            calc c₀ * ((2 / 3 : ℝ) ^ (-αbar) * ‖x‖ ^ (-αbar)) *
                  ((N : ℝ) * V₁ * ((3 : ℝ) ^ α * ‖x‖ ^ α / α))
                = C₄ * (‖x‖ ^ (-αbar) * ‖x‖ ^ α) := by dsimp [C₄, V₁]; ring
              _ = C₄ * ‖x‖ ^ (α - αbar) := by
                  rw [← Real.rpow_add hx_pos]; congr 2; ring
    have h0 := hR₄ ‖x‖ hxR₄
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    linarith
  have hnonneg : 0 ≤ rieszPotentialReal α (fun y ↦ u y ^ p) x :=
    rieszPotentialReal_nonneg_of_ae (ae_nonneg_rpow_of_ne_zero hNpos p hnn)
  rw [sub_zero, abs_of_nonneg hnonneg, hsplit]
  linarith

end RieszDecayAtInfinity

end Papers.arxiv_1610_09062
