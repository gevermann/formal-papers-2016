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

public import Papers.arxiv_1610_09062.BrezisLionsHelpers
public import Papers.arxiv_1610_09062.Defs
public import Papers.arxiv_1610_09062.GreenKernel
public import Papers.arxiv_1610_09062.GreenPotential
public import Papers.arxiv_1610_09062.Nonexistence
public import Papers.arxiv_1610_09062.Supersolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_1610_09062.BrezisLionsGreen
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.ZerothOrderMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Iteration Definitions, Local Hölder Riesz Estimate, and Supersolution Green Representation

This module provides the Section 3.2 Picard iteration definitions (`iterSeq`,
`minimalSingularSol`), local Hölder regularity for Riesz potentials, and the Green potential
representation (`supersolProfile_eq_greenPotential_add`) of the Section 3.2 barrier `w_k` in
Huyuan Chen and Feng Zhou, *"Isolated singularities of positive solutions for Choquard equations in
sublinear case"*, `arXiv:1610.09062`, in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). Convergence of `iterSeq`, minimality of
`minimalSingularSol`, and Theorem 1.3 are established in `MinimalSolution.lean`
and `Decay.lean`.

## Main declarations

* `iterSeq`, `iterSeq_zero`, `iterSeq_succ`: monotone Picard iteration
  `v_0 = k Γ₀`, `v_{n+1} = 𝔾[I_α[v_n^p] v_n^q] + k Γ₀`.
* `minimalSingularSol`, `minimalSingularSol_def`: pointwise supremum `u_k(x) = ⨆ n, v_n(x)`.
* `holderOnWith_rieszPotentialReal_of_integrable_bdd`, `holderOnWith_mul_of_bdd`,
  `rpow_abs_sub_le_of_ge`: local Hölder regularity of Riesz potentials and products.
* `supersolProfile_props`, `supersolProfile_eq_greenPotential_add`: `L¹_loc` / `L^p` integrability
  and Green representation `w = 𝔾[fw] + k Γ₀` for the Section 3.2 supersolution barrier.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.2 (Eq. (3.5), Lemma 3.2): `iterSeq`, `minimalSingularSol`,
  `supersolProfile_eq_greenPotential_add`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

section IterationDefs

/-- Monotone Picard iteration sequence `v_0 = k Γ₀`, `v_{n+1} = 𝔾[I_α[v_n^p] v_n^q] + k Γ₀`. -/
def iterSeq (N : ℕ) (α p q k : ℝ) : ℕ → EuclideanSpace ℝ (Fin N) → ℝ
  | 0, x => k * greenKernel x
  | n + 1, x =>
      greenPotential (fun y ↦ rieszPotentialReal α (fun z ↦ iterSeq N α p q k n z ^ p) y *
        iterSeq N α p q k n y ^ q) x + k * greenKernel x

/-- Base case `iterSeq N α p q k 0 x = k * greenKernel x`. -/
@[simp]
theorem iterSeq_zero (N : ℕ) (α p q k : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    iterSeq N α p q k 0 x = k * greenKernel x := by
  rw [iterSeq]

/-- Recurrence step for `iterSeq`. -/
@[simp]
theorem iterSeq_succ (N : ℕ) (α p q k : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    iterSeq N α p q k (n + 1) x =
      greenPotential (fun y ↦ rieszPotentialReal α (fun z ↦ iterSeq N α p q k n z ^ p) y *
        iterSeq N α p q k n y ^ q) x + k * greenKernel x := by
  rw [iterSeq]

/-- Pointwise limit (supremum) `u_k(x) = ⨆ n, iterSeq N α p q k n x` of the monotone Picard
iteration. -/
def minimalSingularSol (N : ℕ) (α p q k : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⨆ n : ℕ, iterSeq N α p q k n x

/-- Unfolding lemma for `minimalSingularSol`. -/
theorem minimalSingularSol_def (N : ℕ) (α p q k : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    minimalSingularSol N α p q k x = ⨆ n : ℕ, iterSeq N α p q k n x := by
  rw [minimalSingularSol]

end IterationDefs

section LocalHolderRiesz

private lemma dim_propsE {N : ℕ} (hN : 3 ≤ N) :
    0 < N ∧ (3 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N ∧
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have hNpos : 0 < N := by omega
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨hNpos, hN3, by linarith, by simp,
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])⟩

private lemma ae_ne_zeroE {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

private lemma measurable_of_continuousOn_compl_zero {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N)))) :
    Measurable f :=
  measurable_of_restrict_of_restrict_compl (measurableSet_singleton 0) Measurable.of_discrete
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable

private lemma nhdsNE_zero_neBot {N : ℕ} (hN : 0 < N) :
    (𝓝[≠] (0 : EuclideanSpace ℝ (Fin N))).NeBot := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp ⟨0, hN⟩) h
    simp [e₀] at h0
  have ht : Tendsto (fun r : ℝ ↦ r • e₀) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ smul_ne_zero hr.ne' he₀⟩
    have hc : Continuous (fun r : ℝ ↦ r • e₀) := continuous_id.smul continuous_const
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact ht.neBot

private lemma isRieszIntegrableAt_of_ball_bdd_of_integrableE {N : ℕ}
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

private lemma norm_fderiv_norm_sub_rpow_le {N : ℕ} (s : ℝ)
    {y z : EuclideanSpace ℝ (Fin N)} (hzy : z ≠ y) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - y‖ ^ s)
      ((s * ‖z - y‖ ^ (s - 2)) • innerSL ℝ (z - y)) z ∧
    ‖(s * ‖z - y‖ ^ (s - 2)) • innerSL ℝ (z - y)‖ ≤ |s| * ‖z - y‖ ^ (s - 1) := by
  have hne : z - y ≠ 0 := sub_ne_zero.mpr hzy
  have hz_pos : 0 < ‖z - y‖ := norm_pos_iff.mpr hne
  have hd_sub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ w - y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) z :=
    (hasFDerivAt_id z).sub_const y
  have hd_sq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (z - y)) z := by
    have h_inner : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ ⟪w - y, w - y⟫_ℝ)
        ((2 : ℝ) • innerSL ℝ (z - y)) z :=
      (hd_sub.inner ℝ hd_sub).congr_fderiv (by
        ext v; simp [real_inner_comm (z - y) v, inner_sub_left, two_mul])
    have heq : (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - y‖ ^ 2) =
        fun w ↦ ⟪w - y, w - y⟫_ℝ := funext fun w ↦ (real_inner_self_eq_norm_sq _).symm
    rwa [heq]
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (s / 2)) ((s / 2) * (‖z - y‖ ^ 2) ^ (s / 2 - 1))
      (‖z - y‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (pow_pos hz_pos 2).ne')
  have hd_comp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ (‖w - y‖ ^ 2) ^ (s / 2))
      (((s / 2) * (‖z - y‖ ^ 2) ^ (s / 2 - 1)) • ((2 : ℝ) • innerSL ℝ (z - y))) z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ ↦ t ^ (s / 2)) z hd_pow hd_sq
  have heq_fn : (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - y‖ ^ s) =
      fun w ↦ (‖w - y‖ ^ 2) ^ (s / 2) := funext fun w ↦ by
    rw [← Real.rpow_natCast ‖w - y‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    ring_nf
  have heq_der : ((s / 2) * (‖z - y‖ ^ 2) ^ (s / 2 - 1)) • ((2 : ℝ) • innerSL ℝ (z - y)) =
      (s * ‖z - y‖ ^ (s - 2)) • innerSL ℝ (z - y) := by
    rw [smul_smul]; congr 1
    rw [← Real.rpow_natCast ‖z - y‖ 2, ← Real.rpow_mul hz_pos.le, Nat.cast_ofNat]
    have h2 : 2 * (s / 2 - 1) = s - 2 := by ring
    rw [h2]; ring
  rw [heq_fn, ← heq_der]
  refine ⟨hd_comp, ?_⟩
  rw [heq_der]
  have hinner_norm : ‖innerSL ℝ (z - y)‖ ≤ ‖z - y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [coe_innerSL_apply]
    exact abs_real_inner_le_norm (z - y) v
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hz_pos.le _)]
  calc |s| * ‖z - y‖ ^ (s - 2) * ‖innerSL ℝ (z - y)‖
      ≤ |s| * ‖z - y‖ ^ (s - 2) * ‖z - y‖ :=
        mul_le_mul_of_nonneg_left hinner_norm (mul_nonneg (abs_nonneg _) (by positivity))
    _ = |s| * (‖z - y‖ ^ (s - 2) * ‖z - y‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = |s| * ‖z - y‖ ^ (s - 1) := by
        rw [← Real.rpow_add hz_pos, show s - 2 + 1 = s - 1 by ring]

private lemma norm_sub_rpow_diff_le_ball {N : ℕ} {s : ℝ} (hs : s ≤ 0)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : Convex ℝ U)
    {y : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ z ∈ U, δ ≤ ‖z - y‖) {x₁ x₂ : EuclideanSpace ℝ (Fin N)}
    (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) :
    |‖x₁ - y‖ ^ s - ‖x₂ - y‖ ^ s| ≤ |s| * δ ^ (s - 1) * ‖x₁ - x₂‖ := by
  have h_diff : ∀ z ∈ U, HasFDerivWithinAt (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - y‖ ^ s)
      ((s * ‖z - y‖ ^ (s - 2)) • innerSL ℝ (z - y)) U z := fun z hz ↦
    (norm_fderiv_norm_sub_rpow_le (y := y) (z := z) s
      (sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hδ (hdist z hz))))).1.hasFDerivWithinAt
  have h_bd : ∀ z ∈ U, ‖(s * ‖z - y‖ ^ (s - 2)) • innerSL ℝ (z - y)‖ ≤ |s| * δ ^ (s - 1) :=
    fun z hz ↦ by
      have h1 := (norm_fderiv_norm_sub_rpow_le (y := y) (z := z) s
        (sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hδ (hdist z hz))))).2
      have h2 : ‖z - y‖ ^ (s - 1) ≤ δ ^ (s - 1) :=
        Real.rpow_le_rpow_of_nonpos hδ (hdist z hz) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  simpa [Real.norm_eq_abs, norm_sub_rev] using
    hU.norm_image_sub_le_of_norm_hasFDerivWithin_le h_diff h_bd hx₂ hx₁

/-- Local Hölder continuity on `ball x₀ r` of the Riesz potential `I_α[g]` when `g ∈ L¹(ℝ^N)` is
essentially bounded by `M` on `ball x₀ (2 * r)`, with exponent `min (1/2) (α/2)`. -/
theorem holderOnWith_rieszPotentialReal_of_integrable_bdd {N : ℕ} (hN : 3 ≤ N)
    {α r M : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r) (hM : 0 ≤ M)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_int : Integrable g volume)
    (x₀ : EuclideanSpace ℝ (Fin N))
    (hg_near : ∀ᵐ y ∂volume.restrict (ball x₀ (2 * r)), |g y| ≤ M) :
    let γ : ℝ≥0 := ⟨min (1 / 2 : ℝ) (α / 2), by positivity⟩
    ∃ H : ℝ≥0, HolderOnWith H γ (rieszPotentialReal α g) (ball x₀ r) := by
  obtain ⟨_, _, _, hfin, _⟩ := dim_propsE hN
  let γ_r : ℝ := min (1 / 2 : ℝ) (α / 2)
  let γ : ℝ≥0 := ⟨γ_r, by positivity⟩
  have hγ₀ : 0 < γ_r := lt_min (by norm_num) (by positivity)
  have hγ_half : γ_r ≤ 1 / 2 := min_le_left _ _
  have hγ_alpha : γ_r ≤ α / 2 := min_le_right _ _
  have hint_x : ∀ x ∈ ball x₀ r, IsRieszIntegrableAt α g x := fun x hx ↦ by
    refine isRieszIntegrableAt_of_ball_bdd_of_integrableE (M := M) hα₀ hαN hr hg_int x ?_
    exact ae_restrict_of_ae_restrict_of_subset (fun y hy ↦ by
      rw [mem_ball] at hy hx ⊢; linarith [dist_triangle y x x₀]) hg_near
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let I_abs : ℝ := ∫ y : EuclideanSpace ℝ (Fin N), |g y|
  have hI_abs_nn : 0 ≤ I_abs := integral_nonneg fun _ ↦ abs_nonneg _
  let B₀ : ℝ := M * ((N : ℝ) * V₁ * ((3 * r) ^ α / α)) + r ^ (α - (N : ℝ)) * I_abs
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have h_pt_bd : ∀ x ∈ ball x₀ r, |rieszPotentialReal α g x| ≤ B₀ := fun x hx ↦ by
    have hx_int := (isRieszIntegrableAt_iff α g x).mp (hint_x x hx)
    have hx_abs : Integrable (fun y ↦ ‖x - y‖ ^ (α - (N : ℝ)) * |g y|) volume :=
      hx_int.abs.congr (ae_of_all _ fun y ↦ by
        dsimp only
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    have hsub : ball x₀ (2 * r) ⊆ ball x (3 * r) := fun y hy ↦ by
      rw [mem_ball] at hy hx ⊢; linarith [dist_triangle y x₀ x, dist_comm x₀ x]
    have hint_k := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume)
      (s := α - (N : ℝ)) (by rw [hfin]; linarith) x (R := 3 * r)
    have h1 : ∫ y in ball x₀ (2 * r), ‖x - y‖ ^ (α - (N : ℝ)) * |g y| ≤
        M * ((N : ℝ) * V₁ * ((3 * r) ^ α / α)) := by
      have hae : ∀ᵐ y ∂volume.restrict (ball x₀ (2 * r)),
          ‖x - y‖ ^ (α - (N : ℝ)) * |g y| ≤ M * ‖x - y‖ ^ (α - (N : ℝ)) := by
        filter_upwards [hg_near] with y hy
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg (norm_nonneg _) _)
      calc ∫ y in ball x₀ (2 * r), ‖x - y‖ ^ (α - (N : ℝ)) * |g y|
          ≤ ∫ y in ball x₀ (2 * r), M * ‖x - y‖ ^ (α - (N : ℝ)) :=
            setIntegral_mono_ae_restrict hx_abs.integrableOn
              ((hint_k.mono_set hsub).const_mul M) hae
        _ = M * ∫ y in ball x₀ (2 * r), ‖x - y‖ ^ (α - (N : ℝ)) := integral_const_mul _ _
        _ ≤ M * ∫ y in ball x (3 * r), ‖x - y‖ ^ (α - (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_k
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Eventually.of_forall hsub)) hM
        _ = _ := by
            rw [TauCeti.integral_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
              (by rw [hfin]; linarith) (by positivity) x, hfin,
              show (N : ℝ) + (α - (N : ℝ)) = α by ring]
    have h2 : ∫ y in (ball x₀ (2 * r))ᶜ, ‖x - y‖ ^ (α - (N : ℝ)) * |g y| ≤
        r ^ (α - (N : ℝ)) * I_abs := by
      have hae : ∀ᵐ y ∂volume.restrict (ball x₀ (2 * r))ᶜ,
          ‖x - y‖ ^ (α - (N : ℝ)) * |g y| ≤ r ^ (α - (N : ℝ)) * |g y| := by
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        have hy_ge : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hy
        have hx_lt : ‖x - x₀‖ < r := mem_ball_iff_norm.mp hx
        have hxy : r ≤ ‖x - y‖ := by
          have := norm_add_le (y - x) (x - x₀)
          rw [show (y - x) + (x - x₀) = y - x₀ by abel, norm_sub_rev y x] at this; linarith
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hr hxy (by linarith)) (abs_nonneg _)
      calc ∫ y in (ball x₀ (2 * r))ᶜ, ‖x - y‖ ^ (α - (N : ℝ)) * |g y|
          ≤ ∫ y in (ball x₀ (2 * r))ᶜ, r ^ (α - (N : ℝ)) * |g y| :=
            setIntegral_mono_ae_restrict hx_abs.integrableOn
              (hg_int.abs.integrableOn.const_mul _) hae
        _ = r ^ (α - (N : ℝ)) * ∫ y in (ball x₀ (2 * r))ᶜ, |g y| := integral_const_mul _ _
        _ ≤ r ^ (α - (N : ℝ)) * I_abs := mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hg_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)) (by positivity)
    calc |rieszPotentialReal α g x|
        ≤ ∫ y, |‖x - y‖ ^ (α - (N : ℝ)) * g y| := by
          rw [rieszPotentialReal_def]; exact abs_integral_le_integral_abs
      _ = ∫ y, ‖x - y‖ ^ (α - (N : ℝ)) * |g y| := integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
      _ = (∫ y in ball x₀ (2 * r), ‖x - y‖ ^ (α - (N : ℝ)) * |g y|) +
            ∫ y in (ball x₀ (2 * r))ᶜ, ‖x - y‖ ^ (α - (N : ℝ)) * |g y| := by
          rw [← setIntegral_univ, ← union_compl_self (ball x₀ (2 * r)),
            setIntegral_union disjoint_compl_right measurableSet_ball.compl
              hx_abs.integrableOn hx_abs.integrableOn]
      _ ≤ B₀ := add_le_add h1 h2
  let C₁ : ℝ := M * ((N : ℝ) * V₁ * ((2 ^ α + 3 ^ α) / α)) * (r / 2) ^ (α - γ_r)
  let C₂ : ℝ := M * |α - (N : ℝ)| * (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) *
    ((N : ℝ) * V₁ * ((3 * r) ^ (α - γ_r) / (α - γ_r)))
  let C₃ : ℝ := |α - (N : ℝ)| * r ^ (α - (N : ℝ) - γ_r) * I_abs
  let C_big : ℝ := 2 * B₀ * (2 / r) ^ γ_r
  let H_r : ℝ := max C_big (C₁ + C₂ + C₃)
  have hH_nn : 0 ≤ H_r := le_trans (by positivity : 0 ≤ C_big) (le_max_left _ _)
  let H : ℝ≥0 := ⟨H_r, hH_nn⟩
  refine ⟨H, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) γ.coe_nonneg,
    show (H : ℝ≥0∞) = ENNReal.ofReal H_r from ENNReal.ofReal_coe_nnreal.symm,
    ← ENNReal.ofReal_mul hH_nn]
  apply ENNReal.ofReal_le_ofReal
  change |rieszPotentialReal α g x₁ - rieszPotentialReal α g x₂| ≤ H_r * ‖x₁ - x₂‖ ^ γ_r
  rcases eq_or_ne x₁ x₂ with rfl | hx₁₂
  · simp [Real.zero_rpow hγ₀.ne']
  set d : ℝ := ‖x₁ - x₂‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hx₁₂)
  by_cases hd_large : r / 2 ≤ d
  · have hpow : 1 ≤ (2 / r) ^ γ_r * d ^ γ_r := by
      have h1 : 1 ≤ (2 / r) * d := by
        calc (1 : ℝ) = (2 / r) * (r / 2) := by field_simp [hr.ne']
          _ ≤ (2 / r) * d := mul_le_mul_of_nonneg_left hd_large (by positivity)
      calc (1 : ℝ) ≤ ((2 / r) * d) ^ γ_r := Real.one_le_rpow h1 hγ₀.le
        _ = (2 / r) ^ γ_r * d ^ γ_r := Real.mul_rpow (by positivity) hd_pos.le
    calc |rieszPotentialReal α g x₁ - rieszPotentialReal α g x₂|
        ≤ |rieszPotentialReal α g x₁| + |rieszPotentialReal α g x₂| := abs_sub _ _
      _ ≤ 2 * B₀ := by linarith [h_pt_bd x₁ hx₁, h_pt_bd x₂ hx₂]
      _ ≤ (2 * B₀) * ((2 / r) ^ γ_r * d ^ γ_r) := le_mul_of_one_le_right (by positivity) hpow
      _ = C_big * d ^ γ_r := by dsimp [C_big]; ring
      _ ≤ H_r * d ^ γ_r := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hd_large
    have hx1_int := (isRieszIntegrableAt_iff α g x₁).mp (hint_x x₁ hx₁)
    have hx2_int := (isRieszIntegrableAt_iff α g x₂).mp (hint_x x₂ hx₂)
    have hdiff_int : Integrable (fun y ↦ (‖x₁ - y‖ ^ (α - (N : ℝ)) -
        ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y) volume :=
      (hx1_int.sub hx2_int).congr (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply]; ring)
    let A₁ : Set (EuclideanSpace ℝ (Fin N)) := ball x₁ (2 * d)
    let A₂ : Set (EuclideanSpace ℝ (Fin N)) := ball x₀ (2 * r) \ ball x₁ (2 * d)
    let A₃ : Set (EuclideanSpace ℝ (Fin N)) := (ball x₀ (2 * r))ᶜ
    have hA1_sub : A₁ ⊆ ball x₀ (2 * r) := fun y hy ↦ by
      rw [mem_ball] at hy hx₁ ⊢; linarith [dist_triangle y x₁ x₀]
    have h12_u : A₁ ∪ A₂ = ball x₀ (2 * r) := Set.union_sdiff_cancel hA1_sub
    have h123_u : (A₁ ∪ A₂) ∪ A₃ = univ := by rw [h12_u, Set.union_compl_self]
    have h12_d : Disjoint A₁ A₂ := disjoint_sdiff_self_right
    have h123_d : Disjoint (A₁ ∪ A₂) A₃ := by rw [h12_u]; exact disjoint_compl_right
    have h_eq : rieszPotentialReal α g x₁ - rieszPotentialReal α g x₂ =
        (∫ y in A₁, (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y) +
        (∫ y in A₂, (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y) +
        (∫ y in A₃, (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y) := by
      rw [rieszPotentialReal_def, rieszPotentialReal_def, ← integral_sub hx1_int hx2_int]
      have heq_f : (fun y ↦ ‖x₁ - y‖ ^ (α - (N : ℝ)) * g y - ‖x₂ - y‖ ^ (α - (N : ℝ)) * g y) =
          fun y ↦ (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y :=
        funext fun y ↦ by ring
      rw [heq_f, ← setIntegral_univ, ← h123_u,
        setIntegral_union h123_d measurableSet_ball.compl
          hdiff_int.integrableOn hdiff_int.integrableOn,
        setIntegral_union h12_d (measurableSet_ball.diff measurableSet_ball)
          hdiff_int.integrableOn hdiff_int.integrableOn]
    have hI1 : |∫ y in A₁, (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y| ≤
        C₁ * d ^ γ_r := by
      have hk1 := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume)
        (s := α - (N : ℝ)) (by rw [hfin]; linarith) x₁ (R := 2 * d)
      have hk2 := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume)
        (s := α - (N : ℝ)) (by rw [hfin]; linarith) x₂ (R := 3 * d)
      have hA1_x2 : A₁ ⊆ ball x₂ (3 * d) := fun y hy ↦ by
        rw [mem_ball] at hy ⊢
        have htx : dist x₁ x₂ = d := dist_eq_norm x₁ x₂
        linarith [dist_triangle y x₁ x₂]
      have hdom : IntegrableOn (fun y ↦ M * (‖x₁ - y‖ ^ (α - (N : ℝ)) +
          ‖x₂ - y‖ ^ (α - (N : ℝ)))) A₁ volume :=
        (hk1.add (hk2.mono_set hA1_x2)).const_mul M
      have hae : ∀ᵐ y ∂volume.restrict A₁,
          ‖(‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y‖ ≤
            M * (‖x₁ - y‖ ^ (α - (N : ℝ)) + ‖x₂ - y‖ ^ (α - (N : ℝ))) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hA1_sub hg_near] with y hy
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        have habs_k : |‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))| ≤
            ‖x₁ - y‖ ^ (α - (N : ℝ)) + ‖x₂ - y‖ ^ (α - (N : ℝ)) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_mul habs_k hy (abs_nonneg _) (by positivity)
      have hd_pow : d ^ α ≤ (r / 2) ^ (α - γ_r) * d ^ γ_r := by
        calc d ^ α = d ^ (α - γ_r) * d ^ γ_r := by
              rw [← Real.rpow_add hd_pos, sub_add_cancel]
          _ ≤ (r / 2) ^ (α - γ_r) * d ^ γ_r :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hd_large.le
                (by linarith)) (by positivity)
      calc |∫ y in A₁, (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y|
          ≤ ∫ y in A₁, ‖(‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y‖ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := volume.restrict A₁) (fun y ↦
                (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y)
        _ ≤ ∫ y in A₁, M * (‖x₁ - y‖ ^ (α - (N : ℝ)) + ‖x₂ - y‖ ^ (α - (N : ℝ))) :=
            setIntegral_mono_ae_restrict hdiff_int.integrableOn.norm hdom hae
        _ = M * ((∫ y in A₁, ‖x₁ - y‖ ^ (α - (N : ℝ))) +
              ∫ y in A₁, ‖x₂ - y‖ ^ (α - (N : ℝ))) := by
            rw [integral_const_mul, integral_add hk1 (hk2.mono_set hA1_x2)]
        _ ≤ M * ((∫ y in ball x₁ (2 * d), ‖x₁ - y‖ ^ (α - (N : ℝ))) +
              ∫ y in ball x₂ (3 * d), ‖x₂ - y‖ ^ (α - (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (setIntegral_mono_set hk2
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Eventually.of_forall hA1_x2))) hM
        _ = M * ((N : ℝ) * V₁ * ((2 ^ α + 3 ^ α) / α)) * d ^ α := by
            rw [TauCeti.integral_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
              (by rw [hfin]; linarith) (by positivity) x₁,
              TauCeti.integral_norm_sub_rpow_ball (mu := volume) (s := α - (N : ℝ))
              (by rw [hfin]; linarith) (by positivity) x₂, hfin,
              show (N : ℝ) + (α - (N : ℝ)) = α by ring,
              Real.mul_rpow zero_le_two hd_pos.le,
              Real.mul_rpow (by norm_num) hd_pos.le]
            dsimp [V₁]; ring
        _ ≤ C₁ * d ^ γ_r := by
            dsimp [C₁]; rw [mul_assoc (M * _)]
            exact mul_le_mul_of_nonneg_left hd_pow (by positivity)
    have hI2 : |∫ y in A₂, (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y| ≤
        C₂ * d ^ γ_r := by
      have hA2_sub : A₂ ⊆ ball x₁ (3 * r) := fun y hy ↦ by
        have h1 := mem_ball.mp hy.1; have h2 := mem_ball.mp hx₁
        rw [mem_ball]; linarith [dist_triangle y x₀ x₁, dist_comm x₀ x₁]
      have hA2_2 : A₂ ⊆ ball x₀ (2 * r) := Set.sdiff_subset
      have hk_ag := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume)
        (s := α - γ_r - (N : ℝ)) (by rw [hfin]; linarith) x₁ (R := 3 * r)
      let K_m : ℝ := M * |α - (N : ℝ)| * (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1)
      have hae : ∀ᵐ y ∂volume.restrict A₂,
          ‖(‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y‖ ≤
            (K_m * d ^ γ_r) * ‖x₁ - y‖ ^ (α - γ_r - (N : ℝ)) := by
        filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball),
          ae_restrict_of_ae_restrict_of_subset hA2_2 hg_near] with y hy hyM
        have hy_ge : 2 * d ≤ ‖x₁ - y‖ := by
          have h := hy.2; rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at h; exact h
        have hxy_pos : 0 < ‖x₁ - y‖ := lt_of_lt_of_le (by positivity) hy_ge
        have hdist : ∀ z ∈ closedBall x₁ d, ‖x₁ - y‖ / 2 ≤ ‖z - y‖ := fun z hz ↦ by
          have hz1 : ‖z - x₁‖ ≤ d := mem_closedBall_iff_norm.mp hz
          have htri := norm_add_le (x₁ - z) (z - y)
          rw [show (x₁ - z) + (z - y) = x₁ - y by abel, norm_sub_rev x₁ z] at htri; linarith
        have hmvt := norm_sub_rpow_diff_le_ball (s := α - (N : ℝ)) (by linarith)
          (convex_closedBall x₁ d) (half_pos hxy_pos) hdist
          (x₁ := x₁) (x₂ := x₂) (mem_closedBall_self hd_pos.le)
          (mem_closedBall_iff_norm.mpr (by rw [norm_sub_rev]))
        have hk_bd : |‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))| ≤
            |α - (N : ℝ)| * (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) *
              ‖x₁ - y‖ ^ (α - γ_r - (N : ℝ)) * d ^ γ_r := by
          have hd_pow : d ≤ ‖x₁ - y‖ ^ (1 - γ_r) * d ^ γ_r := by
            calc d = d ^ (1 - γ_r) * d ^ γ_r := by
                  rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
              _ ≤ ‖x₁ - y‖ ^ (1 - γ_r) * d ^ γ_r :=
                  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le (by linarith)
                    (by linarith)) (by positivity)
          have hhalf : (‖x₁ - y‖ / 2) ^ (α - (N : ℝ) - 1) =
              (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) * ‖x₁ - y‖ ^ (α - (N : ℝ) - 1) := by
            rw [div_eq_mul_inv, mul_comm ‖x₁ - y‖,
              Real.mul_rpow (by norm_num) hxy_pos.le, ← one_div]
          have hcomb : ‖x₁ - y‖ ^ (α - (N : ℝ) - 1) * ‖x₁ - y‖ ^ (1 - γ_r) =
              ‖x₁ - y‖ ^ (α - γ_r - (N : ℝ)) := by
            rw [← Real.rpow_add hxy_pos]; congr 1; ring
          calc |‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))|
              ≤ |α - (N : ℝ)| * (‖x₁ - y‖ / 2) ^ (α - (N : ℝ) - 1) * d := hmvt
            _ ≤ |α - (N : ℝ)| * ((1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) *
                  ‖x₁ - y‖ ^ (α - (N : ℝ) - 1)) * (‖x₁ - y‖ ^ (1 - γ_r) * d ^ γ_r) := by
                rw [hhalf]; exact mul_le_mul_of_nonneg_left hd_pow (by positivity)
            _ = |α - (N : ℝ)| * (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) *
                  (‖x₁ - y‖ ^ (α - (N : ℝ) - 1) * ‖x₁ - y‖ ^ (1 - γ_r)) * d ^ γ_r := by ring
            _ = _ := by rw [hcomb]
        rw [Real.norm_eq_abs, abs_mul]
        calc |‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))| * |g y|
            ≤ (|α - (N : ℝ)| * (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) *
                ‖x₁ - y‖ ^ (α - γ_r - (N : ℝ)) * d ^ γ_r) * M :=
              mul_le_mul hk_bd hyM (abs_nonneg _) (by positivity)
          _ = (K_m * d ^ γ_r) * ‖x₁ - y‖ ^ (α - γ_r - (N : ℝ)) := by dsimp [K_m]; ring
      calc |∫ y in A₂, (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y|
          ≤ ∫ y in A₂, ‖(‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y‖ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := volume.restrict A₂) (fun y ↦
                (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y)
        _ ≤ ∫ y in A₂, (K_m * d ^ γ_r) * ‖x₁ - y‖ ^ (α - γ_r - (N : ℝ)) :=
            setIntegral_mono_ae_restrict hdiff_int.integrableOn.norm
              ((hk_ag.mono_set hA2_sub).const_mul _) hae
        _ = (K_m * d ^ γ_r) * ∫ y in A₂, ‖x₁ - y‖ ^ (α - γ_r - (N : ℝ)) := integral_const_mul _ _
        _ ≤ (K_m * d ^ γ_r) * ∫ y in ball x₁ (3 * r), ‖x₁ - y‖ ^ (α - γ_r - (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hk_ag (ae_of_all _ fun _ ↦
              Real.rpow_nonneg (norm_nonneg _) _) (Eventually.of_forall hA2_sub)) (by positivity)
        _ = C₂ * d ^ γ_r := by
            rw [TauCeti.integral_norm_sub_rpow_ball (mu := volume) (s := α - γ_r - (N : ℝ))
              (by rw [hfin]; linarith) (by positivity) x₁, hfin,
              show (N : ℝ) + (α - γ_r - (N : ℝ)) = α - γ_r by ring]
            dsimp [C₂, K_m, V₁]; ring
    have hI3 : |∫ y in A₃, (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y| ≤
        C₃ * d ^ γ_r := by
      have hae : ∀ᵐ y ∂volume.restrict A₃,
          ‖(‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y‖ ≤
            (|α - (N : ℝ)| * r ^ (α - (N : ℝ) - γ_r) * d ^ γ_r) * |g y| := by
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        have hy_ge : 2 * r ≤ ‖y - x₀‖ := by simpa [A₃, mem_ball, dist_eq_norm, not_lt] using hy
        have hdist : ∀ z ∈ ball x₀ r, r ≤ ‖z - y‖ := fun z hz ↦ by
          have hz_lt : ‖z - x₀‖ < r := mem_ball_iff_norm.mp hz
          have := norm_add_le (y - z) (z - x₀)
          rw [show (y - z) + (z - x₀) = y - x₀ by abel, norm_sub_rev y z] at this; linarith
        have hmvt := norm_sub_rpow_diff_le_ball (s := α - (N : ℝ)) (by linarith)
          (convex_ball x₀ r) hr hdist hx₁ hx₂
        have hd_pow : d ≤ r ^ (1 - γ_r) * d ^ γ_r := by
          calc d = d ^ (1 - γ_r) * d ^ γ_r := by
                rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
            _ ≤ r ^ (1 - γ_r) * d ^ γ_r :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le (by linarith)
                  (by linarith)) (by positivity)
        have hpow_r : r ^ (α - (N : ℝ) - 1) * r ^ (1 - γ_r) = r ^ (α - (N : ℝ) - γ_r) := by
          rw [← Real.rpow_add hr]; congr 1; ring
        rw [Real.norm_eq_abs, abs_mul]
        calc |‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))| * |g y|
            ≤ (|α - (N : ℝ)| * r ^ (α - (N : ℝ) - 1) * d) * |g y| :=
              mul_le_mul_of_nonneg_right hmvt (abs_nonneg _)
          _ ≤ (|α - (N : ℝ)| * r ^ (α - (N : ℝ) - 1) * (r ^ (1 - γ_r) * d ^ γ_r)) * |g y| := by
              gcongr
          _ = |α - (N : ℝ)| * (r ^ (α - (N : ℝ) - 1) * r ^ (1 - γ_r)) * d ^ γ_r * |g y| := by
              ring
          _ = (|α - (N : ℝ)| * r ^ (α - (N : ℝ) - γ_r) * d ^ γ_r) * |g y| := by rw [hpow_r]
      calc |∫ y in A₃, (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y|
          ≤ ∫ y in A₃, ‖(‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y‖ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (μ := volume.restrict A₃) (fun y ↦
                (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y)
        _ ≤ ∫ y in A₃, (|α - (N : ℝ)| * r ^ (α - (N : ℝ) - γ_r) * d ^ γ_r) * |g y| :=
            setIntegral_mono_ae_restrict hdiff_int.integrableOn.norm
              (hg_int.abs.integrableOn.const_mul _) hae
        _ = (|α - (N : ℝ)| * r ^ (α - (N : ℝ) - γ_r) * d ^ γ_r) * ∫ y in A₃, |g y| :=
            integral_const_mul _ _
        _ ≤ (|α - (N : ℝ)| * r ^ (α - (N : ℝ) - γ_r) * d ^ γ_r) * I_abs := by
            gcongr; exact setIntegral_le_integral hg_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        _ = C₃ * d ^ γ_r := by dsimp [C₃, I_abs]; ring
    let f_diff : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g y
    have h_eq' : rieszPotentialReal α g x₁ - rieszPotentialReal α g x₂ =
        (∫ y in A₁, f_diff y) + (∫ y in A₂, f_diff y) + (∫ y in A₃, f_diff y) := h_eq
    calc |rieszPotentialReal α g x₁ - rieszPotentialReal α g x₂|
        ≤ |∫ y in A₁, f_diff y| + |∫ y in A₂, f_diff y| + |∫ y in A₃, f_diff y| := by
          rw [h_eq']
          exact (abs_add_le ((∫ y in A₁, f_diff y) + ∫ y in A₂, f_diff y)
            (∫ y in A₃, f_diff y)).trans (add_le_add
              (abs_add_le (∫ y in A₁, f_diff y) (∫ y in A₂, f_diff y)) le_rfl)
      _ ≤ (C₁ + C₂ + C₃) * d ^ γ_r := by linarith
      _ ≤ H_r * d ^ γ_r := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Product of two bounded `γ`-Hölder functions on a set `s` is `γ`-Hölder on `s`. -/
theorem holderOnWith_mul_of_bdd {N : ℕ} {γ Hf Hg : ℝ≥0}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} {s : Set (EuclideanSpace ℝ (Fin N))}
    {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf_bd : ∀ x ∈ s, |f x| ≤ Mf) (hg_bd : ∀ x ∈ s, |g x| ≤ Mg)
    (hf : HolderOnWith Hf γ f s) (hg : HolderOnWith Hg γ g s) :
    HolderOnWith ⟨Mf * Hg + Mg * Hf, by positivity⟩ γ (fun x ↦ f x * g x) s := by
  let H : ℝ≥0 := ⟨Mf * Hg + Mg * Hf, by positivity⟩
  change HolderOnWith H γ (fun x ↦ f x * g x) s
  intro x hx y hy
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) γ.coe_nonneg,
    show (H : ℝ≥0∞) = ENNReal.ofReal (H : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg H)]
  apply ENNReal.ofReal_le_ofReal
  have hfx : |f x| ≤ Mf := hf_bd x hx
  have hgy : |g y| ≤ Mg := hg_bd y hy
  have hdg : |g x - g y| ≤ (Hg : ℝ) * ‖x - y‖ ^ (γ : ℝ) := by
    simpa [Real.dist_eq, dist_eq_norm] using hg.dist_le hx hy
  have hdf : |f x - f y| ≤ (Hf : ℝ) * ‖x - y‖ ^ (γ : ℝ) := by
    simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le hx hy
  calc |f x * g x - f y * g y|
      = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
    _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ Mf * ((Hg : ℝ) * ‖x - y‖ ^ (γ : ℝ)) + ((Hf : ℝ) * ‖x - y‖ ^ (γ : ℝ)) * Mg := by gcongr
    _ = (Mf * Hg + Mg * Hf) * ‖x - y‖ ^ (γ : ℝ) := by ring

/-- Lipschitz bound for `t ↦ t ^ q` (`0 < q < 1`) away from zero on `[m, ∞)`. -/
theorem rpow_abs_sub_le_of_ge {q m a b : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |a ^ q - b ^ q| ≤ q * m ^ (q - 1) * |a - b| := by
  let U : Set ℝ := Set.Ici m
  have h_diff : ∀ t ∈ U, HasDerivWithinAt (fun x : ℝ ↦ x ^ q) (q * t ^ (q - 1)) U t :=
    fun t ht ↦ (Real.hasDerivAt_rpow_const (p := q)
      (Or.inl (lt_of_lt_of_le hm ht).ne')).hasDerivWithinAt
  have h_bd : ∀ t ∈ U, ‖q * t ^ (q - 1)‖ ≤ q * m ^ (q - 1) := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le hm ht
    rw [Real.norm_of_nonneg (mul_nonneg hq₀.le (Real.rpow_nonneg ht0.le _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm ht (by linarith)) hq₀.le
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    (convex_Ici m).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun t ht ↦ (h_diff t ht).hasFDerivWithinAt)
      (fun t ht ↦ by simpa using h_bd t ht) hb ha

end LocalHolderRiesz

section BarrierGreenRepresentation

private lemma tauZero_mul_lt_neg_dim {N : ℕ} (hN : 3 ≤ N) {α p q : ℝ}
    (hp₀ : 0 < p) (hq₁ : q < 1) (hreg : IsStrictSubcriticalExistRegime N α p q) :
    tauZero N α q * p < -(N : ℝ) := by
  obtain ⟨_, _, hN0, _, _⟩ := dim_propsE hN
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hτ₀ : ((N : ℝ) - α) / (1 - q) ≤ -tauZero N α q := by
    rw [tauZero_def, neg_neg]; exact le_max_left _ _
  have hqreg : 1 < (1 - α / (N : ℝ)) * p + q :=
    ((isStrictSubcriticalExistRegime_iff N α p q).mp hreg).1
  have h1 : ((N : ℝ) - α) / (N : ℝ) * p = (1 - α / (N : ℝ)) * p := by field_simp [hN0.ne']
  have h1' : 1 - q < ((N : ℝ) - α) / (N : ℝ) * p := by linarith
  have h2 : (N : ℝ) * (1 - q) < ((N : ℝ) - α) * p :=
    (mul_lt_mul_of_pos_left h1' hN0).trans_eq (by field_simp [hN0.ne'])
  have h3 : (N : ℝ) < (((N : ℝ) - α) / (1 - q)) * p := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ h1q]; linarith
  linarith [mul_le_mul_of_nonneg_right hτ₀ hp₀.le]

private lemma laplacian_norm_rpow_mul_expE {N : ℕ} (hN : 3 ≤ N) (s : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖y‖ ^ s * Real.exp (-‖y‖ ^ 2 / (2 * (N : ℝ)))) x ∧
    Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ s * Real.exp (-‖y‖ ^ 2 / (2 * (N : ℝ)))) x =
      (s * (s + (N : ℝ) - 2) * ‖x‖ ^ (s - 2) - (((N : ℝ) + 2 * s) / (N : ℝ)) * ‖x‖ ^ s +
        (1 / (N : ℝ) ^ 2) * ‖x‖ ^ (s + 2)) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) := by
  obtain ⟨_, _, hN0, _, _⟩ := dim_propsE hN; have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let F : ℝ → ℝ := fun ρ ↦ ρ ^ s * Real.exp (-ρ ^ 2 / (2 * (N : ℝ)))
  have hFcd : ContDiffAt ℝ 2 F ‖x‖ := (Real.contDiffAt_rpow_const_of_ne hxpos.ne').mul
    (Real.contDiff_exp.contDiffAt.comp ‖x‖
      (((contDiff_id.pow 2).neg.div_const (2 * (N : ℝ))).contDiffAt))
  refine ⟨hFcd.comp x (contDiffAt_norm ℝ hx), ?_⟩
  change Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ F ‖y‖) x = _
  rw [hFcd.laplacian_comp_norm hx, finrank_euclideanSpace_fin]
  have hd_exp : ∀ ρ : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * (N : ℝ))))
      (Real.exp (-ρ ^ 2 / (2 * (N : ℝ))) * (-ρ / (N : ℝ))) ρ := fun ρ ↦
    (Real.hasDerivAt_exp _).comp ρ ((((hasDerivAt_pow 2 ρ).neg).div_const
      (2 * (N : ℝ))).congr_deriv (by field_simp [hN0.ne']; ring))
  have hF1_ev : deriv F =ᶠ[𝓝 ‖x‖] fun ρ : ℝ ↦
      (s * ρ ^ (s - 1) - (1 / (N : ℝ)) * ρ ^ (s + 1)) * Real.exp (-ρ ^ 2 / (2 * (N : ℝ))) := by
    filter_upwards [Ioi_mem_nhds hxpos] with ρ (hρ : 0 < ρ)
    have hd : HasDerivAt F ((s * ρ ^ (s - 1)) * Real.exp (-ρ ^ 2 / (2 * (N : ℝ))) +
        ρ ^ s * (Real.exp (-ρ ^ 2 / (2 * (N : ℝ))) * (-ρ / (N : ℝ)))) ρ :=
      (Real.hasDerivAt_rpow_const (p := s) (Or.inl hρ.ne')).mul (hd_exp ρ)
    rw [hd.deriv, ← show ρ ^ s * ρ = ρ ^ (s + 1) by
      calc ρ ^ s * ρ = ρ ^ s * ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ρ ^ (s + 1) := (Real.rpow_add hρ s 1).symm]; ring
  have hF2 : deriv (deriv F) ‖x‖ =
      (s * (s - 1) * ‖x‖ ^ (s - 2) - ((2 * s + 1) / (N : ℝ)) * ‖x‖ ^ s +
        (1 / (N : ℝ) ^ 2) * ‖x‖ ^ (s + 2)) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) := by
    rw [hF1_ev.deriv_eq]
    have hdP : HasDerivAt (fun ρ : ℝ ↦ s * ρ ^ (s - 1) - (1 / (N : ℝ)) * ρ ^ (s + 1))
        (s * (s - 1) * ‖x‖ ^ (s - 2) - ((s + 1) / (N : ℝ)) * ‖x‖ ^ s) ‖x‖ := by
      refine (((Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hxpos.ne')).const_mul s).sub
        ((Real.hasDerivAt_rpow_const (p := s + 1) (Or.inl hxpos.ne')).const_mul
          (1 / (N : ℝ)))).congr_deriv ?_
      rw [show s - 1 - 1 = s - 2 by ring, show s + 1 - 1 = s by ring]; ring
    have hp1 : ‖x‖ ^ (s - 1) * ‖x‖ = ‖x‖ ^ s := by
      calc ‖x‖ ^ (s - 1) * ‖x‖ = ‖x‖ ^ (s - 1) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖x‖ ^ s := by rw [← Real.rpow_add hxpos, sub_add_cancel]
    have hp2 : ‖x‖ ^ (s + 1) * ‖x‖ = ‖x‖ ^ (s + 2) := by
      calc ‖x‖ ^ (s + 1) * ‖x‖ = ‖x‖ ^ (s + 1) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖x‖ ^ (s + 2) := by rw [← Real.rpow_add hxpos]; ring_nf
    have hd_prod : HasDerivAt (fun ρ : ℝ ↦
        (s * ρ ^ (s - 1) - (1 / (N : ℝ)) * ρ ^ (s + 1)) * Real.exp (-ρ ^ 2 / (2 * (N : ℝ))))
        _ ‖x‖ := hdP.mul (hd_exp ‖x‖)
    rw [hd_prod.deriv]
    linear_combination (-s / (N : ℝ) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) * hp1 +
      (1 / (N : ℝ) ^ 2 * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) * hp2
  have hd_div1 : ‖x‖ ^ (s - 1) / ‖x‖ = ‖x‖ ^ (s - 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hxpos]; ring_nf
  have hd_div2 : ‖x‖ ^ (s + 1) / ‖x‖ = ‖x‖ ^ s := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hxpos]; ring_nf
  rw [hF2, hF1_ev.self_of_nhds,
    show ((N : ℝ) - 1) * ((s * ‖x‖ ^ (s - 1) - (1 / (N : ℝ)) * ‖x‖ ^ (s + 1)) *
      Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) / ‖x‖ =
      ((N : ℝ) - 1) * (s * (‖x‖ ^ (s - 1) / ‖x‖) - (1 / (N : ℝ)) * (‖x‖ ^ (s + 1) / ‖x‖)) *
        Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) by ring, hd_div1, hd_div2]
  have hNne : (N : ℝ) ≠ 0 := hN0.ne'
  calc (s * (s - 1) * ‖x‖ ^ (s - 2) - (2 * s + 1) / (N : ℝ) * ‖x‖ ^ s +
          1 / (N : ℝ) ^ 2 * ‖x‖ ^ (s + 2)) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) +
        ((N : ℝ) - 1) * (s * ‖x‖ ^ (s - 2) - 1 / (N : ℝ) * ‖x‖ ^ s) *
          Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))
      = (s * (s + (N : ℝ) - 2) * ‖x‖ ^ (s - 2) - ((N : ℝ) + 2 * s) / (N : ℝ) * ‖x‖ ^ s +
          1 / (N : ℝ) ^ 2 * ‖x‖ ^ (s + 2)) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) := by
        field_simp [hNne]; ring

private lemma laplacian_auxPhiE {N : ℕ} (hN : 3 ≤ N) (τ : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x ∧
    Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x =
      ((τ * (τ + (N : ℝ) - 2) * ‖x‖ ^ (τ - 2) - (((N : ℝ) + 2 * τ) / (N : ℝ)) * ‖x‖ ^ τ +
          (1 / (N : ℝ) ^ 2) * ‖x‖ ^ (τ + 2)) +
        ((((N : ℝ) - 4) / (N : ℝ)) * ‖x‖ ^ (2 - (N : ℝ)) +
          (1 / (N : ℝ) ^ 2) * ‖x‖ ^ (4 - (N : ℝ)))) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) := by
  obtain ⟨_, _, hN0, _, _⟩ := dim_propsE hN
  have h1 := laplacian_norm_rpow_mul_expE hN (2 - (N : ℝ)) hx
  have h2 := laplacian_norm_rpow_mul_expE hN τ hx
  have heq_fn : (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) =
      (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖y‖ ^ (2 - (N : ℝ)) * Real.exp (-‖y‖ ^ 2 / (2 * (N : ℝ)))) +
      (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖y‖ ^ τ * Real.exp (-‖y‖ ^ 2 / (2 * (N : ℝ)))) := by
    ext y; simp only [Pi.add_apply, auxPhi_def]; ring
  rw [heq_fn]; refine ⟨h1.1.add h2.1, ?_⟩
  rw [h1.1.laplacian_add h2.1, h1.2, h2.2,
    show (2 - (N : ℝ)) * (2 - (N : ℝ) + (N : ℝ) - 2) = 0 by ring,
    show ((N : ℝ) + 2 * (2 - (N : ℝ))) / (N : ℝ) = -(((N : ℝ) - 4) / (N : ℝ)) by
      field_simp [hN0.ne']; ring,
    show 2 - (N : ℝ) + 2 = 4 - (N : ℝ) by ring]; ring

private lemma laplacian_auxVarphi_eqE {N : ℕ} (_hN : 3 ≤ N) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (τ₀ : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (auxVarphi r₀ τ₀) x ∧ Δ (auxVarphi r₀ τ₀) x =
      τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2) + ((N : ℝ) - 1) * τ₀ * (r₀ + ‖x‖) ^ (τ₀ - 1) / ‖x‖ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsum_pos : 0 < r₀ + ‖x‖ := by linarith
  let G : ℝ → ℝ := fun ρ ↦ (r₀ + ρ) ^ τ₀
  have hGcd : ContDiffAt ℝ 2 G ‖x‖ :=
    (Real.contDiffAt_rpow_const_of_ne hsum_pos.ne').comp ‖x‖ (contDiffAt_const.add contDiffAt_id)
  have heq : auxVarphi r₀ τ₀ (N := N) = fun y ↦ G ‖y‖ := funext fun y ↦ auxVarphi_def r₀ τ₀ y
  rw [heq]
  refine ⟨hGcd.comp x (contDiffAt_norm ℝ hx), ?_⟩
  rw [hGcd.laplacian_comp_norm hx, finrank_euclideanSpace_fin]
  have hG1_ev : deriv G =ᶠ[𝓝 ‖x‖] fun ρ : ℝ ↦ τ₀ * (r₀ + ρ) ^ (τ₀ - 1) := by
    filter_upwards [Ioi_mem_nhds (by linarith : -r₀ < ‖x‖)] with ρ (hρ : -r₀ < ρ)
    have h1 : HasDerivAt (fun t : ℝ ↦ r₀ + t) 1 ρ := by simpa using (hasDerivAt_id ρ).const_add r₀
    have hd := (Real.hasDerivAt_rpow_const (p := τ₀)
      (Or.inl (by linarith : r₀ + ρ ≠ 0))).comp ρ h1
    simpa [G, Function.comp_def, mul_one] using hd.deriv
  have hG2 : deriv (deriv G) ‖x‖ = τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2) := by
    rw [hG1_ev.deriv_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ r₀ + t) 1 ‖x‖ := by
      simpa using (hasDerivAt_id ‖x‖).const_add r₀
    simpa [show τ₀ - 1 - 1 = τ₀ - 2 by ring, mul_assoc] using
      (((Real.hasDerivAt_rpow_const (p := τ₀ - 1) (Or.inl hsum_pos.ne')).comp ‖x‖
        h1).const_mul τ₀).deriv
  rw [hG2, hG1_ev.self_of_nhds]; ring

private lemma rpow_mul_exp_bdd_ge_oneE {N : ℕ} (hN : 3 ≤ N) (s : ℝ) :
    ∃ C > 0, ∀ r : ℝ, 1 ≤ r → r ^ s * Real.exp (-r ^ 2 / (2 * (N : ℝ))) ≤ C := by
  obtain ⟨_, _, hN0, _, _⟩ := dim_propsE hN
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (1 / (2 * (N : ℝ))) (by positivity)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (ht.eventually (ge_mem_nhds zero_lt_one))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuousOn_id.rpow_const fun r (hr : r ∈ Icc 1 (max R₁ 1)) ↦
      Or.inl (zero_lt_one.trans_le hr.1).ne')).mul
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const _)).continuousOn)
  refine ⟨max M 1 + 1, by positivity, fun r hr1 ↦ ?_⟩
  by_cases hle : r ≤ max R₁ 1
  · exact ((le_abs_self _).trans (hM r ⟨hr1, hle⟩)).trans ((le_max_left M 1).trans (by linarith))
  · push Not at hle
    have hexp : Real.exp (-r ^ 2 / (2 * (N : ℝ))) ≤ Real.exp (-(1 / (2 * (N : ℝ))) * r) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv := div_le_div_of_nonneg_right (by nlinarith : r ≤ r ^ 2)
        (by positivity : 0 ≤ 2 * (N : ℝ))
      linarith [show -(1 / (2 * (N : ℝ))) * r = -(r / (2 * (N : ℝ))) by ring,
        show -r ^ 2 / (2 * (N : ℝ)) = -(r ^ 2 / (2 * (N : ℝ))) by ring]
    exact ((mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (zero_lt_one.trans_le hr1).le _)).trans
      (hR₁ r ((le_max_left R₁ 1).trans hle.le))).trans ((le_max_right M 1).trans (by linarith))

private lemma locallyIntegrable_of_ball_rpow_bdd {N : ℕ} (hN : 3 ≤ N) {s C M : ℝ}
    (hs : -(N : ℝ) < s) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (hf_near : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → ‖x‖ ≤ 1 → |f x| ≤ C * (1 + ‖x‖ ^ s))
    (hf_far : ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ → |f x| ≤ M) :
    LocallyIntegrable f volume := by
  obtain ⟨hNpos, _, _, hfin, _⟩ := dim_propsE hN
  have hf_meas : Measurable f := measurable_of_continuousOn_compl_zero hf_cont
  have hball : IntegrableOn f (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) volume := by
    have hint_cb : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ s)
        (closedBall 0 1) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (mu := volume) (s := s)
        (by rw [hfin]; exact hs) (R := 2)).mono_set (closedBall_subset_ball one_lt_two)
    have hdom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ max C 0 * (1 + ‖y‖ ^ s))
        (closedBall 0 1) volume :=
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := eNorm_ne_top)).add
        hint_cb).const_mul _
    refine hdom.mono' hf_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (ae_ne_zeroE hNpos)] with y hy hy0
    have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
    rw [Real.norm_eq_abs]
    exact (hf_near y hy0 hy1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)))
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  let R' : ℝ := max R 1
  have hK_sub : K ⊆ closedBall 0 1 ∪ (closedBall 0 R' \ closedBall 0 1) :=
    hKR.trans fun y hy ↦ by
      by_cases hy1 : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
      · exact Or.inl hy1
      · exact Or.inr ⟨closedBall_subset_closedBall (le_max_left _ _) hy, hy1⟩
  have h_ann : IntegrableOn f (closedBall 0 R' \ closedBall 0 1) volume := by
    refine (integrableOn_const (C := max M 0)
      (hs := (measure_closedBall_lt_top.trans_le' (measure_mono Set.sdiff_subset)).ne)
      (hC := eNorm_ne_top)).mono' hf_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_closedBall)]
      with y hy
    have hy1 : 1 < ‖y‖ := by simpa [mem_closedBall_zero_iff, not_le] using hy.2
    rw [Real.norm_eq_abs]
    exact (hf_far y hy1.le).trans (le_max_left _ _)
  exact (hball.union h_ann).mono_set hK_sub

/-- Regularity, integrability, exterior decay, and pointwise near/far bounds for the barrier
`supersolProfile` and its Helmholtz operator `fw = -Δ w + w` away from `0`. -/
theorem supersolProfile_props {N : ℕ} (hN : 3 ≤ N)
    {α p τ a₀ r₀ τ₀ t : ℝ} (_hαN : α < (N : ℝ)) (hp₀ : 0 < p)
    (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2)) (hτ_low : 2 - (N : ℝ) < τ) (hτ_neg : τ < 0)
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hτ₀_le : τ₀ ≤ 2 - (N : ℝ)) (hτ₀p : τ₀ * p < -(N : ℝ))
    (ht : 0 < t) :
    let w := supersolProfile N τ a₀ r₀ τ₀ t
    let fw : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x = 0 then 0 else -Δ w x + w x
    ContDiffOn ℝ 2 w ({0}ᶜ) ∧ LocallyIntegrable w volume ∧
      Tendsto w (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) ∧
      Integrable (fun y ↦ w y ^ p) volume ∧
      ContinuousOn fw ({0}ᶜ) ∧ LocallyIntegrable fw volume ∧
      (∃ C_near > 0, ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → ‖x‖ ≤ 1 →
        |fw x| ≤ C_near * (1 + ‖x‖ ^ min (τ - 2) (2 - (N : ℝ)))) ∧
      (∃ M_far > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ → |fw x| ≤ M_far) := by
  obtain ⟨hNpos, hN3, hN0, hfin, _⟩ := dim_propsE hN
  have hτ₀_neg : τ₀ < 0 := by linarith
  let w := supersolProfile N τ a₀ r₀ τ₀ t
  let fw : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x = 0 then 0 else -Δ w x + w x
  have hw_eq : w = fun x ↦ t * (auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x) :=
    funext (supersolProfile_def N τ a₀ r₀ τ₀ t)
  have hw_cd : ContDiffOn ℝ 2 w ({0}ᶜ) := fun x hx ↦ by
    have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
    rw [hw_eq]
    exact (contDiffAt_const.mul ((laplacian_auxPhiE hN τ hx0).1.add
      (contDiffAt_const.mul (laplacian_auxVarphi_eqE hN hr₀ τ₀ hx0).1))).contDiffWithinAt
  have hw_near : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → ‖x‖ ≤ 1 →
      |w x| ≤ (t * (2 + a₀ * r₀ ^ τ₀)) * (1 + ‖x‖ ^ (2 - (N : ℝ))) := fun x hx hx1 ↦ by
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hphi : auxPhi N τ ‖x‖ ≤ 2 * ‖x‖ ^ (2 - (N : ℝ)) := by
      rw [auxPhi_def]
      have hexp : Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hτ_le := Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hτ_low.le
      exact ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)).trans
        (by linarith)
    have hv : auxVarphi r₀ τ₀ x ≤ r₀ ^ τ₀ := by
      rw [auxVarphi_def]
      exact Real.rpow_le_rpow_of_nonpos hr₀ (by linarith [norm_nonneg x]) hτ₀_neg.le
    rw [abs_of_pos (supersolProfile_pos ha₀ hr₀ ht hx), supersolProfile_def]
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ (2 - (N : ℝ)) :=
      le_add_of_nonneg_right (Real.rpow_nonneg hxpos.le _)
    have h2 : ‖x‖ ^ (2 - (N : ℝ)) ≤ 1 + ‖x‖ ^ (2 - (N : ℝ)) :=
      le_add_of_nonneg_left zero_le_one
    have ha : 2 * ‖x‖ ^ (2 - (N : ℝ)) ≤ 2 * (1 + ‖x‖ ^ (2 - (N : ℝ))) :=
      mul_le_mul_of_nonneg_left h2 zero_le_two
    have hb : a₀ * r₀ ^ τ₀ ≤ a₀ * r₀ ^ τ₀ * (1 + ‖x‖ ^ (2 - (N : ℝ))) :=
      le_mul_of_one_le_right (by positivity) h1
    calc t * (auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x)
        ≤ t * (2 * ‖x‖ ^ (2 - (N : ℝ)) + a₀ * r₀ ^ τ₀) := by gcongr
      _ ≤ t * (2 * (1 + ‖x‖ ^ (2 - (N : ℝ))) + a₀ * r₀ ^ τ₀ * (1 + ‖x‖ ^ (2 - (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (add_le_add ha hb) ht.le
      _ = (t * (2 + a₀ * r₀ ^ τ₀)) * (1 + ‖x‖ ^ (2 - (N : ℝ))) := by ring
  have hw_far_bd : ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
      |w x| ≤ t * (2 + a₀ * r₀ ^ τ₀) := fun x hx1 ↦ by
    have hxpos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
    have hphi : auxPhi N τ ‖x‖ ≤ 2 := by
      rw [auxPhi_def]
      have hexp : Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have h1 : ‖x‖ ^ (2 - (N : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
      have h2 : ‖x‖ ^ τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 hτ_neg.le
      calc (‖x‖ ^ (2 - (N : ℝ)) + ‖x‖ ^ τ) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))
          ≤ (1 + 1) * 1 := mul_le_mul (add_le_add h1 h2) hexp (Real.exp_pos _).le (by positivity)
        _ = 2 := by norm_num
    have hv : auxVarphi r₀ τ₀ x ≤ r₀ ^ τ₀ := by
      rw [auxVarphi_def]
      exact Real.rpow_le_rpow_of_nonpos hr₀ (by linarith [norm_nonneg x]) hτ₀_neg.le
    rw [abs_of_nonneg (supersolProfile_nonneg ha₀.le hr₀.le ht.le x), supersolProfile_def]
    gcongr
  have hw_loc : LocallyIntegrable w volume :=
    locallyIntegrable_of_ball_rpow_bdd hN (by linarith : -(N : ℝ) < 2 - (N : ℝ))
      hw_cd.continuousOn hw_near hw_far_bd
  have hw_tend : Tendsto w (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
    obtain ⟨C_dec, _, hdec⟩ :=
      exists_supersolProfile_le_const_mul_norm_rpow_tauZero hN hτ_neg ha₀ hr₀ hτ₀_neg ht
    rw [tendsto_cocompact_iff_forall_norm_le]
    intro ε hε
    have ht_τ : Tendsto (fun r : ℝ ↦ C_dec * r ^ τ₀) atTop (𝓝 0) := by
      simpa [neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr hτ₀_neg)).const_mul C_dec
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp ht_τ ε hε
    refine ⟨max R₁ 1, by positivity, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
    have h0 := hR₁ ‖x‖ ((le_max_left _ _).trans hx)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    rw [sub_zero, abs_of_nonneg (supersolProfile_nonneg ha₀.le hr₀.le ht.le x)]
    exact (hdec x hx1).trans_lt h0
  have hw_rpow_int : Integrable (fun y ↦ w y ^ p) volume := by
    have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin N) ↦ w y ^ p) volume :=
      ((measurable_of_continuousOn_compl_zero hw_cd.continuousOn).pow_const
        p).aestronglyMeasurable
    have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ w y ^ p)
        (closedBall 0 1) volume := by
      let C₁ : ℝ := (t * (2 + a₀ * r₀ ^ τ₀) * 2) ^ p
      have hs_gt : -(N : ℝ) < (2 - (N : ℝ)) * p := by
        have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
        linarith [(mul_lt_mul_of_pos_left hp_crit hN2).trans_eq (mul_div_cancel₀ _ hN2.ne')]
      have hint_cb : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ ((2 - (N : ℝ)) * p))
          (closedBall 0 1) volume :=
        (TauCeti.integrableOn_norm_rpow_ball (mu := volume) (s := (2 - (N : ℝ)) * p)
          (by rw [hfin]; exact hs_gt) (R := 2)).mono_set (closedBall_subset_ball one_lt_two)
      refine (hint_cb.const_mul C₁).mono' hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_restrict_of_ae (ae_ne_zeroE hNpos)] with y hy hy0
      have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
      have h1_le : (1 : ℝ) ≤ ‖y‖ ^ (2 - (N : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hypos hy1 (by linarith)
      have hwy : w y ≤ (t * (2 + a₀ * r₀ ^ τ₀) * 2) * ‖y‖ ^ (2 - (N : ℝ)) := by
        have hw1 := (le_abs_self (w y)).trans (hw_near y hy0 hy1)
        linarith [mul_le_mul_of_nonneg_left (show 1 + ‖y‖ ^ (2 - (N : ℝ)) ≤
          2 * ‖y‖ ^ (2 - (N : ℝ)) by linarith) (by positivity : 0 ≤ t * (2 + a₀ * r₀ ^ τ₀))]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (supersolProfile_nonneg ha₀.le hr₀.le ht.le y) p)]
      calc w y ^ p ≤ ((t * (2 + a₀ * r₀ ^ τ₀) * 2) * ‖y‖ ^ (2 - (N : ℝ))) ^ p :=
            Real.rpow_le_rpow (supersolProfile_nonneg ha₀.le hr₀.le ht.le y) hwy hp₀.le
        _ = C₁ * ‖y‖ ^ ((2 - (N : ℝ)) * p) := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hypos.le _),
              ← Real.rpow_mul hypos.le]
    obtain ⟨C_dec, hC_dec, hdec⟩ :=
      exists_supersolProfile_le_const_mul_norm_rpow_tauZero hN hτ_neg ha₀ hr₀ hτ₀_neg ht
    have h2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ w y ^ p)
        (closedBall 0 1)ᶜ volume := by
      have hint_out := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
        (E := EuclideanSpace ℝ (Fin N)) (mu := volume) (R := 1)
        (s := τ₀ * p) zero_lt_one).mpr (by rw [hfin]; exact hτ₀p)
      refine (hint_out.const_mul (C_dec ^ p)).mono' hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with y hy
      have hy1 : 1 < ‖y‖ := by simpa [mem_closedBall_zero_iff, not_le] using hy
      have hypos : 0 < ‖y‖ := zero_lt_one.trans hy1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (supersolProfile_nonneg ha₀.le hr₀.le ht.le y) p)]
      calc w y ^ p ≤ (C_dec * ‖y‖ ^ τ₀) ^ p :=
            Real.rpow_le_rpow (supersolProfile_nonneg ha₀.le hr₀.le ht.le y)
              (hdec y hy1.le) hp₀.le
        _ = C_dec ^ p * ‖y‖ ^ (τ₀ * p) := by
            rw [Real.mul_rpow hC_dec.le (Real.rpow_nonneg hypos.le _), ← Real.rpow_mul hypos.le]
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)]
    exact h1.union h2
  have hfw_cont : ContinuousOn fw ({0}ᶜ) := by
    have hc : ContinuousOn (fun x ↦ -Δ w x + w x) ({0}ᶜ) :=
      (hw_cd.continuousOn_laplacian isOpen_compl_singleton).neg.add hw_cd.continuousOn
    exact hc.congr fun x (hx : x ≠ 0) ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hfw_eq : ∀ {x : EuclideanSpace ℝ (Fin N)}, x ≠ 0 →
      fw x = t * ((-Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x + auxPhi N τ ‖x‖) +
        a₀ * (-Δ (auxVarphi r₀ τ₀) x + auxVarphi r₀ τ₀ x)) := fun {x} hx ↦ by
    have h1 := (laplacian_auxPhiE hN τ hx).1
    have h2 := (laplacian_auxVarphi_eqE hN hr₀ τ₀ hx).1
    have h2s : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ a₀ • auxVarphi r₀ τ₀ y) x :=
      h2.const_smul a₀
    have hw_sm : w = t • (fun y : EuclideanSpace ℝ (Fin N) ↦
        auxPhi N τ ‖y‖ + a₀ • auxVarphi r₀ τ₀ y) := by
      ext y; simp [w, supersolProfile_def, smul_eq_mul]
    have hΔw : Δ w x = t * (Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x +
        a₀ * Δ (auxVarphi r₀ τ₀) x) := by
      rw [hw_sm, laplacian_smul t (h1.add h2s), smul_eq_mul]
      have hadd := h1.laplacian_add h2s
      change Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖ + a₀ • auxVarphi r₀ τ₀ y) x =
        Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x +
        Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ a₀ • auxVarphi r₀ τ₀ y) x at hadd
      rw [hadd, show (fun y : EuclideanSpace ℝ (Fin N) ↦ a₀ • auxVarphi r₀ τ₀ y) =
        a₀ • auxVarphi r₀ τ₀ from rfl, laplacian_smul a₀ h2, smul_eq_mul]
    simp only [fw, ite_eq_right_iff.mpr fun h ↦ absurd h hx, hΔw]
    rw [show w x = t * (auxPhi N τ ‖x‖ + a₀ * auxVarphi r₀ τ₀ x) from
      supersolProfile_def _ _ _ _ _ _ _]
    ring
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  let K_phi : ℝ := |τ * (τ + (N : ℝ) - 2)| + (((N : ℝ) + 2 * |τ|) / (N : ℝ) + 1) +
    1 / (N : ℝ) ^ 2 + 4 / (N : ℝ) + 1 / (N : ℝ) ^ 2
  let K_v : ℝ := |τ₀ * (τ₀ - 1)| * r₀ ^ (τ₀ - 2) + ((N : ℝ) - 1) * |τ₀| * r₀ ^ (τ₀ - 1) + r₀ ^ τ₀
  have hK_v_nn : 0 ≤ K_v := by dsimp [K_v]; positivity
  let s_near : ℝ := min (τ - 2) (2 - (N : ℝ))
  have hfw_near : ∃ C_near > 0, ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → ‖x‖ ≤ 1 →
      |fw x| ≤ C_near * (1 + ‖x‖ ^ s_near) := by
    refine ⟨t * (K_phi + a₀ * K_v) + 1, by dsimp [K_phi]; positivity, fun x hx hx1 ↦ ?_⟩
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hL1 := (laplacian_auxPhiE hN τ hx).2
    have hL2 := (laplacian_auxVarphi_eqE hN hr₀ τ₀ hx).2
    have hexp : Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hpow_le : ∀ s : ℝ, s_near ≤ s → ‖x‖ ^ s ≤ ‖x‖ ^ s_near := fun s hs ↦
      Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hs
    have h1_le : 1 ≤ ‖x‖ ^ s_near :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hxpos hx1 (min_le_of_left_le (by linarith))
    have hp_a := hpow_le (τ - 2) (min_le_left _ _)
    have hp_b := hpow_le τ (le_trans (min_le_left _ _) (by linarith))
    have hp_c := hpow_le (τ + 2) (le_trans (min_le_left _ _) (by linarith))
    have hp_d := hpow_le (2 - (N : ℝ)) (min_le_right _ _)
    have hp_e := hpow_le (4 - (N : ℝ)) (le_trans (min_le_right _ _) (by linarith))
    have hp_m1 := hpow_le (-1 : ℝ) (le_trans (min_le_right _ _) (by linarith))
    have hphi_bd : |-Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x +
        auxPhi N τ ‖x‖| ≤ K_phi * ‖x‖ ^ s_near := by
      rw [hL1, auxPhi_def, show -((τ * (τ + (N : ℝ) - 2) * ‖x‖ ^ (τ - 2) -
          (((N : ℝ) + 2 * τ) / (N : ℝ)) * ‖x‖ ^ τ + (1 / (N : ℝ) ^ 2) * ‖x‖ ^ (τ + 2) +
          ((((N : ℝ) - 4) / (N : ℝ)) * ‖x‖ ^ (2 - (N : ℝ)) +
          (1 / (N : ℝ) ^ 2) * ‖x‖ ^ (4 - (N : ℝ)))) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
          (‖x‖ ^ (2 - (N : ℝ)) + ‖x‖ ^ τ) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) =
        (-τ * (τ + (N : ℝ) - 2) * ‖x‖ ^ (τ - 2) +
          ((((N : ℝ) + 2 * τ) / (N : ℝ) + 1) * ‖x‖ ^ τ) +
          (-(1 / (N : ℝ) ^ 2) * ‖x‖ ^ (τ + 2)) +
          (-((N : ℝ) - 4) / (N : ℝ) + 1) * ‖x‖ ^ (2 - (N : ℝ)) +
          (-(1 / (N : ℝ) ^ 2) * ‖x‖ ^ (4 - (N : ℝ)))) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) by ring]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_of_le_one_right (abs_nonneg _) hexp).trans ?_
      have h_abs1 : |((N : ℝ) + 2 * τ) / (N : ℝ) + 1| ≤ ((N : ℝ) + 2 * |τ|) / (N : ℝ) + 1 := by
        have htri : |((N : ℝ) + 2 * τ) / (N : ℝ) + 1| ≤ |((N : ℝ) + 2 * τ) / (N : ℝ)| + 1 :=
          by simpa using abs_add_le (((N : ℝ) + 2 * τ) / (N : ℝ)) 1
        rw [abs_div, abs_of_pos hN0] at htri
        have htri2 : |(N : ℝ) + 2 * τ| ≤ (N : ℝ) + 2 * |τ| := by
          simpa [abs_of_pos hN0, abs_mul] using abs_add_le (N : ℝ) (2 * τ)
        linarith [div_le_div_of_nonneg_right htri2 hN0.le]
      have h_abs2 : |-((N : ℝ) - 4) / (N : ℝ) + 1| = 4 / (N : ℝ) := by
        rw [show -((N : ℝ) - 4) / (N : ℝ) + 1 = 4 / (N : ℝ) by field_simp [hN0.ne']; ring]
        exact abs_of_pos (by positivity)
      have t_sum := abs_add_le (-τ * (τ + (N : ℝ) - 2) * ‖x‖ ^ (τ - 2) +
          ((((N : ℝ) + 2 * τ) / (N : ℝ) + 1) * ‖x‖ ^ τ) + (-(1 / (N : ℝ) ^ 2) * ‖x‖ ^ (τ + 2)) +
          (-((N : ℝ) - 4) / (N : ℝ) + 1) * ‖x‖ ^ (2 - (N : ℝ)))
          (-(1 / (N : ℝ) ^ 2) * ‖x‖ ^ (4 - (N : ℝ)))
      have t_sum2 := abs_add_le (-τ * (τ + (N : ℝ) - 2) * ‖x‖ ^ (τ - 2) +
          ((((N : ℝ) + 2 * τ) / (N : ℝ) + 1) * ‖x‖ ^ τ) + (-(1 / (N : ℝ) ^ 2) * ‖x‖ ^ (τ + 2)))
          ((-((N : ℝ) - 4) / (N : ℝ) + 1) * ‖x‖ ^ (2 - (N : ℝ)))
      have t_sum3 := abs_add_le (-τ * (τ + (N : ℝ) - 2) * ‖x‖ ^ (τ - 2) +
          ((((N : ℝ) + 2 * τ) / (N : ℝ) + 1) * ‖x‖ ^ τ)) (-(1 / (N : ℝ) ^ 2) * ‖x‖ ^ (τ + 2))
      have t_sum4 := abs_add_le (-τ * (τ + (N : ℝ) - 2) * ‖x‖ ^ (τ - 2))
          ((((N : ℝ) + 2 * τ) / (N : ℝ) + 1) * ‖x‖ ^ τ)
      simp only [abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hxpos _),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2)] at t_sum t_sum2 t_sum3 t_sum4
      dsimp [K_phi]
      calc |-τ * (τ + (N : ℝ) - 2) * ‖x‖ ^ (τ - 2) +
              ((((N : ℝ) + 2 * τ) / (N : ℝ) + 1) * ‖x‖ ^ τ) +
              -(1 / (N : ℝ) ^ 2) * ‖x‖ ^ (τ + 2) +
              (-((N : ℝ) - 4) / (N : ℝ) + 1) * ‖x‖ ^ (2 - (N : ℝ)) +
              -(1 / (N : ℝ) ^ 2) * ‖x‖ ^ (4 - (N : ℝ))|
          ≤ |τ * (τ + (N : ℝ) - 2)| * ‖x‖ ^ (τ - 2) +
              |((N : ℝ) + 2 * τ) / (N : ℝ) + 1| * ‖x‖ ^ τ +
              1 / (N : ℝ) ^ 2 * ‖x‖ ^ (τ + 2) +
              |-((N : ℝ) - 4) / (N : ℝ) + 1| * ‖x‖ ^ (2 - (N : ℝ)) +
              1 / (N : ℝ) ^ 2 * ‖x‖ ^ (4 - (N : ℝ)) := by
            rw [abs_mul τ (τ + (N : ℝ) - 2)]; linarith
        _ ≤ |τ * (τ + (N : ℝ) - 2)| * ‖x‖ ^ s_near +
              (((N : ℝ) + 2 * |τ|) / (N : ℝ) + 1) * ‖x‖ ^ s_near +
              1 / (N : ℝ) ^ 2 * ‖x‖ ^ s_near +
              4 / (N : ℝ) * ‖x‖ ^ s_near +
              1 / (N : ℝ) ^ 2 * ‖x‖ ^ s_near := by rw [h_abs2]; gcongr
        _ = _ := by ring
    have hv_bd : |-Δ (auxVarphi r₀ τ₀) x + auxVarphi r₀ τ₀ x| ≤ K_v * ‖x‖ ^ s_near := by
      rw [hL2, auxVarphi_def]
      have h1 : (r₀ + ‖x‖) ^ (τ₀ - 2) ≤ r₀ ^ (τ₀ - 2) :=
        Real.rpow_le_rpow_of_nonpos hr₀ (by linarith [norm_nonneg x]) (by linarith)
      have h2 : (r₀ + ‖x‖) ^ (τ₀ - 1) ≤ r₀ ^ (τ₀ - 1) :=
        Real.rpow_le_rpow_of_nonpos hr₀ (by linarith [norm_nonneg x]) (by linarith)
      have h3 : (r₀ + ‖x‖) ^ τ₀ ≤ r₀ ^ τ₀ :=
        Real.rpow_le_rpow_of_nonpos hr₀ (by linarith [norm_nonneg x]) hτ₀_neg.le
      have h_inv : ‖x‖⁻¹ ≤ ‖x‖ ^ s_near := by
        simpa [Real.rpow_neg_one] using hp_m1
      have h_tri : |-(τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2) +
            ((N : ℝ) - 1) * τ₀ * (r₀ + ‖x‖) ^ (τ₀ - 1) / ‖x‖) + (r₀ + ‖x‖) ^ τ₀| ≤
          |τ₀ * (τ₀ - 1)| * (r₀ + ‖x‖) ^ (τ₀ - 2) +
            ((N : ℝ) - 1) * |τ₀| * (r₀ + ‖x‖) ^ (τ₀ - 1) * ‖x‖⁻¹ + (r₀ + ‖x‖) ^ τ₀ := by
        have t1 := abs_add_le (-(τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2) +
            ((N : ℝ) - 1) * τ₀ * (r₀ + ‖x‖) ^ (τ₀ - 1) / ‖x‖)) ((r₀ + ‖x‖) ^ τ₀)
        have t2 := abs_add_le (τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2))
            (((N : ℝ) - 1) * τ₀ * (r₀ + ‖x‖) ^ (τ₀ - 1) / ‖x‖)
        rw [abs_neg] at t1
        simp only [abs_div, abs_mul, abs_of_pos hxpos, abs_of_pos hNm1,
          abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < r₀ + ‖x‖) _)] at t1 t2
        simp_rw [div_eq_mul_inv] at t1 t2 ⊢
        rw [← abs_mul τ₀ (τ₀ - 1)] at t2
        linarith
      have hNm1_nn : 0 ≤ (N : ℝ) - 1 := hNm1.le
      calc |-(τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2) +
              ((N : ℝ) - 1) * τ₀ * (r₀ + ‖x‖) ^ (τ₀ - 1) / ‖x‖) + (r₀ + ‖x‖) ^ τ₀|
          ≤ |τ₀ * (τ₀ - 1)| * r₀ ^ (τ₀ - 2) * 1 +
              ((N : ℝ) - 1) * |τ₀| * r₀ ^ (τ₀ - 1) * ‖x‖⁻¹ + r₀ ^ τ₀ * 1 := by
            refine h_tri.trans ?_; rw [mul_one, mul_one]; gcongr
        _ ≤ |τ₀ * (τ₀ - 1)| * r₀ ^ (τ₀ - 2) * ‖x‖ ^ s_near +
              ((N : ℝ) - 1) * |τ₀| * r₀ ^ (τ₀ - 1) * ‖x‖ ^ s_near +
              r₀ ^ τ₀ * ‖x‖ ^ s_near := by gcongr
        _ = K_v * ‖x‖ ^ s_near := by dsimp [K_v]; ring
    rw [hfw_eq hx, abs_mul, abs_of_pos ht]
    calc t * |(-Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x + auxPhi N τ ‖x‖) +
            a₀ * (-Δ (auxVarphi r₀ τ₀) x + auxVarphi r₀ τ₀ x)|
        ≤ t * (|-Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x + auxPhi N τ ‖x‖| +
            a₀ * |-Δ (auxVarphi r₀ τ₀) x + auxVarphi r₀ τ₀ x|) := by
          gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos ha₀])
      _ ≤ t * (K_phi * ‖x‖ ^ s_near + a₀ * (K_v * ‖x‖ ^ s_near)) := by gcongr
      _ ≤ (t * (K_phi + a₀ * K_v) + 1) * (1 + ‖x‖ ^ s_near) := by
          have hnn1 : 0 ≤ t * (K_phi + a₀ * K_v) := by dsimp [K_phi, K_v]; positivity
          calc t * (K_phi * ‖x‖ ^ s_near + a₀ * (K_v * ‖x‖ ^ s_near))
              = (t * (K_phi + a₀ * K_v)) * ‖x‖ ^ s_near := by ring
            _ ≤ (t * (K_phi + a₀ * K_v) + 1) * (1 + ‖x‖ ^ s_near) := by
                gcongr
                · linarith
                · exact le_add_of_nonneg_left zero_le_one
  have hfw_far : ∃ M_far > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ → |fw x| ≤ M_far := by
    obtain ⟨B₁, hB₁, hb1⟩ := rpow_mul_exp_bdd_ge_oneE hN (τ - 2)
    obtain ⟨B₂, hB₂, hb2⟩ := rpow_mul_exp_bdd_ge_oneE hN τ
    obtain ⟨B₃, hB₃, hb3⟩ := rpow_mul_exp_bdd_ge_oneE hN (τ + 2)
    obtain ⟨B₄, hB₄, hb4⟩ := rpow_mul_exp_bdd_ge_oneE hN (2 - (N : ℝ))
    obtain ⟨B₅, hB₅, hb5⟩ := rpow_mul_exp_bdd_ge_oneE hN (4 - (N : ℝ))
    let M_phi : ℝ := |τ * (τ + (N : ℝ) - 2)| * B₁ + (((N : ℝ) + 2 * |τ|) / (N : ℝ) + 1) * B₂ +
      1 / (N : ℝ) ^ 2 * B₃ + (4 / (N : ℝ)) * B₄ + 1 / (N : ℝ) ^ 2 * B₅
    refine ⟨t * (M_phi + a₀ * K_v) + 1, by dsimp [M_phi, K_v]; positivity, fun x hx1 ↦ ?_⟩
    have hxpos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
    have hx : x ≠ 0 := norm_pos_iff.mp hxpos
    have hL1 := (laplacian_auxPhiE hN τ hx).2
    have hL2 := (laplacian_auxVarphi_eqE hN hr₀ τ₀ hx).2
    have hphi_bd : |-Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x +
        auxPhi N τ ‖x‖| ≤ M_phi := by
      rw [hL1, auxPhi_def, show -((τ * (τ + (N : ℝ) - 2) * ‖x‖ ^ (τ - 2) -
          (((N : ℝ) + 2 * τ) / (N : ℝ)) * ‖x‖ ^ τ + (1 / (N : ℝ) ^ 2) * ‖x‖ ^ (τ + 2) +
          ((((N : ℝ) - 4) / (N : ℝ)) * ‖x‖ ^ (2 - (N : ℝ)) +
          (1 / (N : ℝ) ^ 2) * ‖x‖ ^ (4 - (N : ℝ)))) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
          (‖x‖ ^ (2 - (N : ℝ)) + ‖x‖ ^ τ) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) =
        (-τ * (τ + (N : ℝ) - 2) * (‖x‖ ^ (τ - 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
          (((N : ℝ) + 2 * τ) / (N : ℝ) + 1) * (‖x‖ ^ τ * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
          -(1 / (N : ℝ) ^ 2) * (‖x‖ ^ (τ + 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
          (-((N : ℝ) - 4) / (N : ℝ) + 1) * (‖x‖ ^ (2 - (N : ℝ)) *
            Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
          -(1 / (N : ℝ) ^ 2) * (‖x‖ ^ (4 - (N : ℝ)) *
            Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))))) by ring]
      have h_abs1 : |((N : ℝ) + 2 * τ) / (N : ℝ) + 1| ≤ ((N : ℝ) + 2 * |τ|) / (N : ℝ) + 1 := by
        have htri : |((N : ℝ) + 2 * τ) / (N : ℝ) + 1| ≤ |((N : ℝ) + 2 * τ) / (N : ℝ)| + 1 :=
          by simpa using abs_add_le (((N : ℝ) + 2 * τ) / (N : ℝ)) 1
        rw [abs_div, abs_of_pos hN0] at htri
        have htri2 : |(N : ℝ) + 2 * τ| ≤ (N : ℝ) + 2 * |τ| := by
          simpa [abs_of_pos hN0, abs_mul] using abs_add_le (N : ℝ) (2 * τ)
        linarith [div_le_div_of_nonneg_right htri2 hN0.le]
      have h_abs2 : |-((N : ℝ) - 4) / (N : ℝ) + 1| = 4 / (N : ℝ) := by
        rw [show -((N : ℝ) - 4) / (N : ℝ) + 1 = 4 / (N : ℝ) by field_simp [hN0.ne']; ring]
        exact abs_of_pos (by positivity)
      have t1 := abs_add_le (-τ * (τ + (N : ℝ) - 2) *
          (‖x‖ ^ (τ - 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
          (((N : ℝ) + 2 * τ) / (N : ℝ) + 1) * (‖x‖ ^ τ * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
          -(1 / (N : ℝ) ^ 2) * (‖x‖ ^ (τ + 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
          (-((N : ℝ) - 4) / (N : ℝ) + 1) * (‖x‖ ^ (2 - (N : ℝ)) *
            Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))))
          (-(1 / (N : ℝ) ^ 2) * (‖x‖ ^ (4 - (N : ℝ)) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))))
      have t2 := abs_add_le (-τ * (τ + (N : ℝ) - 2) *
          (‖x‖ ^ (τ - 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
          (((N : ℝ) + 2 * τ) / (N : ℝ) + 1) * (‖x‖ ^ τ * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
          -(1 / (N : ℝ) ^ 2) * (‖x‖ ^ (τ + 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))))
          ((-((N : ℝ) - 4) / (N : ℝ) + 1) * (‖x‖ ^ (2 - (N : ℝ)) *
            Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))))
      have t3 := abs_add_le (-τ * (τ + (N : ℝ) - 2) *
          (‖x‖ ^ (τ - 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
          (((N : ℝ) + 2 * τ) / (N : ℝ) + 1) * (‖x‖ ^ τ * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))))
          (-(1 / (N : ℝ) ^ 2) * (‖x‖ ^ (τ + 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))))
      have t4 := abs_add_le (-τ * (τ + (N : ℝ) - 2) *
          (‖x‖ ^ (τ - 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))))
          ((((N : ℝ) + 2 * τ) / (N : ℝ) + 1) * (‖x‖ ^ τ * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))))
      simp only [abs_mul, abs_neg, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hxpos _)
        (Real.exp_pos _)), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2)] at t1 t2 t3 t4
      dsimp [M_phi]
      calc _ ≤ |τ * (τ + (N : ℝ) - 2)| * (‖x‖ ^ (τ - 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
              |((N : ℝ) + 2 * τ) / (N : ℝ) + 1| *
                (‖x‖ ^ τ * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
              1 / (N : ℝ) ^ 2 * (‖x‖ ^ (τ + 2) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
              |-((N : ℝ) - 4) / (N : ℝ) + 1| *
                (‖x‖ ^ (2 - (N : ℝ)) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) +
              1 / (N : ℝ) ^ 2 * (‖x‖ ^ (4 - (N : ℝ)) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ)))) := by
            rw [abs_mul τ (τ + (N : ℝ) - 2)]; linarith
        _ ≤ _ := by
            rw [h_abs2]
            have := hb1 ‖x‖ hx1; have := hb2 ‖x‖ hx1; have := hb3 ‖x‖ hx1
            have := hb4 ‖x‖ hx1; have := hb5 ‖x‖ hx1; gcongr
    have hv_bd : |-Δ (auxVarphi r₀ τ₀) x + auxVarphi r₀ τ₀ x| ≤ K_v := by
      rw [hL2, auxVarphi_def]
      have h1 : (r₀ + ‖x‖) ^ (τ₀ - 2) ≤ r₀ ^ (τ₀ - 2) :=
        Real.rpow_le_rpow_of_nonpos hr₀ (by linarith) (by linarith)
      have h2 : (r₀ + ‖x‖) ^ (τ₀ - 1) ≤ r₀ ^ (τ₀ - 1) :=
        Real.rpow_le_rpow_of_nonpos hr₀ (by linarith) (by linarith)
      have h3 : (r₀ + ‖x‖) ^ τ₀ ≤ r₀ ^ τ₀ :=
        Real.rpow_le_rpow_of_nonpos hr₀ (by linarith) hτ₀_neg.le
      have h_inv : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
      have h_tri : |-(τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2) +
            ((N : ℝ) - 1) * τ₀ * (r₀ + ‖x‖) ^ (τ₀ - 1) / ‖x‖) + (r₀ + ‖x‖) ^ τ₀| ≤
          |τ₀ * (τ₀ - 1)| * (r₀ + ‖x‖) ^ (τ₀ - 2) +
            ((N : ℝ) - 1) * |τ₀| * (r₀ + ‖x‖) ^ (τ₀ - 1) * ‖x‖⁻¹ + (r₀ + ‖x‖) ^ τ₀ := by
        have t1 := abs_add_le (-(τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2) +
            ((N : ℝ) - 1) * τ₀ * (r₀ + ‖x‖) ^ (τ₀ - 1) / ‖x‖)) ((r₀ + ‖x‖) ^ τ₀)
        have t2 := abs_add_le (τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2))
            (((N : ℝ) - 1) * τ₀ * (r₀ + ‖x‖) ^ (τ₀ - 1) / ‖x‖)
        rw [abs_neg] at t1
        simp only [abs_div, abs_mul, abs_of_pos hxpos, abs_of_pos hNm1,
          abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < r₀ + ‖x‖) _)] at t1 t2
        simp_rw [div_eq_mul_inv] at t1 t2 ⊢
        rw [← abs_mul τ₀ (τ₀ - 1)] at t2
        linarith
      have hNm1_nn : 0 ≤ (N : ℝ) - 1 := hNm1.le
      calc |-(τ₀ * (τ₀ - 1) * (r₀ + ‖x‖) ^ (τ₀ - 2) +
              ((N : ℝ) - 1) * τ₀ * (r₀ + ‖x‖) ^ (τ₀ - 1) / ‖x‖) + (r₀ + ‖x‖) ^ τ₀|
          ≤ |τ₀ * (τ₀ - 1)| * (r₀ + ‖x‖) ^ (τ₀ - 2) +
              ((N : ℝ) - 1) * |τ₀| * (r₀ + ‖x‖) ^ (τ₀ - 1) * ‖x‖⁻¹ + (r₀ + ‖x‖) ^ τ₀ := h_tri
        _ ≤ |τ₀ * (τ₀ - 1)| * r₀ ^ (τ₀ - 2) +
              ((N : ℝ) - 1) * |τ₀| * r₀ ^ (τ₀ - 1) * 1 + r₀ ^ τ₀ := by gcongr
        _ = K_v := by dsimp [K_v]; ring
    rw [hfw_eq hx, abs_mul, abs_of_pos ht]
    calc t * |(-Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x + auxPhi N τ ‖x‖) +
            a₀ * (-Δ (auxVarphi r₀ τ₀) x + auxVarphi r₀ τ₀ x)|
        ≤ t * (|-Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ auxPhi N τ ‖y‖) x + auxPhi N τ ‖x‖| +
            a₀ * |-Δ (auxVarphi r₀ τ₀) x + auxVarphi r₀ τ₀ x|) := by
          gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos ha₀])
      _ ≤ t * (M_phi + a₀ * K_v) := by gcongr
      _ ≤ t * (M_phi + a₀ * K_v) + 1 := by linarith
  obtain ⟨C_near, hC_near, hnear⟩ := hfw_near
  obtain ⟨M_far, hM_far, hfar⟩ := hfw_far
  have hfw_loc : LocallyIntegrable fw volume :=
    locallyIntegrable_of_ball_rpow_bdd hN (lt_min (by linarith) (by linarith) : -(N : ℝ) < s_near)
      hfw_cont (fun x hx hx1 ↦ hnear x hx hx1) hfar
  exact ⟨hw_cd, hw_loc, hw_tend, hw_rpow_int, hfw_cont, hfw_loc, ⟨C_near, hC_near, hnear⟩,
    ⟨M_far, hM_far, hfar⟩⟩

/-- Green potential representation `w = 𝔾[fw] + k Γ₀`, pole domination `k Γ₀ ≤ w`, and
Picard subsolution domination `𝔾[I_α[w^p] w^q] + k Γ₀ ≤ w` for the Section 3.2 barrier. -/
theorem supersolProfile_eq_greenPotential_add {N : ℕ} (hN : 3 ≤ N)
    {α p q τ a₀ r₀ τ₀ k : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p)
    (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2)) (hτ_low : 2 - (N : ℝ) < τ) (hτ_neg : τ < 0)
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hτ₀_le : τ₀ ≤ 2 - (N : ℝ)) (hτ₀p : τ₀ * p < -(N : ℝ))
    (hk₀ : 0 < k)
    (hsup : IsClassicalPuncturedChoquardSupersol α p q
      (supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k))) :
    let w := supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k)
    let fw : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x = 0 then 0 else -Δ w x + w x
    (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → w x = greenPotential fw x + k * greenKernel x) ∧
    (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → k * greenKernel x ≤ w x) ∧
    (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → IsGreenIntegrableAt fw x) ∧
    (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      greenPotential (fun y ↦ rieszPotentialReal α (fun z ↦ w z ^ p) y * w y ^ q) x +
        k * greenKernel x ≤ w x) := by
  obtain ⟨hNpos, _, _, _, _⟩ := dim_propsE hN
  let t : ℝ := newtonianConst N * k
  have ht : 0 < t := mul_pos (newtonianConst_pos hN) hk₀
  let w := supersolProfile N τ a₀ r₀ τ₀ t
  let fw : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x = 0 then 0 else -Δ w x + w x
  obtain ⟨hw_cd, hw_loc, hw_tend, hw_rpow_int, hfw_cont, hfw_loc, ⟨C_near, hC_near, hfw_near⟩,
    ⟨M_far, hM_far, hfw_far⟩⟩ := supersolProfile_props hN hαN hp₀ hp_crit hτ_low hτ_neg ha₀ hr₀
    hτ₀_le hτ₀p ht
  obtain ⟨k_w, _, hdist⟩ := brezis_lions_dirac_of_punctured_sol hN hw_cd hw_loc
    (fun x _ ↦ supersolProfile_nonneg ha₀.le hr₀.le ht.le x) hfw_loc
    (fun x hx ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h hx).symm)
  obtain ⟨R_u, _, hR_u⟩ := tendsto_cocompact_iff_forall_norm_le.mp hw_tend 1 zero_lt_one
  have hw_ae := ae_eq_greenPotential_add_const_mul_greenKernel_of_distributional hN hw_loc hfw_loc
    ⟨R_u, 1, ae_of_all _ fun y hy ↦ by simpa [sub_zero] using (hR_u y hy).le⟩
    ⟨1, M_far, ae_of_all _ hfw_far⟩ hdist
  have hfw_bdd_U : ∀ x₀ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))), ∃ r > 0, ∃ C : ℝ,
      ball x₀ r ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
      ∀ᵐ y ∂volume.restrict (ball x₀ r), |fw y| ≤ C := fun x₀ hx₀ ↦ by
    have hx₀_ne : x₀ ≠ 0 := mem_compl_singleton_iff.mp hx₀
    let r : ℝ := ‖x₀‖ / 2
    have hr : 0 < r := half_pos (norm_pos_iff.mpr hx₀_ne)
    have hsub : closedBall x₀ r ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun y hy ↦
      mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
        have := norm_sub_norm_le x₀ y; have := mem_closedBall_iff_norm.mp hy
        rw [norm_sub_rev] at this; dsimp [r] at *; linarith))
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
      (hfw_cont.mono hsub)
    refine ⟨r, hr, C, ball_subset_closedBall.trans hsub, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simpa [Real.norm_eq_abs] using hC y (ball_subset_closedBall hy)
  have hgp_cd1 : ContDiffOn ℝ 1 (greenPotential fw) ({0}ᶜ) :=
    contDiffOn_one_greenPotential_of_locallyBdd hN isOpen_compl_singleton hfw_loc
      ⟨1, M_far, ae_of_all _ hfw_far⟩ hfw_bdd_U
  have hw_pt : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      w x = greenPotential fw x + k_w * greenKernel x :=
    eqOn_greenPotential_add_const_mul_greenKernel_of_continuousOn hw_ae hw_cd.continuousOn
      hgp_cd1.continuousOn
  have hlim_lhs : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ w x * ‖x‖ ^ ((N : ℝ) - 2))
      (𝓝[≠] 0) (𝓝 t) := by
    have heq : ∀ x ≠ (0 : EuclideanSpace ℝ (Fin N)),
        w x * ‖x‖ ^ ((N : ℝ) - 2) = t * ((1 + ‖x‖ ^ (τ + (N : ℝ) - 2)) *
          Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) +
          a₀ * auxVarphi r₀ τ₀ x * ‖x‖ ^ ((N : ℝ) - 2)) := fun x hx ↦ by
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp [w]
      rw [supersolProfile_def, auxPhi_def]
      have h1 : ‖x‖ ^ (2 - (N : ℝ)) * ‖x‖ ^ ((N : ℝ) - 2) = 1 := by
        rw [← Real.rpow_add hxpos, show 2 - (N : ℝ) + ((N : ℝ) - 2) = 0 by ring, Real.rpow_zero]
      have h2 : ‖x‖ ^ τ * ‖x‖ ^ ((N : ℝ) - 2) = ‖x‖ ^ (τ + (N : ℝ) - 2) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      calc t * ((‖x‖ ^ (2 - (N : ℝ)) + ‖x‖ ^ τ) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) +
              a₀ * auxVarphi r₀ τ₀ x) * ‖x‖ ^ ((N : ℝ) - 2)
          = t * ((‖x‖ ^ (2 - (N : ℝ)) * ‖x‖ ^ ((N : ℝ) - 2) +
                ‖x‖ ^ τ * ‖x‖ ^ ((N : ℝ) - 2)) * Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))) +
              a₀ * auxVarphi r₀ τ₀ x * ‖x‖ ^ ((N : ℝ) - 2)) := by ring
        _ = _ := by rw [h1, h2]
    have hnorm0 : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖) (𝓝[≠] 0) (𝓝 0) :=
      ((continuous_norm.continuousAt (x := (0 : EuclideanSpace ℝ (Fin N)))).tendsto.mono_left
        nhdsWithin_le_nhds).trans (by simp)
    have ht1 : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ (τ + (N : ℝ) - 2))
        (𝓝[≠] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (by linarith : 0 ≤ τ + (N : ℝ) - 2)).continuousAt
        (x := (0 : ℝ))
      simpa [Function.comp_def, Real.zero_rpow (by linarith : τ + (N : ℝ) - 2 ≠ 0)] using
        hc.tendsto.comp hnorm0
    have ht2 : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))))
        (𝓝[≠] 0) (𝓝 1) := by
      have hc : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-‖x‖ ^ 2 / (2 * (N : ℝ))))
          (𝓝 0) (𝓝 1) := by
        simpa [Function.comp_def] using ((Real.continuous_exp.comp
          ((continuous_norm.pow 2).neg.div_const (2 * (N : ℝ)))).continuousAt
          (x := (0 : EuclideanSpace ℝ (Fin N)))).tendsto
      exact hc.mono_left nhdsWithin_le_nhds
    have ht3 : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦
        a₀ * auxVarphi r₀ τ₀ x * ‖x‖ ^ ((N : ℝ) - 2)) (𝓝[≠] 0) (𝓝 0) := by
      have hva : ContinuousAt (auxVarphi r₀ τ₀ (N := N)) 0 := by
        rw [show auxVarphi r₀ τ₀ (N := N) = fun y ↦ (r₀ + ‖y‖) ^ τ₀ from
          funext (auxVarphi_def r₀ τ₀)]
        exact ((continuous_const.add continuous_norm).rpow_const
          (fun y ↦ Or.inl (by dsimp; linarith [norm_nonneg y]))).continuousAt
      have hrp := (Real.continuous_rpow_const (by linarith [dim_propsE hN] :
        (0 : ℝ) ≤ (N : ℝ) - 2)).continuousAt (x := (0 : ℝ))
      have h0 : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ ((N : ℝ) - 2))
          (𝓝[≠] 0) (𝓝 0) := by
        simpa [Function.comp_def,
          Real.zero_rpow (by linarith [dim_propsE hN] : (N : ℝ) - 2 ≠ 0)] using
          hrp.tendsto.comp hnorm0
      simpa using ((hva.tendsto.mono_left nhdsWithin_le_nhds).const_mul a₀).mul h0
    have htot := ((((tendsto_const_nhds (x := (1 : ℝ))).add ht1).mul ht2).add ht3).const_mul t
    rw [add_zero, mul_one, add_zero, mul_one] at htot
    exact htot.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (heq x hx).symm)
  have hlim_gp : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ ((N : ℝ) - 2) * greenPotential fw x) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_norm_rpow_mul_greenPotential_zero_of_le_norm_rpow hN hfw_loc
      ⟨1, M_far, ae_of_all _ hfw_far⟩ one_pos
      (le_max_of_le_left (by linarith) : 0 ≤ max (2 - τ) ((N : ℝ) - 2))
      (max_lt (by linarith) (by linarith) : max (2 - τ) ((N : ℝ) - 2) < (N : ℝ)) (by
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (ae_ne_zeroE hNpos)] with y hy hy0
        have hy1 : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le
        simpa [show -(max (2 - τ) ((N : ℝ) - 2)) = min (τ - 2) (2 - (N : ℝ)) by
          simp only [max_def, min_def]; split_ifs <;> linarith] using hfw_near y hy0 hy1)
  have hlim_rhs : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ w x * ‖x‖ ^ ((N : ℝ) - 2))
      (𝓝[≠] 0) (𝓝 (k_w * newtonianConst N)) := by
    have h0 := hlim_gp.add ((tendsto_greenKernel_mul_norm_rpow_zero hN).const_mul k_w)
    rw [zero_add] at h0
    refine h0.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    dsimp only; rw [hw_pt x (mem_compl_singleton_iff.mp hx)]; ring
  have hk_eq : k_w = k := by
    have : (𝓝[≠] (0 : EuclideanSpace ℝ (Fin N))).NeBot := nhdsNE_zero_neBot hNpos
    have h1 := tendsto_nhds_unique hlim_lhs hlim_rhs
    exact mul_left_cancel₀ (newtonianConst_pos hN).ne' (by linarith)
  subst hk_eq
  have hfw_nn : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 → 0 ≤ fw y := fun y hy ↦ by
    rw [show fw y = -Δ w y + w y from ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    exact (mul_nonneg (rieszPotentialReal_nonneg_of_ae ((ae_ne_zeroE hNpos).mono fun z hz ↦
      Real.rpow_nonneg (hsup.nonneg hz) p)) (Real.rpow_nonneg (hsup.nonneg hy) q)).trans
      (hsup.ineq hy)
  have hfw_nn_ae : ∀ᵐ y ∂volume, 0 ≤ fw y := (ae_ne_zeroE hNpos).mono fun y hy ↦ hfw_nn y hy
  have hfw_int : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → IsGreenIntegrableAt fw x := fun x hx ↦
    isGreenIntegrableAt_of_locallyIntegrable_bdd_far hN hfw_loc ⟨1, M_far, ae_of_all _ hfw_far⟩
      (fun z hz ↦ let ⟨r, hr, C, _, hC⟩ := hfw_bdd_U z hz; ⟨r, hr, C, hC⟩)
      (mem_compl_singleton_iff.mpr hx)
  refine ⟨hw_pt, fun x hx ↦ ?_, hfw_int, fun x hx ↦ ?_⟩
  · linarith [hw_pt x hx, greenPotential_nonneg_of_ae (x := x) hfw_nn_ae]
  · have hae_meas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin N) ↦
        rieszPotentialReal α (fun z ↦ w z ^ p) y * w y ^ q) volume := by
      have hc : ContinuousOn (fun y ↦ rieszPotentialReal α (fun z ↦ w z ^ p) y * w y ^ q) ({0}ᶜ) :=
        fun y hy ↦ by
          have hy0 : y ≠ 0 := mem_compl_singleton_iff.mp hy
          let r : ℝ := ‖y‖ / 4
          have hr : 0 < r := by positivity
          have hsub : closedBall y (2 * r) ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun z hz ↦
            mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
              have := norm_sub_norm_le y z; have := mem_closedBall_iff_norm.mp hz
              rw [norm_sub_rev] at this; dsimp [r] at *; linarith))
          obtain ⟨Cw, hCw⟩ := (isCompact_closedBall y (2 * r)).exists_bound_of_continuousOn
            (hw_cd.continuousOn.mono hsub)
          obtain ⟨H, hH⟩ := holderOnWith_rieszPotentialReal_of_integrable_bdd hN hα₀ hαN hr
            (by positivity : 0 ≤ (max Cw 0) ^ p) hw_rpow_int y
            (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ by
              have hz_nn : 0 ≤ w z := hsup.nonneg (mem_compl_singleton_iff.mp
                (hsub (ball_subset_closedBall hz)))
              rw [abs_of_nonneg (Real.rpow_nonneg hz_nn p)]
              exact Real.rpow_le_rpow hz_nn ((le_abs_self _).trans ((hCw z
                (ball_subset_closedBall hz)).trans (le_max_left _ _))) hp₀.le)
          have hγ_pos : (0 : ℝ≥0) < ⟨min (1 / 2 : ℝ) (α / 2), by positivity⟩ :=
            Subtype.mk_lt_mk.mpr (lt_min (by norm_num) (half_pos hα₀))
          have hc1 : ContinuousAt (rieszPotentialReal α (fun z ↦ w z ^ p)) y :=
            (hH.continuousOn hγ_pos).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
          have hc2 : ContinuousAt (fun z ↦ w z ^ q) y :=
            ((hw_cd.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)).rpow_const
              (Or.inl (supersolProfile_pos ha₀ hr₀ ht hy0).ne'))
          exact (hc1.mul hc2).continuousWithinAt
      exact measurable_of_continuousOn_compl_zero hc |>.aestronglyMeasurable
    have hmono := greenPotential_mono hae_meas
      ((ae_ne_zeroE hNpos).mono fun y hy ↦ mul_nonneg (rieszPotentialReal_nonneg_of_ae
        ((ae_ne_zeroE hNpos).mono fun z hz ↦ Real.rpow_nonneg (hsup.nonneg hz) p))
        (Real.rpow_nonneg (hsup.nonneg hy) q))
      ((ae_ne_zeroE hNpos).mono fun y hy ↦ by
        rw [show fw y = -Δ w y + w y from ite_eq_right_iff.mpr fun h ↦ absurd h hy]
        exact hsup.ineq hy) (hfw_int x hx)
    linarith [hw_pt x hx]

end BarrierGreenRepresentation

end Papers.arxiv_1610_09062
