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
public import Papers.arxiv_1610_09062.Existence
public import Papers.arxiv_1610_09062.GreenPotential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Papers.arxiv_1610_09062.GreenKernel
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.MetricSpace.Holder

/-!
# Schauder–Green `C^{2,γ}` Regularity Upgrade and Kernel `L^t` Estimates

This module provides the local Hölder estimate for Riesz potentials of `L¹_loc` functions with
exterior polynomial decay, the general `C^{2,γ}` Schauder–Green regularity upgrade for
`u = 𝔾[I_α[u^p] u^q] + h`, and supporting `MemLp`/`IsRieszIntegrableAt` estimates for
Huyuan Chen and Feng Zhou, *"Isolated singularities of positive solutions for Choquard equations in
sublinear case"*, `arXiv:1610.09062`, in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `rpow_abs_sub_rpow_le_rpow_abs_sub`: global subadditive Hölder bound `|a^q - b^q| ≤ |a - b|^q`
  for `0 < q ≤ 1` and `0 ≤ a, b`.
* `holderOnWith_rieszPotentialReal_of_locallyIntegrable_bdd_and_rpow_le`: local Hölder
  regularity of `I_α[g]` on `ball x₀ r` when `g ∈ L¹_loc(ℝ^N)` is locally bounded near `x₀` and
  satisfies `|g y| ≤ c₀ ‖y‖^{-ᾱ}` for `‖y‖ > 1` with `ᾱ ∈ (α, N)`.
* `contDiffOn_two_of_eqOn_greenPotential_add`: general `C^{2,γ}` regularity upgrade on any open
  set `U` for solutions satisfying `u = 𝔾[I_α[u^p] u^q] + h` with `h ∈ C²(U)`.
* `memLp_greenKernel_of_lt`, `isRieszIntegrableAt_of_ball_bdd_of_decay`, `memLp_of_ae_bound_ball`:
  `L^t` membership of `greenKernel` for `1 ≤ t < N / (N - 2)`, Riesz integrability under local
  boundedness plus integrable or `‖y‖^{-ᾱ}` decay, and `MemLp` on balls for bounded functions.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Eq. (1.9), Proof of Theorem 1.2):
  `holderOnWith_rieszPotentialReal_of_locallyIntegrable_bdd_and_rpow_le`,
  `memLp_greenKernel_of_lt`, `isRieszIntegrableAt_of_ball_bdd_of_decay`.
* Section 3.2 (Proof of Theorem 1.3): `rpow_abs_sub_rpow_le_rpow_abs_sub`,
  `contDiffOn_two_of_eqOn_greenPotential_add`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff ENNReal NNReal

section HolderAndSchauderUpgrade

private lemma dim_propsSU {N : ℕ} (hN : 3 ≤ N) :
    0 < N ∧ (3 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N ∧
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have hNpos : 0 < N := by omega
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨hNpos, hN3, by linarith, by simp,
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])⟩

private lemma ae_ne_zeroSU {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

private lemma isRieszIntegrableAt_of_ball_bdd_of_integrableSU {N : ℕ}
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

private lemma norm_fderiv_norm_sub_rpow_leSU {N : ℕ} (s : ℝ)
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

private lemma norm_sub_rpow_diff_le_ballSU {N : ℕ} {s : ℝ} (hs : s ≤ 0)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : Convex ℝ U)
    {y : EuclideanSpace ℝ (Fin N)} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ z ∈ U, δ ≤ ‖z - y‖) {x₁ x₂ : EuclideanSpace ℝ (Fin N)}
    (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) :
    |‖x₁ - y‖ ^ s - ‖x₂ - y‖ ^ s| ≤ |s| * δ ^ (s - 1) * ‖x₁ - x₂‖ := by
  have h_diff : ∀ z ∈ U, HasFDerivWithinAt (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w - y‖ ^ s)
      ((s * ‖z - y‖ ^ (s - 2)) • innerSL ℝ (z - y)) U z := fun z hz ↦
    (norm_fderiv_norm_sub_rpow_leSU (y := y) (z := z) s
      (sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hδ (hdist z hz))))).1.hasFDerivWithinAt
  have h_bd : ∀ z ∈ U, ‖(s * ‖z - y‖ ^ (s - 2)) • innerSL ℝ (z - y)‖ ≤ |s| * δ ^ (s - 1) :=
    fun z hz ↦ by
      have h1 := (norm_fderiv_norm_sub_rpow_leSU (y := y) (z := z) s
        (sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hδ (hdist z hz))))).2
      have h2 : ‖z - y‖ ^ (s - 1) ≤ δ ^ (s - 1) :=
        Real.rpow_le_rpow_of_nonpos hδ (hdist z hz) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  simpa [Real.norm_eq_abs, norm_sub_rev] using
    hU.norm_image_sub_le_of_norm_hasFDerivWithin_le h_diff h_bd hx₂ hx₁

/-- Global Hölder continuity of `t ↦ t ^ q` (`0 < q ≤ 1`) on `[0, ∞)`:
`|a ^ q - b ^ q| ≤ |a - b| ^ q`. -/
theorem rpow_abs_sub_rpow_le_rpow_abs_sub {q a b : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ q - b ^ q| ≤ |a - b| ^ q := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (a ^ q), abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have hpow : a ^ q ≤ b ^ q := Real.rpow_le_rpow ha hab hq₀.le
  rw [abs_of_nonpos (sub_nonpos.mpr hpow), abs_of_nonpos (sub_nonpos.mpr hab),
    neg_sub, neg_sub, sub_le_iff_le_add']
  have hsub := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hq₀.le hq₁
  simpa [add_sub_cancel] using hsub

private lemma holderOnWith_rieszPotentialReal_tail {N : ℕ} (hN : 3 ≤ N)
    {α αbar c₀ r R₀ : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hαbar₀ : α < αbar)
    (hc₀ : 0 ≤ c₀) (hr : 0 < r) {x₀ : EuclideanSpace ℝ (Fin N)}
    (hR₀ : max (2 * ‖x₀‖ + 4 * r + 2) 2 ≤ R₀)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_far : ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → |g y| ≤ c₀ * ‖y‖ ^ (-αbar)) :
    let γ : ℝ≥0 := ⟨min (1 / 2 : ℝ) (α / 2), by positivity⟩
    let g₂ : EuclideanSpace ℝ (Fin N) → ℝ := (closedBall 0 R₀)ᶜ.indicator g
    (∀ x ∈ ball x₀ r, IsRieszIntegrableAt α g₂ x) ∧
      ∃ H : ℝ≥0, HolderOnWith H γ (rieszPotentialReal α g₂) (ball x₀ r) := by
  obtain ⟨_, _, _, hfin, _⟩ := dim_propsSU hN
  let γ_r : ℝ := min (1 / 2 : ℝ) (α / 2)
  let γ : ℝ≥0 := ⟨γ_r, by positivity⟩
  let g₂ : EuclideanSpace ℝ (Fin N) → ℝ := (closedBall 0 R₀)ᶜ.indicator g
  have hR₀_ge2 : 2 ≤ R₀ := (le_max_right _ _).trans hR₀
  have hR₀_ge1 : 1 < R₀ := lt_of_lt_of_le one_lt_two hR₀_ge2
  have hR₀_x : 2 * ‖x₀‖ + 4 * r + 2 ≤ R₀ := (le_max_left _ _).trans hR₀
  have hg₂_meas : AEStronglyMeasurable g₂ volume :=
    hg_meas.indicator measurableSet_closedBall.compl
  have hint_tail : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖y‖ ^ (α - (N : ℝ) - αbar)) (closedBall 0 R₀)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := R₀)
      (lt_of_lt_of_le zero_lt_two hR₀_ge2), hfin]
    linarith
  have hhalf_ge : ∀ {z y : EuclideanSpace ℝ (Fin N)},
      z ∈ ball x₀ r → y ∈ (closedBall 0 R₀)ᶜ →
        ‖y‖ / 2 ≤ ‖z - y‖ ∧ 1 ≤ ‖y‖ / 2 ∧ 1 < ‖y‖ := by
    intro z y hz hy
    have hy_gt : R₀ < ‖y‖ := by simpa [mem_closedBall_zero_iff, not_le] using hy
    have hz_lt : ‖z - x₀‖ < r := mem_ball_iff_norm.mp hz
    have hz_bd : ‖z‖ ≤ ‖x₀‖ + r := by
      have := norm_add_le (z - x₀) x₀; simp only [sub_add_cancel] at this; linarith
    have hzy : ‖y‖ - ‖z‖ ≤ ‖z - y‖ := by
      have := norm_add_le (y - z) z; simp only [sub_add_cancel, norm_sub_rev] at this; linarith
    refine ⟨by linarith, by linarith, lt_trans hR₀_ge1 hy_gt⟩
  have hint_z : ∀ z ∈ ball x₀ r, IsRieszIntegrableAt α g₂ z := fun z hz ↦ by
    rw [isRieszIntegrableAt_iff]
    have hk_meas : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖z - y‖ ^ (α - (N : ℝ))) volume :=
      (continuous_const.sub continuous_id).norm.measurable.pow_const _ |>.aestronglyMeasurable
    let C_t : ℝ := c₀ * (1 / 2 : ℝ) ^ (α - (N : ℝ))
    have h1 : IntegrableOn (fun y ↦ ‖z - y‖ ^ (α - (N : ℝ)) * g₂ y)
        (closedBall 0 R₀) volume :=
      integrableOn_zero.congr_fun (fun y hy ↦ by simp [g₂, hy]) measurableSet_closedBall
    have h2 : IntegrableOn (fun y ↦ ‖z - y‖ ^ (α - (N : ℝ)) * g₂ y)
        (closedBall 0 R₀)ᶜ volume := by
      refine (hint_tail.const_mul C_t).mono' (hk_meas.restrict.mul hg₂_meas.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with y hy
      obtain ⟨hzy, _, hy1⟩ := hhalf_ge hz hy
      have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        show g₂ y = g y from Set.indicator_of_mem hy g]
      calc ‖z - y‖ ^ (α - (N : ℝ)) * |g y|
          ≤ (‖y‖ / 2) ^ (α - (N : ℝ)) * (c₀ * ‖y‖ ^ (-αbar)) :=
            mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hzy (by linarith))
              (hg_far y hy1) (abs_nonneg _) (by positivity)
        _ = C_t * (‖y‖ ^ (α - (N : ℝ)) * ‖y‖ ^ (-αbar)) := by
            rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hy_pos.le, ← one_div]
            dsimp [C_t]; ring
        _ = C_t * ‖y‖ ^ (α - (N : ℝ) - αbar) := by
            rw [← Real.rpow_add hy_pos, ← sub_eq_add_neg]
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀)]
    exact h1.union h2
  let I_tail : ℝ := ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀)ᶜ,
    ‖y‖ ^ (α - (N : ℝ) - αbar)
  have hI_tail_nn : 0 ≤ I_tail :=
    setIntegral_nonneg measurableSet_closedBall.compl fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  let C_lip : ℝ :=
    |α - (N : ℝ)| * c₀ * (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) * I_tail
  let H_r : ℝ := (2 * r) ^ (1 - γ_r) * C_lip
  have hγ_le_one : γ_r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hH_nn : 0 ≤ H_r := by dsimp [H_r, C_lip]; positivity
  let H_nn : ℝ≥0 := ⟨H_r, hH_nn⟩
  refine ⟨hint_z, H_nn, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) γ.coe_nonneg,
    show (H_nn : ℝ≥0∞) = ENNReal.ofReal (H_nn : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg H_nn)]
  apply ENNReal.ofReal_le_ofReal
  change |rieszPotentialReal α g₂ x₁ - rieszPotentialReal α g₂ x₂| ≤ H_r * ‖x₁ - x₂‖ ^ γ_r
  have hx1_int := (isRieszIntegrableAt_iff α g₂ x₁).mp (hint_z x₁ hx₁)
  have hx2_int := (isRieszIntegrableAt_iff α g₂ x₂).mp (hint_z x₂ hx₂)
  have hdiff_int : Integrable (fun y ↦
      (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g₂ y) volume :=
    (hx1_int.sub hx2_int).congr (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply]; ring)
  have h_eq : rieszPotentialReal α g₂ x₁ - rieszPotentialReal α g₂ x₂ =
      ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀)ᶜ,
        (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g₂ y := by
    rw [rieszPotentialReal_def, rieszPotentialReal_def, ← integral_sub hx1_int hx2_int]
    have h1 : (fun y ↦ ‖x₁ - y‖ ^ (α - (N : ℝ)) * g₂ y - ‖x₂ - y‖ ^ (α - (N : ℝ)) * g₂ y) =
        fun y ↦ (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g₂ y :=
      funext fun y ↦ by ring
    rw [h1, ← setIntegral_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀),
      setIntegral_union disjoint_compl_right measurableSet_closedBall.compl
        hdiff_int.integrableOn hdiff_int.integrableOn]
    have h0 : ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀,
        (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g₂ y = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [g₂, hy]
    rw [h0, zero_add]
  have h_lip : |rieszPotentialReal α g₂ x₁ - rieszPotentialReal α g₂ x₂| ≤ C_lip * ‖x₁ - x₂‖ := by
    rw [h_eq]
    have hae : ∀ᵐ y ∂volume.restrict (closedBall 0 R₀)ᶜ,
        ‖(‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g₂ y‖ ≤
          (|α - (N : ℝ)| * c₀ * (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) * ‖x₁ - x₂‖) *
            ‖y‖ ^ (α - (N : ℝ) - αbar) := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with y hy
      obtain ⟨_, hy_half, hy1⟩ := hhalf_ge hx₁ hy
      have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy1
      have hdist : ∀ z ∈ ball x₀ r, ‖y‖ / 2 ≤ ‖z - y‖ := fun z hz ↦ (hhalf_ge hz hy).1
      have hmvt := norm_sub_rpow_diff_le_ballSU (s := α - (N : ℝ)) (by linarith)
        (convex_ball x₀ r) (by positivity) hdist hx₁ hx₂
      have h_exp : ‖y‖ ^ (α - (N : ℝ) - 1 - αbar) ≤ ‖y‖ ^ (α - (N : ℝ) - αbar) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h_pow_half : (‖y‖ / 2) ^ (α - (N : ℝ) - 1) =
          (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) * ‖y‖ ^ (α - (N : ℝ) - 1) := by
        rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hy_pos.le, ← one_div]
      rw [Real.norm_eq_abs, abs_mul, show g₂ y = g y from Set.indicator_of_mem hy g]
      calc |‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))| * |g y|
          ≤ (|α - (N : ℝ)| * (‖y‖ / 2) ^ (α - (N : ℝ) - 1) * ‖x₁ - x₂‖) *
              (c₀ * ‖y‖ ^ (-αbar)) :=
            mul_le_mul hmvt (hg_far y hy1) (abs_nonneg _) (by positivity)
        _ = (|α - (N : ℝ)| * c₀ * (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) * ‖x₁ - x₂‖) *
              (‖y‖ ^ (α - (N : ℝ) - 1) * ‖y‖ ^ (-αbar)) := by
            rw [h_pow_half]; ring
        _ = (|α - (N : ℝ)| * c₀ * (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) * ‖x₁ - x₂‖) *
              ‖y‖ ^ (α - (N : ℝ) - 1 - αbar) := by
            rw [← Real.rpow_add hy_pos, show α - (N : ℝ) - 1 + -αbar =
              α - (N : ℝ) - 1 - αbar by ring]
        _ ≤ (|α - (N : ℝ)| * c₀ * (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) * ‖x₁ - x₂‖) *
              ‖y‖ ^ (α - (N : ℝ) - αbar) :=
            mul_le_mul_of_nonneg_left h_exp (by positivity)
    calc |∫ y in (closedBall 0 R₀)ᶜ,
            (‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g₂ y|
        ≤ ∫ y in (closedBall 0 R₀)ᶜ,
            ‖(‖x₁ - y‖ ^ (α - (N : ℝ)) - ‖x₂ - y‖ ^ (α - (N : ℝ))) * g₂ y‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ y in (closedBall 0 R₀)ᶜ,
            (|α - (N : ℝ)| * c₀ * (1 / 2 : ℝ) ^ (α - (N : ℝ) - 1) * ‖x₁ - x₂‖) *
              ‖y‖ ^ (α - (N : ℝ) - αbar) :=
          setIntegral_mono_ae_restrict hdiff_int.integrableOn.norm (hint_tail.const_mul _) hae
      _ = C_lip * ‖x₁ - x₂‖ := by
          rw [integral_const_mul]; dsimp [C_lip, I_tail]; ring
  have hdiam : ‖x₁ - x₂‖ ≤ 2 * r := by
    have h1 := mem_ball_iff_norm.mp hx₁; have h2 := mem_ball_iff_norm.mp hx₂
    have htri := norm_add_le (x₁ - x₀) (x₀ - x₂)
    rw [show (x₁ - x₀) + (x₀ - x₂) = x₁ - x₂ by abel, norm_sub_rev x₀ x₂] at htri
    linarith
  have hd_pow : ‖x₁ - x₂‖ ≤ (2 * r) ^ (1 - γ_r) * ‖x₁ - x₂‖ ^ γ_r := by
    rcases eq_or_ne ‖x₁ - x₂‖ 0 with h0 | h0
    · rw [h0]; positivity
    have hd_pos : 0 < ‖x₁ - x₂‖ := (norm_nonneg _).lt_of_ne' h0
    calc ‖x₁ - x₂‖ = ‖x₁ - x₂‖ ^ (1 - γ_r) * ‖x₁ - x₂‖ ^ γ_r := by
          rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ (2 * r) ^ (1 - γ_r) * ‖x₁ - x₂‖ ^ γ_r :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hdiam (by linarith))
            (by positivity)
  calc |rieszPotentialReal α g₂ x₁ - rieszPotentialReal α g₂ x₂|
      ≤ C_lip * ‖x₁ - x₂‖ := h_lip
    _ ≤ C_lip * ((2 * r) ^ (1 - γ_r) * ‖x₁ - x₂‖ ^ γ_r) :=
        mul_le_mul_of_nonneg_left hd_pow (by dsimp [C_lip]; positivity)
    _ = H_r * ‖x₁ - x₂‖ ^ γ_r := by dsimp [H_r]; ring

/-- Local Hölder continuity on `ball x₀ r` of `I_α[g]` when `g ∈ L¹_loc(ℝ^N)` is essentially
bounded by `M` on `ball x₀ (2 * r)` and satisfies `|g y| ≤ c₀ ‖y‖^{-ᾱ}` for `‖y‖ > 1` with
`ᾱ ∈ (α, N)`. -/
theorem holderOnWith_rieszPotentialReal_of_locallyIntegrable_bdd_and_rpow_le {N : ℕ}
    (hN : 3 ≤ N) {α αbar c₀ r M : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hαbar₀ : α < αbar)
    (_hαbarN : αbar < (N : ℝ)) (hc₀ : 0 ≤ c₀) (hr : 0 < r) (hM : 0 ≤ M)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_loc : LocallyIntegrable g volume)
    (x₀ : EuclideanSpace ℝ (Fin N))
    (hg_near : ∀ᵐ y ∂volume.restrict (ball x₀ (2 * r)), |g y| ≤ M)
    (hg_far : ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → |g y| ≤ c₀ * ‖y‖ ^ (-αbar)) :
    let γ : ℝ≥0 := ⟨min (1 / 2 : ℝ) (α / 2), by positivity⟩
    ∃ H : ℝ≥0, HolderOnWith H γ (rieszPotentialReal α g) (ball x₀ r) := by
  let γ : ℝ≥0 := ⟨min (1 / 2 : ℝ) (α / 2), by positivity⟩
  let R₀ : ℝ := max (2 * ‖x₀‖ + 4 * r + 2) 2
  let g₁ : EuclideanSpace ℝ (Fin N) → ℝ := (closedBall 0 R₀).indicator g
  let g₂ : EuclideanSpace ℝ (Fin N) → ℝ := (closedBall 0 R₀)ᶜ.indicator g
  have hg₁_int : Integrable g₁ volume :=
    (hg_loc.integrableOn_isCompact (isCompact_closedBall 0 R₀)).integrable_indicator
      measurableSet_closedBall
  have hg₁_near : ∀ᵐ y ∂volume.restrict (ball x₀ (2 * r)), |g₁ y| ≤ M := by
    filter_upwards [hg_near] with y hy
    by_cases hym : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀
    · simpa [g₁, hym] using hy
    · simpa [g₁, hym] using hM
  obtain ⟨H₁, hH₁⟩ := holderOnWith_rieszPotentialReal_of_integrable_bdd hN hα₀ hαN hr hM hg₁_int
    x₀ hg₁_near
  obtain ⟨hg₂_int, H₂, hH₂⟩ := holderOnWith_rieszPotentialReal_tail hN hα₀ hαN hαbar₀ hc₀ hr
    (le_rfl : R₀ ≤ R₀) hg_loc.aestronglyMeasurable hg_far
  have hg₁_int_x : ∀ x ∈ ball x₀ r, IsRieszIntegrableAt α g₁ x := fun x hx ↦
    isRieszIntegrableAt_of_ball_bdd_of_integrableSU hα₀ hαN hr hg₁_int x
      (ae_restrict_of_ae_restrict_of_subset (fun y hy ↦ by
        rw [mem_ball] at hy hx ⊢; linarith [dist_triangle y x x₀]) hg₁_near)
  have hg_eq : g = g₁ + g₂ := funext fun y ↦ by
    by_cases hy : y ∈ closedBall 0 R₀ <;> simp [g₁, g₂, hy]
  refine ⟨H₁ + H₂, fun x hx y hy ↦ ?_⟩
  have h12 := (hH₁.add hH₂) x hx y hy
  rw [Pi.add_apply, Pi.add_apply] at h12
  change edist (rieszPotentialReal α g x) (rieszPotentialReal α g y) ≤ _
  rwa [hg_eq, rieszPotentialReal_add (hg₁_int_x x hx) (hg₂_int x hx),
    rieszPotentialReal_add (hg₁_int_x y hy) (hg₂_int y hy)]

private lemma holderOnWith_downcast {N : ℕ} {H : ℝ≥0} {γ₁ γ₂ : ℝ≥0} (hγ : γ₂ ≤ γ₁)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hf : HolderOnWith H γ₁ f (ball x₀ r)) :
    HolderOnWith ⟨(H : ℝ) * (2 * r) ^ ((γ₁ : ℝ) - (γ₂ : ℝ)), by positivity⟩ γ₂ f (ball x₀ r) := by
  let H' : ℝ≥0 := ⟨(H : ℝ) * (2 * r) ^ ((γ₁ : ℝ) - (γ₂ : ℝ)), by positivity⟩
  change HolderOnWith H' γ₂ f (ball x₀ r)
  intro x hx y hy
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) γ₂.coe_nonneg,
    show (H' : ℝ≥0∞) = ENNReal.ofReal (H' : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg H')]
  apply ENNReal.ofReal_le_ofReal
  change |f x - f y| ≤ (H' : ℝ) * ‖x - y‖ ^ (γ₂ : ℝ)
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, abs_zero]
    exact mul_nonneg (NNReal.coe_nonneg H') (Real.rpow_nonneg (norm_nonneg _) _)
  have hd_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hdiam : ‖x - y‖ ≤ 2 * r := by
    have h1 := mem_ball_iff_norm.mp hx; have h2 := mem_ball_iff_norm.mp hy
    have htri := norm_add_le (x - x₀) (x₀ - y)
    rw [show (x - x₀) + (x₀ - y) = x - y by abel, norm_sub_rev x₀ y] at htri
    linarith
  have h1 : |f x - f y| ≤ (H : ℝ) * ‖x - y‖ ^ (γ₁ : ℝ) := by
    simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le hx hy
  have hpow : ‖x - y‖ ^ (γ₁ : ℝ) ≤ (2 * r) ^ ((γ₁ : ℝ) - (γ₂ : ℝ)) * ‖x - y‖ ^ (γ₂ : ℝ) := by
    calc ‖x - y‖ ^ (γ₁ : ℝ) = ‖x - y‖ ^ ((γ₁ : ℝ) - (γ₂ : ℝ)) * ‖x - y‖ ^ (γ₂ : ℝ) := by
          rw [← Real.rpow_add hd_pos, sub_add_cancel]
      _ ≤ (2 * r) ^ ((γ₁ : ℝ) - (γ₂ : ℝ)) * ‖x - y‖ ^ (γ₂ : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hd_pos.le hdiam (sub_nonneg.mpr hγ)) (by positivity)
  calc |f x - f y| ≤ (H : ℝ) * ((2 * r) ^ ((γ₁ : ℝ) - (γ₂ : ℝ)) * ‖x - y‖ ^ (γ₂ : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_left hpow H.coe_nonneg)
    _ = (H' : ℝ) * ‖x - y‖ ^ (γ₂ : ℝ) := by rw [← mul_assoc]; rfl

private lemma nonneg_on_open_of_ae_nonneg {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : ContinuousOn u U)
    (hu_nn : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ u y) :
    ∀ x ∈ U, 0 ≤ u x := fun x hx ↦ by
  by_contra hlt; push Not at hlt
  have h_open : IsOpen (U ∩ {y | u y < 0}) :=
    hu_cont.isOpen_inter_preimage hU (isOpen_Iio (a := (0 : ℝ)))
  have hx_mem : x ∈ U ∩ {y | u y < 0} := ⟨hx, hlt⟩
  have h_pos : 0 < volume (U ∩ {y | u y < 0}) := h_open.measure_pos volume ⟨x, hx_mem⟩
  have h_null : volume {y : EuclideanSpace ℝ (Fin N) | ¬ 0 ≤ u y} = 0 := ae_iff.mp hu_nn
  have h_sub : U ∩ {y | u y < 0} ⊆ {y : EuclideanSpace ℝ (Fin N) | ¬ 0 ≤ u y} :=
    fun y hy ↦ not_le.mpr hy.2
  exact h_pos.ne' (measure_mono_null h_sub h_null)

/-- General `C^{2,γ}` Schauder–Green upgrade on an open set `U`: if `u = 𝔾[I_α[u^p] u^q] + h` on
`U` with `h ∈ C²(U)` and `u` locally bounded on `U`, and `u^p` is either integrable or locally
integrable with exterior polynomial decay `‖x‖^{-ᾱ}` (`ᾱ ∈ (α, N)`), while
`I_α[u^p] u^q ∈ L¹_loc(ℝ^N) ∩ L^∞(‖x‖ > R)`, then `u ∈ C²(U)` and solves
`-Δ u + u = I_α[u^p] u^q + (-Δ h + h)` pointwise on `U`. -/
theorem contDiffOn_two_of_eqOn_greenPotential_add {N : ℕ} (hN : 3 ≤ N)
    {α p q : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u h : EuclideanSpace ℝ (Fin N) → ℝ} (hh_cd : ContDiffOn ℝ 2 h U)
    (hu_nn : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 → 0 ≤ u y)
    (hup_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 ≤ c₀ ∧
          ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → u y ^ p ≤ c₀ * ‖y‖ ^ (-αbar)))
    (hu_bdd_U : ∀ x₀ ∈ U, ∃ r > 0, ∃ C : ℝ, ball x₀ r ⊆ U ∧
      ∀ᵐ y ∂volume.restrict (ball x₀ r), |u y| ≤ C)
    (hf_loc : LocallyIntegrable
      (fun y : EuclideanSpace ℝ (Fin N) ↦
        rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) volume)
    (hf_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ →
      |rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q| ≤ M)
    (hu_eq : ∀ x ∈ U, u x =
      greenPotential (fun y : EuclideanSpace ℝ (Fin N) ↦
        rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) x + h x) :
    ContDiffOn ℝ 2 u U ∧
      ∀ x ∈ U, -Δ u x + u x =
        rieszPotentialReal α (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) x * u x ^ q +
          (-Δ h x + h x) := by
  obtain ⟨hNpos, _, _, _, _⟩ := dim_propsSU hN
  have hu_nn_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ u y :=
    (ae_ne_zeroSU hNpos).mono fun y hy ↦ hu_nn y hy
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
  let γ₁ : ℝ≥0 := ⟨min (1 / 2 : ℝ) (α / 2), by positivity⟩
  have hγ₁_pos : (0 : ℝ≥0) < γ₁ := Subtype.mk_lt_mk.mpr (lt_min (by norm_num) (half_pos hα₀))
  have hI_holder_of_bdd : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r C : ℝ}, 0 < r → 0 ≤ C →
      (∀ᵐ y ∂volume.restrict (ball x₀ (2 * r)), |u y| ≤ C) →
      ∃ H : ℝ≥0, HolderOnWith H γ₁ (rieszPotentialReal α (fun z ↦ u z ^ p)) (ball x₀ r) := by
    intro x₀ r C hr hC hbd
    have hup_bd : ∀ᵐ y ∂volume.restrict (ball x₀ (2 * r)), |u y ^ p| ≤ C ^ p := by
      filter_upwards [hbd, ae_restrict_of_ae hu_nn_ae] with y hy hy0
      rw [abs_of_nonneg (Real.rpow_nonneg hy0 p)]
      exact Real.rpow_le_rpow hy0 ((le_abs_self _).trans hy) hp₀.le
    rcases hup_decay with hup_int | ⟨hup_loc, αbar, c₀, hαbar₀, hαbarN, hc₀, hup_far⟩
    · exact holderOnWith_rieszPotentialReal_of_integrable_bdd hN hα₀ hαN hr (by positivity)
        hup_int x₀ hup_bd
    · refine holderOnWith_rieszPotentialReal_of_locallyIntegrable_bdd_and_rpow_le hN hα₀ hαN
        hαbar₀ hαbarN hc₀ hr (by positivity) hup_loc x₀ hup_bd fun y hy1 ↦ ?_
      have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      rw [abs_of_nonneg (Real.rpow_nonneg (hu_nn y hy0) p)]
      exact hup_far y hy1
  have hf_bdd_U : ∀ x₀ ∈ U, ∃ r > 0, ∃ C : ℝ, ball x₀ r ⊆ U ∧
      ∀ᵐ y ∂volume.restrict (ball x₀ r), |f y| ≤ C := fun x₀ hx₀ ↦ by
    obtain ⟨r₀, hr₀, C₀, hsub₀, hbd₀⟩ := hu_bdd_U x₀ hx₀
    let r : ℝ := r₀ / 4
    have hr : 0 < r := by positivity
    let C : ℝ := max C₀ 0
    have hC : 0 ≤ C := le_max_right _ _
    have h2r_sub : ball x₀ (2 * r) ⊆ ball x₀ r₀ := ball_subset_ball (by dsimp [r]; linarith)
    have h2r_bd : ∀ᵐ y ∂volume.restrict (ball x₀ (2 * r)), |u y| ≤ C :=
      ae_restrict_of_ae_restrict_of_subset h2r_sub (hbd₀.mono fun _ hy ↦ hy.trans (le_max_left _ _))
    obtain ⟨H₁, hH₁⟩ := hI_holder_of_bdd x₀ hr hC h2r_bd
    have hI_cont : ContinuousOn (rieszPotentialReal α (fun z ↦ u z ^ p)) (ball x₀ r) :=
      hH₁.continuousOn hγ₁_pos
    obtain ⟨CI, hCI⟩ := (isCompact_closedBall x₀ (r / 2)).exists_bound_of_continuousOn
      (hI_cont.mono (closedBall_subset_ball (half_lt_self hr)))
    have hCI_nn : 0 ≤ CI := (norm_nonneg _).trans (hCI x₀ (mem_closedBall_self (by positivity)))
    refine ⟨r / 2, by positivity, CI * C ^ q,
      (ball_subset_ball (by dsimp [r]; linarith)).trans hsub₀, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by dsimp [r]; linarith)) hbd₀,
      ae_restrict_of_ae hu_nn_ae] with y hy hy_u hy0
    have hI_y : |rieszPotentialReal α (fun z ↦ u z ^ p) y| ≤ CI := by
      simpa [Real.norm_eq_abs] using hCI y (ball_subset_closedBall hy)
    have hu_y : |u y ^ q| ≤ C ^ q := by
      rw [abs_of_nonneg (Real.rpow_nonneg hy0 q)]
      exact Real.rpow_le_rpow hy0 ((le_abs_self _).trans (hy_u.trans (le_max_left _ _))) hq₀.le
    rw [abs_mul]
    exact mul_le_mul hI_y hu_y (abs_nonneg _) hCI_nn
  have hgp_cd1 : ContDiffOn ℝ 1 (greenPotential f) U :=
    contDiffOn_one_greenPotential_of_locallyBdd hN hU hf_loc hf_far hf_bdd_U
  have hu_cd1 : ContDiffOn ℝ 1 u U :=
    (hgp_cd1.add (hh_cd.of_le (WithTop.coe_le_coe.mpr (by decide)))).congr fun x hx ↦
      hu_eq x hx
  have hu_nn_U : ∀ x ∈ U, 0 ≤ u x :=
    nonneg_on_open_of_ae_nonneg hU hu_cd1.continuousOn hu_nn_ae
  let γq : ℝ≥0 := ⟨q, hq₀.le⟩
  let γ : ℝ≥0 := ⟨min (min (1 / 2 : ℝ) (α / 2)) q, by positivity⟩
  have hγ₀ : (0 : ℝ≥0) < γ :=
    Subtype.mk_lt_mk.mpr (lt_min (lt_min (by norm_num) (half_pos hα₀)) hq₀)
  have hγ₁_top : γ < 1 :=
    Subtype.mk_lt_mk.mpr ((min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num)))
  have hγ_le_γ₁ : γ ≤ γ₁ := Subtype.mk_le_mk.mpr (min_le_left _ _)
  have hγ_le_q : γ ≤ γq := Subtype.mk_le_mk.mpr (min_le_right _ _)
  have hf_hol : ∀ x₀ ∈ U, ∃ r > 0, ∃ H : ℝ≥0, ball x₀ r ⊆ U ∧ HolderOnWith H γ f (ball x₀ r) := by
    intro x₀ hx₀
    obtain ⟨r₀, hr₀, hsub₀⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    let r : ℝ := r₀ / 4
    have hr : 0 < r := by positivity
    have h2r_cb : closedBall x₀ (2 * r) ⊆ U :=
      (closedBall_subset_ball (by dsimp [r]; linarith)).trans hsub₀
    have hr_sub : ball x₀ r ⊆ U := ball_subset_closedBall.trans ((closedBall_subset_closedBall
      (by linarith)).trans h2r_cb)
    obtain ⟨Cu, hCu⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn
      (hu_cd1.continuousOn.mono h2r_cb)
    have hCu_nn : 0 ≤ Cu := (norm_nonneg _).trans (hCu x₀ (mem_closedBall_self (by positivity)))
    have h2r_ae : ∀ᵐ y ∂volume.restrict (ball x₀ (2 * r)), |u y| ≤ Cu :=
      ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ by
        simpa [Real.norm_eq_abs] using hCu y (ball_subset_closedBall hy)
    obtain ⟨HI₁, hHI₁⟩ := hI_holder_of_bdd x₀ hr hCu_nn h2r_ae
    have hI_cont : ContinuousOn (rieszPotentialReal α (fun z ↦ u z ^ p)) (ball x₀ r) :=
      hHI₁.continuousOn hγ₁_pos
    have hHI := holderOnWith_downcast hγ_le_γ₁ hr hHI₁
    obtain ⟨CI, hCI⟩ := (isCompact_closedBall x₀ (r / 2)).exists_bound_of_continuousOn
      (hI_cont.mono (closedBall_subset_ball (half_lt_self hr)))
    have hCI_nn : 0 ≤ CI := (norm_nonneg _).trans (hCI x₀ (mem_closedBall_self (by positivity)))
    obtain ⟨L, hL⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
      ((hu_cd1.continuousOn_fderiv_of_isOpen hU le_rfl).mono
        ((closedBall_subset_closedBall (by linarith)).trans h2r_cb))
    have hL_nn : 0 ≤ max L 0 := le_max_right _ _
    have hu_lip : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, |u x - u y| ≤ max L 0 * ‖x - y‖ := by
      intro x hx y hy
      have hd_in : ∀ z ∈ ball x₀ r, HasFDerivWithinAt u (fderiv ℝ u z) (ball x₀ r) z := fun z hz ↦
        (hu_cd1.differentiableOn one_ne_zero z (hr_sub hz)).differentiableAt
          (hU.mem_nhds (hr_sub hz)) |>.hasFDerivAt.hasFDerivWithinAt
      have hbd : ∀ z ∈ ball x₀ r, ‖fderiv ℝ u z‖ ≤ max L 0 := fun z hz ↦
        (hL z (ball_subset_closedBall hz)).trans (le_max_left _ _)
      simpa [Real.norm_eq_abs] using
        (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le hd_in hbd hy hx
    let Hq : ℝ≥0 := ⟨(max L 0) ^ q, by positivity⟩
    have huq_hol₁ : HolderOnWith Hq γq (fun y ↦ u y ^ q) (ball x₀ r) := by
      intro x hx y hy
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) γq.coe_nonneg,
        show (Hq : ℝ≥0∞) = ENNReal.ofReal (Hq : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg Hq)]
      apply ENNReal.ofReal_le_ofReal
      change |u x ^ q - u y ^ q| ≤ (Hq : ℝ) * ‖x - y‖ ^ q
      calc |u x ^ q - u y ^ q| ≤ |u x - u y| ^ q :=
            rpow_abs_sub_rpow_le_rpow_abs_sub hq₀ hq₁.le (hu_nn_U x (hr_sub hx))
              (hu_nn_U y (hr_sub hy))
        _ ≤ (max L 0 * ‖x - y‖) ^ q :=
            Real.rpow_le_rpow (abs_nonneg _) (hu_lip x hx y hy) hq₀.le
        _ = (Hq : ℝ) * ‖x - y‖ ^ q := by
            rw [Real.mul_rpow hL_nn (norm_nonneg _)]; rfl
    have huq_hol := holderOnWith_downcast hγ_le_q hr huq_hol₁
    let r₂ : ℝ := r / 2
    have hr₂ : 0 < r₂ := by positivity
    have hsub₂ : ball x₀ r₂ ⊆ ball x₀ r := ball_subset_ball (by dsimp [r₂]; linarith)
    have hI_bd : ∀ y ∈ ball x₀ r₂, |rieszPotentialReal α (fun z ↦ u z ^ p) y| ≤ CI := fun y hy ↦ by
      simpa [Real.norm_eq_abs] using hCI y (ball_subset_closedBall hy)
    have huq_bd : ∀ y ∈ ball x₀ r₂, |u y ^ q| ≤ Cu ^ q := fun y hy ↦ by
      have hy_u : y ∈ U := hr_sub (hsub₂ hy)
      rw [abs_of_nonneg (Real.rpow_nonneg (hu_nn_U y hy_u) q)]
      have h1 : |u y| ≤ Cu := by
        simpa [Real.norm_eq_abs] using
          hCu y (closedBall_subset_closedBall (by dsimp [r₂]; linarith) (ball_subset_closedBall hy))
      exact Real.rpow_le_rpow (hu_nn_U y hy_u) ((le_abs_self _).trans h1) hq₀.le
    refine ⟨r₂, hr₂, _, hsub₂.trans hr_sub, holderOnWith_mul_of_bdd hCI_nn (by positivity) hI_bd
      huq_bd (hHI.mono hsub₂) (huq_hol.mono hsub₂)⟩
  obtain ⟨hgp_cd2, hgp_pde⟩ :=
    contDiffOn_two_greenPotential_of_locallyHolder hN hγ₀ hγ₁_top hU hf_loc hf_far hf_hol
  refine ⟨(hgp_cd2.add hh_cd).congr fun x hx ↦ hu_eq x hx, fun x hx ↦ ?_⟩
  have hev : u =ᶠ[𝓝 x] fun z ↦ greenPotential f z + h z :=
    Filter.mem_of_superset (hU.mem_nhds hx) hu_eq
  have h1 := (laplacian_congr_nhds hev).eq_of_nhds
  have h2 : Δ (fun z ↦ greenPotential f z + h z) x = Δ (greenPotential f) x + Δ h x :=
    ((hgp_cd2 x hx).contDiffAt (hU.mem_nhds hx)).laplacian_add
      ((hh_cd x hx).contDiffAt (hU.mem_nhds hx))
  have hadd_f : -Δ u x + u x = (-Δ (greenPotential f) x + greenPotential f x) + (-Δ h x + h x) := by
    rw [h1, h2, hu_eq x hx]; ring
  rw [hadd_f, hgp_pde x hx]

end HolderAndSchauderUpgrade

section LpAndRieszIntegrabilityHelpers

/-- `greenKernel` belongs to `L^t(ℝ^N)` for every `1 ≤ t < N / (N - 2)`. -/
theorem memLp_greenKernel_of_lt {N : ℕ} (hN : 3 ≤ N) {t : ℝ} (ht1 : 1 ≤ t)
    (ht_crit : t < (N : ℝ) / ((N : ℝ) - 2)) :
    MemLp (greenKernel (N := N)) (ENNReal.ofReal t) volume := by
  obtain ⟨hNpos, hN3, hN0, hfin, _⟩ := dim_propsSU hN
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hN2 : 0 < (N : ℝ) - 2 := by linarith
  have hmeas : AEStronglyMeasurable (greenKernel (N := N)) volume :=
    measurable_greenKernel.aestronglyMeasurable
  have hint_rpow : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖greenKernel x‖ ^ t) volume := by
    have hm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖greenKernel x‖ ^ t) volume :=
      (measurable_greenKernel.norm.pow_const t).aestronglyMeasurable
    have h1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖greenKernel x‖ ^ t)
        (ball 0 1) volume := by
      have hs : -(N : ℝ) < (2 - (N : ℝ)) * t := by
        have hlt := (mul_lt_mul_of_pos_left ht_crit hN2).trans_eq (mul_div_cancel₀ _ hN2.ne')
        linarith
      have hkb := TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin N)) (mu := volume)
        (s := (2 - (N : ℝ)) * t) (by rw [hfin]; exact hs) (R := 1)
      refine (hkb.const_mul (newtonianConst N ^ t)).mono' hm.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (ae_ne_zeroSU hNpos)] with x hx hx0
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hkle : greenKernel x ≤ newtonianConst N * ‖x‖ ^ (2 - (N : ℝ)) := by
        simpa [newtonianKernel_eq_newtonianConst_mul] using greenKernel_le_newtonianKernel hN x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (greenKernel_nonneg x)]
      calc greenKernel x ^ t
          ≤ (newtonianConst N * ‖x‖ ^ (2 - (N : ℝ))) ^ t :=
            Real.rpow_le_rpow (greenKernel_nonneg x) hkle ht0.le
        _ = newtonianConst N ^ t * ‖x‖ ^ ((2 - (N : ℝ)) * t) := by
            rw [Real.mul_rpow (newtonianConst_pos hN).le (Real.rpow_nonneg hpos.le _),
              ← Real.rpow_mul hpos.le]
    have h2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖greenKernel x‖ ^ t)
        (ball 0 1)ᶜ volume := by
      refine (integrable_greenKernel.integrableOn.const_mul
        (newtonianConst N ^ (t - 1))).mono' hm.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      have hx1 : 1 ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx
      have hkle : greenKernel x ≤ newtonianConst N := by
        refine (greenKernel_le_newtonianKernel hN x).trans ?_
        rw [newtonianKernel_eq_newtonianConst_mul]
        exact mul_le_of_le_one_right (newtonianConst_pos hN).le
          (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (greenKernel_nonneg x)]
      calc greenKernel x ^ t = greenKernel x ^ (t - 1) * greenKernel x := by
            rcases eq_or_lt_of_le (greenKernel_nonneg x) with h0 | hpos
            · simp [← h0, ht0.ne']
            · conv_rhs => rhs; rw [← Real.rpow_one (greenKernel x)]
              rw [← Real.rpow_add hpos, sub_add_cancel]
        _ ≤ newtonianConst N ^ (t - 1) * greenKernel x :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (greenKernel_nonneg x) hkle
              (sub_nonneg.mpr ht1)) (greenKernel_nonneg x)
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin N)) 1)]
    exact h1.union h2
  have hp0 : ENNReal.ofReal t ≠ 0 := by simpa using ht0
  have hp_top : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas, ENNReal.toReal_ofReal ht0.le]
  have hlin : ∫⁻ x : EuclideanSpace ℝ (Fin N), ‖greenKernel x‖ₑ ^ t < ⊤ := by
    have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖greenKernel x‖ₑ ^ t) =
        fun x ↦ ENNReal.ofReal (‖greenKernel x‖ ^ t) := funext fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ht0.le]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_rpow
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr ht0.le) hlin.ne

/-- Riesz integrability at `x` for any function locally bounded on `ball x r` that is either
globally `L¹(ℝ^N)` or locally integrable with exterior bound `|g y| ≤ c₀ ‖y‖^{-ᾱ}` (`ᾱ ∈ (α, N)`).
-/
theorem isRieszIntegrableAt_of_ball_bdd_of_decay {N : ℕ} (hN : 3 ≤ N)
    {α r M : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_decay : Integrable g volume ∨
      (LocallyIntegrable g volume ∧ ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 ≤ c₀ ∧
        ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → |g y| ≤ c₀ * ‖y‖ ^ (-αbar)))
    (x : EuclideanSpace ℝ (Fin N))
    (hg_near : ∀ᵐ y ∂volume.restrict (ball x r), |g y| ≤ M) :
    IsRieszIntegrableAt α g x := by
  obtain ⟨_, _, _, hfin, _⟩ := dim_propsSU hN
  rcases hg_decay with hg_int | ⟨hg_loc, αbar, c₀, hαbar₀, hαbarN, hc₀, hg_far⟩
  · exact isRieszIntegrableAt_of_ball_bdd_of_integrableSU hα₀ hαN hr hg_int x hg_near
  · rw [isRieszIntegrableAt_iff]
    have hk_meas : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (α - (N : ℝ))) volume :=
      (continuous_const.sub continuous_id).norm.measurable.pow_const _ |>.aestronglyMeasurable
    have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖x - y‖ ^ (α - (N : ℝ)) * g y) (ball x r) volume := by
      have hint_k := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume)
        (s := α - (N : ℝ)) (by rw [hfin]; linarith) x (R := r)
      refine (hint_k.mul_const M).mono'
        (hk_meas.restrict.mul hg_loc.aestronglyMeasurable.restrict) ?_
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
      let C_t : ℝ := c₀ * (1 / 2 : ℝ) ^ (α - (N : ℝ))
      have hint_t : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
          ‖y‖ ^ (α - (N : ℝ) - αbar)) (closedBall 0 R₀)ᶜ volume := by
        rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := R₀)
          (lt_of_lt_of_le zero_lt_two (le_max_right _ _)), hfin]; linarith
      refine ((hint_t.mono_set
          (fun _ (hy : _ ∈ (ball x r)ᶜ \ closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀) ↦
            hy.2)).const_mul C_t).mono'
        (hk_meas.restrict.mul hg_loc.aestronglyMeasurable.restrict) ?_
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
        _ = C_t * (‖y‖ ^ (α - (N : ℝ)) * ‖y‖ ^ (-αbar)) := by
            rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) (by positivity),
              ← one_div]
            dsimp [C_t]; ring
        _ = C_t * ‖y‖ ^ (α - (N : ℝ) - αbar) := by
            rw [← Real.rpow_add (by linarith), ← sub_eq_add_neg]
    have hun2 : ((ball x r)ᶜ ∩ closedBall 0 R₀) ∪ ((ball x r)ᶜ \ closedBall 0 R₀) = (ball x r)ᶜ :=
      Set.inter_union_sdiff _ _
    rw [← integrableOn_univ, ← union_compl_self (ball x r), ← hun2]
    exact h1.union (h2a.union h2b)

/-- Essentially bounded measurable functions on `ball 0 r` lie in `L^p(ball 0 r)` for `p > 0`. -/
theorem memLp_of_ae_bound_ball {N : ℕ} {r M p : ℝ} (_hp₀ : 0 < p)
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) r)))
    (hg_bd : ∀ᵐ y ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) r), |g y| ≤ M) :
    MemLp g (ENNReal.ofReal p) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) r)) := by
  have hle := MeasureTheory.eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) hg_meas
    (by simpa [Real.norm_eq_abs] using hg_bd)
  have hfin : (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) r)) Set.univ ^
      (ENNReal.ofReal p).toReal⁻¹ * ENNReal.ofReal M < ⊤ := by
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_)
      ENNReal.ofReal_lt_top
    simpa [Measure.restrict_apply_univ] using measure_ball_lt_top.ne
  exact hle.trans_lt hfin

end LpAndRieszIntegrabilityHelpers

end Papers.arxiv_1610_09062
