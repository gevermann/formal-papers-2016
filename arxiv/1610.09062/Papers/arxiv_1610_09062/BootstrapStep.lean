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
public import Papers.arxiv_1610_09062.SchauderUpgrade
import Mathlib.Analysis.Convolution
import Mathlib.Basic.ENNReal.Holder
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_1610_09062.GreenKernel
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Subcritical Moser–HLS–Young Bootstrap Iteration Step

This module provides the initial `L^{m₀}(B_2)` membership and one-step HLS/Young/Hölder bootstrap
advance on `ball 0 2` needed for the removable-singularity (`k = 0`) regularity theorem in Huyuan
Chen and Feng Zhou, *"Isolated singularities of positive solutions for Choquard equations in
sublinear case"*, `arXiv:1610.09062`, in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `exists_rieszPotentialReal_compl_ball4_bdd`: uniform bound on `B_2` for the far-field Riesz
  potential `I_α[1_{B_4^c} u₊^p]` under `L¹` or `‖y‖^{-ᾱ}` (`ᾱ ∈ (α, N)`) decay.
* `memLp_uPos_ball2_init`: initial `L^{m₀}(B_2)` integrability of `u₊` for `1 ≤ m₀ < N / (N - 2)`
  from `u =ᵐ 𝔾[f]` with `f ∈ L¹_loc(ℝ^N) ∩ L^∞(B_2^c)`.
* `bootstrap_step`: one-step advance either achieving `L^∞(B_2)` or reducing `1 / m` by `δ₀ > 0`
  via Hardy–Littlewood–Sobolev, Hölder, and Young's convolution inequality with `greenKernel`.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Eq. (1.9), Proof of Theorem 1.2):
  `exists_rieszPotentialReal_compl_ball4_bdd`, `memLp_uPos_ball2_init`, `bootstrap_step`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti TopologicalSpace Topology
open scoped ContDiff Convolution ENNReal NNReal

section BootstrapIteration

private lemma dim_propsBS {N : ℕ} (hN : 3 ≤ N) :
    0 < N ∧ (3 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N ∧
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have hNpos : 0 < N := by omega
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨hNpos, hN3, by linarith, by simp,
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])⟩

private lemma ae_ne_zeroBS {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

/-- Uniform bound on `ball 0 2` for the far-field Riesz potential `I_α[1_{B_4^c} u₊^p]` under
either `u^p ∈ L¹(ℝ^N)` or `u^p ∈ L¹_loc(ℝ^N)` with exterior bound `u(y)^p ≤ c₀ ‖y‖^{-ᾱ}`
(`ᾱ ∈ (α, N)`). -/
theorem exists_rieszPotentialReal_compl_ball4_bdd {N : ℕ} (hN : 3 ≤ N)
    {α p : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (_hp₀ : 0 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_nn : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 → 0 ≤ u y)
    (hup_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 ≤ c₀ ∧
          ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → u y ^ p ≤ c₀ * ‖y‖ ^ (-αbar))) :
    let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
    let g_far : EuclideanSpace ℝ (Fin N) → ℝ :=
      (ball (0 : EuclideanSpace ℝ (Fin N)) 4)ᶜ.indicator (fun y ↦ uPos y ^ p)
    ∃ C_far ≥ 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2,
      IsRieszIntegrableAt α g_far x ∧ rieszPotentialReal α g_far x ≤ C_far := by
  obtain ⟨hNpos, _, _, hfin, _⟩ := dim_propsBS hN
  let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
  let g_far : EuclideanSpace ℝ (Fin N) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin N)) 4)ᶜ.indicator (fun y ↦ uPos y ^ p)
  have huPos_ae : uPos =ᵐ[volume] u := (ae_ne_zeroBS hNpos).mono fun y hy ↦ max_eq_left (hu_nn y hy)
  have huPosp_ae : (fun y ↦ uPos y ^ p) =ᵐ[volume] (fun y ↦ u y ^ p) :=
    huPos_ae.mono fun y hy ↦ by dsimp only; rw [hy]
  have huPosp_nn : ∀ y, 0 ≤ uPos y ^ p := fun y ↦ Real.rpow_nonneg (le_max_right _ _) p
  rcases hup_decay with hup_int | ⟨hup_loc, αbar, c₀, hαbar₀, hαbarN, hc₀, hup_far⟩
  · have hg_int : Integrable g_far volume :=
      (hup_int.congr huPosp_ae.symm).indicator measurableSet_ball.compl
    let C_far : ℝ := (2 : ℝ) ^ (α - (N : ℝ)) * ∫ y, |u y ^ p|
    refine ⟨C_far, by positivity, fun x hx ↦ ?_⟩
    have hx_int : IsRieszIntegrableAt α g_far x :=
      isRieszIntegrableAt_of_ball_bdd_of_decay hN (M := 0) hα₀ hαN one_pos (Or.inl hg_int) x
        (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ by
          have hy4 : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4 := mem_ball_zero_iff.mpr (by
            have h1 := mem_ball_zero_iff.mp hx; have h2 := mem_ball_iff_norm.mp hy
            have := norm_add_le (y - x) x; simp only [sub_add_cancel] at this; linarith)
          simp [g_far, hy4])
    refine ⟨hx_int, ?_⟩
    have hpt : ∀ y, ‖x - y‖ ^ (α - (N : ℝ)) * g_far y ≤
        (2 : ℝ) ^ (α - (N : ℝ)) * |uPos y ^ p| := fun y ↦ by
      by_cases hy4 : y ∈ (ball (0 : EuclideanSpace ℝ (Fin N)) 4)ᶜ
      · have hy_ge : 4 ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hy4
        have hx_lt : ‖x‖ < 2 := mem_ball_zero_iff.mp hx
        have hxy : 2 ≤ ‖x - y‖ := by
          have := norm_add_le (y - x) x; simp only [sub_add_cancel, norm_sub_rev] at this; linarith
        rw [show g_far y = uPos y ^ p from Set.indicator_of_mem hy4 _,
          abs_of_nonneg (huPosp_nn y)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos zero_lt_two hxy (by linarith)) (huPosp_nn y)
      · simp only [g_far, Set.indicator_of_notMem hy4, mul_zero]; positivity
    rw [rieszPotentialReal_def]
    calc ∫ y, ‖x - y‖ ^ (α - (N : ℝ)) * g_far y
        ≤ ∫ y, (2 : ℝ) ^ (α - (N : ℝ)) * |uPos y ^ p| :=
          integral_mono ((isRieszIntegrableAt_iff α g_far x).mp hx_int)
            ((hup_int.congr huPosp_ae.symm).abs.const_mul _) hpt
      _ = C_far := by
          rw [integral_const_mul]
          congr 1
          exact integral_congr_ae (huPosp_ae.mono fun y hy ↦ by simp [hy])
  · have hg_meas : AEStronglyMeasurable g_far volume :=
      (hup_loc.aestronglyMeasurable.congr huPosp_ae.symm).indicator measurableSet_ball.compl
    have hint_tail : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖y‖ ^ (α - (N : ℝ) - αbar)) (ball 0 4)ᶜ volume := by
      have hsub : (ball (0 : EuclideanSpace ℝ (Fin N)) 4)ᶜ ⊆ (closedBall 0 2)ᶜ :=
        compl_subset_compl.mpr (closedBall_subset_ball (by norm_num))
      exact ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := EuclideanSpace ℝ (Fin N))
        (mu := volume) (R := 2) zero_lt_two).mpr (by rw [hfin]; linarith)).mono_set hsub
    let C_t : ℝ := c₀ * (1 / 2 : ℝ) ^ (α - (N : ℝ))
    let C_far : ℝ := C_t * ∫ y in (ball (0 : EuclideanSpace ℝ (Fin N)) 4)ᶜ,
      ‖y‖ ^ (α - (N : ℝ) - αbar)
    refine ⟨C_far, by
      dsimp [C_far, C_t]
      exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball.compl
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _), fun x hx ↦ ?_⟩
    have hpt : ∀ y ∈ (ball (0 : EuclideanSpace ℝ (Fin N)) 4)ᶜ,
        ‖x - y‖ ^ (α - (N : ℝ)) * g_far y ≤ C_t * ‖y‖ ^ (α - (N : ℝ) - αbar) := fun y hy ↦ by
      have hy_ge : 4 ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hy
      have hy_pos : 0 < ‖y‖ := by linarith
      have hx_lt : ‖x‖ < 2 := mem_ball_zero_iff.mp hx
      have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
        have := norm_add_le (y - x) x; simp only [sub_add_cancel, norm_sub_rev] at this; linarith
      have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
      have hu_eq_y : uPos y = u y := max_eq_left (hu_nn y hy_ne)
      rw [show g_far y = u y ^ p by simp [g_far, hy, hu_eq_y]]
      calc ‖x - y‖ ^ (α - (N : ℝ)) * u y ^ p
          ≤ (‖y‖ / 2) ^ (α - (N : ℝ)) * (c₀ * ‖y‖ ^ (-αbar)) :=
            mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hxy (by linarith))
              (hup_far y (by linarith)) (Real.rpow_nonneg (hu_nn y hy_ne) p) (by positivity)
        _ = C_t * (‖y‖ ^ (α - (N : ℝ)) * ‖y‖ ^ (-αbar)) := by
            rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hy_pos.le, ← one_div]
            dsimp [C_t]; ring
        _ = C_t * ‖y‖ ^ (α - (N : ℝ) - αbar) := by
            rw [← Real.rpow_add hy_pos, ← sub_eq_add_neg]
    have hint_c : IntegrableOn (fun y ↦ ‖x - y‖ ^ (α - (N : ℝ)) * g_far y)
        (ball 0 4)ᶜ volume := by
      have hk_meas : AEStronglyMeasurable
          (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (α - (N : ℝ))) volume :=
        (continuous_const.sub continuous_id).norm.measurable.pow_const _ |>.aestronglyMeasurable
      refine (hint_tail.const_mul C_t).mono' (hk_meas.restrict.mul hg_meas.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
      have hnn : 0 ≤ ‖x - y‖ ^ (α - (N : ℝ)) * g_far y :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Set.indicator_nonneg (fun _ _ ↦ huPosp_nn _) y)
      rw [Real.norm_of_nonneg hnn]
      exact hpt y hy
    have hint_in : IntegrableOn (fun y ↦ ‖x - y‖ ^ (α - (N : ℝ)) * g_far y)
        (ball 0 4) volume :=
      integrableOn_zero.congr_fun (fun y hy ↦ by simp [g_far, hy]) measurableSet_ball
    have hx_int : IsRieszIntegrableAt α g_far x := by
      rw [isRieszIntegrableAt_iff, ← integrableOn_univ,
        ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin N)) 4)]
      exact hint_in.union hint_c
    refine ⟨hx_int, ?_⟩
    have hsplit : rieszPotentialReal α g_far x =
        ∫ y in (ball (0 : EuclideanSpace ℝ (Fin N)) 4)ᶜ,
          ‖x - y‖ ^ (α - (N : ℝ)) * g_far y := by
      rw [rieszPotentialReal_def, ← setIntegral_univ,
        ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin N)) 4),
        setIntegral_union disjoint_compl_right measurableSet_ball.compl hint_in hint_c]
      have h0 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) 4,
          ‖x - y‖ ^ (α - (N : ℝ)) * g_far y = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [g_far, hy]
      rw [h0, zero_add]
    rw [hsplit]
    dsimp [C_far]
    rw [← integral_const_mul]
    exact setIntegral_mono_ae_restrict hint_c (hint_tail.const_mul C_t)
      ((ae_restrict_mem measurableSet_ball.compl).mono fun y hy ↦ hpt y hy)

/-- Initial `L^{m₀}(B_2)` integrability for `1 ≤ m₀ < N / (N - 2)` from `uPos =ᵐ 𝔾[f]`
with `f ∈ L¹_loc(ℝ^N) ∩ L^∞(B_2^c)`. -/
theorem memLp_uPos_ball2_init {N : ℕ} (hN : 3 ≤ N)
    {uPos f : EuclideanSpace ℝ (Fin N) → ℝ} (_huPos_meas : Measurable uPos)
    (hf_loc : LocallyIntegrable f volume) {M_f : ℝ}
    (hf_compl2 : ∀ᵐ y ∂volume, y ∉ ball (0 : EuclideanSpace ℝ (Fin N)) 2 → |f y| ≤ M_f)
    (hu_ae_gp : uPos =ᵐ[volume] greenPotential f)
    {m₀ : ℝ} (hm0_ge : 1 ≤ m₀) (hm0_lt : m₀ < (N : ℝ) / ((N : ℝ) - 2)) :
    MemLp uPos (ENNReal.ofReal m₀) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) := by
  have hm0_pos : 0 < m₀ := zero_lt_one.trans_le hm0_ge
  let f₁ : EuclideanSpace ℝ (Fin N) → ℝ := (ball (0 : EuclideanSpace ℝ (Fin N)) 2).indicator f
  let f₂ : EuclideanSpace ℝ (Fin N) → ℝ := (ball (0 : EuclideanSpace ℝ (Fin N)) 2)ᶜ.indicator f
  have hf₁_int : Integrable f₁ volume :=
    ((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 2)).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hf₂_meas : AEStronglyMeasurable f₂ volume :=
    hf_loc.aestronglyMeasurable.indicator measurableSet_ball.compl
  have hf₂_bdd : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, |f₂ y| ≤ max M_f 0 := by
    filter_upwards [hf_compl2] with y hy
    by_cases hy2 : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2
    · simp [f₂, hy2]
    · dsimp [f₂]; rw [Set.indicator_of_mem (mem_compl hy2)]
      exact (hy hy2).trans (le_max_left _ _)
  obtain ⟨hgp1_int_ae, hgp1_int, _, _⟩ := greenPotential_integrable_of_integrable hf₁_int
  have hgp2_int : ∀ x, IsGreenIntegrableAt f₂ x := isGreenIntegrableAt_of_bdd hf₂_meas hf₂_bdd
  have hgp_split : greenPotential f =ᵐ[volume] fun x ↦ greenPotential f₁ x + greenPotential f₂ x :=
    hgp1_int_ae.mono fun x hx1 ↦ by
      rw [show f = f₁ + f₂ from funext fun y ↦ by by_cases hy : y ∈ ball 0 2 <;> simp [f₁, f₂, hy],
        greenPotential_add hx1 (hgp2_int x)]
  have hgp1_eq_conv : greenPotential f₁ =
      f₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (greenKernel (N := N)) := funext fun x ↦ by
    rw [greenPotential_def, convolution_def]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [mul_comm])
  have hgp1_mem : MemLp (greenPotential f₁) (ENNReal.ofReal m₀) volume := by
    rw [MemLp, hgp1_eq_conv]
    have hK_mem := memLp_greenKernel_of_lt hN hm0_ge hm0_lt
    have hf₁_mem1 : MemLp f₁ 1 volume := memLp_one_iff_integrable.mpr hf₁_int
    have h_young := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
      (ContinuousLinearMap.lsmul ℝ ℝ) (f := f₁) (g := greenKernel (N := N)) (μ := volume)
      (p := 1) (r := ENNReal.ofReal m₀) (q := ENNReal.ofReal m₀)
      le_rfl (ENNReal.one_le_ofReal.mpr hm0_ge) (by simp)
      hf₁_int.aestronglyMeasurable measurable_greenKernel.aestronglyMeasurable
    exact h_young.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top eNorm_lt_top hf₁_mem1.eLpNorm_lt_top) hK_mem.eLpNorm_lt_top)
  have hgp2_mem : MemLp (greenPotential f₂) (ENNReal.ofReal m₀)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) :=
    memLp_of_ae_bound_ball hm0_pos
      (contDiff_one_greenPotential_of_bdd hf₂_meas hf₂_bdd).continuous.aestronglyMeasurable.restrict
      (ae_of_all _ fun x ↦ abs_greenPotential_le_of_bdd hf₂_bdd x)
  have hsum_mem : MemLp (fun x ↦ greenPotential f₁ x + greenPotential f₂ x) (ENNReal.ofReal m₀)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) :=
    (hgp1_mem.mono_measure Measure.restrict_le_self).add hgp2_mem
  exact hsum_mem.ae_eq (ae_restrict_of_ae (hu_ae_gp.trans hgp_split).symm)

private lemma memLp_ball4_of_ball2_and_compl {N : ℕ} {m M_out : ℝ}
    (hm : 1 ≤ m) {uPos u : EuclideanSpace ℝ (Fin N) → ℝ}
    (huPos_meas : Measurable uPos) (huPos_eq : ∀ x ≠ 0, uPos x = u x)
    (hu_out : ∀ x : EuclideanSpace ℝ (Fin N), 1 / 2 ≤ ‖x‖ → |u x| ≤ M_out)
    (hmem : MemLp uPos (ENNReal.ofReal m)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2))) :
    MemLp uPos (ENNReal.ofReal m) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) := by
  let b2 : Set (EuclideanSpace ℝ (Fin N)) := ball 0 2
  let b4 : Set (EuclideanSpace ℝ (Fin N)) := ball 0 4
  let ann : Set (EuclideanSpace ℝ (Fin N)) := b4 \ b2
  have hann_m : MeasurableSet ann := measurableSet_ball.diff measurableSet_ball
  have hu_ind4 : b4.indicator uPos = b2.indicator uPos + ann.indicator uPos := funext fun y ↦ by
    by_cases hy2 : y ∈ b2
    · have hy4 : y ∈ b4 := ball_subset_ball (by norm_num) hy2
      simp [b2, b4, ann, hy2, hy4]
    · by_cases hy4 : y ∈ b4 <;> simp [b2, b4, ann, hy2, hy4]
  have h_b2 : eLpNorm (b2.indicator uPos) (ENNReal.ofReal m) volume < ⊤ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    exact hmem.eLpNorm_lt_top
  have h_ann : eLpNorm (ann.indicator uPos) (ENNReal.ofReal m) volume < ⊤ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hann_m.nullMeasurableSet]
    have h_ae : ∀ᵐ y ∂volume.restrict ann, ‖uPos y‖ ≤ M_out := by
      refine (ae_restrict_mem hann_m).mono fun y hy ↦ ?_
      have hy2 : 2 ≤ ‖y‖ := by
        have h := hy.2
        rw [mem_ball, dist_zero_right, not_lt] at h
        exact h
      have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      rw [Real.norm_eq_abs, huPos_eq y hy_ne]
      exact hu_out y (by linarith)
    have h_le := MeasureTheory.eLpNorm_le_of_ae_bound (p := ENNReal.ofReal m)
      huPos_meas.aestronglyMeasurable.restrict h_ae
    refine h_le.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_)
      ENNReal.ofReal_lt_top)
    rw [Measure.restrict_apply_univ]
    exact ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal m := ENNReal.one_le_ofReal.mpr hm
  have h_b4_eLp : eLpNorm (b4.indicator uPos) (ENNReal.ofReal m) volume < ⊤ := by
    rw [hu_ind4]
    exact (eLpNorm_add_le hm1).trans_lt (ENNReal.add_lt_top.mpr ⟨h_b2, h_ann⟩)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet] at h_b4_eLp
  rw [MemLp]
  exact h_b4_eLp

/-- Single bootstrap advance: starting from `uPos ∈ L^m(B_2)` with `inv_m = 1 / m ≤ 1 / m₀`,
either `uPos ∈ L^∞(B_2)` (when `1 / r_f < 2 / N`) or `uPos ∈ L^{m_next}(B_2)` with
`1 / m_next ≤ 1 / m - δ₀`. -/
theorem bootstrap_step {N : ℕ} (hN : 3 ≤ N)
    {α p q m₀ gap₀ δ₀ M_out M_f C_far inv_m : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hm0_lt_1 : 1 < m₀) (hp_lt_m0 : p < m₀) (hpq_m0 : (p + q) / m₀ < 1 + α / (N : ℝ))
    (hgap0_eq : gap₀ = (α + 2) / (N : ℝ) - max 0 ((p + q - 1) / m₀))
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ min (1 / (2 * (N : ℝ))) (gap₀ / 2))
    (_hM_out : 0 ≤ M_out) (hM_f : 0 ≤ M_f) (hC_far_nn : 0 ≤ C_far)
    (hinv_pos : 0 < inv_m) (hinv_le : inv_m ≤ 1 / m₀)
    {uPos u f : EuclideanSpace ℝ (Fin N) → ℝ} (huPos_meas : Measurable uPos)
    (huPos_nn : ∀ y, 0 ≤ uPos y) (huPos_eq : ∀ x ≠ 0, uPos x = u x)
    (hf_loc : LocallyIntegrable f volume)
    (hf_eq : ∀ x ≠ 0, f x = rieszPotentialReal α (fun z ↦ u z ^ p) x * u x ^ q)
    (hf_compl2 : ∀ᵐ y ∂volume, y ∉ ball (0 : EuclideanSpace ℝ (Fin N)) 2 → |f y| ≤ M_f)
    (hu_out : ∀ x : EuclideanSpace ℝ (Fin N), 1 / 2 ≤ ‖x‖ → |u x| ≤ M_out)
    (hu_ae_gp : uPos =ᵐ[volume] greenPotential f)
    (hC_far : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2,
      IsRieszIntegrableAt α ((ball 0 4)ᶜ.indicator (fun y ↦ uPos y ^ p)) x ∧
        rieszPotentialReal α ((ball 0 4)ᶜ.indicator (fun y ↦ uPos y ^ p)) x ≤ C_far)
    (hmem : MemLp uPos (ENNReal.ofReal inv_m⁻¹)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2))) :
    (∃ C_near ≥ 0,
        ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2), |uPos x| ≤ C_near) ∨
      ∃ inv_m_next : ℝ, 0 < inv_m_next ∧ inv_m_next ≤ inv_m - δ₀ ∧
        MemLp uPos (ENNReal.ofReal inv_m_next⁻¹)
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) := by
  obtain ⟨hNpos, hN3, hN0, hfin, _⟩ := dim_propsBS hN
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hm0_pos : 0 < m₀ := zero_lt_one.trans hm0_lt_1
  let m : ℝ := inv_m⁻¹
  have hm_ge : m₀ ≤ m := by
    rw [le_inv_comm₀ hm0_pos hinv_pos]; simpa [one_div] using hinv_le
  have hm_pos : 0 < m := hm0_pos.trans_le hm_ge
  have hm_gt_1 : 1 < m := hm0_lt_1.trans_le hm_ge
  have hm_gt_p : p < m := hp_lt_m0.trans_le hm_ge
  have hinv_eq : 1 / m = inv_m := by simp [m]
  have hδ₀_2N : δ₀ ≤ 1 / (2 * (N : ℝ)) := hδ₀_le.trans (min_le_left _ _)
  have hδ₀_gap : δ₀ ≤ gap₀ / 2 := hδ₀_le.trans (min_le_right _ _)
  let δ_t : ℝ := δ₀ / 2
  have hδ_t_pos : 0 < δ_t := half_pos hδ₀_pos
  have hδ_t_4N : δ_t ≤ 1 / (4 * (N : ℝ)) := by
    calc δ_t = δ₀ / 2 := rfl
      _ ≤ (1 / (2 * (N : ℝ))) / 2 := div_le_div_of_nonneg_right hδ₀_2N zero_le_two
      _ = 1 / (4 * (N : ℝ)) := by ring
  let ε_s : ℝ := min (δ₀ / 2) (min ((1 - q) / 4) ((1 - α / (N : ℝ)) / 2))
  have hε_s_pos : 0 < ε_s :=
    lt_min (half_pos hδ₀_pos) (lt_min (div_pos (sub_pos.mpr hq₁) (by norm_num))
      (half_pos (sub_pos.mpr ((div_lt_one hN0).mpr hαN))))
  have hε_s_4N : ε_s ≤ 1 / (4 * (N : ℝ)) := (min_le_left _ _).trans hδ_t_4N
  have hε_s_q : ε_s ≤ (1 - q) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_s_α : ε_s ≤ (1 - α / (N : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let inv_s : ℝ := max (p / m) (α / (N : ℝ) + ε_s)
  let s : ℝ := inv_s⁻¹
  have hαN_lt1 : α / (N : ℝ) + ε_s < 1 := by
    have : α / (N : ℝ) < 1 := (div_lt_one hN0).mpr hαN
    linarith
  have hpm_lt1 : p / m < 1 := (div_lt_one hm_pos).mpr hm_gt_p
  have hinv_s_gt_αN : α / (N : ℝ) < inv_s :=
    lt_of_lt_of_le (lt_add_of_pos_right _ hε_s_pos) (le_max_right _ _)
  have hinv_s_pos : 0 < inv_s := lt_trans (div_pos hα₀ hN0) hinv_s_gt_αN
  have hinv_s_lt1 : inv_s < 1 := max_lt hpm_lt1 hαN_lt1
  have hs_gt1 : 1 < s := (one_lt_inv₀ hinv_s_pos).mpr hinv_s_lt1
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  have hps_le_m : p * s ≤ m := by
    have h1 : p / m ≤ inv_s := le_max_left _ _
    calc p * s = p / inv_s := div_eq_mul_inv p inv_s |>.symm
      _ ≤ p / (p / m) := div_le_div_of_nonneg_left hp₀.le (div_pos hp₀ hm_pos) h1
      _ = m := by field_simp [hp₀.ne', hm_pos.ne']
  let inv_rI : ℝ := inv_s - α / (N : ℝ)
  let r_I : ℝ := inv_rI⁻¹
  have hinv_rI_ge_ε : ε_s ≤ inv_rI := by
    dsimp [inv_rI, inv_s]; linarith [le_max_right (p / m) (α / (N : ℝ) + ε_s)]
  have hinv_rI_pos : 0 < inv_rI := hε_s_pos.trans_le hinv_rI_ge_ε
  have hinv_rI_lt1 : inv_rI < 1 := by dsimp [inv_rI]; linarith [div_pos hα₀ hN0]
  have hrI_gt1 : 1 < r_I := (one_lt_inv₀ hinv_rI_pos).mpr hinv_rI_lt1
  have hrI_pos : 0 < r_I := zero_lt_one.trans hrI_gt1
  let g_near : EuclideanSpace ℝ (Fin N) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator (fun y ↦ uPos y ^ p)
  have hg_near_meas : AEStronglyMeasurable g_near volume :=
    (huPos_meas.pow_const p).aestronglyMeasurable.indicator measurableSet_ball
  have huPos_b4_mem : MemLp uPos (ENNReal.ofReal m)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4)) :=
    memLp_ball4_of_ball2_and_compl hm_gt_1.le huPos_meas huPos_eq hu_out hmem
  have hg_near_mem : MemLp g_near (ENNReal.ofReal s) volume := by
    rw [MemLp]
    have hps_pos : 0 < p * s := mul_pos hp₀ hs_pos
    have hs_inv : (ENNReal.ofReal s)⁻¹ = ENNReal.ofReal p * (ENNReal.ofReal (p * s))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hs_pos, ← ENNReal.ofReal_inv_of_pos hps_pos,
        ← ENNReal.ofReal_mul hp₀.le]
      congr 1; field_simp [hp₀.ne', hs_pos.ne']
    have h_rpow := TauCeti.eLpNorm_le_eLpNorm_rpow
      (f := (ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator uPos) (u := g_near)
      (p := ENNReal.ofReal (p * s)) (s := ENNReal.ofReal s) hp₀.le hg_near_meas hs_inv
      (ae_of_all _ fun y ↦ by
        by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4
        · simp only [g_near, Set.indicator_of_mem hy, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (huPos_nn y) p), abs_of_nonneg (huPos_nn y)]
          exact le_rfl
        · simp [g_near, hy, Real.zero_rpow hp₀.ne'])
    have h_mon : eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator uPos)
        (ENNReal.ofReal (p * s)) volume < ⊤ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
      have h_le := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (f := uPos) (μ := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 4))
        (ENNReal.ofReal_le_ofReal hps_le_m) huPos_meas.aestronglyMeasurable.restrict
      refine h_le.trans_lt (ENNReal.mul_lt_top huPos_b4_mem.eLpNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg ?_ ?_))
      · rw [ENNReal.toReal_ofReal hps_pos.le, ENNReal.toReal_ofReal hm_pos.le, sub_nonneg]
        exact one_div_le_one_div_of_le hps_pos hps_le_m
      · simpa [Measure.restrict_apply_univ] using measure_ball_lt_top.ne
    exact h_rpow.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp₀.le h_mon.ne)
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  let rI_nn : ℝ≥0 := ⟨r_I, hrI_pos.le⟩
  obtain ⟨C_hls, hC_hls⟩ := by
    have hp_nn : 1 < s_nn := Subtype.mk_lt_mk.mpr hs_gt1
    have hpq_nn : (rI_nn : ℝ)⁻¹ =
        (s_nn : ℝ)⁻¹ - α / Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
      rw [hfin]
      change r_I⁻¹ = s⁻¹ - α / (N : ℝ)
      simp only [r_I, s, inv_rI, inv_inv]
    exact TauCeti.exists_eLpNorm_rieszPotential_le (E := EuclideanSpace ℝ (Fin N))
      (F := ℝ) volume hα₀ hp_nn hpq_nn
  have hI_near_eLp : eLpNorm (TauCeti.rieszPotential volume α g_near)
      (ENNReal.ofReal r_I) volume < ⊤ := by
    have h_bnd := hC_hls g_near
    have hp_eq : (s_nn : ℝ≥0∞) = ENNReal.ofReal s := ENNReal.ofReal_coe_nnreal.symm
    have hq_eq : (rI_nn : ℝ≥0∞) = ENNReal.ofReal r_I := ENNReal.ofReal_coe_nnreal.symm
    rw [hp_eq, hq_eq] at h_bnd
    exact h_bnd.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg_near_mem.eLpNorm_lt_top)
  have hI_near_lt_top : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume,
      TauCeti.rieszPotential volume α g_near x < ⊤ :=
    TauCeti.ae_lt_top_of_eLpNorm_ne_top (by simpa using hrI_pos) hI_near_eLp.ne
  have hg_near_int_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, IsRieszIntegrableAt α g_near x :=
    hI_near_lt_top.mono fun x hx ↦
      (isRieszIntegrableAt_iff_rieszPotential_lt_top hNpos hg_near_meas
        (ae_of_all _ fun y ↦
          Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (huPos_nn _) p) y)).mpr hx
  let φ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ (TauCeti.rieszPotential volume α g_near x).toReal + C_far
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) :=
    ((TauCeti.aemeasurable_rieszPotential
      hg_near_meas.eNorm).ennreal_toReal.aestronglyMeasurable.add_const C_far).restrict
  have hφ_eLp : eLpNorm φ (ENNReal.ofReal r_I)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) < ⊤ := by
    have hrI_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r_I := ENNReal.one_le_ofReal.mpr hrI_gt1.le
    have h1 : eLpNorm (fun x ↦ (TauCeti.rieszPotential volume α g_near x).toReal)
        (ENNReal.ofReal r_I) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) < ⊤ := by
      refine (MeasureTheory.eLpNorm_mono_eNorm
        ((TauCeti.aemeasurable_rieszPotential
          hg_near_meas.eNorm).ennreal_toReal.aestronglyMeasurable.restrict)
        (fun x ↦ by
          change ‖(TauCeti.rieszPotential volume α g_near x).toReal‖ₑ ≤
            ‖TauCeti.rieszPotential volume α g_near x‖ₑ
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le)).trans_lt
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hI_near_eLp)
    have h2 : eLpNorm (fun _ : EuclideanSpace ℝ (Fin N) ↦ C_far)
        (ENNReal.ofReal r_I) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) < ⊤ :=
      (memLp_of_ae_bound_ball hrI_pos aestronglyMeasurable_const
        (ae_of_all _ fun _ ↦ abs_of_nonneg hC_far_nn |>.le)).eLpNorm_lt_top
    exact (eLpNorm_add_le hrI_ge1).trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
  let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ uPos x ^ q
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) :=
    (huPos_meas.pow_const q).aestronglyMeasurable.restrict
  have hψ_eLp : eLpNorm ψ (ENNReal.ofReal (m / q))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) < ⊤ := by
    have hmq_pos : 0 < m / q := div_pos hm_pos hq₀
    have hinv_q : (ENNReal.ofReal (m / q))⁻¹ = ENNReal.ofReal q * (ENNReal.ofReal m)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hmq_pos, ← ENNReal.ofReal_inv_of_pos hm_pos,
        ← ENNReal.ofReal_mul hq₀.le]
      congr 1; field_simp [hm_pos.ne', hq₀.ne']
    have h_rpow := TauCeti.eLpNorm_le_eLpNorm_rpow
      (f := uPos) (u := ψ) (p := ENNReal.ofReal m) (s := ENNReal.ofReal (m / q))
      hq₀.le hψ_meas hinv_q (ae_of_all _ fun y ↦ by
        simp only [ψ, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (huPos_nn y) q),
          abs_of_nonneg (huPos_nn y)]
        exact le_rfl)
    exact h_rpow.trans_lt (ENNReal.rpow_lt_top_of_nonneg hq₀.le hmem.eLpNorm_lt_top.ne)
  let inv_rf : ℝ := inv_rI + q / m
  let r_f : ℝ := inv_rf⁻¹
  have hinv_rf_pos : 0 < inv_rf := add_pos hinv_rI_pos (div_pos hq₀ hm_pos)
  have hinv_rf_lt1 : inv_rf < 1 := by
    have h1 : (p + q) / m - α / (N : ℝ) < 1 := by
      have hpm : (p + q) / m ≤ (p + q) / m₀ :=
        div_le_div_of_nonneg_left (by linarith) hm0_pos hm_ge
      linarith
    have h2 : ε_s + q / m < 1 := by
      have hqm : q / m < q := (div_lt_iff₀ hm_pos).mpr (by nlinarith)
      linarith
    dsimp [inv_rf, inv_rI, inv_s]
    rcases le_total (p / m) (α / (N : ℝ) + ε_s) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith [show p / m - α / (N : ℝ) + q / m =
        (p + q) / m - α / (N : ℝ) by ring]
  have hrf_gt1 : 1 < r_f := (one_lt_inv₀ hinv_rf_pos).mpr hinv_rf_lt1
  have hrf_pos : 0 < r_f := zero_lt_one.trans hrf_gt1
  have hf_b2_mem : MemLp f (ENNReal.ofReal r_f)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) := by
    have h_ht : ENNReal.HolderTriple (ENNReal.ofReal r_I) (ENNReal.ofReal (m / q))
        (ENNReal.ofReal r_f) := by
      have hmq_pos : 0 < m / q := div_pos hm_pos hq₀
      have heq : ((ENNReal.ofReal r_I)⁻¹ + (ENNReal.ofReal (m / q))⁻¹)⁻¹ = ENNReal.ofReal r_f := by
        rw [← ENNReal.ofReal_inv_of_pos hrI_pos, ← ENNReal.ofReal_inv_of_pos hmq_pos,
          ← ENNReal.ofReal_add (inv_nonneg.mpr hrI_pos.le) (inv_nonneg.mpr hmq_pos.le),
          ← ENNReal.ofReal_inv_of_pos (by dsimp [r_I]; positivity)]
        congr 1; simp [r_f, inv_rf, r_I, div_eq_mul_inv]
      exact heq ▸ ENNReal.HolderTriple.of (ENNReal.ofReal r_I) (ENNReal.ofReal (m / q))
    have h_prod :=
      MeasureTheory.eLpNorm_smul_le_mul_eLpNorm hφ_meas hψ_meas (hpqr := h_ht)
    have h_prod_lt : eLpNorm (φ • ψ) (ENNReal.ofReal r_f)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) < ⊤ :=
      h_prod.trans_lt (ENNReal.mul_lt_top hφ_eLp hψ_eLp)
    have hf_le_ae : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2),
        ‖f x‖ ≤ ‖(φ • ψ) x‖ := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (ae_ne_zeroBS hNpos),
        ae_restrict_of_ae hg_near_int_ae,
        ae_restrict_of_ae hI_near_lt_top] with x hx hx0 hx_near hx_top
      obtain ⟨hx_far, hx_far_le⟩ := hC_far x hx
      have huPosp_ae : (fun z ↦ uPos z ^ p) =ᵐ[volume] (fun z ↦ u z ^ p) :=
        (ae_ne_zeroBS hNpos).mono fun z hz ↦ by dsimp only; rw [huPos_eq z hz]
      have hI_eq : rieszPotentialReal α (fun z ↦ u z ^ p) x =
          rieszPotentialReal α g_near x +
            rieszPotentialReal α ((ball (0 : EuclideanSpace ℝ (Fin N)) 4)ᶜ.indicator
              (fun y ↦ uPos y ^ p)) x := by
        rw [← rieszPotentialReal_congr_ae huPosp_ae]
        have hsplit : (fun z ↦ uPos z ^ p) =
            g_near + (ball (0 : EuclideanSpace ℝ (Fin N)) 4)ᶜ.indicator (fun y ↦ uPos y ^ p) :=
          funext fun y ↦ by by_cases hy : y ∈ ball 0 4 <;> simp [g_near, hy]
        conv_lhs => rw [hsplit]
        exact rieszPotentialReal_add hx_near hx_far
      have hI_near_eq : rieszPotentialReal α g_near x =
          (TauCeti.rieszPotential volume α g_near x).toReal :=
        rieszPotentialReal_eq_toReal_rieszPotential hNpos
          (ae_of_all _ fun y ↦ Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (huPos_nn _) p) y)
          hx_near
      have hf_x_nn : 0 ≤ f x := by
        rw [hf_eq x hx0]
        exact mul_nonneg (rieszPotentialReal_nonneg_of_ae
          (huPosp_ae.symm.mono fun z hz ↦ by
            dsimp only at hz; rw [hz]; exact Real.rpow_nonneg (huPos_nn z) p))
          (Real.rpow_nonneg (by rw [← huPos_eq x hx0]; exact huPos_nn x) q)
      have hI_le_φ : rieszPotentialReal α (fun z ↦ u z ^ p) x ≤ φ x := by
        rw [hI_eq, hI_near_eq]; exact add_le_add_right hx_far_le _ |>.trans_eq rfl
      have hφ_nn : 0 ≤ φ x := add_nonneg ENNReal.toReal_nonneg hC_far_nn
      have hψ_nn : 0 ≤ ψ x := Real.rpow_nonneg (huPos_nn x) q
      rw [Real.norm_of_nonneg hf_x_nn]
      change f x ≤ ‖φ x * ψ x‖
      rw [Real.norm_of_nonneg (mul_nonneg hφ_nn hψ_nn), hf_eq x hx0, ← huPos_eq x hx0]
      exact mul_le_mul_of_nonneg_right hI_le_φ hψ_nn
    exact (MeasureTheory.eLpNorm_mono_ae hf_loc.aestronglyMeasurable.restrict hf_le_ae).trans_lt
      h_prod_lt
  let f₁ : EuclideanSpace ℝ (Fin N) → ℝ := (ball (0 : EuclideanSpace ℝ (Fin N)) 2).indicator f
  let f₂ : EuclideanSpace ℝ (Fin N) → ℝ := (ball (0 : EuclideanSpace ℝ (Fin N)) 2)ᶜ.indicator f
  have hf₁_int : Integrable f₁ volume :=
    ((hf_loc.integrableOn_isCompact (isCompact_closedBall 0 2)).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal r_f) volume := by
    rw [MemLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    exact hf_b2_mem.eLpNorm_lt_top
  have hf₂_meas : AEStronglyMeasurable f₂ volume :=
    hf_loc.aestronglyMeasurable.indicator measurableSet_ball.compl
  have hf₂_bdd : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, |f₂ y| ≤ M_f := by
    filter_upwards [hf_compl2] with y hy
    by_cases hy2 : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2
    · simp [f₂, hy2, hM_f]
    · dsimp [f₂]; rw [Set.indicator_of_mem (mem_compl hy2)]
      exact hy hy2
  obtain ⟨hgp1_ae_int, hgp1_int, _, _⟩ := greenPotential_integrable_of_integrable hf₁_int
  have hgp2_int : ∀ x, IsGreenIntegrableAt f₂ x := isGreenIntegrableAt_of_bdd hf₂_meas hf₂_bdd
  have hgp_split : greenPotential f =ᵐ[volume] fun x ↦ greenPotential f₁ x + greenPotential f₂ x :=
    hgp1_ae_int.mono fun x hx1 ↦ by
      rw [show f = f₁ + f₂ from funext fun y ↦ by by_cases hy : y ∈ ball 0 2 <;> simp [f₁, f₂, hy],
        greenPotential_add hx1 (hgp2_int x)]
  by_cases h_done : inv_rf < 2 / (N : ℝ)
  · left
    let inv_rf' : ℝ := 1 - inv_rf
    let r_f' : ℝ := inv_rf'⁻¹
    have hinv_rf'_pos : 0 < inv_rf' := by dsimp [inv_rf']; linarith
    have hrf'_gt1 : 1 < r_f' := by
      dsimp [r_f', inv_rf']
      exact (one_lt_inv₀ hinv_rf'_pos).mpr (by linarith)
    have hrf'_crit : r_f' < (N : ℝ) / ((N : ℝ) - 2) := by
      have hinv_gt : ((N : ℝ) - 2) / (N : ℝ) < inv_rf' := by
        dsimp [inv_rf']; linarith [show ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) by
          field_simp [hN0.ne']]
      calc r_f' = inv_rf'⁻¹ := rfl
        _ < (((N : ℝ) - 2) / (N : ℝ))⁻¹ :=
            inv_strictAnti₀ (div_pos hN2 hN0) hinv_gt
        _ = (N : ℝ) / ((N : ℝ) - 2) := by rw [inv_div]
    have hK_mem : MemLp (greenKernel (N := N)) (ENNReal.ofReal r_f') volume :=
      memLp_greenKernel_of_lt hN hrf'_gt1.le hrf'_crit
    have hconj : Real.HolderConjugate r_f r_f' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hrf_gt1, ?_⟩
      simp only [r_f, r_f', inv_rf', inv_inv]; ring
    have hK_lin : ∫⁻ z : EuclideanSpace ℝ (Fin N), ‖greenKernel z‖ₑ ^ r_f' < ⊤ := by
      have hrp_pos : 0 < r_f' := zero_lt_one.trans hrf'_gt1
      have h_eLp := hK_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hrp_pos) ENNReal.ofReal_ne_top
        measurable_greenKernel.aestronglyMeasurable, ENNReal.toReal_ofReal hrp_pos.le] at h_eLp
      have heq_lt : ∫⁻ z, ‖greenKernel (N := N) z‖ₑ ^ r_f' ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hrp_pos)] at h_eLp
        exact (lt_irrefl ⊤) h_eLp
      exact lt_top_iff_ne_top.mpr heq_lt
    have hf₁_lin : ∫⁻ y : EuclideanSpace ℝ (Fin N), ‖f₁ y‖ₑ ^ r_f < ⊤ := by
      have h_eLp := hf₁_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hrf_pos) ENNReal.ofReal_ne_top
        hf₁_int.aestronglyMeasurable, ENNReal.toReal_ofReal hrf_pos.le] at h_eLp
      have heq_lt : ∫⁻ y, ‖f₁ y‖ₑ ^ r_f ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hrf_pos)] at h_eLp
        exact (lt_irrefl ⊤) h_eLp
      exact lt_top_iff_ne_top.mpr heq_lt
    let C_enn : ℝ≥0∞ :=
      (∫⁻ z : EuclideanSpace ℝ (Fin N), ‖greenKernel z‖ₑ ^ r_f') ^ (1 / r_f') *
      (∫⁻ y : EuclideanSpace ℝ (Fin N), ‖f₁ y‖ₑ ^ r_f) ^ (1 / r_f)
    have hC_enn_lt : C_enn < ⊤ :=
      ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr (zero_lt_one.trans hrf'_gt1).le)
          hK_lin.ne)
        (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hrf_pos.le) hf₁_lin.ne)
    have hgp1_bd : ∀ x : EuclideanSpace ℝ (Fin N), |greenPotential f₁ x| ≤ C_enn.toReal :=
      fun x ↦ by
        have h_hol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj.symm
          (f := fun y ↦ ‖greenKernel (x - y)‖ₑ) (g := fun y ↦ ‖f₁ y‖ₑ)
          (measurable_greenKernel.comp (measurable_const.sub measurable_id)).eNorm.aemeasurable
          hf₁_int.aestronglyMeasurable.eNorm
        have hK_shift : ∫⁻ y : EuclideanSpace ℝ (Fin N), ‖greenKernel (x - y)‖ₑ ^ r_f' =
            ∫⁻ z : EuclideanSpace ℝ (Fin N), ‖greenKernel z‖ₑ ^ r_f' := by
          simp_rw [greenKernel_sub_comm x]
          exact lintegral_sub_right_eq_self (fun z ↦ ‖greenKernel z‖ₑ ^ r_f') x
        rw [hK_shift] at h_hol
        have h_norm_int : ‖greenPotential f₁ x‖ₑ ≤ C_enn := by
          rw [greenPotential_def]
          refine (MeasureTheory.eNorm_integral_le_lintegral_eNorm _).trans ?_
          calc ∫⁻ y, ‖greenKernel (x - y) * f₁ y‖ₑ
              = ∫⁻ y, ‖greenKernel (x - y)‖ₑ * ‖f₁ y‖ₑ := by simp_rw [eNorm_mul]
            _ ≤ C_enn := by simpa [C_enn] using h_hol
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hC_enn_lt.ne]
        simpa [Real.eNorm_eq_ofReal_abs] using h_norm_int
    refine ⟨C_enn.toReal + M_f, by positivity, ?_⟩
    filter_upwards [ae_restrict_of_ae (hu_ae_gp.trans hgp_split)] with x hx
    rw [hx]
    exact (abs_add_le _ _).trans (add_le_add (hgp1_bd x) (abs_greenPotential_le_of_bdd hf₂_bdd x))
  · right
    push Not at h_done
    let inv_t : ℝ := ((N : ℝ) - 2) / (N : ℝ) + δ_t
    let t : ℝ := inv_t⁻¹
    have hinv_t_gt : ((N : ℝ) - 2) / (N : ℝ) < inv_t := lt_add_of_pos_right _ hδ_t_pos
    have hinv_t_pos : 0 < inv_t := lt_trans (div_pos hN2 hN0) hinv_t_gt
    have hδ_lt_2N : δ_t < 2 / (N : ℝ) :=
      hδ_t_4N.trans_lt (by rw [div_lt_div_iff₀ (by positivity) hN0]; linarith)
    have hinv_t_lt1 : inv_t < 1 := by
      have : ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) := by field_simp [hN0.ne']
      dsimp [inv_t]; linarith
    have ht_gt1 : 1 < t := (one_lt_inv₀ hinv_t_pos).mpr hinv_t_lt1
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
    have ht_crit : t < (N : ℝ) / ((N : ℝ) - 2) := by
      calc t = inv_t⁻¹ := rfl
        _ < (((N : ℝ) - 2) / (N : ℝ))⁻¹ := inv_strictAnti₀ (div_pos hN2 hN0) hinv_t_gt
        _ = (N : ℝ) / ((N : ℝ) - 2) := by rw [inv_div]
    let inv_m_next : ℝ := inv_rf + inv_t - 1
    have hinv_next_pos : 0 < inv_m_next := by
      have : ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 / (N : ℝ) := by field_simp [hN0.ne']
      dsimp [inv_m_next, inv_t]; linarith
    have hinv_next_lt1 : inv_m_next < 1 := by dsimp [inv_m_next]; linarith
    have hm_next_gt1 : 1 < inv_m_next⁻¹ := (one_lt_inv₀ hinv_next_pos).mpr hinv_next_lt1
    have hdrop : inv_m_next ≤ inv_m - δ₀ := by
      have h_id : inv_t - 1 = -2 / (N : ℝ) + δ_t := by
        dsimp [inv_t]; field_simp [hN0.ne']; ring
      have h_sub : inv_m_next = inv_rf - 2 / (N : ℝ) + δ_t := by
        dsimp [inv_m_next]; rw [add_sub_assoc, h_id]; ring
      rcases le_total ((p / m - α / (N : ℝ))) ε_s with hcase | hcase
      · have hinv_rf_eq : inv_rf = ε_s + q / m := by
          dsimp [inv_rf, inv_rI, inv_s]
          rw [max_eq_right (by linarith)]
          ring
        have h_est : inv_m - inv_m_next = (1 - q) * inv_m + (2 / (N : ℝ) - ε_s - δ_t) := by
          rw [h_sub, hinv_rf_eq, ← hinv_eq]; ring
        have h1 : 0 ≤ (1 - q) * inv_m := mul_nonneg (sub_nonneg.mpr hq₁.le) hinv_pos.le
        have h2 : δ₀ ≤ 2 / (N : ℝ) - ε_s - δ_t := by
          have : 1 / (2 * (N : ℝ)) ≤ 3 / (2 * (N : ℝ)) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          have h_calc : 2 / (N : ℝ) - 1 / (4 * (N : ℝ)) - 1 / (4 * (N : ℝ)) =
              3 / (2 * (N : ℝ)) := by ring
          linarith
        linarith
      · have hinv_rf_eq : inv_rf = (p + q) / m - α / (N : ℝ) := by
          dsimp [inv_rf, inv_rI, inv_s]
          rw [max_eq_left (by linarith)]
          ring
        have h_est : inv_m - inv_m_next = ((α + 2) / (N : ℝ) - (p + q - 1) / m) - δ_t := by
          rw [h_sub, hinv_rf_eq, ← hinv_eq]; ring
        have h_pqm : (p + q - 1) / m ≤ max 0 ((p + q - 1) / m₀) := by
          rcases le_or_gt (p + q - 1) 0 with hle0 | hgt0
          · exact (div_nonpos_of_nonpos_of_nonneg hle0 hm_pos.le).trans (le_max_left _ _)
          · exact (div_le_div_of_nonneg_left hgt0.le hm0_pos hm_ge).trans (le_max_right _ _)
        have h_gap_le : gap₀ ≤ (α + 2) / (N : ℝ) - (p + q - 1) / m := by
          rw [hgap0_eq]; linarith only [h_pqm]
        have h_delta_le : δ_t + δ₀ ≤ gap₀ := by
          have h_def : δ_t = δ₀ / 2 := rfl
          linarith only [h_def, hδ₀_gap, hδ₀_pos]
        linarith only [h_est, h_gap_le, h_delta_le]
    have hK_mem := memLp_greenKernel_of_lt hN ht_gt1.le ht_crit
    have hgp1_eq_conv : greenPotential f₁ =
        f₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (greenKernel (N := N)) := funext fun x ↦ by
      rw [greenPotential_def, convolution_def]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [mul_comm])
    have hgp1_mem : MemLp (greenPotential f₁) (ENNReal.ofReal inv_m_next⁻¹) volume := by
      rw [MemLp, hgp1_eq_conv]
      have hpqr : (ENNReal.ofReal r_f)⁻¹ + (ENNReal.ofReal t)⁻¹ =
          1 + (ENNReal.ofReal inv_m_next⁻¹)⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos hrf_pos, ← ENNReal.ofReal_inv_of_pos ht_pos,
          ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hinv_next_pos),
          show (inv_m_next⁻¹ : ℝ)⁻¹ = inv_m_next from inv_inv _,
          ← ENNReal.ofReal_add (inv_nonneg.mpr hrf_pos.le) (inv_nonneg.mpr ht_pos.le),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hinv_next_pos.le]
        congr 1; simp only [r_f, t, inv_inv]; dsimp [inv_m_next]; ring
      have h_young := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
        (ContinuousLinearMap.lsmul ℝ ℝ) (f := f₁) (g := greenKernel (N := N)) (μ := volume)
        (p := ENNReal.ofReal r_f) (r := ENNReal.ofReal t) (q := ENNReal.ofReal inv_m_next⁻¹)
        (ENNReal.one_le_ofReal.mpr hrf_gt1.le) (ENNReal.one_le_ofReal.mpr ht_gt1.le) hpqr
        hf₁_int.aestronglyMeasurable measurable_greenKernel.aestronglyMeasurable
      exact h_young.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top eNorm_lt_top hf₁_mem.eLpNorm_lt_top) hK_mem.eLpNorm_lt_top)
    have hgp2_mem : MemLp (greenPotential f₂) (ENNReal.ofReal inv_m_next⁻¹)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) :=
      memLp_of_ae_bound_ball (inv_pos.mpr hinv_next_pos)
        (contDiff_one_greenPotential_of_bdd
          hf₂_meas hf₂_bdd).continuous.aestronglyMeasurable.restrict
        (ae_of_all _ fun x ↦ abs_greenPotential_le_of_bdd hf₂_bdd x)
    have hsum_mem : MemLp (fun x ↦ greenPotential f₁ x + greenPotential f₂ x)
        (ENNReal.ofReal inv_m_next⁻¹) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) :=
      (hgp1_mem.mono_measure Measure.restrict_le_self).add hgp2_mem
    exact ⟨inv_m_next, hinv_next_pos, hdrop,
      hsum_mem.ae_eq (ae_restrict_of_ae (hu_ae_gp.trans hgp_split).symm)⟩

end BootstrapIteration

end Papers.arxiv_1610_09062
