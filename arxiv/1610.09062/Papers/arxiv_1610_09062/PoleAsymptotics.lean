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
import Mathlib.Analysis.Convolution
import Mathlib.Basic.ENNReal.Holder
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_1610_09062.BrezisLionsHelpers
import Papers.arxiv_1610_09062.GreenKernel
import Papers.arxiv_1610_09062.GreenPotential
import Papers.arxiv_1610_09062.PoleLpHelpers
import Papers.arxiv_1610_09062.ScaleInvariantBound
import Papers.arxiv_1610_09062.SchauderUpgrade
import Papers.arxiv_1610_09062.SingularityClassification
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Scale-Invariant Singularity Bounds and Pole Asymptotics (`lim_{x → 0} ‖x‖^{N - 2} u(x) = c_N k`)

This module completes the scale-invariant `O(‖x‖^{2 - N})` bound and sharp pole asymptotic
limit `lim_{x → 0} u(x) ‖x‖^{N - 2} = newtonianConst N * k` in the subcritical Dirac regime
Eq. (1.8) for Huyuan Chen and Feng Zhou, *"Isolated singularities of positive solutions for
Choquard equations in sublinear case"*, `arXiv:1610.09062`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `exists_scaleInvariant_bound_of_choquard`: uniform scale-invariant upper bound
  `u(x) ≤ C ‖x‖^{2 - N}` on `0 < ‖x‖ ≤ 1` in the subcritical Dirac regime Eq. (1.8).

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Eqs. (1.5), (1.8), Proof of Theorem 1.2):
  `exists_scaleInvariant_bound_of_choquard`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti TopologicalSpace Topology
open scoped ContDiff Convolution ENNReal NNReal Pointwise

section RescaledEstimate

private lemma dim_propsPA {N : ℕ} (hN : 3 ≤ N) :
    0 < N ∧ (3 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧ (0 : ℝ) < (N : ℝ) - 2 ∧
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N ∧
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have hNpos : 0 < N := by omega
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨hNpos, hN3, by linarith, by linarith, by simp,
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])⟩

private lemma ae_ne_zeroPA {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

private lemma measurable_of_continuousOn_compl_zeroPA {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ContinuousOn g ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N)))) : Measurable g :=
  measurable_of_restrict_of_restrict_compl (measurableSet_singleton 0) Measurable.of_discrete
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable

private lemma riesz_rescale_Q34 {N : ℕ} {α p q t B_u8 : ℝ} {uPos : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (_hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ht₁ : 1 < t) (hp_lt_t : p < t)
    (h4_t : 0 < (N : ℝ) + α - (N : ℝ) * p / t - ((N : ℝ) - 2) * q)
    (hne_t : 1 - p / t ≠ ((N : ℝ) - α) / (N : ℝ)) (hB_u8_nn : 0 ≤ B_u8)
    (huPos_meas : Measurable uPos) (huPos_nn : ∀ y, 0 ≤ uPos y)
    (hB_u8_bd : eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 8).indicator uPos)
      (ENNReal.ofReal t) volume ≤ ENNReal.ofReal B_u8) :
    ∃ C_34 ≥ 0, ∀ (r : ℝ) (z : EuclideanSpace ℝ (Fin N)),
      0 < r → r ≤ 1 / 8 → z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8) →
      IntegrableOn (fun y ↦ ‖r • z - y‖ ^ (α - (N : ℝ)) * uPos y ^ p) (ball 0 4) volume →
      r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) *
        (∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) 4 \ ball 0 (4 * r),
          ‖r • z - y‖ ^ (α - (N : ℝ)) * uPos y ^ p) +
      r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) *
        (∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) (r / 16),
          ‖r • z - y‖ ^ (α - (N : ℝ)) * uPos y ^ p) ≤ C_34 := by
  obtain ⟨_, _, hN0, _, _, _⟩ := dim_propsPA hN
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ uPos y ^ p
  have hg_meas : Measurable g := huPos_meas.pow_const p
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ Real.rpow_nonneg (huPos_nn y) p
  have ht_pos : 0 < t := zero_lt_one.trans ht₁
  let s_t : ℝ := t / p
  have hs_t1 : 1 < s_t := (one_lt_div hp₀).mpr hp_lt_t
  have hs_t_pos : 0 < s_t := zero_lt_one.trans hs_t1
  let s_t' : ℝ := (1 - s_t⁻¹)⁻¹
  have hs_t'_conj : Real.HolderConjugate s_t s_t' :=
    Real.holderConjugate_iff.mpr ⟨hs_t1, by simp [s_t']⟩
  have hs_t'_pos : 0 < s_t' := hs_t'_conj.symm.pos
  have hst'_ne : (α - (N : ℝ)) * s_t' ≠ -(N : ℝ) := fun heq ↦ by
    have h1 : s_t'⁻¹ = ((N : ℝ) - α) / (N : ℝ) := by
      have : ((N : ℝ) - α) * s_t' = (N : ℝ) := by linarith
      field_simp [hs_t'_pos.ne', hN0.ne']; linarith
    exact hne_t ((by simp [s_t', s_t] : s_t'⁻¹ = 1 - p / t).symm.trans h1)
  have hB_u4_p : Integrable (fun y ↦ g y ^ s_t) (volume.restrict (ball 0 4)) ∧
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) 4, g y ^ s_t ≤ (B_u8 ^ p) ^ s_t := by
    have h_eLp4 := (eLpNorm_indicator_mono_subset (ball_subset_ball (by norm_num) :
      ball (0 : EuclideanSpace ℝ (Fin N)) 4 ⊆ ball 0 8)
      huPos_meas measurableSet_ball _).trans hB_u8_bd
    have h_rpow := eLpNorm_rpow_indicator_le (R_bound := 8) (ball_subset_ball (by norm_num))
      measurableSet_ball huPos_meas (fun y _ ↦ huPos_nn y) ht_pos hp₀ hs_t_pos
      (by dsimp [s_t]; field_simp [hp₀.ne']; rfl) hB_u8_nn h_eLp4
    rw [show 1 / (p * s_t) - 1 / t = 0 by dsimp [s_t]; field_simp [hp₀.ne', ht_pos.ne']; ring,
      Real.rpow_zero, mul_one] at h_rpow
    exact integrable_rpow_and_integral_le_of_eLpNorm (S := ball (0 : EuclideanSpace ℝ (Fin N)) 4)
      measurableSet_ball hg_meas (fun y _ ↦ hg_nn y) hs_t_pos
      (Real.rpow_nonneg hB_u8_nn p) h_rpow
  let I_ext3 : ℝ :=
    ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, ‖z‖ ^ ((α - (N : ℝ)) * s_t')
  let I_ball3 : ℝ := ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 4, ‖z‖ ^ ((α - (N : ℝ)) * s_t')
  have hI_ext3_nn : 0 ≤ I_ext3 := setIntegral_nonneg measurableSet_closedBall.compl fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _
  have hI_ball3_nn : 0 ≤ I_ball3 := setIntegral_nonneg measurableSet_ball fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  let C_3 : ℝ := (2 : ℝ) ^ ((N : ℝ) - α) * B_u8 ^ p *
    max (I_ext3 ^ (1 / s_t')) (I_ball3 ^ (1 / s_t'))
  let C_4 : ℝ := (16 : ℝ) ^ ((N : ℝ) - α) * B_u8 ^ p * V₁ ^ (1 - p / t)
  refine ⟨C_3 + C_4, by dsimp [C_3, C_4]; positivity, fun r z hr₀ hr₁ hz hint_b4 ↦ ?_⟩
  have hzn : 1 / 8 ≤ ‖z‖ ∧ ‖z‖ < 2 := ⟨by simpa [mem_ball_zero_iff, not_lt] using hz.2,
    mem_ball_zero_iff.mp hz.1⟩
  have hrq_exp : 0 < (N : ℝ) - ((N : ℝ) - 2) * q := by nlinarith
  have hrq_le1 : r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) ≤ 1 :=
    Real.rpow_le_one hr₀.le (by linarith) hrq_exp.le
  have hrq_nn : 0 ≤ r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) := Real.rpow_nonneg hr₀.le _
  let Q₃ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 4 \ ball 0 (4 * r)
  let Q₄ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 (r / 16)
  have hQ₃_m : MeasurableSet Q₃ := measurableSet_ball.diff measurableSet_ball
  have hQ₄_m : MeasurableSet Q₄ := measurableSet_ball
  have hI₃ :
      r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) * ∫ y in Q₃, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y ≤
        C_3 := by
    have hpt3 : ∀ y ∈ Q₃, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y ≤
        (2 : ℝ) ^ ((N : ℝ) - α) * (g y * ‖y‖ ^ (α - (N : ℝ))) := fun y hy ↦ by
      have hy4r : 4 * r ≤ ‖y‖ := by simpa [Q₃, mem_ball_zero_iff, not_lt] using hy.2
      have hy_pos : 0 < ‖y‖ := by linarith
      have hrz_lt : ‖r • z‖ < 2 * r := by
        rw [norm_smul, Real.norm_of_nonneg hr₀.le]; nlinarith [hzn.2]
      have hdist : ‖y‖ / 2 ≤ ‖r • z - y‖ := by
        have := norm_add_le (y - r • z) (r • z); rw [sub_add_cancel, norm_sub_rev] at this; linarith
      have hker : ‖r • z - y‖ ^ (α - (N : ℝ)) ≤ (2 : ℝ) ^ ((N : ℝ) - α) * ‖y‖ ^ (α - (N : ℝ)) := by
        calc ‖r • z - y‖ ^ (α - (N : ℝ)) ≤ (‖y‖ / 2) ^ (α - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hdist (by linarith)
          _ = (2 : ℝ) ^ ((N : ℝ) - α) * ‖y‖ ^ (α - (N : ℝ)) := by
              rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hy_pos.le,
                ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two]; congr 2; ring
      exact (mul_le_mul_of_nonneg_right hker (hg_nn y)).trans_eq (by ring)
    rcases lt_or_gt_of_ne hst'_ne with hlt | hgt
    · obtain ⟨h_hol_int, h_hol_le⟩ := setIntegral_norm_rpow_mul_compl_closedBall_le hQ₃_m
        Set.sdiff_subset (R := 2 * r) (s := α - (N : ℝ)) (by positivity) (fun y hy ↦ by
          simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
          have : 4 * r ≤ ‖y‖ := by simpa [Q₃, mem_ball_zero_iff, not_lt] using hy.2
          linarith) hN hs_t'_conj hlt hg_meas hg_nn (Real.rpow_nonneg hB_u8_nn p)
          hB_u4_p.1 hB_u4_p.2
      have h_mono : ∫ y in Q₃, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y ≤
          (2 : ℝ) ^ ((N : ℝ) - α) * ∫ y in Q₃, g y * ‖y‖ ^ (α - (N : ℝ)) := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hint_b4.mono_set Set.sdiff_subset)
          (h_hol_int.const_mul _) hQ₃_m hpt3
      have hrpow_bd : r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) *
          (2 * r) ^ (((N : ℝ) + (α - (N : ℝ)) * s_t') / s_t') ≤ 1 := by
        have h2le : (2 : ℝ) ^ (((N : ℝ) + (α - (N : ℝ)) * s_t') / s_t') ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos one_le_two
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hs_t'_pos.le)
        have heq_r : ((N : ℝ) - ((N : ℝ) - 2) * q) + ((N : ℝ) + (α - (N : ℝ)) * s_t') / s_t' =
            (N : ℝ) + α - (N : ℝ) * p / t - ((N : ℝ) - 2) * q := by
          have hs_inv : s_t'⁻¹ = 1 - p / t := by simp [s_t', s_t]
          calc ((N : ℝ) - ((N : ℝ) - 2) * q) + ((N : ℝ) + (α - (N : ℝ)) * s_t') / s_t'
              = (N : ℝ) - ((N : ℝ) - 2) * q + (N : ℝ) * s_t'⁻¹ + (α - (N : ℝ)) := by
                field_simp [hs_t'_pos.ne']; ring
            _ = _ := by rw [hs_inv]; ring
        rw [Real.mul_rpow zero_le_two hr₀.le, ← mul_assoc, mul_comm (r ^ _), mul_assoc,
          ← Real.rpow_add hr₀, heq_r]
        exact (mul_le_mul h2le (Real.rpow_le_one hr₀.le (by linarith) h4_t.le)
          (Real.rpow_nonneg hr₀.le _) zero_le_one).trans_eq (one_mul _)
      calc r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) * ∫ y in Q₃, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y
          ≤ (r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) *
              (2 * r) ^ (((N : ℝ) + (α - (N : ℝ)) * s_t') / s_t')) *
              ((2 : ℝ) ^ ((N : ℝ) - α) * B_u8 ^ p * I_ext3 ^ (1 / s_t')) :=
            (mul_le_mul_of_nonneg_left
              (h_mono.trans (mul_le_mul_of_nonneg_left h_hol_le (by positivity)))
              hrq_nn).trans_eq (by ring)
        _ ≤ 1 * ((2 : ℝ) ^ ((N : ℝ) - α) * B_u8 ^ p * I_ext3 ^ (1 / s_t')) :=
            mul_le_mul_of_nonneg_right hrpow_bd (by positivity)
        _ ≤ C_3 := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · obtain ⟨h_hol_int, h_hol_le⟩ := setIntegral_norm_rpow_mul_ball4_le hQ₃_m Set.sdiff_subset
        (s := α - (N : ℝ)) hN hs_t'_conj hgt hg_meas hg_nn (Real.rpow_nonneg hB_u8_nn p)
        hB_u4_p.1 hB_u4_p.2
      have h_mono : ∫ y in Q₃, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y ≤
          (2 : ℝ) ^ ((N : ℝ) - α) * ∫ y in Q₃, g y * ‖y‖ ^ (α - (N : ℝ)) := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hint_b4.mono_set Set.sdiff_subset)
          (h_hol_int.const_mul _) hQ₃_m hpt3
      calc r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) * ∫ y in Q₃, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y
          ≤ 1 * ((2 : ℝ) ^ ((N : ℝ) - α) * B_u8 ^ p * I_ball3 ^ (1 / s_t')) := mul_le_mul hrq_le1
              ((h_mono.trans
                (mul_le_mul_of_nonneg_left h_hol_le (by positivity))).trans_eq (by ring))
              (setIntegral_nonneg hQ₃_m fun _ _ ↦
                mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg_nn _))
              zero_le_one
        _ ≤ C_3 := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hI₄ :
      r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) * ∫ y in Q₄, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y ≤
        C_4 := by
    have h_ker4 : ∀ y ∈ Q₄, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y ≤
        (16 : ℝ) ^ ((N : ℝ) - α) * r ^ (α - (N : ℝ)) * g y := fun y hy ↦ by
      have hy16 : ‖y‖ < r / 16 := mem_ball_zero_iff.mp hy
      have hrz_ge : r / 8 ≤ ‖r • z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr₀.le]; nlinarith [hzn.1]
      have hdist : r / 16 ≤ ‖r • z - y‖ := by
        have := norm_add_le (r • z - y) y; rw [sub_add_cancel] at this; linarith
      have hk1 : ‖r • z - y‖ ^ (α - (N : ℝ)) ≤ (16 : ℝ) ^ ((N : ℝ) - α) * r ^ (α - (N : ℝ)) := by
        calc ‖r • z - y‖ ^ (α - (N : ℝ)) ≤ (r / 16) ^ (α - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hdist (by linarith)
          _ = (16 : ℝ) ^ ((N : ℝ) - α) * r ^ (α - (N : ℝ)) := by
              rw [div_eq_mul_inv, mul_comm r, Real.mul_rpow (by norm_num) hr₀.le,
                ← Real.rpow_neg_one (16 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
              congr 2; ring
      exact mul_le_mul_of_nonneg_right hk1 (hg_nn y)
    have h_eLp4 := (eLpNorm_indicator_mono_subset (ball_subset_ball (by linarith) :
      Q₄ ⊆ ball 0 8) huPos_meas hQ₄_m _).trans hB_u8_bd
    have h_eLp_g4 := eLpNorm_rpow_indicator_le (R_bound := r) (ball_subset_ball (by linarith)) hQ₄_m
      huPos_meas (fun y _ ↦ huPos_nn y) ht_pos hp₀ one_pos (by linarith) hB_u8_nn h_eLp4
    let B_g4 : ℝ := (B_u8 * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) r) ^
      (1 / (p * 1) - 1 / t)) ^ p
    change eLpNorm (Q₄.indicator g) (ENNReal.ofReal 1) volume ≤ ENNReal.ofReal B_g4 at h_eLp_g4
    obtain ⟨hint_g4_one, h_int_g4⟩ := integrable_rpow_and_integral_le_of_eLpNorm (S := Q₄) hQ₄_m
      hg_meas (fun y _ ↦ hg_nn y) (r := 1) (C := B_g4) one_pos
      (by dsimp [B_g4]; positivity) h_eLp_g4
    have hint_g4 : IntegrableOn g Q₄ volume :=
      hint_g4_one.congr (ae_of_all _ fun y ↦ Real.rpow_one (g y))
    have h_g4_eq : ∫ y in Q₄, g y ≤ B_u8 ^ p * V₁ ^ (1 - p / t) * r ^ ((N : ℝ) * (1 - p / t)) := by
      have hvol_r : volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) r) = r ^ (N : ℝ) * V₁ := by
        rw [Measure.real_def, Measure.addHaar_ball_of_pos volume 0 hr₀, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hr₀.le _), finrank_euclideanSpace_fin,
          Real.rpow_natCast]
        rfl
      have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
      rw [setIntegral_congr_fun hQ₄_m fun y _ ↦ (Real.rpow_one (g y)).symm]
      refine h_int_g4.trans_eq ?_
      dsimp [B_g4]
      rw [hvol_r, Real.rpow_one, Real.mul_rpow hB_u8_nn
          (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hr₀.le _) hV₁_nn) _),
        Real.mul_rpow (Real.rpow_nonneg hr₀.le _) hV₁_nn,
        Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg hr₀.le _) _)
          (Real.rpow_nonneg hV₁_nn _),
        ← Real.rpow_mul (Real.rpow_nonneg hr₀.le _),
        ← Real.rpow_mul hr₀.le, ← Real.rpow_mul hV₁_nn,
        show (1 / (p * 1) - 1 / t) * p = 1 - p / t by field_simp [hp₀.ne', ht_pos.ne']]
      ring
    have h_mono : ∫ y in Q₄, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y ≤
        ((16 : ℝ) ^ ((N : ℝ) - α) * r ^ (α - (N : ℝ))) * ∫ y in Q₄, g y := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hint_b4.mono_set (ball_subset_ball (by linarith)))
        (hint_g4.const_mul _) hQ₄_m h_ker4
    have hrpow_4 : r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) *
        (r ^ (α - (N : ℝ)) * r ^ ((N : ℝ) * (1 - p / t))) ≤ 1 := by
      rw [← Real.rpow_add hr₀, ← Real.rpow_add hr₀,
        show (N : ℝ) - ((N : ℝ) - 2) * q + (α - (N : ℝ) + (N : ℝ) * (1 - p / t)) =
          (N : ℝ) + α - (N : ℝ) * p / t - ((N : ℝ) - 2) * q by ring]
      exact Real.rpow_le_one hr₀.le (by linarith) h4_t.le
    calc r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) * ∫ y in Q₄, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y
        ≤ (r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) * (r ^ (α - (N : ℝ)) * r ^ ((N : ℝ) * (1 - p / t)))) *
            C_4 := (mul_le_mul_of_nonneg_left (h_mono.trans (mul_le_mul_of_nonneg_left h_g4_eq
              (by positivity))) hrq_nn).trans_eq (by dsimp [C_4]; ring)
      _ ≤ 1 * C_4 := mul_le_mul_of_nonneg_right hrpow_4 (by dsimp [C_4]; positivity)
      _ = C_4 := one_mul _
  exact add_le_add hI₃ hI₄

private lemma riesz_rescale_Q1234 {N : ℕ} {α p q M_out C_far8 t : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1) (ht₁ : 1 < t) (hp_lt_t : p < t)
    (h4_t : 0 < (N : ℝ) + α - (N : ℝ) * p / t - ((N : ℝ) - 2) * q)
    (hne_t : 1 - p / t ≠ ((N : ℝ) - α) / (N : ℝ)) (hM_out_nn : 0 ≤ M_out)
    (hu_nn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x) (hu_meas : Measurable u)
    (hu_ri : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → IsRieszIntegrableAt α (fun y ↦ u y ^ p) x)
    (hu_out : ∀ x : EuclideanSpace ℝ (Fin N), 1 / 2 ≤ ‖x‖ → |u x| ≤ M_out)
    (huPos_b8 : MemLp (fun y : EuclideanSpace ℝ (Fin N) ↦ max (u y) 0)
      (ENNReal.ofReal t) (volume.restrict (ball 0 8)))
    (hC_far8_nn : 0 ≤ C_far8)
    (hC_far8 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4,
      let g_far : EuclideanSpace ℝ (Fin N) → ℝ :=
        (ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ.indicator (fun y ↦ max (u y) 0 ^ p)
      IsRieszIntegrableAt α g_far x ∧ rieszPotentialReal α g_far x ≤ C_far8) :
    let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
    ∃ C_R0 ≥ 0, ∀ (r : ℝ) (z : EuclideanSpace ℝ (Fin N)),
      0 < r → r ≤ 1 / 8 → z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8) →
      r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) *
        rieszPotentialReal α (fun y ↦ uPos y ^ p) (r • z) ≤
        C_R0 + r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) *
          ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) (4 * r) \ ball 0 (r / 16),
            ‖r • z - y‖ ^ (α - (N : ℝ)) * uPos y ^ p := by
  obtain ⟨hNpos, _, _, _, _, _⟩ := dim_propsPA hN
  let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ uPos y ^ p
  have huPos_meas : Measurable uPos := hu_meas.max measurable_const
  have huPos_nn : ∀ y, 0 ≤ uPos y := fun y ↦ le_max_right _ _
  have huPos_eq : ∀ y ≠ 0, uPos y = u y := fun y hy ↦ max_eq_left (hu_nn y hy)
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ Real.rpow_nonneg (huPos_nn y) p
  have hB8_lt : eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 8).indicator uPos)
      (ENNReal.ofReal t) volume < ⊤ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
    exact huPos_b8.eLpNorm_lt_top
  let B_u8 : ℝ := (eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin N)) 8).indicator uPos)
    (ENNReal.ofReal t) volume).toReal
  obtain ⟨C_34, hC_34_nn, hQ34⟩ := riesz_rescale_Q34 hN hα₀ hαN hp₀ hq₀ hq₁ ht₁ hp_lt_t
    h4_t hne_t ENNReal.toReal_nonneg huPos_meas huPos_nn (ENNReal.ofReal_toReal hB8_lt.ne).ge
  let C_2 : ℝ := M_out ^ p * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 8)
  refine ⟨C_far8 + C_2 + C_34, by dsimp [C_2]; positivity, fun r z hr₀ hr₁ hz ↦ ?_⟩
  have hzn : 1 / 8 ≤ ‖z‖ ∧ ‖z‖ < 2 := ⟨by simpa [mem_ball_zero_iff, not_lt] using hz.2,
    mem_ball_zero_iff.mp hz.1⟩
  have hrz_ne : r • z ≠ 0 := smul_ne_zero hr₀.ne' (norm_ne_zero_iff.mp (by linarith))
  have hrz_b4 : r • z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr₀.le]; nlinarith
  have huPos_ae : g =ᵐ[volume] (fun y ↦ u y ^ p) :=
    (ae_ne_zeroPA hNpos).mono fun y hy ↦ by dsimp only [g]; rw [huPos_eq y hy]
  have hint_ri := (isRieszIntegrableAt_iff _ _ _).mp
    (isRieszIntegrableAt_congr_ae huPos_ae.symm (hu_ri (r • z) hrz_ne))
  let Q₁ : Set (EuclideanSpace ℝ (Fin N)) := (ball 0 8)ᶜ
  let Q₂ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 8 \ ball 0 4
  let Q₃ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 4 \ ball 0 (4 * r)
  let Q₄ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 (r / 16)
  let Q₅ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 (4 * r) \ ball 0 (r / 16)
  have h45_u : Q₄ ∪ Q₅ = ball (0 : EuclideanSpace ℝ (Fin N)) (4 * r) :=
    Set.union_sdiff_cancel (ball_subset_ball (by linarith))
  have h345_u : (Q₄ ∪ Q₅) ∪ Q₃ = ball (0 : EuclideanSpace ℝ (Fin N)) 4 := by
    rw [h45_u]; exact Set.union_sdiff_cancel (ball_subset_ball (by linarith))
  have h2345_u : ((Q₄ ∪ Q₅) ∪ Q₃) ∪ Q₂ = ball (0 : EuclideanSpace ℝ (Fin N)) 8 := by
    rw [h345_u]; exact Set.union_sdiff_cancel (ball_subset_ball (by norm_num))
  have h_split : rieszPotentialReal α g (r • z) =
      (∫ y in Q₁, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y) +
      (∫ y in Q₂, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y) +
      (∫ y in Q₃, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y) +
      (∫ y in Q₄, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y) +
      (∫ y in Q₅, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y) := by
    rw [rieszPotentialReal_def, ← setIntegral_univ,
      ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin N)) 8),
      setIntegral_union disjoint_compl_right measurableSet_ball.compl
        hint_ri.integrableOn hint_ri.integrableOn]
    conv_lhs =>
      arg 1; rw [← h2345_u,
        setIntegral_union (by rw [h345_u]; exact disjoint_sdiff_self_right)
          (measurableSet_ball.diff measurableSet_ball) hint_ri.integrableOn hint_ri.integrableOn,
        setIntegral_union (by rw [h45_u]; exact disjoint_sdiff_self_right)
          (measurableSet_ball.diff measurableSet_ball) hint_ri.integrableOn hint_ri.integrableOn,
        setIntegral_union disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
          hint_ri.integrableOn hint_ri.integrableOn]
    dsimp [Q₁]; ring
  have hrq_exp : 0 < (N : ℝ) - ((N : ℝ) - 2) * q := by nlinarith
  have hrq_le1 : r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) ≤ 1 :=
    Real.rpow_le_one hr₀.le (by linarith) hrq_exp.le
  have hI₁ : r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) *
      ∫ y in Q₁, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y ≤ C_far8 := by
    have h1 : ∫ y in Q₁, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y ≤ C_far8 := by
      rw [← integral_indicator measurableSet_ball.compl]
      calc ∫ y, Q₁.indicator (fun y ↦ ‖r • z - y‖ ^ (α - (N : ℝ)) * g y) y
          = rieszPotentialReal α (Q₁.indicator g) (r • z) := by
            rw [rieszPotentialReal_def]
            exact integral_congr_ae (ae_of_all _ fun y ↦ by by_cases hy : y ∈ Q₁ <;> simp [hy])
        _ ≤ C_far8 := (hC_far8 (r • z) hrz_b4).2
    exact (mul_le_mul hrq_le1 h1 (setIntegral_nonneg measurableSet_ball.compl fun y _ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg_nn y)) zero_le_one).trans_eq (one_mul _)
  have hI₂ : r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) *
      ∫ y in Q₂, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y ≤ C_2 := by
    have hpt2 : ∀ y ∈ Q₂, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y ≤ M_out ^ p := fun y hy ↦ by
      have hy4 : 4 ≤ ‖y‖ := by simpa [Q₂, mem_ball_zero_iff, not_lt] using hy.2
      have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hrz_norm : ‖r • z‖ < 1 / 4 := by rw [norm_smul, Real.norm_of_nonneg hr₀.le]; nlinarith
      have hdist : 1 ≤ ‖r • z - y‖ := by
        have := norm_add_le (y - r • z) (r • z); rw [sub_add_cancel, norm_sub_rev] at this; linarith
      have hgy : g y ≤ M_out ^ p := by
        dsimp [g]; rw [huPos_eq y hy_ne]
        exact Real.rpow_le_rpow (hu_nn y hy_ne) ((le_abs_self _).trans (hu_out y (by linarith)))
          hp₀.le
      exact (mul_le_mul ((Real.rpow_le_rpow_of_nonpos zero_lt_one hdist (by linarith)).trans_eq
        (Real.one_rpow _)) hgy (hg_nn y) zero_le_one).trans_eq (one_mul _)
    have h1 : ∫ y in Q₂, ‖r • z - y‖ ^ (α - (N : ℝ)) * g y ≤ M_out ^ p * volume.real Q₂ := by
      have hQ₂_fin : volume Q₂ ≠ ⊤ :=
        (measure_ball_lt_top.trans_le' (measure_mono Set.sdiff_subset)).ne
      simpa [smul_eq_mul, mul_comm] using setIntegral_mono_on hint_ri.integrableOn
        (integrableOn_const (hs := hQ₂_fin)) (measurableSet_ball.diff measurableSet_ball) hpt2
    have hvol2 := measureReal_mono (Set.sdiff_subset : Q₂ ⊆ ball 0 8)
      (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 8)).ne
    exact (mul_le_mul hrq_le1
      (h1.trans (mul_le_mul_of_nonneg_left hvol2 (Real.rpow_nonneg hM_out_nn p)))
      (setIntegral_nonneg (measurableSet_ball.diff measurableSet_ball) fun y _ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg_nn y)) zero_le_one).trans_eq (one_mul _)
  have hI₃₄ := hQ34 r z hr₀ hr₁ hz hint_ri.integrableOn
  rw [h_split, mul_add, mul_add, mul_add, mul_add]; linarith

private lemma riesz_rescale_bound {N : ℕ} {α p q k M_out C_far8 t : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1) (hreg : IsSubcriticalDiracRegime N α p q)
    (ht₁ : 1 < t) (hp_lt_t : p < t)
    (h4_t : 0 < (N : ℝ) + α - (N : ℝ) * p / t - ((N : ℝ) - 2) * q)
    (hne_t : 1 - p / t ≠ ((N : ℝ) - α) / (N : ℝ)) (hM_out_nn : 0 ≤ M_out)
    (hu_nn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x) (hu_meas : Measurable u)
    (hu_ri : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → IsRieszIntegrableAt α (fun y ↦ u y ^ p) x)
    (hu_out : ∀ x : EuclideanSpace ℝ (Fin N), 1 / 2 ≤ ‖x‖ → |u x| ≤ M_out)
    (heq_gp : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      u x = greenPotential (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) x +
        k * greenKernel x)
    (hv_cont : ContinuousOn (greenPotential
      (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q)) ({0}ᶜ))
    (hv_nn : ∀ x, 0 ≤ greenPotential
      (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) x)
    (huPos_b8 : MemLp (fun y : EuclideanSpace ℝ (Fin N) ↦ max (u y) 0)
      (ENNReal.ofReal t) (volume.restrict (ball 0 8)))
    (hC_far8_nn : 0 ≤ C_far8)
    (hC_far8 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4,
      let g_far : EuclideanSpace ℝ (Fin N) → ℝ :=
        (ball (0 : EuclideanSpace ℝ (Fin N)) 8)ᶜ.indicator (fun y ↦ max (u y) 0 ^ p)
      IsRieszIntegrableAt α g_far x ∧ rieszPotentialReal α g_far x ≤ C_far8) :
    let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
    let f : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
    let v_r : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun r w ↦ r ^ ((N : ℝ) - 2) * greenPotential f (r • w)
    let U_r : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun r w ↦ v_r r w + |k| * newtonianConst N * (16 : ℝ) ^ ((N : ℝ) - 2)
    let W_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 4 \ ball 0 (1 / 16)
    let Z_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 2 \ ball 0 (1 / 8)
    ∃ C_R0 ≥ 0, ∀ r : ℝ, 0 < r → r ≤ 1 / 8 →
      Measurable (U_r r) ∧ (∀ w, 0 ≤ U_r r w) ∧ (∃ M_U : ℝ, ∀ w ∈ W_ann, |U_r r w ^ p| ≤ M_U) ∧
      ∀ z ∈ Z_ann,
        (∀ w ∈ W_ann, r ^ ((N : ℝ) - 2) * uPos (r • w) ≤ U_r r w) ∧
        IsRieszIntegrableAt α (W_ann.indicator (fun w ↦ U_r r w ^ p)) z ∧
        r ^ (N : ℝ) * f (r • z) ≤ (C_R0 + (TauCeti.rieszPotential volume α
          (W_ann.indicator (fun w ↦ U_r r w ^ p)) z).toReal) * U_r r z ^ q := by
  obtain ⟨hNpos, _, _, hN2, _, _⟩ := dim_propsPA hN
  obtain ⟨hpq_crit, _⟩ := (isSubcriticalDiracRegime_iff N α p q).mp hreg
  obtain ⟨C_R0, hC_R0_nn, hQ1234⟩ := riesz_rescale_Q1234 hN hα₀ hαN hp₀ hq₀ hq₁ ht₁ hp_lt_t
    h4_t hne_t hM_out_nn hu_nn hu_meas hu_ri hu_out huPos_b8 hC_far8_nn hC_far8
  let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
  let v : EuclideanSpace ℝ (Fin N) → ℝ := greenPotential f
  let W_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 4 \ ball 0 (1 / 16)
  let Z_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 2 \ ball 0 (1 / 8)
  let C_k : ℝ := |k| * newtonianConst N
  have hC_k_nn : 0 ≤ C_k := mul_nonneg (abs_nonneg k) (newtonianConst_pos hN).le
  have huPos_meas : Measurable uPos := hu_meas.max measurable_const
  have huPos_nn : ∀ y, 0 ≤ uPos y := fun y ↦ le_max_right _ _
  have huPos_eq : ∀ y ≠ 0, uPos y = u y := fun y hy ↦ max_eq_left (hu_nn y hy)
  have hv_meas : Measurable v := measurable_of_continuousOn_compl_zeroPA hv_cont
  refine ⟨C_R0, hC_R0_nn, fun r hr₀ hr₁ ↦ ?_⟩
  let v_r : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦ r ^ ((N : ℝ) - 2) * v (r • w)
  let U_r : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦ v_r w + C_k * (16 : ℝ) ^ ((N : ℝ) - 2)
  have hUr_nn : ∀ w, 0 ≤ U_r w := fun w ↦ add_nonneg (mul_nonneg (Real.rpow_nonneg hr₀.le _)
    (hv_nn _)) (mul_nonneg hC_k_nn (Real.rpow_nonneg (by norm_num) _))
  have hUr_meas : Measurable U_r :=
    ((hv_meas.comp (measurable_id.const_smul r)).const_mul _).add measurable_const
  obtain ⟨M_U, hM_U⟩ : ∃ M_U : ℝ, ∀ w ∈ W_ann, |U_r w ^ p| ≤ M_U := by
    let K_W : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 4 \ ball 0 (1 / 16)
    have hK_sub : K_W ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun w hw ↦
      mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
        have : 1 / 16 ≤ ‖w‖ := by simpa [mem_ball_zero_iff, not_lt] using hw.2
        linarith))
    have hvr_cont : ContinuousOn U_r K_W :=
      (continuousOn_const.mul (hv_cont.comp (continuous_const_smul r).continuousOn
        fun w hw ↦ mem_compl_singleton_iff.mpr (smul_ne_zero hr₀.ne'
          (mem_compl_singleton_iff.mp (hK_sub hw))))).add continuousOn_const
    obtain ⟨M_U, hM_U⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 4).diff
      (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin N))) (ε := 1 / 16)))
      |>.exists_bound_of_continuousOn (fun w hw ↦ (hvr_cont w hw).rpow_const (Or.inr hp₀.le))
    exact ⟨M_U, fun w hw ↦ by
      simpa [Real.norm_eq_abs] using hM_U w ⟨ball_subset_closedBall hw.1, hw.2⟩⟩
  refine ⟨hUr_meas, hUr_nn, ⟨M_U, hM_U⟩, fun z hz ↦ ?_⟩
  have hu_le_Ur : ∀ w ∈ W_ann, r ^ ((N : ℝ) - 2) * uPos (r • w) ≤ U_r w := fun w hw ↦ by
    have hw16 : 1 / 16 ≤ ‖w‖ := by simpa [W_ann, mem_ball_zero_iff, not_lt] using hw.2
    have hrw_ne : r • w ≠ 0 := smul_ne_zero hr₀.ne' (norm_ne_zero_iff.mp (by linarith))
    have hk1 : k * greenKernel (r • w) ≤ C_k * ‖r • w‖ ^ (2 - (N : ℝ)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self k) (greenKernel_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left (greenKernel_le_newtonianKernel hN _) (abs_nonneg k)).trans_eq
          (by rw [newtonianKernel_eq_newtonianConst_mul]; dsimp [C_k]; ring))
    have hpow_rw : r ^ ((N : ℝ) - 2) * ‖r • w‖ ^ (2 - (N : ℝ)) = ‖w‖ ^ (2 - (N : ℝ)) := by
      rw [norm_smul, Real.norm_of_nonneg hr₀.le, Real.mul_rpow hr₀.le (norm_nonneg w), ← mul_assoc,
        ← Real.rpow_add hr₀, show (N : ℝ) - 2 + (2 - (N : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
    have hw_pow : ‖w‖ ^ (2 - (N : ℝ)) ≤ (16 : ℝ) ^ ((N : ℝ) - 2) :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hw16 (by linarith)).trans_eq (by
        rw [one_div, ← Real.rpow_neg_one (16 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
        congr 1; ring)
    have hker_le : r ^ ((N : ℝ) - 2) * (k * greenKernel (r • w)) ≤ C_k * (16 : ℝ) ^ ((N : ℝ) - 2) :=
      (mul_le_mul_of_nonneg_left hk1 (Real.rpow_nonneg hr₀.le _)).trans
        ((by rw [← mul_assoc, mul_comm (r ^ _), mul_assoc, hpow_rw] :
          r ^ ((N : ℝ) - 2) * (C_k * ‖r • w‖ ^ (2 - (N : ℝ))) = C_k * ‖w‖ ^ (2 - (N : ℝ))) ▸
          mul_le_mul_of_nonneg_left hw_pow hC_k_nn)
    rw [huPos_eq _ hrw_ne, heq_gp _ hrw_ne, mul_add]; exact add_le_add_right hker_le _
  have hW_m : MeasurableSet W_ann := measurableSet_ball.diff measurableSet_ball
  have hW_int_on : IntegrableOn (fun w ↦ ‖z - w‖ ^ (α - (N : ℝ)) * U_r w ^ p) W_ann volume :=
    integrableOn_norm_sub_rpow_mul_bdd (S := W_ann) Set.sdiff_subset hW_m (hUr_meas.pow_const p)
      hM_U (s := α - (N : ℝ)) (by linarith) z
  have hW_int : IsRieszIntegrableAt α (W_ann.indicator (fun w ↦ U_r w ^ p)) z := by
    rw [isRieszIntegrableAt_iff]
    exact (hW_int_on.integrable_indicator hW_m).congr (ae_of_all _ fun w ↦ by
      by_cases hw : w ∈ W_ann <;> simp [hw])
  refine ⟨hu_le_Ur, hW_int, ?_⟩
  have hzW : z ∈ W_ann := ⟨ball_subset_ball (by norm_num) hz.1, fun h16 ↦
    hz.2 (ball_subset_ball (by norm_num) h16)⟩
  have hzn : 1 / 8 ≤ ‖z‖ := by simpa [Z_ann, mem_ball_zero_iff, not_lt] using hz.2
  have hQ₅_eq : r • W_ann = ball (0 : EuclideanSpace ℝ (Fin N)) (4 * r) \ ball 0 (r / 16) := by
    dsimp [W_ann]; rw [smul_annulus hr₀, show r * (1 / 16) = r / 16 by ring, mul_comm r 4]
  have hchg := MeasureTheory.Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖r • z - y‖ ^ (α - (N : ℝ)) * uPos y ^ p) W_ann hr₀
  rw [hQ₅_eq, finrank_euclideanSpace_fin, smul_eq_mul] at hchg
  have h_smul_eq : ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) (4 * r) \ ball 0 (r / 16),
      ‖r • z - y‖ ^ (α - (N : ℝ)) * uPos y ^ p = r ^ (α - ((N : ℝ) - 2) * p) *
        ∫ w in W_ann, ‖z - w‖ ^ (α - (N : ℝ)) * (r ^ ((N : ℝ) - 2) * uPos (r • w)) ^ p := by
    rw [← (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero N hr₀.ne')).mp hchg, ← integral_const_mul,
      ← integral_const_mul]
    refine setIntegral_congr_fun hW_m fun w _ ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr₀.le, Real.mul_rpow hr₀.le (norm_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg hr₀.le _) (huPos_nn _), ← Real.rpow_mul hr₀.le,
      ← Real.rpow_natCast r N]
    calc r ^ (N : ℝ) * (r ^ (α - (N : ℝ)) * ‖z - w‖ ^ (α - (N : ℝ)) * uPos (r • w) ^ p)
        = (r ^ (N : ℝ) * r ^ (α - (N : ℝ))) *
            (‖z - w‖ ^ (α - (N : ℝ)) * uPos (r • w) ^ p) := by ring
      _ = _ := by
          rw [← Real.rpow_add hr₀, show (N : ℝ) + (α - (N : ℝ)) =
            (α - ((N : ℝ) - 2) * p) + (((N : ℝ) - 2) * p) by ring, Real.rpow_add hr₀]; ring
  have h_mono_W : ∫ w in W_ann, ‖z - w‖ ^ (α - (N : ℝ)) * (r ^ ((N : ℝ) - 2) * uPos (r • w)) ^ p ≤
      ∫ w in W_ann, ‖z - w‖ ^ (α - (N : ℝ)) * U_r w ^ p := by
    have hint_lhs : IntegrableOn
        (fun w ↦ ‖z - w‖ ^ (α - (N : ℝ)) * (r ^ ((N : ℝ) - 2) * uPos (r • w)) ^ p)
        W_ann volume := by
      refine hW_int_on.mono' (((continuous_const.sub continuous_id).norm.measurable.pow_const _).mul
        (((huPos_meas.comp (measurable_id.const_smul r)).const_mul _).pow_const p)
        |>.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem hW_m] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg (z - w)) _)
        (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hr₀.le _) (huPos_nn _)) p))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hr₀.le _)
        (huPos_nn _)) (hu_le_Ur w hw) hp₀.le) (Real.rpow_nonneg (norm_nonneg _) _)
    exact setIntegral_mono_on hint_lhs hW_int_on hW_m fun w hw ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hr₀.le _) (huPos_nn _))
        (hu_le_Ur w hw) hp₀.le) (Real.rpow_nonneg (norm_nonneg _) _)
  have h_riesz_eq : ∫ w in W_ann, ‖z - w‖ ^ (α - (N : ℝ)) * U_r w ^ p =
      (TauCeti.rieszPotential volume α (W_ann.indicator (fun w ↦ U_r w ^ p)) z).toReal := by
    rw [← rieszPotentialReal_eq_toReal_rieszPotential hNpos
      (ae_of_all _ fun w ↦ Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (hUr_nn _) p) w)
      hW_int, rieszPotentialReal_def, ← integral_indicator hW_m]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by by_cases hw : w ∈ W_ann <;> simp [hw])
  have hrpq_exp : 0 < (N : ℝ) + α - ((N : ℝ) - 2) * (p + q) := by
    have := (lt_div_iff₀ hN2).mp hpq_crit; linarith
  have hr_sub_le1 : r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) * r ^ (α - ((N : ℝ) - 2) * p) ≤ 1 := by
    rw [← Real.rpow_add hr₀, show (N : ℝ) - ((N : ℝ) - 2) * q + (α - ((N : ℝ) - 2) * p) =
      (N : ℝ) + α - ((N : ℝ) - 2) * (p + q) by ring]
    exact Real.rpow_le_one hr₀.le (by linarith) hrpq_exp.le
  have hI_tot : r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) *
      rieszPotentialReal α (fun y ↦ uPos y ^ p) (r • z) ≤
      C_R0 + (TauCeti.rieszPotential volume α (W_ann.indicator (fun w ↦ U_r w ^ p)) z).toReal := by
    have hQ₅ : r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) *
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) (4 * r) \ ball 0 (r / 16),
          ‖r • z - y‖ ^ (α - (N : ℝ)) * uPos y ^ p ≤
        (TauCeti.rieszPotential volume α (W_ann.indicator (fun w ↦ U_r w ^ p)) z).toReal := by
      rw [h_smul_eq, ← mul_assoc]
      exact (mul_le_mul hr_sub_le1 (h_mono_W.trans_eq h_riesz_eq) (setIntegral_nonneg hW_m fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (mul_nonneg
          (Real.rpow_nonneg hr₀.le _) (huPos_nn _)) p)) zero_le_one).trans_eq (one_mul _)
    exact (hQ1234 r z hr₀ hr₁ hz).trans (add_le_add_right hQ₅ _)
  have huPos_ae : (fun y ↦ uPos y ^ p) =ᵐ[volume] (fun y ↦ u y ^ p) :=
    (ae_ne_zeroPA hNpos).mono fun y hy ↦ by dsimp only; rw [huPos_eq y hy]
  have h_fac : r ^ (N : ℝ) * f (r • z) =
      (r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) * rieszPotentialReal α (fun y ↦ uPos y ^ p) (r • z)) *
        (r ^ ((N : ℝ) - 2) * uPos (r • z)) ^ q := by
    dsimp [f]
    rw [← huPos_eq _ (smul_ne_zero hr₀.ne' (norm_ne_zero_iff.mp (by linarith))),
      ← rieszPotentialReal_congr_ae huPos_ae,
      Real.mul_rpow (Real.rpow_nonneg hr₀.le _) (huPos_nn _), ← Real.rpow_mul hr₀.le]
    have h1 : r ^ ((N : ℝ) - ((N : ℝ) - 2) * q) * r ^ (((N : ℝ) - 2) * q) = r ^ (N : ℝ) := by
      rw [← Real.rpow_add hr₀]; congr 1; ring
    conv_lhs => rw [← h1]
    ring
  rw [h_fac]
  exact mul_le_mul hI_tot (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hr₀.le _)
    (huPos_nn _)) (hu_le_Ur z hzW) hq₀.le) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hr₀.le _)
    (huPos_nn _)) q) (add_nonneg hC_R0_nn ENNReal.toReal_nonneg)

end RescaledEstimate

section ScaleInvariantBoundMain

private def bootAnn {N : ℕ} (M_step k : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  ball 0 (15 / 8 - (k : ℝ) / (8 * (M_step : ℝ))) \
    ball 0 (3 / 16 + (k : ℝ) / (16 * (M_step : ℝ)))

private lemma bootAnn_measurableSet {N : ℕ} (M_step k : ℕ) :
    MeasurableSet (bootAnn (N := N) M_step k) :=
  measurableSet_ball.diff measurableSet_ball

private lemma bootAnn_mono {N : ℕ} (M_step : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    bootAnn (N := N) M_step k₂ ⊆ bootAnn (N := N) M_step k₁ := fun w hw ↦ by
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
  have hM : (0 : ℝ) ≤ M_step := by positivity
  refine ⟨ball_subset_ball ?_ hw.1, fun h1 ↦ hw.2 (ball_subset_ball ?_ h1)⟩ <;> gcongr

private lemma bootAnn_subset_Z {N : ℕ} {M_step k : ℕ} :
    bootAnn (N := N) M_step k ⊆ ball 0 2 \ ball 0 (1 / 8) := fun w hw ↦ by
  have hM : (0 : ℝ) ≤ M_step := by positivity
  refine ⟨ball_subset_ball ?_ hw.1, fun h1 ↦ hw.2 (ball_subset_ball ?_ h1)⟩
  · linarith [(by positivity : 0 ≤ (k : ℝ) / (8 * (M_step : ℝ)))]
  · linarith [(by positivity : 0 ≤ (k : ℝ) / (16 * (M_step : ℝ)))]

private lemma bootAnn_norm_bounds {N : ℕ} {M_step k : ℕ} {w : EuclideanSpace ℝ (Fin N)}
    (hw : w ∈ bootAnn M_step k) : 3 / 16 ≤ ‖w‖ ∧ ‖w‖ ≤ 31 / 16 := by
  have hM : (0 : ℝ) ≤ M_step := by positivity
  have h1 : ‖w‖ < 15 / 8 - (k : ℝ) / (8 * (M_step : ℝ)) := mem_ball_zero_iff.mp hw.1
  have h2 : 3 / 16 + (k : ℝ) / (16 * (M_step : ℝ)) ≤ ‖w‖ := by
    simpa [bootAnn, mem_ball_zero_iff, not_lt] using hw.2
  have hdiv1 : 0 ≤ (k : ℝ) / (8 * (M_step : ℝ)) :=
    div_nonneg (Nat.cast_nonneg k) (mul_nonneg (by norm_num) hM)
  have hdiv2 : 0 ≤ (k : ℝ) / (16 * (M_step : ℝ)) :=
    div_nonneg (Nat.cast_nonneg k) (mul_nonneg (by norm_num) hM)
  exact ⟨by linarith, by linarith⟩

private lemma bootAnn_dist_le {N : ℕ} {M_step : ℕ} (hM : 0 < M_step) (k : ℕ)
    {w z : EuclideanSpace ℝ (Fin N)}
    (hw : w ∈ bootAnn M_step (k + 1)) (hz : z ∉ bootAnn M_step k) :
    1 / (16 * (M_step : ℝ)) ≤ ‖w - z‖ := by
  have hM0 : (0 : ℝ) < M_step := by exact_mod_cast hM
  have hw1 : ‖w‖ < 15 / 8 - ((k : ℝ) + 1) / (8 * (M_step : ℝ)) := by
    simpa [bootAnn, mem_ball_zero_iff, Nat.cast_add, Nat.cast_one] using hw.1
  have hw2 : 3 / 16 + ((k : ℝ) + 1) / (16 * (M_step : ℝ)) ≤ ‖w‖ := by
    simpa [bootAnn, mem_ball_zero_iff, not_lt, Nat.cast_add, Nat.cast_one] using hw.2
  have hnot : ¬ (‖z‖ < 15 / 8 - (k : ℝ) / (8 * (M_step : ℝ)) ∧
      3 / 16 + (k : ℝ) / (16 * (M_step : ℝ)) ≤ ‖z‖) := fun h ↦
    hz ⟨mem_ball_zero_iff.mpr h.1, by simpa [mem_ball_zero_iff, not_lt] using h.2⟩
  have hstep1 : 1 / (8 * (M_step : ℝ)) =
      ((k : ℝ) + 1) / (8 * (M_step : ℝ)) - (k : ℝ) / (8 * (M_step : ℝ)) := by ring
  have hstep2 : 1 / (16 * (M_step : ℝ)) =
      ((k : ℝ) + 1) / (16 * (M_step : ℝ)) - (k : ℝ) / (16 * (M_step : ℝ)) := by ring
  have hhalf : 1 / (16 * (M_step : ℝ)) ≤ 1 / (8 * (M_step : ℝ)) := by
    gcongr; linarith
  rcases not_and_or.mp hnot with hz1 | hz2
  · have htri := norm_add_le (z - w) w; rw [sub_add_cancel, norm_sub_rev] at htri
    linarith [not_lt.mp hz1]
  · have htri := norm_add_le (w - z) z; rw [sub_add_cancel] at htri
    linarith [not_le.mp hz2]

private lemma mem_bootAnn_last_of_norm_eq_one {N M_step : ℕ} (hM : 0 < M_step)
    {w : EuclideanSpace ℝ (Fin N)} (hw : ‖w‖ = 1) : w ∈ bootAnn M_step M_step := by
  have hMne : (M_step : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨mem_ball_zero_iff.mpr ?_, fun h ↦ ?_⟩
  · rw [hw, show (M_step : ℝ) / (8 * (M_step : ℝ)) = 1 / 8 by field_simp [hMne]]
    norm_num
  · rw [mem_ball_zero_iff, hw, show (M_step : ℝ) / (16 * (M_step : ℝ)) = 1 / 16 by
      field_simp [hMne]] at h
    norm_num at h

private lemma boot_step_eLpNorm_f {N : ℕ} {α p q k C_R0 C_U1 δ_step : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {v_r : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {U_r : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p) (hq₀ : 0 < q) (_hq₁ : q < 1)
    (hreg : IsSubcriticalDiracRegime N α p q)
    (hC_R0_nn : 0 ≤ C_R0) (hC_U1_nn : 0 ≤ C_U1) (hδ_pos : 0 < δ_step)
    {A_src A_tgt : Set (EuclideanSpace ℝ (Fin N))}
    (hA_src_m : MeasurableSet A_src) (hA_tgt_m : MeasurableSet A_tgt)
    (hA_sub : A_tgt ⊆ A_src)
    (hA_src_Z : A_src ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8))
    (hdist : ∀ z ∈ A_tgt, ∀ w ∈ (ball (0 : EuclideanSpace ℝ (Fin N)) 4 \ ball 0 (1 / 16)) \ A_src,
      δ_step ≤ ‖z - w‖)
    {ε_s inv_m B_j : ℝ} (hε_pos : 0 < ε_s) (hε_α : ε_s ≤ (1 - α / (N : ℝ)) / 2)
    (hε_q : ε_s ≤ (1 - q) / 2) (hinv_pos : 0 < inv_m) (hinv_lt : inv_m < ((N : ℝ) - 2) / (N : ℝ))
    (hB_j_nn : 0 ≤ B_j)
    (hf_meas : Measurable f) (hf_nn : ∀ y ≠ 0, 0 ≤ f y)
    (hU_def : ∀ r w, U_r r w = v_r r w + |k| * newtonianConst N * (16 : ℝ) ^ ((N : ℝ) - 2))
    (hU_meas : ∀ r, 0 < r → r ≤ 1 / 8 → Measurable (U_r r))
    (hU_nn : ∀ r, 0 < r → r ≤ 1 / 8 → ∀ w, 0 ≤ U_r r w)
    (hU_intW : ∀ r, 0 < r → r ≤ 1 / 8 →
      IntegrableOn (fun w ↦ U_r r w ^ p) (ball 0 4 \ ball 0 (1 / 16)) volume ∧
        ∫ w in ball (0 : EuclideanSpace ℝ (Fin N)) 4 \ ball 0 (1 / 16), U_r r w ^ p ≤ C_U1)
    (hres : ∀ r, 0 < r → r ≤ 1 / 8 → ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8),
      IsRieszIntegrableAt α ((ball (0 : EuclideanSpace ℝ (Fin N)) 4 \ ball 0 (1 / 16)).indicator
        (fun w ↦ U_r r w ^ p)) z ∧
      r ^ (N : ℝ) * f (r • z) ≤ (C_R0 + (TauCeti.rieszPotential volume α
        ((ball (0 : EuclideanSpace ℝ (Fin N)) 4 \ ball 0 (1 / 16)).indicator
          (fun w ↦ U_r r w ^ p)) z).toReal) * U_r r z ^ q)
    (hv_bd : ∀ r, 0 < r → r ≤ 1 / 8 →
      eLpNorm (A_src.indicator (v_r r)) (ENNReal.ofReal inv_m⁻¹) volume ≤ ENNReal.ofReal B_j) :
    let r_f := (bootInvRf N α p q ε_s inv_m)⁻¹
    1 < r_f ∧ ∃ B_f ≥ 0, ∀ r, 0 < r → r ≤ 1 / 8 →
      eLpNorm (A_tgt.indicator (fun z ↦ r ^ (N : ℝ) * f (r • z)))
        (ENNReal.ofReal r_f) volume ≤ ENNReal.ofReal B_f := by
  obtain ⟨hNpos, _, hN0, hN2, _, _⟩ := dim_propsPA hN
  obtain ⟨hpq_crit, hp_crit⟩ := (isSubcriticalDiracRegime_iff N α p q).mp hreg
  let m : ℝ := inv_m⁻¹
  have hm_crit : (N : ℝ) / ((N : ℝ) - 2) < m :=
    (inv_div _ _).symm.trans_lt (inv_strictAnti₀ hinv_pos hinv_lt)
  have hm_gt1 : 1 < m := lt_trans ((one_lt_div hN2).mpr (by linarith)) hm_crit
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt1
  let inv_s : ℝ := max (p * inv_m) (α / (N : ℝ) + ε_s)
  let s : ℝ := inv_s⁻¹
  have hαN_lt1 : α / (N : ℝ) + ε_s < 1 := by
    have : α / (N : ℝ) < 1 := (div_lt_one hN0).mpr hαN
    linarith
  have hpm_lt1 : p * inv_m < 1 := by
    have h1 : p * inv_m < ((N : ℝ) / ((N : ℝ) - 2)) * (((N : ℝ) - 2) / (N : ℝ)) :=
      mul_lt_mul' hp_crit.le hinv_lt hinv_pos.le (div_pos hN0 hN2)
    rwa [show ((N : ℝ) / ((N : ℝ) - 2)) * (((N : ℝ) - 2) / (N : ℝ)) = 1 by
      field_simp [hN0.ne', hN2.ne']] at h1
  have hinv_s_gt : α / (N : ℝ) < inv_s :=
    lt_of_lt_of_le (lt_add_of_pos_right _ hε_pos) (le_max_right _ _)
  have hinv_s_lt1 : inv_s < 1 := max_lt hpm_lt1 hαN_lt1
  have hs_gt1 : 1 < s := (one_lt_inv₀ (lt_trans (div_pos hα₀ hN0) hinv_s_gt)).mpr hinv_s_lt1
  have hps_le_m : p * s ≤ m := by
    calc p * s = p / inv_s := (div_eq_mul_inv p inv_s).symm
      _ ≤ p / (p * inv_m) := div_le_div_of_nonneg_left hp₀.le (mul_pos hp₀ hinv_pos)
          (le_max_left _ _)
      _ = m := by dsimp [m]; field_simp [hp₀.ne', hinv_pos.ne']
  let inv_rI : ℝ := inv_s - α / (N : ℝ)
  let r_I : ℝ := inv_rI⁻¹
  have hinv_rI_pos : 0 < inv_rI := sub_pos.mpr hinv_s_gt
  have hinv_rI_lt1 : inv_rI < 1 := by dsimp [inv_rI]; linarith [div_pos hα₀ hN0]
  have hrI_gt1 : 1 < r_I := (one_lt_inv₀ hinv_rI_pos).mpr hinv_rI_lt1
  let inv_rf : ℝ := bootInvRf N α p q ε_s inv_m
  let r_f : ℝ := inv_rf⁻¹
  have hinv_rf_eq : inv_rf = inv_rI + q / m := by
    dsimp [inv_rf, inv_rI, inv_s, m]
    rw [bootInvRf_def, div_inv_eq_mul]
    rcases le_total (p * inv_m) (α / (N : ℝ) + ε_s) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  have hinv_rf_pos : 0 < inv_rf := by
    rw [hinv_rf_eq]; exact add_pos hinv_rI_pos (div_pos hq₀ hm_pos)
  have hinv_rf_lt1 : inv_rf < 1 := by
    dsimp [inv_rf]
    rw [bootInvRf_def]
    refine max_lt ?_ ?_
    · have h1 : (p + q) * inv_m < (((N : ℝ) + α) / ((N : ℝ) - 2)) * (((N : ℝ) - 2) / (N : ℝ)) :=
        mul_lt_mul' hpq_crit.le hinv_lt hinv_pos.le (div_pos (by positivity) hN2)
      have h2 : (((N : ℝ) + α) / ((N : ℝ) - 2)) * (((N : ℝ) - 2) / (N : ℝ)) =
          1 + α / (N : ℝ) := by field_simp [hN0.ne', hN2.ne']
      linarith
    · have : q * inv_m ≤ q * 1 := mul_le_mul_of_nonneg_left
        (hinv_lt.le.trans ((div_le_one hN0).mpr (by linarith))) hq₀.le
      linarith
  have hrf_gt1 : 1 < r_f := (one_lt_inv₀ hinv_rf_pos).mpr hinv_rf_lt1
  obtain ⟨C_hls, hC_hls⟩ := exists_hls_const hN hα₀ hs_gt1 (zero_lt_one.trans hrI_gt1)
    (by simp [r_I, s, inv_rI])
  let C_k16 : ℝ := |k| * newtonianConst N * (16 : ℝ) ^ ((N : ℝ) - 2)
  let B_U : ℝ := B_j + |C_k16| * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^ (1 / m)
  have hB_U_nn : 0 ≤ B_U := add_nonneg hB_j_nn (mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  let c_add : ℝ := C_R0 + δ_step ^ (α - (N : ℝ)) * C_U1
  have hc_add_nn : 0 ≤ c_add := add_nonneg hC_R0_nn (mul_nonneg
    (Real.rpow_nonneg hδ_pos.le _) hC_U1_nn)
  let B_f : ℝ := ((C_hls : ℝ) *
    (B_U * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 8) ^
      (1 / (p * s) - 1 / m)) ^ p +
    c_add * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^ (1 / r_I)) *
    (B_U * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^
      (1 / (q * (m / q)) - 1 / m)) ^ q
  refine ⟨hrf_gt1, B_f, by positivity, fun r hr₀ hr₁ ↦ ?_⟩
  let W_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 4 \ ball 0 (1 / 16)
  have hW_m : MeasurableSet W_ann := measurableSet_ball.diff measurableSet_ball
  have hZ_W : ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8) ⊆ W_ann := fun w hw ↦
    ⟨ball_subset_ball (by norm_num) hw.1, fun h ↦ hw.2 (ball_subset_ball (by norm_num) h)⟩
  have hA_src_4 : A_src ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 4 :=
    hA_src_Z.trans (hZ_W.trans Set.sdiff_subset)
  have hA_src_8 : A_src ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 8 :=
    hA_src_4.trans (ball_subset_ball (by norm_num))
  have hA_tgt_4 : A_tgt ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 4 := hA_sub.trans hA_src_4
  have hA_src_W : A_src ⊆ W_ann := hA_src_Z.trans hZ_W
  have hU_src :
      eLpNorm (A_src.indicator (U_r r)) (ENNReal.ofReal m) volume ≤ ENNReal.ofReal B_U := by
    have h_eq : A_src.indicator (U_r r) = A_src.indicator (fun w ↦ v_r r w + C_k16) := by
      ext w; by_cases hw : w ∈ A_src <;> simp [hw, hU_def r w, C_k16]
    rw [h_eq]
    exact eLpNorm_add_const_indicator_le hA_src_4 hA_src_m hm_gt1.le hB_j_nn (hv_bd r hr₀ hr₁)
  have hU_tgt : eLpNorm (A_tgt.indicator (U_r r)) (ENNReal.ofReal m) volume ≤ ENNReal.ofReal B_U :=
    (eLpNorm_indicator_mono_subset hA_sub (hU_meas r hr₀ hr₁) hA_tgt_m _).trans hU_src
  have h_prod := (eLpNorm_riesz_mul_rpow_le (r_f := r_f) hN hp₀ hq₀ hm_gt1 hs_gt1 hrI_gt1
    hps_le_m (by simp [r_f, r_I, hinv_rf_eq, m]) hc_add_nn hB_U_nn hB_U_nn hC_hls hA_src_8 hA_src_m
    hA_tgt_4 hA_tgt_m (hU_meas r hr₀ hr₁) (hU_nn r hr₀ hr₁) hU_src hU_tgt).2
  have hf_meas_r : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦ r ^ (N : ℝ) * f (r • z)) :=
    (hf_meas.comp (measurable_id.const_smul r)).const_mul _
  refine (eLpNorm_mono_eNorm (hf_meas_r.aestronglyMeasurable.indicator hA_tgt_m) fun z ↦ ?_).trans
    h_prod
  by_cases hz : z ∈ A_tgt
  · simp only [Set.indicator_of_mem hz]
    have hz_Z : z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8) :=
      hA_src_Z (hA_sub hz)
    have hzn : 1 / 8 ≤ ‖z‖ := by simpa [mem_ball_zero_iff, not_lt] using hz_Z.2
    have hrz_ne : r • z ≠ 0 := smul_ne_zero hr₀.ne' (norm_ne_zero_iff.mp (by linarith))
    have hf_nn_z : 0 ≤ r ^ (N : ℝ) * f (r • z) :=
      mul_nonneg (Real.rpow_nonneg hr₀.le _) (hf_nn _ hrz_ne)
    obtain ⟨hW_ri, hf_le_W⟩ := hres r hr₀ hr₁ z hz_Z
    let g_Up : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦ U_r r w ^ p
    have hg_meas_Up : Measurable g_Up := (hU_meas r hr₀ hr₁).pow_const p
    have hg_nn_Up : ∀ w, 0 ≤ g_Up w := fun w ↦ Real.rpow_nonneg (hU_nn r hr₀ hr₁ w) p
    have h_ri_src : IsRieszIntegrableAt α (A_src.indicator g_Up) z :=
      isRieszIntegrableAt_of_nonneg_le_ae (hg_meas_Up.aestronglyMeasurable.indicator hA_src_m)
        (ae_of_all _ fun w ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn_Up _) w)
        (ae_of_all _ fun w ↦ by
          by_cases hw : w ∈ A_src
          · have hwW : w ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4 \ ball 0 (1 / 16) := hA_src_W hw
            rw [Set.indicator_of_mem hw, Set.indicator_of_mem hwW]
          · rw [Set.indicator_of_notMem hw]
            exact Set.indicator_nonneg (fun _ _ ↦ hg_nn_Up _) _)
        hW_ri
    have h_ri_rem : IsRieszIntegrableAt α ((W_ann \ A_src).indicator g_Up) z :=
      isRieszIntegrableAt_of_nonneg_le_ae
        (hg_meas_Up.aestronglyMeasurable.indicator (hW_m.diff hA_src_m))
        (ae_of_all _ fun w ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn_Up _) w)
        (ae_of_all _ fun w ↦ by
          by_cases hw : w ∈ W_ann \ A_src
          · have hw1 : w ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4 \ ball 0 (1 / 16) := hw.1
            rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw1]
          · rw [Set.indicator_of_notMem hw]
            exact Set.indicator_nonneg (fun _ _ ↦ hg_nn_Up _) _)
        hW_ri
    have hsplit_W : W_ann.indicator g_Up =
        A_src.indicator g_Up + (W_ann \ A_src).indicator g_Up := funext fun w ↦ by
      dsimp only [Pi.add_apply]
      by_cases hw1 : w ∈ W_ann
      · by_cases hw2 : w ∈ A_src
        · have hw3 : w ∉ W_ann \ A_src := fun h ↦ h.2 hw2
          rw [Set.indicator_of_mem hw1, Set.indicator_of_mem hw2,
            Set.indicator_of_notMem hw3, add_zero]
        · have hw3 : w ∈ W_ann \ A_src := ⟨hw1, hw2⟩
          rw [Set.indicator_of_mem hw1, Set.indicator_of_notMem hw2,
            Set.indicator_of_mem hw3, zero_add]
      · by_cases hw2 : w ∈ A_src
        · exact absurd (hA_src_W hw2) hw1
        · have hw3 : w ∉ W_ann \ A_src := fun h ↦ hw1 h.1
          rw [Set.indicator_of_notMem hw1, Set.indicator_of_notMem hw2,
            Set.indicator_of_notMem hw3, add_zero]
    have h_toReal_split :
        (TauCeti.rieszPotential volume α (W_ann.indicator g_Up) z).toReal =
          (TauCeti.rieszPotential volume α (A_src.indicator g_Up) z).toReal +
          rieszPotentialReal α ((W_ann \ A_src).indicator g_Up) z := by
      rw [← rieszPotentialReal_eq_toReal_rieszPotential hNpos
        (ae_of_all _ fun w ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn_Up _) w) hW_ri,
        hsplit_W, rieszPotentialReal_add h_ri_src h_ri_rem,
        rieszPotentialReal_eq_toReal_rieszPotential hNpos
          (ae_of_all _ fun w ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn_Up _) w) h_ri_src]
    have h_rem_le : rieszPotentialReal α ((W_ann \ A_src).indicator g_Up) z ≤
        δ_step ^ (α - (N : ℝ)) * C_U1 := by
      have h_eq_int : rieszPotentialReal α ((W_ann \ A_src).indicator g_Up) z =
          ∫ w in W_ann \ A_src, ‖z - w‖ ^ (α - (N : ℝ)) * g_Up w := by
        rw [rieszPotentialReal_def, ← integral_indicator (hW_m.diff hA_src_m)]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by
          by_cases hw : w ∈ W_ann \ A_src <;> simp [hw])
      obtain ⟨hU_int, hU_le⟩ := hU_intW r hr₀ hr₁
      have h_int_rem : IntegrableOn (fun w ↦ ‖z - w‖ ^ (α - (N : ℝ)) * g_Up w)
          (W_ann \ A_src) volume :=
        ((isRieszIntegrableAt_iff α _ z).mp h_ri_rem).integrableOn.congr_fun
          (fun w hw ↦ by simp [hw]) (hW_m.diff hA_src_m)
      rw [h_eq_int]
      exact (setIntegral_norm_sub_rpow_mul_compl_le hW_m hA_src_m (by linarith) hδ_pos
        (hdist z hz) (fun w _ ↦ hg_nn_Up w) hU_int h_int_rem).trans
        (mul_le_mul_of_nonneg_left hU_le (Real.rpow_nonneg hδ_pos.le _))
    have h_pt : r ^ (N : ℝ) * f (r • z) ≤
        ((TauCeti.rieszPotential volume α (A_src.indicator g_Up) z).toReal + c_add) *
          U_r r z ^ q := by
      refine hf_le_W.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hU_nn r hr₀ hr₁ z) q))
      rw [h_toReal_split]; dsimp [c_add]; linarith
    have hrhs_nn : 0 ≤ ((TauCeti.rieszPotential volume α (A_src.indicator g_Up) z).toReal +
        c_add) * U_r r z ^ q :=
      mul_nonneg (add_nonneg ENNReal.toReal_nonneg hc_add_nn)
        (Real.rpow_nonneg (hU_nn r hr₀ hr₁ z) q)
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hf_nn_z,
      abs_of_nonneg hrhs_nn]
    exact ENNReal.ofReal_le_ofReal h_pt
  · simp [hz]

private lemma integrableOn_norm_sub_rpow_mul_f_Z {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (hf_meas : Measurable f) (hf_cont : ContinuousOn f ({0}ᶜ))
    {r : ℝ} (hr₀ : 0 < r) (w : EuclideanSpace ℝ (Fin N)) :
    IntegrableOn (fun z ↦ ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)))
      (ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8)) volume := by
  let Z_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 2 \ ball 0 (1 / 8)
  let K_Z : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 2 \ ball 0 (1 / 8)
  have hK_sub : K_Z ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun z hz ↦
    mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
      have : 1 / 8 ≤ ‖z‖ := by simpa [mem_ball_zero_iff, not_lt] using hz.2
      linarith))
  have hf_cont_Z : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) ↦ r ^ (N : ℝ) * f (r • z)) K_Z :=
    continuousOn_const.mul (hf_cont.comp (continuous_const_smul r).continuousOn
      fun z hz ↦ mem_compl_singleton_iff.mpr (smul_ne_zero hr₀.ne'
        (mem_compl_singleton_iff.mp (hK_sub hz))))
  obtain ⟨M_fZ, hM_fZ⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).diff
    (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin N))) (ε := 1 / 8))).exists_bound_of_continuousOn
    hf_cont_Z
  exact integrableOn_norm_sub_rpow_mul_bdd (S := Z_ann)
    (Set.sdiff_subset.trans (ball_subset_ball (by norm_num)))
    (measurableSet_ball.diff measurableSet_ball)
    ((hf_meas.comp (measurable_id.const_smul r)).const_mul _)
    (fun z hz ↦ by simpa [Real.norm_eq_abs] using hM_fZ z ⟨ball_subset_closedBall hz.1, hz.2⟩)
    (s := 2 - (N : ℝ)) (by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN
      linarith) w

private lemma boot_step_eLpNorm_v {N : ℕ} {t r_f inv_m_next C_123 C_fZ δ_step B_f : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {v_r : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (ht₁ : 1 < t) (ht_crit : t < (N : ℝ) / ((N : ℝ) - 2))
    (hrf_gt1 : 1 < r_f) (hinv_next_pos : 0 < inv_m_next)
    (hinv_next_lt : inv_m_next < ((N : ℝ) - 2) / (N : ℝ))
    (hinv_next_eq : r_f⁻¹ + t⁻¹ = 1 + inv_m_next)
    (hC_123_nn : 0 ≤ C_123) (hC_fZ_nn : 0 ≤ C_fZ) (hδ_pos : 0 < δ_step) (hB_f_nn : 0 ≤ B_f)
    {A_src A_tgt : Set (EuclideanSpace ℝ (Fin N))}
    (hA_src_m : MeasurableSet A_src) (hA_tgt_m : MeasurableSet A_tgt)
    (hA_src_Z : A_src ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8))
    (hA_tgt_norm : ∀ w ∈ A_tgt, 3 / 16 ≤ ‖w‖ ∧ ‖w‖ ≤ 31 / 16)
    (hdist : ∀ w ∈ A_tgt, ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8)) \ A_src,
      δ_step ≤ ‖w - z‖)
    (hf_meas : Measurable f) (hf_cont : ContinuousOn f ({0}ᶜ))
    (hf_nn : ∀ y ≠ 0, 0 ≤ f y)
    (hf_intZ : ∀ r, 0 < r → r ≤ 1 / 8 →
      IntegrableOn (fun z ↦ r ^ (N : ℝ) * f (r • z))
        (ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8)) volume ∧
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8), r ^ (N : ℝ) * f (r • z) ≤ C_fZ)
    (hv_meas : ∀ r, 0 < r → r ≤ 1 / 8 → Measurable (v_r r))
    (hv_123 : ∀ r w, 0 < r → r ≤ 1 / 8 → 3 / 16 ≤ ‖w‖ → ‖w‖ ≤ 31 / 16 →
      0 ≤ v_r r w ∧ v_r r w ≤ C_123 + newtonianConst N *
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8),
          ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)))
    (hf_bd : ∀ r, 0 < r → r ≤ 1 / 8 →
      eLpNorm (A_src.indicator (fun z ↦ r ^ (N : ℝ) * f (r • z)))
        (ENNReal.ofReal r_f) volume ≤ ENNReal.ofReal B_f) :
    ∃ B_next ≥ 0, ∀ r, 0 < r → r ≤ 1 / 8 →
      eLpNorm (A_tgt.indicator (v_r r)) (ENNReal.ofReal inv_m_next⁻¹) volume ≤
        ENNReal.ofReal B_next := by
  obtain ⟨_, _, hN0, hN2, _, _⟩ := dim_propsPA hN
  let m_next : ℝ := inv_m_next⁻¹
  have hm_next_crit : (N : ℝ) / ((N : ℝ) - 2) < m_next :=
    (inv_div _ _).symm.trans_lt (inv_strictAnti₀ hinv_next_pos hinv_next_lt)
  have hm_next_gt1 : 1 < m_next := lt_trans ((one_lt_div hN2).mpr (by linarith)) hm_next_crit
  have hm_next_pos : 0 < m_next := zero_lt_one.trans hm_next_gt1
  have hA_tgt_4 : A_tgt ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 4 := fun w hw ↦
    mem_ball_zero_iff.mpr (by linarith [(hA_tgt_norm w hw).2])
  let K_4 : EuclideanSpace ℝ (Fin N) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin N)) 4).indicator (fun y ↦ ‖y‖ ^ (2 - (N : ℝ)))
  have hK4_meas : Measurable K_4 :=
    (continuous_norm.measurable.pow_const (2 - (N : ℝ))).indicator measurableSet_ball
  have hK4_lt : eLpNorm K_4 (ENNReal.ofReal t) volume < ⊤ :=
    eLpNorm_ball4_norm_rpow_lt_top hN (zero_lt_one.trans ht₁) ht_crit
  let B_K4 : ℝ := (eLpNorm K_4 (ENNReal.ofReal t) volume).toReal
  let C_op : ℝ := (‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ).toReal
  let C_conv : ℝ := C_op * B_f * B_K4
  let C_ext : ℝ := C_123 + newtonianConst N * δ_step ^ (2 - (N : ℝ)) * C_fZ
  have hC_ext_nn : 0 ≤ C_ext :=
    add_nonneg hC_123_nn (mul_nonneg (mul_nonneg (newtonianConst_pos hN).le
      (Real.rpow_nonneg hδ_pos.le _)) hC_fZ_nn)
  let B_next : ℝ := C_ext * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^ inv_m_next +
    newtonianConst N * C_conv
  have hC_conv_nn : 0 ≤ C_conv := mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hB_f_nn)
    ENNReal.toReal_nonneg
  refine ⟨B_next, add_nonneg (mul_nonneg hC_ext_nn (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    (mul_nonneg (newtonianConst_pos hN).le hC_conv_nn), fun r hr₀ hr₁ ↦ ?_⟩
  let Z_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 2 \ ball 0 (1 / 8)
  have hZ_m : MeasurableSet Z_ann := measurableSet_ball.diff measurableSet_ball
  let g_f : EuclideanSpace ℝ (Fin N) → ℝ := A_src.indicator (fun z ↦ r ^ (N : ℝ) * f (r • z))
  have hg_f_meas : Measurable g_f :=
    ((hf_meas.comp (measurable_id.const_smul r)).const_mul _).indicator hA_src_m
  have hpqr : (ENNReal.ofReal r_f)⁻¹ + (ENNReal.ofReal t)⁻¹ =
      1 + (ENNReal.ofReal m_next)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hrf_gt1),
      ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans ht₁),
      ← ENNReal.ofReal_inv_of_pos hm_next_pos, show m_next⁻¹ = inv_m_next from inv_inv _,
      ← ENNReal.ofReal_add (inv_nonneg.mpr (zero_lt_one.trans hrf_gt1).le)
        (inv_nonneg.mpr (zero_lt_one.trans ht₁).le),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hinv_next_pos.le, hinv_next_eq]
  have h_young := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
    (ContinuousLinearMap.lsmul ℝ ℝ) (f := g_f) (g := K_4) (μ := volume)
    (p := ENNReal.ofReal r_f) (r := ENNReal.ofReal t) (q := ENNReal.ofReal m_next)
    (ENNReal.one_le_ofReal.mpr hrf_gt1.le) (ENNReal.one_le_ofReal.mpr ht₁.le) hpqr
    hg_f_meas.aestronglyMeasurable hK4_meas.aestronglyMeasurable
  have h_conv_bd : eLpNorm (g_f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K_4)
      (ENNReal.ofReal m_next) volume ≤ ENNReal.ofReal C_conv := by
    calc eLpNorm (g_f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K_4) (ENNReal.ofReal m_next) volume
        ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ‖ₑ * eLpNorm g_f (ENNReal.ofReal r_f) volume *
            eLpNorm K_4 (ENNReal.ofReal t) volume := h_young
      _ ≤ ENNReal.ofReal C_op * ENNReal.ofReal B_f * ENNReal.ofReal B_K4 := by
          rw [← ENNReal.ofReal_toReal
              (eNorm_lt_top (x := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))).ne,
            ← ENNReal.ofReal_toReal hK4_lt.ne]
          gcongr
          exact hf_bd r hr₀ hr₁
      _ = ENNReal.ofReal C_conv := by
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hB_f_nn)]
  let F_ext : EuclideanSpace ℝ (Fin N) → ℝ := A_tgt.indicator (fun _ ↦ C_ext)
  let F_conv : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun w ↦ newtonianConst N * (g_f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K_4) w
  have hF_ext_bd : eLpNorm F_ext (ENNReal.ofReal m_next) volume ≤ ENNReal.ofReal
      (C_ext * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 4) ^ inv_m_next) := by
    have h1 := eLpNorm_add_const_indicator_le (g := 0) (c := C_ext) (B := 0)
      hA_tgt_4 hA_tgt_m hm_next_gt1.le le_rfl (by simp)
    simpa [F_ext, zero_add, abs_of_nonneg hC_ext_nn, m_next, inv_inv, one_div] using h1
  have hF_conv_bd : eLpNorm F_conv (ENNReal.ofReal m_next) volume ≤
      ENNReal.ofReal (newtonianConst N * C_conv) := by
    change eLpNorm ((newtonianConst N) • (g_f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K_4))
      (ENNReal.ofReal m_next) volume ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (newtonianConst_pos hN).le]
    exact (mul_le_mul_of_nonneg_left h_conv_bd zero_le).trans_eq
      (ENNReal.ofReal_mul (newtonianConst_pos hN).le).symm
  have h_sum_bd : eLpNorm (F_ext + F_conv) (ENNReal.ofReal m_next) volume ≤ ENNReal.ofReal B_next :=
    (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hm_next_gt1.le)).trans
      ((add_le_add hF_ext_bd hF_conv_bd).trans_eq
        (ENNReal.ofReal_add (mul_nonneg hC_ext_nn (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          (mul_nonneg (newtonianConst_pos hN).le hC_conv_nn)).symm)
  refine (eLpNorm_mono_eNorm ((hv_meas r hr₀ hr₁).aestronglyMeasurable.indicator hA_tgt_m)
    fun w ↦ ?_).trans h_sum_bd
  by_cases hw : w ∈ A_tgt
  · obtain ⟨hw_low, hw_up⟩ := hA_tgt_norm w hw
    obtain ⟨hvr_nn, hvr_le⟩ := hv_123 r w hr₀ hr₁ hw_low hw_up
    have hint_w := integrableOn_norm_sub_rpow_mul_f_Z hN hf_meas hf_cont hr₀ w
    obtain ⟨hf_Z_int, hf_Z_le⟩ := hf_intZ r hr₀ hr₁
    have hf_r_nn : ∀ z ∈ Z_ann, 0 ≤ r ^ (N : ℝ) * f (r • z) := fun z hz ↦
      mul_nonneg (Real.rpow_nonneg hr₀.le _)
        (hf_nn _ (smul_ne_zero hr₀.ne' (norm_ne_zero_iff.mp (by
          have : 1 / 8 ≤ ‖z‖ := by simpa [Z_ann, mem_ball_zero_iff, not_lt] using hz.2
          linarith))))
    have hZ_eq : (Z_ann \ A_src) ∪ A_src = Z_ann := Set.sdiff_union_of_subset hA_src_Z
    have h_int_split : ∫ z in Z_ann, ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) =
        (∫ z in Z_ann \ A_src, ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z))) +
        ∫ z in A_src, ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) := by
      conv_lhs => rw [← hZ_eq]
      exact setIntegral_union disjoint_sdiff_self_left hA_src_m
        (hint_w.mono_set Set.sdiff_subset) (hint_w.mono_set hA_src_Z)
    have h_rem_le : ∫ z in Z_ann \ A_src, ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) ≤
        δ_step ^ (2 - (N : ℝ)) * C_fZ :=
      (setIntegral_norm_sub_rpow_mul_compl_le hZ_m hA_src_m (by linarith) hδ_pos (hdist w hw)
        hf_r_nn hf_Z_int (hint_w.mono_set Set.sdiff_subset)).trans
        (mul_le_mul_of_nonneg_left hf_Z_le (Real.rpow_nonneg hδ_pos.le _))
    have h_conv_eq : ∫ z in A_src, ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) =
        (g_f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K_4) w := by
      rw [convolution_def, ← integral_indicator hA_src_m]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ A_src
      · have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.mp (hA_src_Z hz).1
        have hwz4 : w - z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4 := mem_ball_zero_iff.mpr (by
          calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
            _ < 31 / 16 + 2 := by linarith
            _ < 4 := by norm_num)
        simp only [Set.indicator_of_mem hz, g_f, K_4, Set.indicator_of_mem hwz4,
          ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
      · simp [hz, g_f]
    have h_le_sum : v_r r w ≤ (F_ext + F_conv) w := by
      have h1 := hvr_le
      rw [h_int_split, h_conv_eq] at h1
      have hCk := (newtonianConst_pos hN).le
      dsimp only [Pi.add_apply, F_ext, F_conv, C_ext]
      rw [Set.indicator_of_mem hw]
      nlinarith
    have h_sum_nn : 0 ≤ (F_ext + F_conv) w := hvr_nn.trans h_le_sum
    simp only [Set.indicator_of_mem hw]
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hvr_nn,
      abs_of_nonneg h_sum_nn]
    exact ENNReal.ofReal_le_ofReal h_le_sum
  · simp [hw]

private lemma boot_final_pt_v {N : ℕ} {t r_f C_123 C_fZ δ_step B_f : ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {v_r : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hN : 3 ≤ N) (ht₁ : 1 < t) (ht_crit : t < (N : ℝ) / ((N : ℝ) - 2)) (hrf_gt1 : 1 < r_f)
    (hrf_stop : r_f⁻¹ ≤ 1 - 1 / t)
    (hC_123_nn : 0 ≤ C_123) (hC_fZ_nn : 0 ≤ C_fZ) (hδ_pos : 0 < δ_step) (hB_f_nn : 0 ≤ B_f)
    {A_src A_tgt : Set (EuclideanSpace ℝ (Fin N))}
    (hA_src_m : MeasurableSet A_src)
    (hA_src_Z : A_src ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8))
    (hA_tgt_norm : ∀ w ∈ A_tgt, 3 / 16 ≤ ‖w‖ ∧ ‖w‖ ≤ 31 / 16)
    (hdist : ∀ w ∈ A_tgt, ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8)) \ A_src,
      δ_step ≤ ‖w - z‖)
    (hf_meas : Measurable f) (hf_cont : ContinuousOn f ({0}ᶜ)) (hf_nn : ∀ y ≠ 0, 0 ≤ f y)
    (hf_intZ : ∀ r, 0 < r → r ≤ 1 / 8 →
      IntegrableOn (fun z ↦ r ^ (N : ℝ) * f (r • z))
        (ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8)) volume ∧
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8), r ^ (N : ℝ) * f (r • z) ≤ C_fZ)
    (hv_123 : ∀ r w, 0 < r → r ≤ 1 / 8 → 3 / 16 ≤ ‖w‖ → ‖w‖ ≤ 31 / 16 →
      0 ≤ v_r r w ∧ v_r r w ≤ C_123 + newtonianConst N *
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8),
          ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)))
    (hf_bd : ∀ r, 0 < r → r ≤ 1 / 8 →
      eLpNorm (A_src.indicator (fun z ↦ r ^ (N : ℝ) * f (r • z)))
        (ENNReal.ofReal r_f) volume ≤ ENNReal.ofReal B_f) :
    ∃ C_v ≥ 0, ∀ r, 0 < r → r ≤ 1 / 8 → ∀ w ∈ A_tgt, v_r r w ≤ C_v := by
  obtain ⟨_, _, hN0, hN2, hfin, _⟩ := dim_propsPA hN
  let inv_rf' : ℝ := 1 - r_f⁻¹
  let r_f' : ℝ := inv_rf'⁻¹
  have hinv_rf'_pos : 0 < inv_rf' := sub_pos.mpr ((inv_lt_one_iff₀.mpr (Or.inr hrf_gt1)))
  have hr_f_pos : 0 < r_f := zero_lt_one.trans hrf_gt1
  have hconj : Real.HolderConjugate r_f r_f' :=
    Real.holderConjugate_iff.mpr ⟨hrf_gt1, by simp [r_f', inv_rf']⟩
  have hrf'_pos : 0 < r_f' := hconj.symm.pos
  have hrf'_le_t : r_f' ≤ t := by
    have ht_pos : 0 < t := zero_lt_one.trans ht₁
    have h1 : t⁻¹ ≤ inv_rf' := by rw [← one_div t]; dsimp [inv_rf']; linarith
    exact (inv_anti₀ (inv_pos.mpr ht_pos) h1).trans_eq (inv_inv t)
  have hrf'_crit : r_f' < (N : ℝ) / ((N : ℝ) - 2) := hrf'_le_t.trans_lt ht_crit
  have hsr' : -(N : ℝ) < (2 - (N : ℝ)) * r_f' := by
    linarith [(mul_lt_mul_of_pos_left hrf'_crit hN2).trans_eq (mul_div_cancel₀ _ hN2.ne')]
  let I_b4 : ℝ := ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) 4, ‖y‖ ^ ((2 - (N : ℝ)) * r_f')
  have hI_b4_nn : 0 ≤ I_b4 := setIntegral_nonneg measurableSet_ball fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) _
  let C_v : ℝ := C_123 + newtonianConst N * (B_f * I_b4 ^ (1 / r_f') +
    δ_step ^ (2 - (N : ℝ)) * C_fZ)
  refine ⟨C_v, add_nonneg hC_123_nn (mul_nonneg (newtonianConst_pos hN).le (add_nonneg
    (mul_nonneg hB_f_nn (Real.rpow_nonneg hI_b4_nn _))
    (mul_nonneg (Real.rpow_nonneg hδ_pos.le _) hC_fZ_nn))), fun r hr₀ hr₁ w hw ↦ ?_⟩
  let Z_ann : Set (EuclideanSpace ℝ (Fin N)) := ball 0 2 \ ball 0 (1 / 8)
  have hZ_m : MeasurableSet Z_ann := measurableSet_ball.diff measurableSet_ball
  obtain ⟨hw_low, hw_up⟩ := hA_tgt_norm w hw
  have hvr_le := (hv_123 r w hr₀ hr₁ hw_low hw_up).2
  have hint_w := integrableOn_norm_sub_rpow_mul_f_Z hN hf_meas hf_cont hr₀ w
  obtain ⟨hf_Z_int, hf_Z_le⟩ := hf_intZ r hr₀ hr₁
  have hf_r_nn : ∀ z ∈ Z_ann, 0 ≤ r ^ (N : ℝ) * f (r • z) := fun z hz ↦
    mul_nonneg (Real.rpow_nonneg hr₀.le _)
      (hf_nn _ (smul_ne_zero hr₀.ne' (norm_ne_zero_iff.mp (by
        have : 1 / 8 ≤ ‖z‖ := by simpa [Z_ann, mem_ball_zero_iff, not_lt] using hz.2
        linarith))))
  have hZ_eq : (Z_ann \ A_src) ∪ A_src = Z_ann := Set.sdiff_union_of_subset hA_src_Z
  have h_int_split : ∫ z in Z_ann, ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) =
      (∫ z in Z_ann \ A_src, ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z))) +
      ∫ z in A_src, ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) := by
    conv_lhs => rw [← hZ_eq]
    exact setIntegral_union disjoint_sdiff_self_left hA_src_m
      (hint_w.mono_set Set.sdiff_subset) (hint_w.mono_set hA_src_Z)
  have h_rem_le : ∫ z in Z_ann \ A_src, ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) ≤
      δ_step ^ (2 - (N : ℝ)) * C_fZ :=
    (setIntegral_norm_sub_rpow_mul_compl_le hZ_m hA_src_m (by linarith) hδ_pos (hdist w hw)
      hf_r_nn hf_Z_int (hint_w.mono_set Set.sdiff_subset)).trans
      (mul_le_mul_of_nonneg_left hf_Z_le (Real.rpow_nonneg hδ_pos.le _))
  let g_r : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ r ^ (N : ℝ) * f (r • z)
  have hg_r_meas : Measurable g_r := (hf_meas.comp (measurable_id.const_smul r)).const_mul _
  obtain ⟨hg_int_pow, hg_int_le⟩ := integrable_rpow_and_integral_le_of_eLpNorm hA_src_m hg_r_meas
    (fun z hz ↦ hf_r_nn z (hA_src_Z hz)) hr_f_pos hB_f_nn (hf_bd r hr₀ hr₁)
  have hA_src_sub_w : A_src ⊆ ball w 4 := fun z hz ↦ by
    have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.mp (hA_src_Z hz).1
    rw [mem_ball, dist_eq_norm]
    calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
      _ < 2 + 31 / 16 := by linarith
      _ < 4 := by norm_num
  have hK_w_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖w - z‖ ^ ((2 - (N : ℝ)) * r_f'))
      (ball w 4) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (by rw [hfin]; exact hsr') w (R := 4)
  have hK_w_le : ∫ z in A_src, ‖w - z‖ ^ ((2 - (N : ℝ)) * r_f') ≤ I_b4 := by
    have h1 := setIntegral_mono_set hK_w_int
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall hA_src_sub_w)
    refine h1.trans_eq ?_
    dsimp [I_b4]
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_sub_left_eq_self _ volume w]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hmem : w - y ∈ ball w 4 ↔ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4 := by
      simp [mem_ball, dist_eq_norm]
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 4 <;> simp [hmem, hy]
  have hB_pow_int : Integrable (fun z : EuclideanSpace ℝ (Fin N) ↦ (‖w - z‖ ^ (2 - (N : ℝ))) ^ r_f')
      (volume.restrict A_src) :=
    (hK_w_int.mono_set hA_src_sub_w).congr_fun
      (fun z _ ↦ by dsimp only; rw [← Real.rpow_mul (norm_nonneg _)]) hA_src_m
  have h_hol := setIntegral_mul_le_holder hg_r_meas.aestronglyMeasurable.restrict
    ((continuous_const.sub continuous_id).norm.measurable.pow_const _).aestronglyMeasurable.restrict
    ((ae_restrict_mem hA_src_m).mono fun z hz ↦ hf_r_nn z (hA_src_Z hz))
    (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
    hconj hg_int_pow hB_pow_int
  have hA_pow : (∫ z in A_src, g_r z ^ r_f) ^ (1 / r_f) ≤ B_f := by
    calc (∫ z in A_src, g_r z ^ r_f) ^ (1 / r_f) ≤ (B_f ^ r_f) ^ (1 / r_f) :=
          Real.rpow_le_rpow (setIntegral_nonneg hA_src_m fun z hz ↦ Real.rpow_nonneg
            (hf_r_nn z (hA_src_Z hz)) _) hg_int_le (by positivity)
      _ = B_f := by rw [← Real.rpow_mul hB_f_nn, mul_one_div_cancel hr_f_pos.ne', Real.rpow_one]
  have hB_nn : 0 ≤ ∫ z in A_src, (‖w - z‖ ^ (2 - (N : ℝ))) ^ r_f' :=
    setIntegral_nonneg hA_src_m fun _ _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _
  have hB_pow :
      (∫ z in A_src, (‖w - z‖ ^ (2 - (N : ℝ))) ^ r_f') ^ (1 / r_f') ≤ I_b4 ^ (1 / r_f') := by
    refine Real.rpow_le_rpow hB_nn ?_ (by positivity)
    calc ∫ z in A_src, (‖w - z‖ ^ (2 - (N : ℝ))) ^ r_f'
        = ∫ z in A_src, ‖w - z‖ ^ ((2 - (N : ℝ)) * r_f') :=
          setIntegral_congr_fun hA_src_m fun z _ ↦ (Real.rpow_mul (norm_nonneg _) _ _).symm
      _ ≤ I_b4 := hK_w_le
  have h_src_le : ∫ z in A_src, ‖w - z‖ ^ (2 - (N : ℝ)) * g_r z ≤ B_f * I_b4 ^ (1 / r_f') := by
    have heq : ∫ z in A_src, ‖w - z‖ ^ (2 - (N : ℝ)) * g_r z =
        ∫ z in A_src, g_r z * ‖w - z‖ ^ (2 - (N : ℝ)) :=
      setIntegral_congr_fun hA_src_m fun _ _ ↦ mul_comm _ _
    rw [heq]
    exact h_hol.2.trans (mul_le_mul hA_pow hB_pow (Real.rpow_nonneg hB_nn _) hB_f_nn)
  have h1 := hvr_le
  rw [h_int_split, add_comm (∫ z in Z_ann \ A_src, _)] at h1
  dsimp only [g_r] at h_src_le
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h_src_le h_rem_le)
    (newtonianConst_pos hN).le))

/-- Uniform scale-invariant upper bound `u(x) ≤ C ‖x‖^{2 - N}` on `0 < ‖x‖ ≤ 1` in the subcritical
Dirac regime Eq. (1.8) (`p < N / (N - 2)` and `p + q < (N + α) / (N - 2)`). -/
theorem exists_scaleInvariant_bound_of_choquard {N : ℕ} {α p q k : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1) (hreg : IsSubcriticalDiracRegime N α p q)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hup_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 < c₀ ∧
          ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → u x ^ p ≤ c₀ * ‖x‖ ^ (-αbar)))
    (hu_dirac : IsDistributionalDiracChoquardSol α p q k u) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → ‖x‖ ≤ 1 →
      u x ≤ C * ‖x‖ ^ (2 - (N : ℝ)) := by
  obtain ⟨hNpos, _, hN0, hN2, _, _⟩ := dim_propsPA hN
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
  let v : EuclideanSpace ℝ (Fin N) → ℝ := greenPotential f
  let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
  have huPos_eq : ∀ x ≠ 0, uPos x = u x := fun x hx ↦ max_eq_left (hnn x hx)
  have hu_meas : Measurable u := measurable_of_continuousOn_compl_zeroPA hu.contDiffOn.continuousOn
  have huPos_meas : Measurable uPos := hu_meas.max measurable_const
  have hf_loc : LocallyIntegrable f volume := hu_dirac.locallyIntegrable_nonlinearity
  have hf_nn : ∀ y ≠ 0, 0 ≤ f y := fun y hy ↦ mul_nonneg (rieszPotentialReal_nonneg_of_ae
    ((ae_ne_zeroPA hNpos).mono fun z hz ↦ Real.rpow_nonneg (hnn z hz) p))
    (Real.rpow_nonneg (hnn y hy) q)
  obtain ⟨M_f, hM_f_pos, M_out, hM_out_nn, hf_far_pt, hu_out⟩ :=
    exists_far_bounds_of_choquard hN hα₀ hαN hp₀ hq₀ hq₁ hu hnn hup_decay
  obtain ⟨hf_cont, hf_green_int, hv_cd1⟩ := continuousOn_and_contDiffOn_greenPotential_choquard hN
    hu hnn hf_loc hf_far_pt
  have hv_cont : ContinuousOn v ({0}ᶜ) := hv_cd1.continuousOn
  have hv_meas : Measurable v := measurable_of_continuousOn_compl_zeroPA hv_cont
  have hv_nn : ∀ x, 0 ≤ v x := fun x ↦ greenPotential_nonneg_of_ae
    ((ae_ne_zeroPA hNpos).mono fun y hy ↦ hf_nn y hy)
  have hf_meas : Measurable f := measurable_of_continuousOn_compl_zeroPA hf_cont
  have heq_gp : ∀ x ≠ 0, u x = v x + k * greenKernel x :=
    eqOn_greenPotential_add_const_mul_greenKernel_of_choquard hN hα₀ hαN hp₀ hq₀ hq₁ hu hnn
      hup_decay hu_dirac
  have hf_compl2 : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume,
      y ∉ ball (0 : EuclideanSpace ℝ (Fin N)) 2 → |f y| ≤ M_f := ae_of_all _ fun y hy ↦ by
    have hy2 : 2 ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hy
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [abs_of_nonneg (hf_nn y hy0)]; exact hf_far_pt y (by linarith)
  have hup_decay' : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 ≤ c₀ ∧
          ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → u y ^ p ≤ c₀ * ‖y‖ ^ (-αbar)) :=
    hup_decay.imp_right fun ⟨h1, αbar, c₀, h2, h3, h4, h5⟩ ↦ ⟨h1, αbar, c₀, h2, h3, h4.le, h5⟩
  obtain ⟨C_far8, hC_far8_nn, hC_far8⟩ := exists_rieszPotentialReal_compl_ball8_bdd hN hα₀ hαN hnn
    hup_decay'
  obtain ⟨M_mid, hM_mid⟩ : ∃ M_mid : ℝ, ∀ x : EuclideanSpace ℝ (Fin N),
      1 / 8 ≤ ‖x‖ → ‖x‖ ≤ 1 → |u x| ≤ M_mid := by
    let K_mid : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 1 \ ball 0 (1 / 8)
    have hK_sub : K_mid ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun x hx ↦
      mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
        have : 1 / 8 ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx.2
        linarith))
    obtain ⟨M_mid, hM_mid⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).diff
      (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin N))) (ε := 1 / 8))).exists_bound_of_continuousOn
      (hu.contDiffOn.continuousOn.mono hK_sub)
    exact ⟨M_mid, fun x h1 h2 ↦ by
      simpa [Real.norm_eq_abs] using hM_mid x
        ⟨mem_closedBall_zero_iff.mpr h2, by simpa [mem_ball_zero_iff, not_lt] using h1⟩⟩
  obtain h_step0 | ⟨m₁, hm₁_crit, hv_mem⟩ := exists_memLp_or_scaleInvariant_step0 hN hα₀ hαN
    hp₀ hq₀ hq₁ hM_f_pos.le hreg hu hnn hup_decay hf_loc hf_compl2 hf_green_int heq_gp
  · obtain ⟨C₀, hC₀_pos, hC₀⟩ := h_step0
    let C : ℝ := max (C₀ + |k| * newtonianConst N) (max M_mid 1)
    refine ⟨C, by positivity, fun x hx hx1 ↦ ?_⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1_le : (1 : ℝ) ≤ ‖x‖ ^ (2 - (N : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx_pos hx1 (by linarith)
    have hk_bd : k * greenKernel x ≤ |k| * newtonianConst N * ‖x‖ ^ (2 - (N : ℝ)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self k) (greenKernel_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left (greenKernel_le_newtonianKernel hN _) (abs_nonneg k)).trans_eq
          (by rw [newtonianKernel_eq_newtonianConst_mul]; ring))
    have hu_bd : u x ≤ (C₀ + |k| * newtonianConst N) * ‖x‖ ^ (2 - (N : ℝ)) := by
      rw [heq_gp x hx]; linarith [hC₀ x hx hx1]
    exact hu_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hx_pos.le _))
  have hm₁_gt1 : 1 < m₁ := lt_trans ((one_lt_div hN2).mpr (by linarith)) hm₁_crit
  obtain ⟨t, ht₁, ht_crit, hp_lt_t, h4_t, h5_t, hne_t, hδ_I⟩ :=
    choose_t_subcritical hN hα₀ hp₀ hq₁ hreg
  have ht_le_m1 : t ≤ m₁ := (ht_crit.trans hm₁_crit).le
  obtain ⟨huPos_b8, r₀, hr₀_gt1, hr₀_lt, hf_b4_mem⟩ := exists_memLp_f_ball4 hN hα₀ hαN hp₀ hq₀ hq₁
    ht₁ ht_crit hp_lt_t h5_t ht_le_m1 hnn hu_meas hu_out hf_loc heq_gp hv_mem hC_far8_nn hC_far8
  obtain ⟨C_R0, hC_R0_nn, hres_raw⟩ := riesz_rescale_bound hN hα₀ hαN hp₀ hq₀ hq₁ hreg ht₁
    hp_lt_t h4_t hne_t hM_out_nn hnn hu_meas (fun x hx ↦ hu.rieszIntegrable hx) hu_out heq_gp
    hv_cont hv_nn huPos_b8 hC_far8_nn hC_far8
  let f₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ if y = 0 then 0 else f y
  have hf₀_ae : f₀ =ᵐ[volume] f :=
    (ae_ne_zeroPA hNpos).mono fun y hy ↦ by
      dsimp only [f₀]
      split_ifs with h
      · exact (hy h).elim
      · rfl
  have hf₀_meas : Measurable f₀ :=
    Measurable.ite (measurableSet_singleton 0) measurable_const hf_meas
  have hf₀_cont : ContinuousOn f₀ ({0}ᶜ) := hf_cont.congr fun y hy ↦ by
    dsimp only [f₀]; split_ifs with h
    · exact absurd h hy
    · rfl
  have hf₀_loc : LocallyIntegrable f₀ volume := hf_loc.congr hf₀_ae.symm
  have hf₀_nn : ∀ y, 0 ≤ f₀ y := fun y ↦ by
    by_cases hy : y = 0 <;> simp [f₀, hy, hf_nn]
  have hf₀_green_int : ∀ x ≠ 0, IsGreenIntegrableAt f₀ x := fun x hx ↦
    isGreenIntegrableAt_congr_ae hf₀_ae.symm (hf_green_int x hx)
  have hf₀_b4_mem : MemLp f₀ (ENNReal.ofReal r₀) (volume.restrict (ball 0 4)) :=
    hf_b4_mem.ae_eq (ae_restrict_of_ae hf₀_ae.symm)
  obtain ⟨C_123, hC_123_nn, hv_123_f₀⟩ := v_rescale_piece123_le hN hM_f_pos.le hr₀_gt1 hr₀_lt
    hf₀_meas hf₀_cont hf₀_loc hf₀_nn (fun y hy ↦ by
      have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      simpa [f₀, hy0] using hf_far_pt y (by linarith))
    hf₀_green_int hf₀_b4_mem
  have hv_123_raw : ∀ r w, 0 < r → r ≤ 1 / 8 → 3 / 16 ≤ ‖w‖ → ‖w‖ ≤ 31 / 16 →
      0 ≤ r ^ ((N : ℝ) - 2) * v (r • w) ∧
      r ^ ((N : ℝ) - 2) * v (r • w) ≤ C_123 + newtonianConst N *
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8),
          ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) := by
    intro r w hr₀ hr₁ hw_low hw_up
    obtain ⟨h0, h1⟩ := hv_123_f₀ r w hr₀ hr₁ hw_low hw_up
    have hv_eq : greenPotential f₀ (r • w) = v (r • w) :=
      greenPotential_congr_ae hf₀_ae
    have hint_eq : ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8),
        ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f₀ (r • z)) =
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8),
        ‖w - z‖ ^ (2 - (N : ℝ)) * (r ^ (N : ℝ) * f (r • z)) := by
      refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun z hz ↦ ?_
      have hzn : 1 / 8 ≤ ‖z‖ := by simpa [mem_ball_zero_iff, not_lt] using hz.2
      have hrz : r • z ≠ 0 := smul_ne_zero hr₀.ne' (norm_ne_zero_iff.mp (by linarith))
      simp [f₀, hrz]
    rw [hv_eq] at h0 h1
    rw [hint_eq] at h1
    exact ⟨h0, h1⟩
  let v_r : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun r w ↦ r ^ ((N : ℝ) - 2) * v (r • w)
  let U_r : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun r w ↦ v_r r w + |k| * newtonianConst N * (16 : ℝ) ^ ((N : ℝ) - 2)
  have hv_r_meas : ∀ r, 0 < r → r ≤ 1 / 8 → Measurable (v_r r) := fun r _ _ ↦
    (hv_meas.comp (measurable_id.const_smul r)).const_mul _
  have hU_meas : ∀ r, 0 < r → r ≤ 1 / 8 → Measurable (U_r r) :=
    fun r hr₀ hr₁ ↦ (hres_raw r hr₀ hr₁).1
  have hU_nn : ∀ r, 0 < r → r ≤ 1 / 8 → ∀ w, 0 ≤ U_r r w :=
    fun r hr₀ hr₁ ↦ (hres_raw r hr₀ hr₁).2.1
  have hres : ∀ r, 0 < r → r ≤ 1 / 8 →
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 \ ball 0 (1 / 8),
      IsRieszIntegrableAt α ((ball (0 : EuclideanSpace ℝ (Fin N)) 4 \ ball 0 (1 / 16)).indicator
        (fun w ↦ U_r r w ^ p)) z ∧
      r ^ (N : ℝ) * f (r • z) ≤ (C_R0 + (TauCeti.rieszPotential volume α
        ((ball (0 : EuclideanSpace ℝ (Fin N)) 4 \ ball 0 (1 / 16)).indicator
          (fun w ↦ U_r r w ^ p)) z).toReal) * U_r r z ^ q :=
    fun r hr₀ hr₁ z hz ↦ ((hres_raw r hr₀ hr₁).2.2.2 z hz).2
  obtain ⟨B_v0, hB_v0_nn, C_U1, hC_U1_nn, C_fZ, hC_fZ_nn, h_unif⟩ := uniform_U1_and_f_intZ hN hα₀
    hαN hp₀ hq₀ hq₁ hreg hm₁_crit hC_R0_nn hf_meas hf_nn hv_meas
    hv_mem (fun _ _ ↦ rfl) hU_meas hU_nn hres
  let ε_s : ℝ := bootEps N α q t
  have hε_pos : 0 < ε_s := by
    dsimp [ε_s]; rw [bootEps_def]
    exact lt_min (half_pos (sub_pos.mpr ((div_lt_one hN0).mpr hαN)))
      (lt_min (half_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht₁)).mpr ht₁)))
        (half_pos (sub_pos.mpr hq₁)))
  have hε_α : ε_s ≤ (1 - α / (N : ℝ)) / 2 := by dsimp [ε_s]; rw [bootEps_def]; exact min_le_left _ _
  have hε_q : ε_s ≤ (1 - q) / 2 := by
    dsimp [ε_s]; rw [bootEps_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨j₀, hj₀_stop, hj₀_lt⟩ : ∃ j₀ : ℕ,
      bootInvRf N α p q ε_s (bootInvM N α p q t ε_s m₁ j₀) ≤ 1 - 1 / t ∧
      ∀ j < j₀, 1 - 1 / t < bootInvRf N α p q ε_s (bootInvM N α p q t ε_s m₁ j) := by
    classical
    have hstop := exists_boot_stop hN hq₁ ht₁ hm₁_crit hδ_I
    exact ⟨Nat.find hstop, Nat.find_spec hstop, fun j hj ↦ lt_of_not_ge (Nat.find_min hstop hj)⟩
  have hj₀_range := bootInvM_range_of_le hN hq₁ ht₁ hm₁_crit hδ_I hj₀_lt
  let M_step : ℕ := 2 * j₀ + 2
  have hM_step_pos : 0 < M_step := by omega
  let δ_step : ℝ := 1 / (16 * (M_step : ℝ))
  have hδ_step_pos : 0 < δ_step := by positivity
  have h_iter : ∀ j : ℕ, j ≤ j₀ → ∃ B_j ≥ 0, ∀ r, 0 < r → r ≤ 1 / 8 →
      eLpNorm ((bootAnn M_step (2 * j)).indicator (v_r r))
        (ENNReal.ofReal (bootInvM N α p q t ε_s m₁ j)⁻¹) volume ≤ ENNReal.ofReal B_j := by
    intro j hj
    induction j with
    | zero =>
        refine ⟨B_v0, hB_v0_nn, fun r hr₀ hr₁ ↦ ?_⟩
        rw [Nat.mul_zero, bootInvM_zero, one_div, inv_inv]
        exact (eLpNorm_indicator_mono_subset
          (bootAnn_subset_Z.trans (Set.sdiff_subset.trans (ball_subset_ball (by norm_num))))
          (hv_r_meas r hr₀ hr₁) (bootAnn_measurableSet M_step 0) _).trans (h_unif r hr₀ hr₁).1
    | succ j ih =>
        obtain ⟨B_j, hB_j_nn, hv_j⟩ := ih (Nat.le_of_succ_le hj)
        obtain ⟨hinv_j_pos, hinv_j_lt⟩ := hj₀_range j (Nat.le_of_succ_le hj)
        obtain ⟨hrf_gt1, B_f, hB_f_nn, hf_j⟩ := boot_step_eLpNorm_f hN hα₀ hαN hp₀ hq₀ hq₁ hreg
          hC_R0_nn hC_U1_nn hδ_step_pos (bootAnn_measurableSet M_step (2 * j))
          (bootAnn_measurableSet M_step (2 * j + 1)) (bootAnn_mono M_step (Nat.le_succ _))
          bootAnn_subset_Z (fun z hz w hw ↦ bootAnn_dist_le hM_step_pos (2 * j) hz hw.2)
          hε_pos hε_α hε_q hinv_j_pos hinv_j_lt hB_j_nn hf_meas hf_nn (fun _ _ ↦ rfl)
          hU_meas hU_nn (fun r hr₀ hr₁ ↦ (h_unif r hr₀ hr₁).2.1) hres hv_j
        obtain ⟨hinv_next_pos, hinv_next_lt⟩ := hj₀_range (j + 1) hj
        have hinv_eq : ((bootInvRf N α p q ε_s (bootInvM N α p q t ε_s m₁ j))⁻¹)⁻¹ + t⁻¹ =
            1 + bootInvM N α p q t ε_s m₁ (j + 1) := by
          rw [inv_inv, bootInvM_succ, one_div]; ring
        have h2j : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
        rw [h2j]
        exact boot_step_eLpNorm_v hN ht₁ ht_crit hrf_gt1 hinv_next_pos hinv_next_lt hinv_eq
          hC_123_nn hC_fZ_nn hδ_step_pos hB_f_nn (bootAnn_measurableSet M_step (2 * j + 1))
          (bootAnn_measurableSet M_step ((2 * j + 1) + 1)) bootAnn_subset_Z
          (fun _ hw ↦ bootAnn_norm_bounds hw)
          (fun w hw z hz ↦ bootAnn_dist_le hM_step_pos (2 * j + 1) hw hz.2)
          hf_meas hf_cont hf_nn (fun r hr₀ hr₁ ↦ (h_unif r hr₀ hr₁).2.2) hv_r_meas
          (fun r w hr₀ hr₁ h316 h3116 ↦ hv_123_raw r w hr₀ hr₁ h316 h3116) hf_j
  obtain ⟨B_last, hB_last_nn, hv_last⟩ := h_iter j₀ le_rfl
  obtain ⟨hinv_last_pos, hinv_last_lt⟩ := hj₀_range j₀ le_rfl
  obtain ⟨hrf_gt1, B_f, hB_f_nn, hf_last⟩ := boot_step_eLpNorm_f hN hα₀ hαN hp₀ hq₀ hq₁ hreg
    hC_R0_nn hC_U1_nn hδ_step_pos (bootAnn_measurableSet M_step (2 * j₀))
    (bootAnn_measurableSet M_step (2 * j₀ + 1)) (bootAnn_mono M_step (Nat.le_succ _))
    bootAnn_subset_Z (fun z hz w hw ↦ bootAnn_dist_le hM_step_pos (2 * j₀) hz hw.2)
    hε_pos hε_α hε_q hinv_last_pos hinv_last_lt hB_last_nn hf_meas hf_nn (fun _ _ ↦ rfl)
    hU_meas hU_nn (fun r hr₀ hr₁ ↦ (h_unif r hr₀ hr₁).2.1) hres hv_last
  obtain ⟨C_v, hC_v_nn, hv_pt⟩ := boot_final_pt_v hN ht₁ ht_crit hrf_gt1 (by rwa [inv_inv])
    hC_123_nn hC_fZ_nn hδ_step_pos hB_f_nn (bootAnn_measurableSet M_step (2 * j₀ + 1))
    bootAnn_subset_Z (fun _ hw ↦ bootAnn_norm_bounds hw)
    (fun w hw z hz ↦ bootAnn_dist_le hM_step_pos (2 * j₀ + 1) hw hz.2)
    hf_meas hf_cont hf_nn (fun r hr₀ hr₁ ↦ (h_unif r hr₀ hr₁).2.2) hv_123_raw hf_last
  let C : ℝ := max (C_v + |k| * newtonianConst N) (max M_mid 1)
  refine ⟨C, by positivity, fun x hx hx1 ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hk_bd : k * greenKernel x ≤ |k| * newtonianConst N * ‖x‖ ^ (2 - (N : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self k) (greenKernel_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (greenKernel_le_newtonianKernel hN _) (abs_nonneg k)).trans_eq
        (by rw [newtonianKernel_eq_newtonianConst_mul]; ring))
  by_cases hsmall : ‖x‖ ≤ 1 / 8
  · let r : ℝ := ‖x‖
    let w : EuclideanSpace ℝ (Fin N) := r⁻¹ • x
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx_pos).le, inv_mul_cancel₀ hx_pos.ne']
    have hrw_eq : r • w = x := smul_inv_smul₀ hx_pos.ne' x
    have hvr_le : r ^ ((N : ℝ) - 2) * v (r • w) ≤ C_v := hv_pt r hx_pos hsmall w
      (by simpa [M_step] using mem_bootAnn_last_of_norm_eq_one hM_step_pos hw_norm)
    have hv_bd : v x ≤ C_v * ‖x‖ ^ (2 - (N : ℝ)) := by
      have h1 : v x = ‖x‖ ^ (2 - (N : ℝ)) * (r ^ ((N : ℝ) - 2) * v (r • w)) := by
        rw [hrw_eq, ← mul_assoc, ← Real.rpow_add hx_pos,
          show 2 - (N : ℝ) + ((N : ℝ) - 2) = 0 by ring, Real.rpow_zero, one_mul]
      rw [h1, mul_comm]
      exact mul_le_mul_of_nonneg_right hvr_le (Real.rpow_nonneg hx_pos.le _)
    have hu_bd : u x ≤ (C_v + |k| * newtonianConst N) * ‖x‖ ^ (2 - (N : ℝ)) := by
      rw [heq_gp x hx]; linarith
    exact hu_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _))
  · push Not at hsmall
    have h1_le : (1 : ℝ) ≤ ‖x‖ ^ (2 - (N : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx_pos hx1 (by linarith)
    have hu_mid : u x ≤ M_mid := (le_abs_self _).trans (hM_mid x hsmall.le hx1)
    calc u x ≤ max M_mid 1 * 1 := by linarith [le_max_left M_mid 1]
      _ ≤ max M_mid 1 * ‖x‖ ^ (2 - (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h1_le (le_trans zero_le_one (le_max_right _ _))
      _ ≤ C * ‖x‖ ^ (2 - (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _)

end ScaleInvariantBoundMain

end Papers.arxiv_1610_09062
