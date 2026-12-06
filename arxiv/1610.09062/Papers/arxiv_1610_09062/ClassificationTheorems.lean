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
public import Papers.arxiv_1610_09062.MinimalSolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Papers.arxiv_1610_09062.Bootstrap
import Papers.arxiv_1610_09062.BrezisLionsGreen
import Papers.arxiv_1610_09062.BrezisLionsHelpers
import Papers.arxiv_1610_09062.Decay
import Papers.arxiv_1610_09062.GreenKernel
import Papers.arxiv_1610_09062.GreenPotential
import Papers.arxiv_1610_09062.PoleAsymptotics
import Papers.arxiv_1610_09062.ScaleInvariantBound
import Papers.arxiv_1610_09062.SingularityClassification
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Classification of Isolated Singularities and Pole Asymptotics (Theorem 1.2)

This module proves Theorem 1.2 for Huyuan Chen and Feng Zhou, *"Isolated
singularities of positive solutions for Choquard equations in sublinear case"*, `arXiv:1610.09062`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `eq_of_isDistributionalDiracChoquardSol`: uniqueness of the Dirac mass `k` in Eq. (1.5).
* `exists_distributionalDirac_of_isClassicalPuncturedChoquardSol`: distributional Dirac
  representation `-Δ u + u = I_α[u^p] u^q + k δ₀` with `k ≥ 0` for nonnegative classical
  punctured solutions.
* `dirac_eq_zero_of_isSupercriticalDiracRegime`: elimination of Dirac mass (`k = 0`) in the
  supercritical regime Eq. (1.7) (`(N + α) / (N - 2) ≤ p + q` or `N / (N - 2) ≤ p`).
* `tendsto_norm_rpow_mul_of_isSubcriticalDiracRegime`: sharp pole asymptotic
  `u(x) ‖x‖^{N - 2} → newtonianConst N * k` as `x → 0` in the subcritical Dirac regime
  Eq. (1.8) (`p + q < (N + α) / (N - 2)` and `p < N / (N - 2)`).
* `theorem_1_2_classification`: complete Theorem 1.2 combining distributional
  Dirac representation, supercritical exclusion, removable-singularity `C²(ℝ^N)` extension for
  `k = 0`, and sharp pole asymptotics Eq. (1.10) for `k > 0`.
* `nonvacuous_theorem_1_2`: joint non-vacuity witness at `N = 3, α = 2, p = 2, q = 1 / 2`.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Theorem 1.2 (Eqs. (1.4), (1.5), (1.7), (1.8), (1.9), (1.10)):
  `eq_of_isDistributionalDiracChoquardSol`,
  `exists_distributionalDirac_of_isClassicalPuncturedChoquardSol`,
  `dirac_eq_zero_of_isSupercriticalDiracRegime`,
  `tendsto_norm_rpow_mul_of_isSubcriticalDiracRegime`,
  `theorem_1_2_classification`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal NNReal

section ClassificationHelpers

private lemma ae_ne_zeroCT {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

private lemma measurable_of_continuousOn_compl_zeroCT {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ContinuousOn g ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N)))) :
    Measurable g :=
  measurable_of_restrict_of_restrict_compl (measurableSet_singleton 0) Measurable.of_discrete
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable

private lemma integral_ball_norm_sub_rpow_mul_norm_rpow_le {N : ℕ} (hN : 3 ≤ N)
    {α s : ℝ} (hα₀ : 0 < α) (hαs : α < s) (hsN : s < (N : ℝ)) :
    ∃ C_I ≥ 0, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), y ≠ 0 →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦
        ‖y - z‖ ^ (α - (N : ℝ)) * ‖z‖ ^ (-s)) (ball 0 1) volume ∧
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ‖y - z‖ ^ (α - (N : ℝ)) * ‖z‖ ^ (-s) ≤ C_I * ‖y‖ ^ (α - s) := by
  have hNpos : 0 < N := by omega
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])
  let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let C₁ : ℝ :=
    (2 : ℝ) ^ ((N : ℝ) - α) * ((N : ℝ) * V₁ / ((N : ℝ) - s)) * (1 / 2 : ℝ) ^ ((N : ℝ) - s)
  let C₂ : ℝ := (2 : ℝ) ^ s * ((N : ℝ) * V₁ / α) * (1 / 2 : ℝ) ^ α
  let C₃ : ℝ := (2 : ℝ) ^ ((N : ℝ) - α + s + (N : ℝ)) * V₁
  let I_ext : ℝ :=
    ∫ w in (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)ᶜ, ‖w‖ ^ (α - (N : ℝ) - s)
  have hI_ext_nn : 0 ≤ I_ext := setIntegral_nonneg measurableSet_closedBall.compl
    fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  let C₄ : ℝ := (2 : ℝ) ^ ((N : ℝ) - α) * I_ext
  refine ⟨C₁ + C₂ + C₃ + C₄, by
    dsimp [C₁, C₂, C₃, C₄]
    have : 0 ≤ (N : ℝ) * V₁ / ((N : ℝ) - s) :=
      div_nonneg (mul_nonneg (by positivity) hV₁_nn) (by linarith)
    have : 0 ≤ (N : ℝ) * V₁ / α :=
      div_nonneg (mul_nonneg (by positivity) hV₁_nn) hα₀.le
    positivity, fun y hy hy0 ↦ ?_⟩
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hy_half : ‖y‖ < 1 / 2 := mem_ball_zero_iff.mp hy
  let h : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ ‖y - z‖ ^ (α - (N : ℝ)) * ‖z‖ ^ (-s)
  have hh_meas : AEStronglyMeasurable h volume :=
    (((continuous_const.sub continuous_id).norm.measurable.pow_const _).mul
      (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
  have hh_nn : ∀ z, 0 ≤ h z := fun z ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  let A₁ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 (‖y‖ / 2)
  let A₂ : Set (EuclideanSpace ℝ (Fin N)) := ball y (‖y‖ / 2)
  let A₃ : Set (EuclideanSpace ℝ (Fin N)) := (ball 0 (2 * ‖y‖) \ A₁) \ A₂
  let A₄ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 1 \ ball 0 (2 * ‖y‖)
  have hA₁_m : MeasurableSet A₁ := measurableSet_ball
  have hA₂_m : MeasurableSet A₂ := measurableSet_ball
  have hA₃_m : MeasurableSet A₃ := (measurableSet_ball.diff hA₁_m).diff hA₂_m
  have hA₄_m : MeasurableSet A₄ := measurableSet_ball.diff measurableSet_ball
  have h1_int : IntegrableOn h A₁ volume ∧ ∫ z in A₁, h z ≤ C₁ * ‖y‖ ^ (α - s) := by
    have hpt1 : ∀ z ∈ A₁, h z ≤ ((2 : ℝ) ^ ((N : ℝ) - α) * ‖y‖ ^ (α - (N : ℝ))) * ‖z‖ ^ (-s) :=
      fun z hz ↦ by
      have hz_lt : ‖z‖ < ‖y‖ / 2 := mem_ball_zero_iff.mp hz
      have hyz : ‖y‖ / 2 ≤ ‖y - z‖ := by
        have := norm_sub_norm_le y z; linarith
      have hk : ‖y - z‖ ^ (α - (N : ℝ)) ≤ (2 : ℝ) ^ ((N : ℝ) - α) * ‖y‖ ^ (α - (N : ℝ)) := by
        calc ‖y - z‖ ^ (α - (N : ℝ))
            ≤ (‖y‖ / 2) ^ (α - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hyz (by linarith)
          _ = (2 : ℝ) ^ ((N : ℝ) - α) * ‖y‖ ^ (α - (N : ℝ)) := by
              rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hy_pos.le,
                ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two]
              congr 2; ring
      exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (norm_nonneg _) _)
    have hint_z : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ (-s)) A₁ volume :=
      TauCeti.integrableOn_norm_rpow_ball (by rw [hfin]; linarith)
    have hint_h1 : IntegrableOn h A₁ volume := by
      refine (hint_z.const_mul ((2 : ℝ) ^ ((N : ℝ) - α) * ‖y‖ ^ (α - (N : ℝ)))).mono'
        hh_meas.restrict ?_
      filter_upwards [ae_restrict_mem hA₁_m] with z hz
      rw [Real.norm_of_nonneg (hh_nn z)]
      exact hpt1 z hz
    refine ⟨hint_h1, ?_⟩
    have hmono : ∫ z in A₁, h z ≤
        ((2 : ℝ) ^ ((N : ℝ) - α) * ‖y‖ ^ (α - (N : ℝ))) * ∫ z in A₁, ‖z‖ ^ (-s) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_h1 (hint_z.const_mul _) hA₁_m hpt1
    have hval := TauCeti.integral_norm_rpow_ball (mu := volume)
      (E := EuclideanSpace ℝ (Fin N)) (s := -s) (by rw [hfin]; linarith) (half_pos hy_pos).le
    rw [hfin] at hval
    have hpow : (‖y‖ / 2) ^ ((N : ℝ) + -s) =
        (1 / 2 : ℝ) ^ ((N : ℝ) - s) * ‖y‖ ^ ((N : ℝ) - s) := by
      rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hy_pos.le, one_div]
      congr 1
    have hpow_y : ‖y‖ ^ (α - (N : ℝ)) * ‖y‖ ^ ((N : ℝ) - s) = ‖y‖ ^ (α - s) := by
      rw [← Real.rpow_add hy_pos]; congr 1; ring
    refine hmono.trans_eq ?_
    rw [hval, hpow]
    calc ((2 : ℝ) ^ ((N : ℝ) - α) * ‖y‖ ^ (α - (N : ℝ))) *
          ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
            ((1 / 2 : ℝ) ^ ((N : ℝ) - s) * ‖y‖ ^ ((N : ℝ) - s) / ((N : ℝ) + -s)))
        = C₁ * (‖y‖ ^ (α - (N : ℝ)) * ‖y‖ ^ ((N : ℝ) - s)) := by
            dsimp [C₁, V₁]; rw [show (N : ℝ) + -s = (N : ℝ) - s by ring]; ring
      _ = C₁ * ‖y‖ ^ (α - s) := by rw [hpow_y]
  have h2_int : IntegrableOn h A₂ volume ∧ ∫ z in A₂, h z ≤ C₂ * ‖y‖ ^ (α - s) := by
    have hpt2 : ∀ z ∈ A₂, h z ≤ ((2 : ℝ) ^ s * ‖y‖ ^ (-s)) * ‖y - z‖ ^ (α - (N : ℝ)) :=
      fun z hz ↦ by
      have hz_lt : ‖z - y‖ < ‖y‖ / 2 := mem_ball_iff_norm.mp hz
      rw [norm_sub_rev] at hz_lt
      have hz_ge : ‖y‖ / 2 ≤ ‖z‖ := by
        have := norm_sub_norm_le y z; linarith
      have hk : ‖z‖ ^ (-s) ≤ (2 : ℝ) ^ s * ‖y‖ ^ (-s) := by
        calc ‖z‖ ^ (-s)
            ≤ (‖y‖ / 2) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hz_ge (by linarith)
          _ = (2 : ℝ) ^ s * ‖y‖ ^ (-s) := by
              rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hy_pos.le,
                ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two]
              congr 2; ring
      exact (mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (by ring)
    have hint_yz :
        IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖y - z‖ ^ (α - (N : ℝ))) A₂ volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball (by rw [hfin]; linarith) y (R := ‖y‖ / 2)
    have hint_h2 : IntegrableOn h A₂ volume := by
      refine (hint_yz.const_mul ((2 : ℝ) ^ s * ‖y‖ ^ (-s))).mono' hh_meas.restrict ?_
      filter_upwards [ae_restrict_mem hA₂_m] with z hz
      rw [Real.norm_of_nonneg (hh_nn z)]
      exact hpt2 z hz
    refine ⟨hint_h2, ?_⟩
    have hmono : ∫ z in A₂, h z ≤
        ((2 : ℝ) ^ s * ‖y‖ ^ (-s)) * ∫ z in A₂, ‖y - z‖ ^ (α - (N : ℝ)) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_h2 (hint_yz.const_mul _) hA₂_m hpt2
    have hval := TauCeti.integral_norm_sub_rpow_ball (mu := volume)
      (E := EuclideanSpace ℝ (Fin N)) (s := α - (N : ℝ)) (by rw [hfin]; linarith)
      (half_pos hy_pos).le y
    rw [hfin, show (N : ℝ) + (α - (N : ℝ)) = α by ring] at hval
    have hpow : (‖y‖ / 2) ^ α = (1 / 2 : ℝ) ^ α * ‖y‖ ^ α := by
      rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hy_pos.le, one_div]
    have hpow_y : ‖y‖ ^ (-s) * ‖y‖ ^ α = ‖y‖ ^ (α - s) := by
      rw [← Real.rpow_add hy_pos]; congr 1; ring
    refine hmono.trans_eq ?_
    rw [hval, hpow]
    calc ((2 : ℝ) ^ s * ‖y‖ ^ (-s)) *
          ((N : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
            ((1 / 2 : ℝ) ^ α * ‖y‖ ^ α / α))
        = C₂ * (‖y‖ ^ (-s) * ‖y‖ ^ α) := by dsimp [C₂, V₁]; ring
      _ = C₂ * ‖y‖ ^ (α - s) := by rw [hpow_y]
  have h3_int : IntegrableOn h A₃ volume ∧ ∫ z in A₃, h z ≤ C₃ * ‖y‖ ^ (α - s) := by
    have hpt3 : ∀ z ∈ A₃, h z ≤ (2 : ℝ) ^ ((N : ℝ) - α + s) * ‖y‖ ^ (α - (N : ℝ) - s) :=
      fun z hz ↦ by
      have hz1 : ‖y‖ / 2 ≤ ‖z‖ := by simpa [A₁, mem_ball_zero_iff, not_lt] using hz.1.2
      have hz2 : ‖y‖ / 2 ≤ ‖y - z‖ := by
        have h' := hz.2
        rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at h'
        exact h'
      have hk1 : ‖y - z‖ ^ (α - (N : ℝ)) ≤ (2 : ℝ) ^ ((N : ℝ) - α) * ‖y‖ ^ (α - (N : ℝ)) := by
        calc ‖y - z‖ ^ (α - (N : ℝ))
            ≤ (‖y‖ / 2) ^ (α - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hz2 (by linarith)
          _ = (2 : ℝ) ^ ((N : ℝ) - α) * ‖y‖ ^ (α - (N : ℝ)) := by
              rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hy_pos.le,
                ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two]
              congr 2; ring
      have hk2 : ‖z‖ ^ (-s) ≤ (2 : ℝ) ^ s * ‖y‖ ^ (-s) := by
        calc ‖z‖ ^ (-s)
            ≤ (‖y‖ / 2) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hz1 (by linarith)
          _ = (2 : ℝ) ^ s * ‖y‖ ^ (-s) := by
              rw [div_eq_mul_inv, mul_comm ‖y‖, Real.mul_rpow (by norm_num) hy_pos.le,
                ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two]
              congr 2; ring
      calc h z ≤ ((2 : ℝ) ^ ((N : ℝ) - α) * ‖y‖ ^ (α - (N : ℝ))) *
              ((2 : ℝ) ^ s * ‖y‖ ^ (-s)) :=
            mul_le_mul hk1 hk2 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
        _ = ((2 : ℝ) ^ ((N : ℝ) - α) * (2 : ℝ) ^ s) *
              (‖y‖ ^ (α - (N : ℝ)) * ‖y‖ ^ (-s)) := by ring
        _ = (2 : ℝ) ^ ((N : ℝ) - α + s) * ‖y‖ ^ (α - (N : ℝ) - s) := by
            rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add hy_pos, ← sub_eq_add_neg]
    have hA₃_sub : A₃ ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ‖y‖) :=
      Set.sdiff_subset.trans Set.sdiff_subset
    have hA₃_fin : volume A₃ ≠ ⊤ :=
      (measure_ball_lt_top.trans_le' (measure_mono hA₃_sub)).ne
    have hint_c : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin N) ↦ (2 : ℝ) ^ ((N : ℝ) - α + s) * ‖y‖ ^ (α - (N : ℝ) - s))
        A₃ volume :=
      integrableOn_const (hs := hA₃_fin)
    have hint_h3 : IntegrableOn h A₃ volume := by
      refine hint_c.mono' hh_meas.restrict ?_
      filter_upwards [ae_restrict_mem hA₃_m] with z hz
      rw [Real.norm_of_nonneg (hh_nn z)]
      exact hpt3 z hz
    refine ⟨hint_h3, ?_⟩
    have hmono : ∫ z in A₃, h z ≤
        ((2 : ℝ) ^ ((N : ℝ) - α + s) * ‖y‖ ^ (α - (N : ℝ) - s)) * volume.real A₃ := by
      have h' := setIntegral_mono_on hint_h3 hint_c hA₃_m hpt3
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at h'
    have hvol_B : volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ‖y‖)) =
        V₁ * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (N : ℝ) := by
      rw [Measure.real_def, Measure.addHaar_ball_of_pos volume 0 (by positivity),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by positivity) _),
        finrank_euclideanSpace_fin, ← Real.rpow_natCast (2 * ‖y‖) N,
        Real.mul_rpow zero_le_two hy_pos.le]
      dsimp [V₁]; rw [Measure.real_def]; ring
    have hvol_A₃ : volume.real A₃ ≤ V₁ * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (N : ℝ) :=
      (measureReal_mono hA₃_sub measure_ball_lt_top.ne).trans_eq hvol_B
    calc ∫ z in A₃, h z
        ≤ ((2 : ℝ) ^ ((N : ℝ) - α + s) * ‖y‖ ^ (α - (N : ℝ) - s)) *
            (V₁ * (2 : ℝ) ^ (N : ℝ) * ‖y‖ ^ (N : ℝ)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hvol_A₃ (by positivity))
      _ = ((2 : ℝ) ^ ((N : ℝ) - α + s) * (2 : ℝ) ^ (N : ℝ)) * V₁ *
            (‖y‖ ^ (α - (N : ℝ) - s) * ‖y‖ ^ (N : ℝ)) := by ring
      _ = C₃ * ‖y‖ ^ (α - s) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add hy_pos]
          dsimp [C₃]; congr 2; ring
  have h4_int : IntegrableOn h A₄ volume ∧ ∫ z in A₄, h z ≤ C₄ * ‖y‖ ^ (α - s) := by
    have hA₄_sub : A₄ ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin N)) ‖y‖)ᶜ := fun z hz ↦ by
      have hz2 : 2 * ‖y‖ ≤ ‖z‖ := by simpa [A₄, mem_ball_zero_iff, not_lt] using hz.2
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      linarith
    have hpt4 : ∀ z ∈ A₄, h z ≤ (2 : ℝ) ^ ((N : ℝ) - α) * ‖z‖ ^ (α - (N : ℝ) - s) :=
      fun z hz ↦ by
      have hz2 : 2 * ‖y‖ ≤ ‖z‖ := by simpa [A₄, mem_ball_zero_iff, not_lt] using hz.2
      have hz_pos : 0 < ‖z‖ := by linarith
      have hyz : ‖z‖ / 2 ≤ ‖y - z‖ := by
        have := norm_sub_norm_le z y; rw [norm_sub_rev] at this; linarith
      have hk : ‖y - z‖ ^ (α - (N : ℝ)) ≤ (2 : ℝ) ^ ((N : ℝ) - α) * ‖z‖ ^ (α - (N : ℝ)) := by
        calc ‖y - z‖ ^ (α - (N : ℝ))
            ≤ (‖z‖ / 2) ^ (α - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (half_pos hz_pos) hyz (by linarith)
          _ = (2 : ℝ) ^ ((N : ℝ) - α) * ‖z‖ ^ (α - (N : ℝ)) := by
              rw [div_eq_mul_inv, mul_comm ‖z‖, Real.mul_rpow (by norm_num) hz_pos.le,
                ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two]
              congr 2; ring
      calc h z ≤ ((2 : ℝ) ^ ((N : ℝ) - α) * ‖z‖ ^ (α - (N : ℝ))) * ‖z‖ ^ (-s) :=
            mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hz_pos.le _)
        _ = (2 : ℝ) ^ ((N : ℝ) - α) * (‖z‖ ^ (α - (N : ℝ)) * ‖z‖ ^ (-s)) := by ring
        _ = (2 : ℝ) ^ ((N : ℝ) - α) * ‖z‖ ^ (α - (N : ℝ) - s) := by
            rw [← Real.rpow_add hz_pos, ← sub_eq_add_neg]
    have hint_compl : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦
        ‖z‖ ^ (α - (N : ℝ) - s)) (closedBall 0 ‖y‖)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := EuclideanSpace ℝ (Fin N))
        (mu := volume) (R := ‖y‖) hy_pos).mpr (by rw [hfin]; linarith)
    have hint_A4_dom : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦
        (2 : ℝ) ^ ((N : ℝ) - α) * ‖z‖ ^ (α - (N : ℝ) - s)) A₄ volume :=
      (hint_compl.mono_set hA₄_sub).const_mul _
    have hint_h4 : IntegrableOn h A₄ volume := by
      refine hint_A4_dom.mono' hh_meas.restrict ?_
      filter_upwards [ae_restrict_mem hA₄_m] with z hz
      rw [Real.norm_of_nonneg (hh_nn z)]
      exact hpt4 z hz
    refine ⟨hint_h4, ?_⟩
    have hmono1 : ∫ z in A₄, h z ≤
        (2 : ℝ) ^ ((N : ℝ) - α) * ∫ z in A₄, ‖z‖ ^ (α - (N : ℝ) - s) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_h4 hint_A4_dom hA₄_m hpt4
    have hmono2 : ∫ z in A₄, ‖z‖ ^ (α - (N : ℝ) - s) ≤
        ∫ z in (closedBall (0 : EuclideanSpace ℝ (Fin N)) ‖y‖)ᶜ, ‖z‖ ^ (α - (N : ℝ) - s) :=
      setIntegral_mono_set hint_compl (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Eventually.of_forall hA₄_sub)
    have hscale := setIntegral_compl_closedBall_norm_rpow (N := N) (s := α - (N : ℝ) - s) hy_pos
    rw [show (N : ℝ) + (α - (N : ℝ) - s) = α - s by ring] at hscale
    calc ∫ z in A₄, h z
        ≤ (2 : ℝ) ^ ((N : ℝ) - α) * (‖y‖ ^ (α - s) * I_ext) :=
          hmono1.trans (mul_le_mul_of_nonneg_left (hmono2.trans_eq hscale) (by positivity))
      _ = C₄ * ‖y‖ ^ (α - s) := by dsimp [C₄]; ring
  have h12_disj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
    have h1 : ‖z‖ < ‖y‖ / 2 := mem_ball_zero_iff.mp hz1
    have h2 : ‖z - y‖ < ‖y‖ / 2 := mem_ball_iff_norm.mp hz2
    have := norm_add_le (y - z) z; rw [sub_add_cancel, norm_sub_rev] at this; linarith
  have h12_sub : A₁ ∪ A₂ ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ‖y‖) := by
    rintro z (hz1 | hz2)
    · exact ball_subset_ball (by linarith) hz1
    · rw [mem_ball_zero_iff]
      have h2 : ‖z - y‖ < ‖y‖ / 2 := mem_ball_iff_norm.mp hz2
      have := norm_add_le (z - y) y; rw [sub_add_cancel] at this; linarith
  have h123_eq : (A₁ ∪ A₂) ∪ A₃ = ball (0 : EuclideanSpace ℝ (Fin N)) (2 * ‖y‖) := by
    dsimp [A₃]
    rw [Set.sdiff_sdiff, Set.union_sdiff_self, Set.union_eq_right.mpr h12_sub]
  have h123_disj : Disjoint (A₁ ∪ A₂) A₃ := by
    dsimp [A₃]; rw [Set.sdiff_sdiff]; exact disjoint_sdiff_self_right
  have h1234_eq : ((A₁ ∪ A₂) ∪ A₃) ∪ A₄ = ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    rw [h123_eq]; exact Set.union_sdiff_cancel (ball_subset_ball (by linarith))
  have h1234_disj : Disjoint ((A₁ ∪ A₂) ∪ A₃) A₄ := by
    rw [h123_eq]; exact disjoint_sdiff_self_right
  have hint_all : IntegrableOn h (ball (0 : EuclideanSpace ℝ (Fin N)) 1) volume := by
    rw [← h1234_eq]
    exact ((h1_int.1.union h2_int.1).union h3_int.1).union h4_int.1
  refine ⟨hint_all, ?_⟩
  have hsplit : ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 1, h z =
      (∫ z in A₁, h z) + (∫ z in A₂, h z) + (∫ z in A₃, h z) + (∫ z in A₄, h z) := by
    rw [← h1234_eq, setIntegral_union h1234_disj hA₄_m
      ((h1_int.1.union h2_int.1).union h3_int.1) h4_int.1,
      setIntegral_union h123_disj hA₃_m (h1_int.1.union h2_int.1) h3_int.1,
      setIntegral_union h12_disj hA₂_m h1_int.1 h2_int.1]
  linarith [h1_int.2, h2_int.2, h3_int.2, h4_int.2]

end ClassificationHelpers

section ClassificationMain

/-- Uniqueness of the Dirac mass `k` in the distributional Choquard equation
`-Δ u + u = I_α[u^p] u^q + k δ₀` on `ℝ^N` (`N > 0`). -/
theorem eq_of_isDistributionalDiracChoquardSol {N : ℕ} (hN : 0 < N)
    {α p q k₁ k₂ : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu₁ : IsDistributionalDiracChoquardSol α p q k₁ u)
    (hu₂ : IsDistributionalDiracChoquardSol α p q k₂ u) :
    k₁ = k₂ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
    ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  have h1 := hu₁.integral_eq φ.contDiff φ.hasCompactSupport
  have h2 := hu₂.integral_eq φ.contDiff φ.hasCompactSupport
  rw [hφ0, mul_one] at h1 h2
  exact h1.symm.trans h2

/-- Any nonnegative classical punctured Choquard solution on `ℝ^N \ {0}` (`N ≥ 3`) satisfying
either `u^p ∈ L¹(ℝ^N)` or `u^p ∈ L¹_loc(ℝ^N)` with exterior polynomial decay `u(x)^p ≤ c₀ ‖x‖^{-ᾱ}`
(`ᾱ ∈ (α, N)`) solves `-Δ u + u = I_α[u^p] u^q + k δ₀` in `𝓓'(ℝ^N)` for some `k ≥ 0`. -/
theorem exists_distributionalDirac_of_isClassicalPuncturedChoquardSol {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hup_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 < c₀ ∧
          ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → u x ^ p ≤ c₀ * ‖x‖ ^ (-αbar))) :
    ∃ k : ℝ, 0 ≤ k ∧ IsDistributionalDiracChoquardSol α p q k u := by
  have hNpos : 0 < N := by omega
  obtain ⟨hu_loc, hf_loc⟩ :
      LocallyIntegrable u volume ∧
      LocallyIntegrable (fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q) volume := by
    rcases hup_decay with hup_int | ⟨hup_loc, hup_dec⟩
    · have h := locallyIntegrable_and_bdd_far_nonlinearity_of_integrable hN hα₀ hαN hp₀ hq₀ hq₁ hu
        hnn hup_int
      exact ⟨h.1, h.2.2.1⟩
    · have h := locallyIntegrable_and_bdd_far_nonlinearity hN hα₀ hαN hp₀ hq₀ hq₁ hu hnn hup_loc
        hup_dec
      exact ⟨h.1, h.2.2.1⟩
  obtain ⟨k, hk_nn, hk_eq⟩ := brezis_lions_dirac_of_punctured_sol hN hu.contDiffOn hu_loc hnn hf_loc
    (fun x hx ↦ hu.eq hx)
  exact ⟨k, hk_nn, (isDistributionalDiracChoquardSol_iff α p q k u).mpr
    ⟨hu_loc, (ae_ne_zeroCT hNpos).mono fun x hx ↦ hu.rieszIntegrable hx, hf_loc, hk_eq,
      hu.tendsto_zero⟩⟩

/-- In the supercritical Dirac regime Eq. (1.7) (`(N + α) / (N - 2) ≤ p + q` or
`N / (N - 2) ≤ p`), any nonnegative classical punctured Choquard solution satisfying the decay
hypothesis has zero distributional Dirac mass (`k = 0`). -/
theorem dirac_eq_zero_of_isSupercriticalDiracRegime {N : ℕ} {α p q k : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hsup_reg : IsSupercriticalDiracRegime N α p q)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hup_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 < c₀ ∧
          ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → u x ^ p ≤ c₀ * ‖x‖ ^ (-αbar)))
    (hu_dirac : IsDistributionalDiracChoquardSol α p q k u) :
    k = 0 := by
  have hNpos : 0 < N := by omega
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N := by simp
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])
  obtain ⟨k', hk'_nn, hu_dirac'⟩ := exists_distributionalDirac_of_isClassicalPuncturedChoquardSol hN
    hα₀ hαN hp₀ hq₀ hq₁ hu hnn hup_decay
  have hk_nn : 0 ≤ k := (eq_of_isDistributionalDiracChoquardSol hNpos hu_dirac hu_dirac') ▸ hk'_nn
  by_contra hk_ne
  have hk_pos : 0 < k := lt_of_le_of_ne hk_nn (Ne.symm hk_ne)
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
  have heq_gp : ∀ x ≠ 0, u x = greenPotential f x + k * greenKernel x :=
    eqOn_greenPotential_add_const_mul_greenKernel_of_choquard hN hα₀ hαN hp₀ hq₀ hq₁ hu hnn
      hup_decay hu_dirac
  have hf_nn_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ f y :=
    (ae_ne_zeroCT hNpos).mono fun y hy ↦ mul_nonneg
      (rieszPotentialReal_nonneg_of_ae ((ae_ne_zeroCT hNpos).mono fun z hz ↦
        Real.rpow_nonneg (hnn z hz) p))
      (Real.rpow_nonneg (hnn y hy) q)
  have hk_ker_le : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → k * greenKernel x ≤ u x := fun x hx ↦ by
    have hv_nn : 0 ≤ greenPotential f x := greenPotential_nonneg_of_ae hf_nn_ae
    rw [heq_gp x hx]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_greenKernel_mul_norm_rpow_zero hN) (newtonianConst N / 2)
    (half_pos (newtonianConst_pos hN))
  let r₀ : ℝ := min δ (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min hδ_pos (by norm_num)
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_right _ _
  let c : ℝ := k * (newtonianConst N / 2)
  have hc_pos : 0 < c := mul_pos hk_pos (half_pos (newtonianConst_pos hN))
  have hu_low : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → ‖x‖ < r₀ →
      c * ‖x‖ ^ (2 - (N : ℝ)) ≤ u x := fun x hx hx_lt ↦ by
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hx_δ : dist x 0 < δ := by
      rw [dist_zero_right]; exact lt_of_lt_of_le hx_lt (min_le_left _ _)
    have h_lim : newtonianConst N / 2 ≤ greenKernel x * ‖x‖ ^ ((N : ℝ) - 2) := by
      have h1 : |greenKernel x * ‖x‖ ^ ((N : ℝ) - 2) - newtonianConst N| <
          newtonianConst N / 2 := by
        simpa [Real.dist_eq] using hδ (mem_compl_singleton_iff.mpr hx) hx_δ
      linarith [(abs_lt.mp h1).1]
    calc c * ‖x‖ ^ (2 - (N : ℝ))
        = k * (newtonianConst N / 2) * ‖x‖ ^ (2 - (N : ℝ)) := rfl
      _ ≤ k * (greenKernel x * ‖x‖ ^ ((N : ℝ) - 2)) * ‖x‖ ^ (2 - (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_lim hk_pos.le)
            (Real.rpow_nonneg hx_pos.le _)
      _ = k * greenKernel x * (‖x‖ ^ ((N : ℝ) - 2) * ‖x‖ ^ (2 - (N : ℝ))) := by ring
      _ = k * greenKernel x := by
          rw [← Real.rpow_add hx_pos, show (N : ℝ) - 2 + (2 - (N : ℝ)) = 0 by ring,
            Real.rpow_zero, mul_one]
      _ ≤ u x := hk_ker_le x hx
  rcases (isSupercriticalDiracRegime_iff N α p q).mp hsup_reg with hpq_sup | hp_sup
  · have hr₀_half2 : r₀ / 2 < r₀ := half_lt_self hr₀_pos
    have hint_f_b : IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin N)) (r₀ / 2)) volume :=
      (hu_dirac.locallyIntegrable_nonlinearity.integrableOn_isCompact
        (isCompact_closedBall 0 (r₀ / 2))).mono_set ball_subset_closedBall
    let V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
    have hV₁_pos : 0 < V₁ := TauCeti.volume_real_unitBall_pos N
    let C₁ : ℝ := (3 / 2 : ℝ) ^ (α - (N : ℝ)) * c ^ p *
      (1 / 2 : ℝ) ^ (-p * ((N : ℝ) - 2)) * (1 / 2 : ℝ) ^ (N : ℝ) * V₁
    have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
    let C₂ : ℝ := C₁ * c ^ q
    have hC₂_pos : 0 < C₂ := mul_pos hC₁_pos (Real.rpow_pos_of_pos hc_pos q)
    have h_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume.restrict (ball 0 (r₀ / 2)),
        ‖‖x‖ ^ (α - (p + q) * ((N : ℝ) - 2))‖ ≤ C₂⁻¹ * ‖f x‖ := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (ae_ne_zeroCT hNpos)] with x hx hx0
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_lt : ‖x‖ < r₀ / 2 := mem_ball_zero_iff.mp hx
      have hx_r0 : ‖x‖ < r₀ := hx_lt.trans hr₀_half2
      let L_x : ℝ := ((3 / 2 : ℝ) * ‖x‖) ^ (α - (N : ℝ)) *
        (c ^ p * (‖x‖ / 2) ^ (-p * ((N : ℝ) - 2)))
      have hI_low : C₁ * ‖x‖ ^ (α - p * ((N : ℝ) - 2)) ≤
          rieszPotentialReal α (fun z ↦ u z ^ p) x := by
        have hsub_int : ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) (‖x‖ / 2),
            ‖x - z‖ ^ (α - (N : ℝ)) * u z ^ p ≤
            rieszPotentialReal α (fun z ↦ u z ^ p) x := by
          rw [rieszPotentialReal_def]
          exact setIntegral_le_integral
            ((isRieszIntegrableAt_iff _ _ _).mp (hu.rieszIntegrable hx0))
            ((ae_ne_zeroCT hNpos).mono fun z hz ↦
              mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hnn z hz) p))
        have h_ae_z : ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume.restrict (ball 0 (‖x‖ / 2)),
            L_x ≤ ‖x - z‖ ^ (α - (N : ℝ)) * u z ^ p := by
          filter_upwards [ae_restrict_mem measurableSet_ball,
            ae_restrict_of_ae (ae_ne_zeroCT hNpos)] with z hz hz0
          have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have hz_lt : ‖z‖ < ‖x‖ / 2 := mem_ball_zero_iff.mp hz
          have hz_r0 : ‖z‖ < r₀ := by linarith
          have hxz_pos : 0 < ‖x - z‖ := by
            have := norm_sub_norm_le x z; linarith
          have hxz_le : ‖x - z‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by
            have := norm_sub_le x z; linarith
          have hk_low : ((3 / 2 : ℝ) * ‖x‖) ^ (α - (N : ℝ)) ≤ ‖x - z‖ ^ (α - (N : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hxz_pos hxz_le (by linarith)
          have huz_low : c * (‖x‖ / 2) ^ (2 - (N : ℝ)) ≤ u z := by
            have h1 := hu_low z hz0 hz_r0
            have h2 : (‖x‖ / 2) ^ (2 - (N : ℝ)) ≤ ‖z‖ ^ (2 - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hz_pos hz_lt.le (by linarith)
            exact (mul_le_mul_of_nonneg_left h2 hc_pos.le).trans h1
          have huzp_low : c ^ p * (‖x‖ / 2) ^ (-p * ((N : ℝ) - 2)) ≤ u z ^ p := by
            have h1 := Real.rpow_le_rpow
              (mul_nonneg hc_pos.le (Real.rpow_nonneg (half_pos hx_pos).le _)) huz_low hp₀.le
            rwa [Real.mul_rpow hc_pos.le (Real.rpow_nonneg (half_pos hx_pos).le _),
              ← Real.rpow_mul (half_pos hx_pos).le,
              show (2 - (N : ℝ)) * p = -p * ((N : ℝ) - 2) by ring] at h1
          exact mul_le_mul hk_low huzp_low (by positivity) (by positivity)
        have hconst_int := setIntegral_mono_ae_restrict
          (integrableOn_const (hs := measure_ball_lt_top.ne))
          ((isRieszIntegrableAt_iff _ _ _).mp (hu.rieszIntegrable hx0)).integrableOn h_ae_z
        rw [setIntegral_const, smul_eq_mul, mul_comm] at hconst_int
        have hvol_rx : volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) (‖x‖ / 2)) =
            V₁ * (‖x‖ / 2) ^ (N : ℝ) := by
          rw [Measure.real_def, Measure.addHaar_ball_of_pos volume 0 (half_pos hx_pos),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (half_pos hx_pos).le _),
            finrank_euclideanSpace_fin, Real.rpow_natCast]
          dsimp [V₁]; rw [Measure.real_def]; ring
        have hpow1 : ((3 / 2 : ℝ) * ‖x‖) ^ (α - (N : ℝ)) =
            (3 / 2 : ℝ) ^ (α - (N : ℝ)) * ‖x‖ ^ (α - (N : ℝ)) :=
          Real.mul_rpow (by norm_num) hx_pos.le
        have hpow2 : (‖x‖ / 2) ^ (-p * ((N : ℝ) - 2)) =
            (1 / 2 : ℝ) ^ (-p * ((N : ℝ) - 2)) * ‖x‖ ^ (-p * ((N : ℝ) - 2)) := by
          rw [div_eq_mul_inv, mul_comm ‖x‖, Real.mul_rpow (by norm_num) hx_pos.le, one_div]
        have hpow3 : (‖x‖ / 2) ^ (N : ℝ) = (1 / 2 : ℝ) ^ (N : ℝ) * ‖x‖ ^ (N : ℝ) := by
          rw [div_eq_mul_inv, mul_comm ‖x‖, Real.mul_rpow (by norm_num) hx_pos.le, one_div]
        have hpow_x :
            ‖x‖ ^ (α - (N : ℝ)) * ‖x‖ ^ (-p * ((N : ℝ) - 2)) * ‖x‖ ^ (N : ℝ) =
            ‖x‖ ^ (α - p * ((N : ℝ) - 2)) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
        have h_eq_C1 : L_x * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) (‖x‖ / 2)) =
            C₁ * ‖x‖ ^ (α - p * ((N : ℝ) - 2)) := by
          dsimp [L_x]
          rw [hvol_rx, hpow1, hpow2, hpow3]
          calc ((3 / 2 : ℝ) ^ (α - (N : ℝ)) * ‖x‖ ^ (α - (N : ℝ))) *
                (c ^ p * ((1 / 2 : ℝ) ^ (-p * ((N : ℝ) - 2)) * ‖x‖ ^ (-p * ((N : ℝ) - 2)))) *
                (V₁ * ((1 / 2 : ℝ) ^ (N : ℝ) * ‖x‖ ^ (N : ℝ)))
              = C₁ * (‖x‖ ^ (α - (N : ℝ)) * ‖x‖ ^ (-p * ((N : ℝ) - 2)) * ‖x‖ ^ (N : ℝ)) := by
                  dsimp [C₁]; ring
            _ = C₁ * ‖x‖ ^ (α - p * ((N : ℝ) - 2)) := by rw [hpow_x]
        exact h_eq_C1.symm.trans_le (hconst_int.trans hsub_int)
      have huxq_low : c ^ q * ‖x‖ ^ (-q * ((N : ℝ) - 2)) ≤ u x ^ q := by
        have h1 := Real.rpow_le_rpow
          (mul_nonneg hc_pos.le (Real.rpow_nonneg hx_pos.le _)) (hu_low x hx0 hx_r0) hq₀.le
        rwa [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le,
          show (2 - (N : ℝ)) * q = -q * ((N : ℝ) - 2) by ring] at h1
      have hpow_tot :
          ‖x‖ ^ (α - p * ((N : ℝ) - 2)) * ‖x‖ ^ (-q * ((N : ℝ) - 2)) =
          ‖x‖ ^ (α - (p + q) * ((N : ℝ) - 2)) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      have hf_low : C₂ * ‖x‖ ^ (α - (p + q) * ((N : ℝ) - 2)) ≤ f x := by
        calc C₂ * ‖x‖ ^ (α - (p + q) * ((N : ℝ) - 2))
            = (C₁ * ‖x‖ ^ (α - p * ((N : ℝ) - 2))) * (c ^ q * ‖x‖ ^ (-q * ((N : ℝ) - 2))) := by
                dsimp [C₂]; rw [← hpow_tot]; ring
          _ ≤ rieszPotentialReal α (fun z ↦ u z ^ p) x * u x ^ q :=
              mul_le_mul hI_low huxq_low (by positivity)
                (rieszPotentialReal_nonneg_of_ae ((ae_ne_zeroCT hNpos).mono fun z hz ↦
                  Real.rpow_nonneg (hnn z hz) p))
          _ = f x := rfl
      have hf_nn_x : 0 ≤ f x :=
        (mul_nonneg hC₂_pos.le (Real.rpow_nonneg hx_pos.le _)).trans hf_low
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), Real.norm_of_nonneg hf_nn_x]
      exact (le_inv_mul_iff₀ hC₂_pos).mpr (by linarith)
    have hint_rpow : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
        ‖x‖ ^ (α - (p + q) * ((N : ℝ) - 2))) (ball 0 (r₀ / 2)) volume :=
      (hint_f_b.norm.const_mul C₂⁻¹).mono'
        (continuous_norm.measurable.pow_const _ |>.aestronglyMeasurable.restrict) h_ae
    have hlt := (TauCeti.integrableOn_norm_rpow_ball_iff (mu := volume)
      (E := EuclideanSpace ℝ (Fin N)) (s := α - (p + q) * ((N : ℝ) - 2))
      (half_pos hr₀_pos)).mp hint_rpow
    rw [hfin] at hlt
    have hlt' : p + q < ((N : ℝ) + α) / ((N : ℝ) - 2) := (lt_div_iff₀ hN2).mpr (by linarith)
    linarith
  · let x₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hNpos⟩ (1 : ℝ)
    have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
    have hx₀_ne : x₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hx₀_norm]; exact one_ne_zero)
    have hint_x₀ : Integrable (fun y ↦ ‖x₀ - y‖ ^ (α - (N : ℝ)) * u y ^ p) volume :=
      (isRieszIntegrableAt_iff _ _ _).mp (hu.rieszIntegrable hx₀_ne)
    let C₁ : ℝ := (2 : ℝ) ^ (α - (N : ℝ)) * c ^ p
    have hC₁_pos : 0 < C₁ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.rpow_pos_of_pos hc_pos p)
    have h_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume.restrict (ball 0 r₀),
        ‖‖y‖ ^ (-p * ((N : ℝ) - 2))‖ ≤ C₁⁻¹ * ‖‖x₀ - y‖ ^ (α - (N : ℝ)) * u y ^ p‖ := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (ae_ne_zeroCT hNpos)] with y hy hy0
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hy_lt : ‖y‖ < r₀ := mem_ball_zero_iff.mp hy
      have hy_half : ‖y‖ < 1 / 2 := lt_of_lt_of_le hy_lt hr₀_half
      have hxy_pos : 0 < ‖x₀ - y‖ := by
        have := norm_sub_norm_le x₀ y; rw [hx₀_norm] at this; linarith
      have hxy_le : ‖x₀ - y‖ ≤ 2 := by
        have := norm_sub_le x₀ y; rw [hx₀_norm] at this; linarith
      have hk_low : (2 : ℝ) ^ (α - (N : ℝ)) ≤ ‖x₀ - y‖ ^ (α - (N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (by linarith)
      have huyp_low : c ^ p * ‖y‖ ^ (-p * ((N : ℝ) - 2)) ≤ u y ^ p := by
        have h1 := Real.rpow_le_rpow
          (mul_nonneg hc_pos.le (Real.rpow_nonneg hy_pos.le _)) (hu_low y hy0 hy_lt) hp₀.le
        rwa [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hy_pos.le _), ← Real.rpow_mul hy_pos.le,
          show (2 - (N : ℝ)) * p = -p * ((N : ℝ) - 2) by ring] at h1
      have hlow : C₁ * ‖y‖ ^ (-p * ((N : ℝ) - 2)) ≤ ‖x₀ - y‖ ^ (α - (N : ℝ)) * u y ^ p := by
        calc C₁ * ‖y‖ ^ (-p * ((N : ℝ) - 2))
            = (2 : ℝ) ^ (α - (N : ℝ)) * (c ^ p * ‖y‖ ^ (-p * ((N : ℝ) - 2))) := by
                dsimp [C₁]; ring
          _ ≤ ‖x₀ - y‖ ^ (α - (N : ℝ)) * u y ^ p :=
              mul_le_mul hk_low huyp_low (by positivity) (by positivity)
      have hnn_y : 0 ≤ ‖x₀ - y‖ ^ (α - (N : ℝ)) * u y ^ p :=
        (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hy_pos.le _)).trans hlow
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _), Real.norm_of_nonneg hnn_y]
      exact (le_inv_mul_iff₀ hC₁_pos).mpr (by linarith)
    have hint_rpow : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖y‖ ^ (-p * ((N : ℝ) - 2))) (ball 0 r₀) volume :=
      (hint_x₀.integrableOn.norm.const_mul C₁⁻¹).mono'
        (continuous_norm.measurable.pow_const _ |>.aestronglyMeasurable.restrict) h_ae
    have hlt := (TauCeti.integrableOn_norm_rpow_ball_iff (mu := volume)
      (E := EuclideanSpace ℝ (Fin N)) (s := -p * ((N : ℝ) - 2)) hr₀_pos).mp hint_rpow
    rw [hfin] at hlt
    have hlt' : p < (N : ℝ) / ((N : ℝ) - 2) := (lt_div_iff₀ hN2).mpr (by linarith)
    linarith

/-- Sharp pole asymptotic `u(x) ‖x‖^{N - 2} → newtonianConst N * k` as `x → 0`, `x ≠ 0`, in the
subcritical Dirac regime Eq. (1.8) (`p + q < (N + α) / (N - 2)` and `p < N / (N - 2)`). -/
theorem tendsto_norm_rpow_mul_of_isSubcriticalDiracRegime {N : ℕ} {α p q k : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hreg : IsSubcriticalDiracRegime N α p q)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hup_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 < c₀ ∧
          ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → u x ^ p ≤ c₀ * ‖x‖ ^ (-αbar)))
    (hu_dirac : IsDistributionalDiracChoquardSol α p q k u) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ u x * ‖x‖ ^ ((N : ℝ) - 2))
      (𝓝[≠] 0) (𝓝 (newtonianConst N * k)) := by
  have hNpos : 0 < N := by omega
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  obtain ⟨C, hC_pos, hC⟩ := exists_scaleInvariant_bound_of_choquard hN hα₀ hαN hp₀ hq₀ hq₁ hreg
    hu hnn hup_decay hu_dirac
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
  have heq_gp : ∀ x ≠ 0, u x = greenPotential f x + k * greenKernel x :=
    eqOn_greenPotential_add_const_mul_greenKernel_of_choquard hN hα₀ hαN hp₀ hq₀ hq₁ hu hnn
      hup_decay hu_dirac
  obtain ⟨M_f, hM_f_pos, _, _, hf_far_pt, _⟩ :=
    exists_far_bounds_of_choquard hN hα₀ hαN hp₀ hq₀ hq₁ hu hnn hup_decay
  have hf_nn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ f x := fun x hx ↦
    mul_nonneg (rieszPotentialReal_nonneg_of_ae ((ae_ne_zeroCT hNpos).mono fun z hz ↦
      Real.rpow_nonneg (hnn z hz) p)) (Real.rpow_nonneg (hnn x hx) q)
  have hf_far : ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M := by
    refine ⟨2, M_f, ae_of_all _ fun y hy ↦ ?_⟩
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [abs_of_nonneg (hf_nn y hy0)]
    exact hf_far_pt y (by linarith)
  obtain ⟨hpq_crit, hp_crit⟩ := (isSubcriticalDiracRegime_iff N α p q).mp hreg
  have hpm_lt : p * ((N : ℝ) - 2) < (N : ℝ) := (lt_div_iff₀ hN2).mp hp_crit
  have hpqm_lt : (p + q) * ((N : ℝ) - 2) < (N : ℝ) + α := (lt_div_iff₀ hN2).mp hpq_crit
  have hqm_lt : q * ((N : ℝ) - 2) < (N : ℝ) := by nlinarith
  let δ_s : ℝ := min (((N : ℝ) - α) / 2) (((N : ℝ) - q * ((N : ℝ) - 2)) / 2)
  have hδ_s_pos : 0 < δ_s := lt_min (half_pos (sub_pos.mpr hαN)) (half_pos (sub_pos.mpr hqm_lt))
  let s : ℝ := if α < p * ((N : ℝ) - 2) then p * ((N : ℝ) - 2) else α + δ_s
  let γ : ℝ := (s - α) + q * ((N : ℝ) - 2)
  have hs_props : α < s ∧ s < (N : ℝ) ∧ p * ((N : ℝ) - 2) ≤ s ∧ 0 ≤ γ ∧ γ < (N : ℝ) := by
    by_cases h_lt : α < p * ((N : ℝ) - 2)
    · have hs_eq : s = p * ((N : ℝ) - 2) := ite_eq_left_iff.mpr fun h ↦ absurd h_lt h
      have hγ_eq : γ = (p + q) * ((N : ℝ) - 2) - α := by dsimp [γ]; rw [hs_eq]; ring
      refine ⟨hs_eq ▸ h_lt, hs_eq ▸ hpm_lt, hs_eq.ge, ?_, ?_⟩
      · dsimp [γ]; linarith [mul_nonneg hq₀.le hN2.le]
      · rw [hγ_eq]; linarith
    · have hs_eq : s = α + δ_s := ite_eq_right_iff.mpr fun h ↦ absurd h h_lt
      have hle1 : δ_s ≤ ((N : ℝ) - α) / 2 := min_le_left _ _
      have hle2 : δ_s ≤ ((N : ℝ) - q * ((N : ℝ) - 2)) / 2 := min_le_right _ _
      have hps : p * ((N : ℝ) - 2) ≤ α := not_lt.mp h_lt
      refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
      · dsimp [γ]; rw [hs_eq]; linarith [mul_nonneg hq₀.le hN2.le]
      · dsimp [γ]; rw [hs_eq]; linarith
  obtain ⟨hαs, hsN, hps, hγ0, hγN⟩ := hs_props
  obtain ⟨C_I, hC_I_nn, hC_I⟩ := integral_ball_norm_sub_rpow_mul_norm_rpow_le hN hα₀ hαs hsN
  let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ max (u z) 0
  have huPos_eq : ∀ z ≠ 0, uPos z = u z := fun z hz ↦ max_eq_left (hnn z hz)
  have huPos_nn : ∀ z, 0 ≤ uPos z := fun z ↦ le_max_right _ _
  have huPos_meas : Measurable uPos :=
    measurable_of_continuousOn_compl_zeroCT
      (fun z hz ↦ (hu.contDiffOn.continuousOn z hz).sup continuousWithinAt_const)
  have huPos_p_ae : (fun z : EuclideanSpace ℝ (Fin N) ↦ uPos z ^ p) =ᵐ[volume]
      fun z ↦ u z ^ p :=
    (ae_ne_zeroCT hNpos).mono fun z hz ↦ by dsimp only; rw [huPos_eq z hz]
  have hup_loc : LocallyIntegrable (fun z : EuclideanSpace ℝ (Fin N) ↦ u z ^ p) volume := by
    rcases hup_decay with h | ⟨h, _⟩
    · exact h.locallyIntegrable
    · exact h
  have hint_cb8 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ uPos z ^ p)
      (closedBall 0 8) volume :=
    (hup_loc.congr huPos_p_ae.symm).integrableOn_isCompact (isCompact_closedBall 0 8)
  let M_mid8 : ℝ := ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin N)) 8, uPos z ^ p
  have hM_mid8_nn : 0 ≤ M_mid8 := setIntegral_nonneg measurableSet_closedBall
    fun _ _ ↦ Real.rpow_nonneg (huPos_nn _) p
  let C_mid8 : ℝ := (1 / 2 : ℝ) ^ (α - (N : ℝ)) * M_mid8
  have hC_mid8_nn : 0 ≤ C_mid8 := mul_nonneg (by positivity) hM_mid8_nn
  obtain ⟨C_far8, hC_far8_nn, hC_far8⟩ :=
    exists_rieszPotentialReal_compl_ball8_bdd hN hα₀ hαN hnn
      (hup_decay.imp_right fun ⟨h1, αbar, c₀, h2, h3, h4, h5⟩ ↦ ⟨h1, αbar, c₀, h2, h3, h4.le, h5⟩)
  let g₁ : EuclideanSpace ℝ (Fin N) → ℝ := (ball 0 1).indicator (fun z ↦ uPos z ^ p)
  let g₂ : EuclideanSpace ℝ (Fin N) → ℝ := (ball 0 8 \ ball 0 1).indicator (fun z ↦ uPos z ^ p)
  let g₃ : EuclideanSpace ℝ (Fin N) → ℝ := (ball 0 8)ᶜ.indicator (fun z ↦ uPos z ^ p)
  have hg_sum : (fun z : EuclideanSpace ℝ (Fin N) ↦ uPos z ^ p) = g₁ + g₂ + g₃ := by
    ext z; simp only [Pi.add_apply, g₁, g₂, g₃]
    by_cases hz1 : z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1
    · have hz8 : z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 8 := ball_subset_ball (by norm_num) hz1
      simp [hz1, hz8]
    · by_cases hz8 : z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 8 <;> simp [hz1, hz8]
  have hg₁_meas : AEStronglyMeasurable g₁ volume :=
    (huPos_meas.pow_const p).aestronglyMeasurable.indicator measurableSet_ball
  have hg₂_meas : AEStronglyMeasurable g₂ volume :=
    (huPos_meas.pow_const p).aestronglyMeasurable.indicator
      (measurableSet_ball.diff measurableSet_ball)
  have hg₃_meas : AEStronglyMeasurable g₃ volume :=
    (huPos_meas.pow_const p).aestronglyMeasurable.indicator measurableSet_ball.compl
  let C' : ℝ := (C ^ p * C_I + C_mid8 + C_far8) * C ^ q
  have hC'_nn : 0 ≤ C' := by positivity
  have hf_near : ∀ᵐ y ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)),
      |f y| ≤ C' * (1 + ‖y‖ ^ (-γ)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_ne_zeroCT hNpos)] with y hy hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_half : ‖y‖ < 1 / 2 := mem_ball_zero_iff.mp hy
    have hy_ri : IsRieszIntegrableAt α (fun z ↦ uPos z ^ p) y :=
      isRieszIntegrableAt_congr_ae huPos_p_ae.symm (hu.rieszIntegrable hy0)
    have hy_g1 : IsRieszIntegrableAt α g₁ y := isRieszIntegrableAt_of_nonneg_le_ae hg₁_meas
      (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (huPos_nn _) p) _)
      (ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ ball 0 1 <;> simp [g₁, hz, Real.rpow_nonneg (huPos_nn _) p])
      hy_ri
    have hy_g2 : IsRieszIntegrableAt α g₂ y := isRieszIntegrableAt_of_nonneg_le_ae hg₂_meas
      (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (huPos_nn _) p) _)
      (ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ ball 0 8 \ ball 0 1 <;> simp [g₂, hz, Real.rpow_nonneg (huPos_nn _) p])
      hy_ri
    have hy_g3 : IsRieszIntegrableAt α g₃ y := isRieszIntegrableAt_of_nonneg_le_ae hg₃_meas
      (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (huPos_nn _) p) _)
      (ae_of_all _ fun z ↦ by
        by_cases hz : z ∈ (ball 0 8)ᶜ <;> simp [g₃, hz, Real.rpow_nonneg (huPos_nn _) p])
      hy_ri
    obtain ⟨hint_ball, hI_ball⟩ := hC_I y hy hy0
    have hI_1 : rieszPotentialReal α g₁ y ≤ (C ^ p * C_I) * ‖y‖ ^ (α - s) := by
      have h_eq : rieszPotentialReal α g₁ y =
          ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ‖y - z‖ ^ (α - (N : ℝ)) * uPos z ^ p := by
        rw [rieszPotentialReal_def, ← integral_indicator measurableSet_ball]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by
          by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1 <;> simp [g₁, hz])
      have h_ae_z : ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume.restrict (ball 0 1),
          ‖y - z‖ ^ (α - (N : ℝ)) * uPos z ^ p ≤
          C ^ p * (‖y - z‖ ^ (α - (N : ℝ)) * ‖z‖ ^ (-s)) := by
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (ae_ne_zeroCT hNpos)] with z hz hz0
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hz_le1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
        have huz : uPos z ≤ C * ‖z‖ ^ (2 - (N : ℝ)) := by
          rw [huPos_eq z hz0]; exact hC z hz0 hz_le1
        have huzp : uPos z ^ p ≤ C ^ p * ‖z‖ ^ (-p * ((N : ℝ) - 2)) := by
          have h1 := Real.rpow_le_rpow (huPos_nn z) huz hp₀.le
          rwa [Real.mul_rpow hC_pos.le (Real.rpow_nonneg hz_pos.le _),
            ← Real.rpow_mul hz_pos.le,
            show (2 - (N : ℝ)) * p = -p * ((N : ℝ) - 2) by ring] at h1
        have hzs : ‖z‖ ^ (-p * ((N : ℝ) - 2)) ≤ ‖z‖ ^ (-s) :=
          Real.rpow_le_rpow_of_exponent_ge hz_pos hz_le1 (by linarith)
        calc ‖y - z‖ ^ (α - (N : ℝ)) * uPos z ^ p
            ≤ ‖y - z‖ ^ (α - (N : ℝ)) * (C ^ p * ‖z‖ ^ (-s)) :=
              mul_le_mul_of_nonneg_left (huzp.trans (mul_le_mul_of_nonneg_left hzs (by positivity)))
                (Real.rpow_nonneg (norm_nonneg _) _)
          _ = C ^ p * (‖y - z‖ ^ (α - (N : ℝ)) * ‖z‖ ^ (-s)) := by ring
      have hint_lhs : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦
          ‖y - z‖ ^ (α - (N : ℝ)) * uPos z ^ p) (ball 0 1) volume := by
        rw [isRieszIntegrableAt_iff] at hy_g1
        refine hy_g1.integrableOn.congr_fun (fun z hz ↦ ?_) measurableSet_ball
        simp [g₁, hz]
      have hmono : ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ‖y - z‖ ^ (α - (N : ℝ)) * uPos z ^ p ≤
          C ^ p * ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ‖y - z‖ ^ (α - (N : ℝ)) * ‖z‖ ^ (-s) := by
        rw [← integral_const_mul]
        exact setIntegral_mono_ae_restrict hint_lhs (hint_ball.const_mul _) h_ae_z
      rw [h_eq]
      exact hmono.trans ((mul_le_mul_of_nonneg_left hI_ball (by positivity)).trans_eq (by ring))
    have hI_2 : rieszPotentialReal α g₂ y ≤ C_mid8 := by
      have h_eq : rieszPotentialReal α g₂ y =
          ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 8 \ ball 0 1,
            ‖y - z‖ ^ (α - (N : ℝ)) * uPos z ^ p := by
        rw [rieszPotentialReal_def,
          ← integral_indicator (measurableSet_ball.diff measurableSet_ball)]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by
          by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 8 \ ball 0 1 <;> simp [g₂, hz])
      have h_ae_z : ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume.restrict (ball 0 8 \ ball 0 1),
          ‖y - z‖ ^ (α - (N : ℝ)) * uPos z ^ p ≤ (1 / 2 : ℝ) ^ (α - (N : ℝ)) * uPos z ^ p := by
        filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with z hz
        have hz1 : 1 ≤ ‖z‖ := by simpa [mem_ball_zero_iff, not_lt] using hz.2
        have hyz : 1 / 2 ≤ ‖y - z‖ := by
          have := norm_sub_norm_le z y; rw [norm_sub_rev] at this; linarith
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hyz (by linarith))
          (Real.rpow_nonneg (huPos_nn _) p)
      have hint_lhs : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦
          ‖y - z‖ ^ (α - (N : ℝ)) * uPos z ^ p) (ball 0 8 \ ball 0 1) volume := by
        rw [isRieszIntegrableAt_iff] at hy_g2
        refine hy_g2.integrableOn.congr_fun (fun z hz ↦ ?_)
          (measurableSet_ball.diff measurableSet_ball)
        simp [g₂, hz]
      have hsub8 : ball (0 : EuclideanSpace ℝ (Fin N)) 8 \ ball 0 1 ⊆ closedBall 0 8 :=
        Set.sdiff_subset.trans ball_subset_closedBall
      rw [h_eq]
      calc ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 8 \ ball 0 1,
            ‖y - z‖ ^ (α - (N : ℝ)) * uPos z ^ p
          ≤ ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 8 \ ball 0 1,
              (1 / 2 : ℝ) ^ (α - (N : ℝ)) * uPos z ^ p :=
            setIntegral_mono_ae_restrict hint_lhs
              ((hint_cb8.mono_set hsub8).const_mul _) h_ae_z
        _ = (1 / 2 : ℝ) ^ (α - (N : ℝ)) *
              ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 8 \ ball 0 1, uPos z ^ p :=
            integral_const_mul _ _
        _ ≤ C_mid8 :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_cb8
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (huPos_nn _) p)
              (Eventually.of_forall hsub8)) (by positivity)
    have hI_3 : rieszPotentialReal α g₃ y ≤ C_far8 :=
      (hC_far8 y (ball_subset_ball (by norm_num) hy)).2
    have hI_tot : rieszPotentialReal α (fun z ↦ u z ^ p) y ≤
        (C ^ p * C_I + C_mid8 + C_far8) * ‖y‖ ^ (α - s) := by
      have h1_le : (1 : ℝ) ≤ ‖y‖ ^ (α - s) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy_pos (by linarith) (by linarith)
      calc rieszPotentialReal α (fun z ↦ u z ^ p) y
          = rieszPotentialReal α (g₁ + g₂ + g₃) y := by
            rw [← hg_sum]; exact rieszPotentialReal_congr_ae huPos_p_ae.symm
        _ = rieszPotentialReal α g₁ y + rieszPotentialReal α g₂ y + rieszPotentialReal α g₃ y := by
            rw [rieszPotentialReal_add (isRieszIntegrableAt_add hy_g1 hy_g2) hy_g3,
              rieszPotentialReal_add hy_g1 hy_g2]
        _ ≤ (C ^ p * C_I) * ‖y‖ ^ (α - s) + (C_mid8 + C_far8) * 1 := by linarith
        _ ≤ (C ^ p * C_I) * ‖y‖ ^ (α - s) + (C_mid8 + C_far8) * ‖y‖ ^ (α - s) := by
            gcongr
        _ = (C ^ p * C_I + C_mid8 + C_far8) * ‖y‖ ^ (α - s) := by ring
    have huy_q : u y ^ q ≤ C ^ q * ‖y‖ ^ (-q * ((N : ℝ) - 2)) := by
      have h1 := Real.rpow_le_rpow (hnn y hy0) (hC y hy0 (by linarith)) hq₀.le
      rwa [Real.mul_rpow hC_pos.le (Real.rpow_nonneg hy_pos.le _), ← Real.rpow_mul hy_pos.le,
        show (2 - (N : ℝ)) * q = -q * ((N : ℝ) - 2) by ring] at h1
    have hpow_y : ‖y‖ ^ (α - s) * ‖y‖ ^ (-q * ((N : ℝ) - 2)) = ‖y‖ ^ (-γ) := by
      rw [← Real.rpow_add hy_pos]; dsimp [γ]; congr 1; ring
    rw [abs_of_nonneg (hf_nn y hy0)]
    calc f y
        ≤ ((C ^ p * C_I + C_mid8 + C_far8) * ‖y‖ ^ (α - s)) *
            (C ^ q * ‖y‖ ^ (-q * ((N : ℝ) - 2))) :=
          mul_le_mul hI_tot huy_q (Real.rpow_nonneg (hnn y hy0) q) (by positivity)
      _ = C' * (‖y‖ ^ (α - s) * ‖y‖ ^ (-q * ((N : ℝ) - 2))) := by dsimp [C']; ring
      _ = C' * ‖y‖ ^ (-γ) := by rw [hpow_y]
      _ ≤ C' * (1 + ‖y‖ ^ (-γ)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC'_nn
  have hv_tend := tendsto_norm_rpow_mul_greenPotential_zero_of_le_norm_rpow hN
    hu_dirac.locallyIntegrable_nonlinearity hf_far (by norm_num : (0 : ℝ) < 1 / 2)
    hγ0 hγN hf_near
  have hk_tend := (tendsto_greenKernel_mul_norm_rpow_zero hN).const_mul k
  have hsum := hv_tend.add hk_tend
  rw [zero_add, mul_comm k (newtonianConst N)] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  rw [heq_gp x hx]
  ring

/-- Complete Theorem 1.2: under `3 ≤ N`, `0 < α < N`, `0 < p`, `0 < q < 1`, and
`IsSingularClassifRegime N α p q`, any nonnegative classical punctured Choquard solution `u` with
`u^p ∈ L¹(ℝ^N)` or `u^p ∈ L¹_loc(ℝ^N)` and `u(x)^p ≤ c₀ ‖x‖^{-ᾱ}` (`ᾱ ∈ (α, N)`) solves
`-Δ u + u = I_α[u^p] u^q + k δ₀` in `𝓓'(ℝ^N)` for a unique `k ≥ 0`, with `k = 0` in the
supercritical regime Eq. (1.7), classical `C²(ℝ^N)` whole-space extension when `k = 0` in the
subcritical regime Eq. (1.8), and sharp pole asymptotic
`u(x) ‖x‖^{N - 2} → newtonianConst N * k` when `k > 0` in Eq. (1.8). -/
theorem theorem_1_2_classification {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (_hclass : IsSingularClassifRegime N α p q)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hup_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 < c₀ ∧
          ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → u x ^ p ≤ c₀ * ‖x‖ ^ (-αbar))) :
    ∃ k : ℝ, 0 ≤ k ∧ IsDistributionalDiracChoquardSol α p q k u ∧
      (IsSupercriticalDiracRegime N α p q → k = 0) ∧
      (IsSubcriticalDiracRegime N α p q →
        (k = 0 → ∃ u_ext : EuclideanSpace ℝ (Fin N) → ℝ,
          IsClassicalWholeSpaceChoquardSol α p q u_ext ∧
          (∀ x : EuclideanSpace ℝ (Fin N), 0 ≤ u_ext x) ∧
          (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → u_ext x = u x)) ∧
        (0 < k → Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ u x * ‖x‖ ^ ((N : ℝ) - 2))
          (𝓝[≠] 0) (𝓝 (newtonianConst N * k)))) := by
  obtain ⟨k, hk_nn, hu_dirac⟩ := exists_distributionalDirac_of_isClassicalPuncturedChoquardSol hN
    hα₀ hαN hp₀ hq₀ hq₁ hu hnn hup_decay
  refine ⟨k, hk_nn, hu_dirac,
    fun hsup ↦ dirac_eq_zero_of_isSupercriticalDiracRegime hN hα₀ hαN hp₀ hq₀ hq₁ hsup hu hnn
      hup_decay hu_dirac,
    fun hsub ↦ ⟨fun hk0 ↦ ?_, fun _ ↦ ?_⟩⟩
  · rw [hk0] at hu_dirac
    exact exists_classicalWholeSpace_of_dirac_zero hN hα₀ hαN hp₀ hq₀ hq₁ hsub hu hnn
      hup_decay hu_dirac
  · exact tendsto_norm_rpow_mul_of_isSubcriticalDiracRegime hN hα₀ hαN hp₀ hq₀ hq₁ hsub hu hnn
      hup_decay hu_dirac

/-- Joint non-vacuity witness for Theorem 1.2 (`theorem_1_2_classification`): at `N = 3`, `α = 2`,
`p = 2`, `q = 1 / 2`, all standing hypotheses, `IsSingularClassifRegime`, and
`IsSubcriticalDiracRegime` hold simultaneously, and `minimalSingularSol 3 2 2 (1 / 2) (kStar / 2)`
provides a strictly positive classical punctured and distributional Dirac solution with
`u ^ 2 ∈ L¹(ℝ³)`, `0 < kStar / 2`, and sharp pole asymptotic `newtonianConst 3 * (kStar / 2)`. -/
theorem nonvacuous_theorem_1_2 :
    (3 ≤ 3 ∧ 0 < (2 : ℝ) ∧ (2 : ℝ) < 3 ∧
      0 < (2 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    IsSingularClassifRegime 3 2 2 (1 / 2) ∧
    IsSubcriticalDiracRegime 3 2 2 (1 / 2) ∧
    ∃ kStar > 0,
      let u := minimalSingularSol 3 2 2 (1 / 2) (kStar / 2)
      0 < kStar / 2 ∧
      IsClassicalPuncturedChoquardSol 2 2 (1 / 2) u ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → 0 < u x) ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ u y ^ (2 : ℝ)) volume ∧
      IsDistributionalDiracChoquardSol 2 2 (1 / 2) (kStar / 2) u ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ u x * ‖x‖ ^ ((3 : ℝ) - 2))
        (𝓝[≠] 0) (𝓝 (newtonianConst 3 * (kStar / 2))) := by
  have hstand : 3 ≤ 3 ∧ 0 < (2 : ℝ) ∧ (2 : ℝ) < 3 ∧
      0 < (2 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hclass : IsSingularClassifRegime 3 2 2 (1 / 2) := by
    rw [isSingularClassifRegime_iff]
    norm_num
  have hsub : IsSubcriticalDiracRegime 3 2 2 (1 / 2) := by
    rw [isSubcriticalDiracRegime_iff]
    norm_num
  have hstrict : IsStrictSubcriticalExistRegime 3 2 2 (1 / 2) := by
    rw [isStrictSubcriticalExistRegime_iff]
    norm_num
  obtain ⟨_, kStar, hkStar, _, _, hsol⟩ := theorem_1_3_minimal_singular_sol (N := 3)
    (α := 2) (p := 2) (q := 1 / 2) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hstrict
  obtain ⟨hu_dist, hu_class, hu_pos, hu_int, hu_pole, _, _, _, _, _⟩ :=
    hsol (kStar / 2) (half_pos hkStar) (half_lt_self hkStar)
  exact ⟨hstand, hclass, hsub, kStar, hkStar, half_pos hkStar, hu_class, hu_pos, hu_int,
    hu_dist, hu_pole⟩

end ClassificationMain

end Papers.arxiv_1610_09062
