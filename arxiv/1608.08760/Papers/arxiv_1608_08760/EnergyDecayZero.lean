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

import PaperLib.Analysis.ODE.ContinuousOpial
import PaperLib.Analysis.ODE.QuasiFejer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Case `ν = 0` of Energy Decay (`arXiv:1608.08760v2`, Proposition 2.1)

Formalization of the `ν = 0` boundary case of Proposition 2.1 (`\label{pr1}`) from Balti and May
(`arXiv:1608.08760v2`, Section 2): when `g ∈ L¹([0, ∞); H)`, the weighted dissipation satisfies
`(1 + t)^{-α} |u'(t)|^2 ∈ L¹([0, ∞))` and `\mathcal{E}(t) → 0` as `t → ∞`.

## Main declarations

- `isLocallyW11On_const_mul_one_add_rpow`: `W^{1,1}_{loc}` regularity for `t ↦ c * (1 + t)^r`.
- `energy_decay_and_dissipation_zero`: boundary case `ν = 0` of Proposition 2.1.

## Source correspondence

- `main.tex` (§2, Proposition 2.1 `\label{pr1}`, lines 265–481,
  `ν = 0`): `energy_decay_and_dissipation_zero`.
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

private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun t ↦ φ t ^ 2) volume a b)
    (hψ : IntervalIntegrable (fun t ↦ ψ t ^ 2) volume a b)
    (hφψ : IntervalIntegrable (fun t ↦ φ t * ψ t) volume a b) :
    (∫ t in a..b, φ t * ψ t) ^ 2 ≤ (∫ t in a..b, φ t ^ 2) * (∫ t in a..b, ψ t ^ 2) := by
  let A : ℝ := ∫ t in a..b, φ t ^ 2
  let B : ℝ := ∫ t in a..b, φ t * ψ t
  let C : ℝ := ∫ t in a..b, ψ t ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
  have hquad : ∀ c : ℝ, 0 ≤ A * c ^ 2 - 2 * B * c + C := fun c ↦ by
    have hnn : 0 ≤ ∫ t in a..b, (c * φ t - ψ t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
    have hexp : (fun t ↦ (c * φ t - ψ t) ^ 2) =
        (fun t ↦ c ^ 2 * φ t ^ 2 - 2 * c * (φ t * ψ t) + ψ t ^ 2) := by ext t; ring
    have hint : ∫ t in a..b, (c * φ t - ψ t) ^ 2 = A * c ^ 2 - 2 * B * c + C := by
      rw [hexp, intervalIntegral.integral_add ((hφ.const_mul (c ^ 2)).sub (hφψ.const_mul (2 * c)))
          hψ,
        intervalIntegral.integral_sub (hφ.const_mul (c ^ 2)) (hφψ.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [A, B, C]; ring
    linarith
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · by_contra hgt
    push Not at hgt
    change A * C < B ^ 2 at hgt
    have hB0 : B ≠ 0 := fun hB ↦ by
      rw [← hA0, hB, zero_mul, sq, mul_zero] at hgt
      exact lt_irrefl 0 hgt
    have hneg := hquad ((C + 1) / (2 * B))
    have heq : A * ((C + 1) / (2 * B)) ^ 2 - 2 * B * ((C + 1) / (2 * B)) + C = -1 := by
      rw [← hA0]; field_simp [hB0]; ring
    linarith
  · have h := hquad (B / A)
    have heq : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [heq, le_div_iff₀ hA_pos, zero_mul] at h
    linarith

end Helpers

/-- For every `c, r : ℝ`, `t ↦ c * (1 + t)^r` belongs to `W^{1,1}_{loc}([0, ∞); ℝ)` with weak
derivative `t ↦ c * r * (1 + t)^(r - 1)`. -/
theorem isLocallyW11On_const_mul_one_add_rpow (c r : ℝ) :
    IsLocallyW11On (fun t : ℝ ↦ c * (1 + t) ^ r)
      (fun t : ℝ ↦ c * r * (1 + t) ^ (r - 1)) := by
  have h := (isLocallyW11On_one_add_rpow r).const_smul c
  have heq1 : (c • fun t : ℝ ↦ (1 + t) ^ r) = fun t : ℝ ↦ c * (1 + t) ^ r := rfl
  have heq2 : (c • fun t : ℝ ↦ r * (1 + t) ^ (r - 1)) =
      fun t : ℝ ↦ c * r * (1 + t) ^ (r - 1) := by
    ext t; simp [smul_eq_mul, mul_assoc]
  rwa [heq1, heq2] at h

/-! ### 1. Boundary Case `ν = 0` of Proposition 2.1 (`\label{pr1}`) -/

section ZeroCase

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_embed_sub_le_rpow_beta {ι : V →L[ℝ] H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hsol : IsEnergySolutionClass ι u u' u'')
    {α : ℝ} (hα_nn : 0 ≤ α) (u_bar : V)
    (hdiss : IntegrableOn (fun t ↦ (1 + t) ^ (-α) * ‖solVelH ι u t‖ ^ 2) (Ici 0)) :
    let D : ℝ := ∫ s in Ici (0 : ℝ), (1 + s) ^ (-α) * ‖solVelH ι u s‖ ^ 2
    let C_u : ℝ := ‖ι (u 0 - u_bar)‖ + Real.sqrt (D / (α + 1))
    0 ≤ C_u ∧ ∀ t ≥ 0, ‖ι (u t - u_bar)‖ ≤ C_u * (1 + t) ^ ((1 + α) / 2) := by
  have := hsol.completeSpace_V
  have := hsol.completeSpace_H
  let β : ℝ := (1 + α) / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  let D : ℝ := ∫ s in Ici (0 : ℝ), (1 + s) ^ (-α) * ‖solVelH ι u s‖ ^ 2
  have hD_nn : 0 ≤ D := setIntegral_nonneg measurableSet_Ici fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (sq_nonneg _)
  let C_u : ℝ := ‖ι (u 0 - u_bar)‖ + Real.sqrt (D / (α + 1))
  refine ⟨by positivity, fun t ht ↦ ?_⟩
  have hιu_w11 : IsLocallyW11On (fun s ↦ ι (u s - u_bar)) (fun s ↦ ι (u' s)) :=
    (hsol.1.sub_const u_bar).comp_clm ι
  have hftc := hιu_w11.integral_eq_sub le_rfl ht
  have hvel_eq : ∫ r in (0 : ℝ)..t, ι (u' r) = ∫ r in (0 : ℝ)..t, solVelH ι u r := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_restrict_Ioi_of_uIoc hsol.2.2 le_rfl ht] with r hr hmem
    exact (hr hmem).symm
  rw [hvel_eq] at hftc
  have hnorm_diff : ‖ι (u t - u_bar)‖ ≤ ‖ι (u 0 - u_bar)‖ + ∫ r in (0 : ℝ)..t, ‖solVelH ι u r‖ := by
    have heq : ι (u t - u_bar) = ι (u 0 - u_bar) + ∫ r in (0 : ℝ)..t, solVelH ι u r := by
      rw [hftc]; abel
    calc ‖ι (u t - u_bar)‖ ≤ ‖ι (u 0 - u_bar)‖ + ‖∫ r in (0 : ℝ)..t, solVelH ι u r‖ := by
          rw [heq]; exact norm_add_le _ _
      _ ≤ ‖ι (u 0 - u_bar)‖ + ∫ r in (0 : ℝ)..t, ‖solVelH ι u r‖ := by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht
  have hφ_int : IntervalIntegrable (fun r : ℝ ↦ ((1 + r) ^ (α / 2)) ^ 2) volume 0 t :=
    (((continuousOn_one_add_rpow (α / 2) le_rfl).mono Icc_subset_Ici_self).pow
      2).intervalIntegrable_of_Icc ht
  have hψ_int : IntervalIntegrable (fun r : ℝ ↦ ((1 + r) ^ (-α / 2) * ‖solVelH ι u r‖) ^ 2)
      volume 0 t :=
    ((((continuousOn_one_add_rpow (-α / 2) le_rfl).mono Icc_subset_Ici_self).mul
      (hsol.2.1.continuousOn.mono Icc_subset_Ici_self).norm).pow 2).intervalIntegrable_of_Icc ht
  have hφψ_int : IntervalIntegrable
      (fun r : ℝ ↦ (1 + r) ^ (α / 2) * ((1 + r) ^ (-α / 2) * ‖solVelH ι u r‖)) volume 0 t :=
    (((continuousOn_one_add_rpow (α / 2) le_rfl).mono Icc_subset_Ici_self).mul
      (((continuousOn_one_add_rpow (-α / 2) le_rfl).mono Icc_subset_Ici_self).mul
        (hsol.2.1.continuousOn.mono Icc_subset_Ici_self).norm)).intervalIntegrable_of_Icc ht
  have hcs_int := intervalIntegral_cauchy_schwarz ht hφ_int hψ_int hφψ_int
  have hprod_eq : ∫ r in (0 : ℝ)..t, ‖solVelH ι u r‖ =
      ∫ r in (0 : ℝ)..t, (1 + r) ^ (α / 2) * ((1 + r) ^ (-α / 2) * ‖solVelH ι u r‖) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht] at hr
    have h1r : 0 < 1 + r := by linarith [hr.1]
    rw [← mul_assoc, ← Real.rpow_add h1r]
    have hexp0 : α / 2 + -α / 2 = 0 := by ring
    rw [hexp0, Real.rpow_zero, one_mul]
  have hpow_int : ∫ r in (0 : ℝ)..t, ((1 + r) ^ (α / 2)) ^ 2 ≤ (1 + t) ^ (α + 1) / (α + 1) := by
    have hrew : ∫ r in (0 : ℝ)..t, ((1 + r) ^ (α / 2)) ^ 2 = ∫ r in (0 : ℝ)..t, (1 + r) ^ α := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ht] at hr
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hr.1])]
      simp
    rw [hrew, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ (1 + r) ^ (α + 1) / (α + 1)) (fun s hs ↦ ?_)
      (((continuousOn_one_add_rpow α le_rfl).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
        ht)]
    · have hpos_den : 0 < α + 1 := by linarith
      have hpos_div : 0 ≤ 1 / (α + 1) := by positivity
      simp only [add_zero, Real.one_rpow]; linarith
    · rw [uIcc_of_le ht] at hs
      have hpos_s : 0 < 1 + s := by linarith [hs.1]
      have hpos_den : α + 1 ≠ 0 := by linarith
      have hd := (((hasDerivAt_id' s).const_add 1).rpow_const (p := α + 1)
        (Or.inl hpos_s.ne')).div_const (α + 1)
      refine hd.congr_deriv ?_
      have hsub1 : α + 1 - 1 = α := by ring
      rw [hsub1, one_mul, mul_div_cancel_left₀ _ hpos_den]
  have hvel_int : ∫ r in (0 : ℝ)..t, ((1 + r) ^ (-α / 2) * ‖solVelH ι u r‖) ^ 2 ≤ D := by
    have hrew : ∫ r in (0 : ℝ)..t, ((1 + r) ^ (-α / 2) * ‖solVelH ι u r‖) ^ 2 =
        ∫ r in (0 : ℝ)..t, (1 + r) ^ (-α) * ‖solVelH ι u r‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ht] at hr
      rw [mul_pow, ← Real.rpow_natCast ((1 + r) ^ (-α / 2)) 2,
        ← Real.rpow_mul (by linarith [hr.1])]
      have h2 : -α / 2 * (2 : ℕ) = -α := by ring
      rw [h2]
    rw [hrew, intervalIntegral.integral_of_le ht]
    refine setIntegral_mono_set hdiss ?_
      (Ioc_subset_Icc_self.trans Icc_subset_Ici_self).eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (sq_nonneg _)
  have hsq_le : (∫ r in (0 : ℝ)..t, ‖solVelH ι u r‖) ^ 2 ≤
      (D / (α + 1)) * (1 + t) ^ (α + 1) := by
    rw [hprod_eq]
    refine hcs_int.trans ?_
    have h2_nn : 0 ≤ (1 + t) ^ (α + 1) / (α + 1) := by positivity
    calc (∫ r in (0 : ℝ)..t, ((1 + r) ^ (α / 2)) ^ 2) *
          (∫ r in (0 : ℝ)..t, ((1 + r) ^ (-α / 2) * ‖solVelH ι u r‖) ^ 2)
        ≤ ((1 + t) ^ (α + 1) / (α + 1)) * D := mul_le_mul hpow_int hvel_int
            (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _) h2_nn
      _ = (D / (α + 1)) * (1 + t) ^ (α + 1) := by ring
  have hsqrt_le : ∫ r in (0 : ℝ)..t, ‖solVelH ι u r‖ ≤
      Real.sqrt (D / (α + 1)) * (1 + t) ^ β := by
    have h1 : Real.sqrt ((D / (α + 1)) * (1 + t) ^ (α + 1)) =
        Real.sqrt (D / (α + 1)) * (1 + t) ^ β := by
      have h1t_nn : 0 ≤ 1 + t := by linarith
      rw [Real.sqrt_mul (div_nonneg hD_nn (by linarith)), Real.sqrt_eq_rpow ((1 + t) ^ (α + 1)),
        ← Real.rpow_mul h1t_nn]
      have hβ_eq : (α + 1) * (1 / 2 : ℝ) = β := by dsimp [β]; ring
      rw [hβ_eq]
    rw [← h1]
    have hnn : 0 ≤ ∫ r in (0 : ℝ)..t, ‖solVelH ι u r‖ :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _
    simpa only [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq_le
  have h1_le_pow : (1 : ℝ) ≤ (1 + t) ^ β := Real.one_le_rpow (by linarith) hβ_pos.le
  calc ‖ι (u t - u_bar)‖ ≤ ‖ι (u 0 - u_bar)‖ + Real.sqrt (D / (α + 1)) * (1 + t) ^ β :=
        by linarith
    _ ≤ ‖ι (u 0 - u_bar)‖ * (1 + t) ^ β + Real.sqrt (D / (α + 1)) * (1 + t) ^ β := by
        gcongr; exact le_mul_of_one_le_right (norm_nonneg _) h1_le_pow
    _ = C_u * (1 + t) ^ β := by ring

private lemma weighted_energy_integral_bound_zero {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ}
    {K t0 α ME C_u : ℝ} {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    {u_bar : V} (hu_bar : u_bar ∈ argMinSet (potential A F))
    (hg : IntegrableOn g (Ici 0)) (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'')
    (hME : ∀ t ≥ 0, energyFn ι A F u t ≤ ME)
    (hdiss : IntegrableOn (fun t ↦ (1 + t) ^ (-α) * ‖solVelH ι u t‖ ^ 2) (Ici 0))
    (hC_u_nn : 0 ≤ C_u)
    (hnorm_sub_le : ∀ t ≥ 0, ‖ι (u t - u_bar)‖ ≤ C_u * (1 + t) ^ ((1 + α) / 2)) :
    ∃ C_bnd : ℝ, ∀ t ≥ t0,
      ∫ s in t0..t, (1 + s) ^ (-((1 + α) / 2)) * energyFn ι A F u s ≤ C_bnd := by
  have := hsol.energySolutionClass.completeSpace_V
  have := hsol.energySolutionClass.completeSpace_H
  let β : ℝ := (1 + α) / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith [hγ.alpha_nonneg]
  have hα_le_β : α ≤ β := by dsimp [β]; linarith [hγ.alpha_lt_one]
  let p : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2
  let p' : ℝ → ℝ := fun t ↦ ⟪solVelH ι u t, ι (u t - u_bar)⟫_ℝ
  have hp_w11 := hsol.energySolutionClass.isLocallyW11On_half_norm_sub_sq u_bar
  have hp'_w11 := hsol.energySolutionClass.isLocallyW11On_inner_vel_sub u_bar
  have hE_w11 := hsol.isLocallyW11On_energyFn hA.symm hF hγ.w11.continuousOn
    (fun _ _ ↦ hg.mono_set (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))
  let w : ℝ → ℝ := fun t ↦ (1 + t) ^ (-β)
  let w' : ℝ → ℝ := fun t ↦ -β * (1 + t) ^ (-β - 1)
  let w'' : ℝ → ℝ := fun t ↦ -β * (-β - 1) * (1 + t) ^ (-β - 2)
  have hw_w11 : IsLocallyW11On w w' := isLocallyW11On_one_add_rpow (-β)
  have hw'_w11 : IsLocallyW11On w' w'' := by
    simpa only [show (-β - 1 - 1 : ℝ) = -β - 2 by ring] using
      isLocallyW11On_const_mul_one_add_rpow (-β) (-β - 1)
  have hwγ_w11 : IsLocallyW11On (fun t ↦ w t * γ t) (fun t ↦ w' t * γ t + w t * γ' t) :=
    hw_w11.mul_real hγ.w11
  let D : ℝ := ∫ s in Ici (0 : ℝ), (1 + s) ^ (-α) * ‖solVelH ι u s‖ ^ 2
  have hD_nn : 0 ≤ D := setIntegral_nonneg measurableSet_Ici fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (sq_nonneg _)
  let K_int : ℝ := (3 / 2 : ℝ) * D + C_u * ∫ s in Ici (0 : ℝ), ‖g s‖
  let C_bnd : ℝ := w t0 * p' t0 - w' t0 * p t0 + w t0 * γ t0 * p t0 +
    C_u * Real.sqrt (2 * ME) + K_int
  refine ⟨C_bnd, fun t ht ↦ ?_⟩
  have ht0_nn : 0 ≤ t0 := hγ.t0_nonneg
  have ht_nn : 0 ≤ t := ht0_nn.trans ht
  have hae_H := ae_restrict_of_ae_restrict_of_subset
    (show Ioc t0 t ⊆ Ioi 0 from fun _ h ↦ lt_of_le_of_lt ht0_nn h.1)
    (hsol.ae_p_second_deriv_le hA.symm hA.nonneg hF hu_bar)
  have hwp''_ibp : ∫ s in t0..t, w s * deriv p' s =
      w t * p' t - w t0 * p' t0 - (w' t * p t - w' t0 * p t0) + ∫ s in t0..t, w'' s * p s := by
    have hac_w := hw_w11.absolutelyContinuousOnInterval ht0_nn ht
    have h1 := hac_w.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hp'_w11.absolutelyContinuousOnInterval ht0_nn ht)
      (ae_restrict_Ioi_of_uIoc hw_w11.ae_hasDerivAt ht0_nn ht)
      (ae_restrict_Ioi_of_uIoc hp'_w11.ae_hasDerivAt ht0_nn ht)
    have hac_w' := hw'_w11.absolutelyContinuousOnInterval ht0_nn ht
    have h2 := hac_w'.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hp_w11.absolutelyContinuousOnInterval ht0_nn ht)
      (ae_restrict_Ioi_of_uIoc hw'_w11.ae_hasDerivAt ht0_nn ht)
      (ae_restrict_Ioi_of_uIoc hp_w11.ae_hasDerivAt ht0_nn ht)
    have hcongr1 : ∫ s in t0..t, w s * deriv p' s =
        ∫ s in t0..t, w s * (⟪u'' s, ι (u s - u_bar)⟫_ℝ + ‖solVelH ι u s‖ ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_restrict_Ioi_of_uIoc hp'_w11.ae_deriv_eq ht0_nn ht] with s hs hmem
      rw [hs hmem]
    rw [hcongr1, h1, show (∫ s in t0..t, w' s * p' s) =
        ∫ s in t0..t, w' s * ⟪solVelH ι u s, ι (u s - u_bar)⟫_ℝ from rfl, h2]
    ring
  have hwγp'_ibp : ∫ s in t0..t, w s * (γ s * p' s) =
      w t * γ t * p t - w t0 * γ t0 * p t0 -
        ∫ s in t0..t, (w' s * γ s + w s * γ' s) * p s := by
    have hac_wγ := hwγ_w11.absolutelyContinuousOnInterval ht0_nn ht
    have h3 := hac_wγ.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hp_w11.absolutelyContinuousOnInterval ht0_nn ht)
      (ae_restrict_Ioi_of_uIoc hwγ_w11.ae_hasDerivAt ht0_nn ht)
      (ae_restrict_Ioi_of_uIoc hp_w11.ae_hasDerivAt ht0_nn ht)
    have hmul_assoc : ∫ s in t0..t, w s * (γ s * p' s) =
        ∫ s in t0..t, (w s * γ s) * ⟪solVelH ι u s, ι (u s - u_bar)⟫_ℝ :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hmul_assoc, h3]
  have hw_sub : ContinuousOn w (Icc t0 t) :=
    (continuousOn_one_add_rpow (-β) ht0_nn).mono Icc_subset_Ici_self
  have hE_sub : ContinuousOn (energyFn ι A F u) (Icc t0 t) :=
    hE_w11.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0_nn))
  have hp_sub : ContinuousOn p (Icc t0 t) :=
    hp_w11.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0_nn))
  have hp'_sub : ContinuousOn p' (Icc t0 t) :=
    hp'_w11.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0_nn))
  have hγ_sub : ContinuousOn γ (Icc t0 t) :=
    hγ.w11.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0_nn))
  have hv_sub : ContinuousOn (solVelH ι u) (Icc t0 t) :=
    hsol.energySolutionClass.2.1.continuousOn.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0_nn))
  have hint_wE : IntervalIntegrable (fun s ↦ w s * energyFn ι A F u s) volume t0 t :=
    (hw_sub.mul hE_sub).intervalIntegrable_of_Icc ht
  have hint_vel : IntervalIntegrable (fun s ↦ (3 / 2 : ℝ) * (w s * ‖solVelH ι u s‖ ^ 2))
      volume t0 t :=
    ((hw_sub.mul (hv_sub.norm.pow 2)).const_mul (3 / 2 : ℝ)).intervalIntegrable_of_Icc ht
  have hint_wp'' : IntervalIntegrable (fun s ↦ w s * deriv p' s) volume t0 t := by
    have h_weak := (hp'_w11.intervalIntegrable ht0_nn ht_nn).continuousOn_mul
      (uIcc_of_le ht ▸ hw_sub)
    refine IntervalIntegrable.congr_ae h_weak ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_restrict_Ioi_of_uIoc hp'_w11.ae_deriv_eq ht0_nn ht] with s hs hmem
    exact (congrArg (w s * ·) (hs hmem)).symm
  have hint_wγp' : IntervalIntegrable (fun s ↦ w s * (γ s * p' s)) volume t0 t :=
    (hw_sub.mul (hγ_sub.mul hp'_sub)).intervalIntegrable_of_Icc ht
  have hint_wg : IntervalIntegrable (fun s ↦ w s * (‖g s‖ * Real.sqrt (2 * p s))) volume t0 t := by
    have hcont_fac : ContinuousOn (fun s ↦ w s * Real.sqrt (2 * p s)) (Icc t0 t) :=
      hw_sub.mul (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hp_sub))
    exact (intervalIntegrable_continuousOn_mul_integrableOn ht0_nn ht hcont_fac hg.norm).congr
      fun _ _ ↦ by ring
  have hmono_int := intervalIntegral_mono_Ioc ht hint_wE
    (((hint_vel.sub hint_wp'').sub hint_wγp').add hint_wg) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_H] with s hs hHs
      have hw_s : 0 ≤ w s := Real.rpow_nonneg (by linarith [ht0_nn, hs.1.le]) _
      have hmul := mul_le_mul_of_nonneg_left hHs hw_s
      dsimp only [p, p'] at *; linarith)
  have h_vel_bound : ∫ s in t0..t, (3 / 2 : ℝ) * (w s * ‖solVelH ι u s‖ ^ 2) ≤ (3 / 2 : ℝ) * D := by
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.integral_of_le ht]
    calc ∫ s in Ioc t0 t, w s * ‖solVelH ι u s‖ ^ 2
        ≤ ∫ s in Ioc t0 t, (1 + s) ^ (-α) * ‖solVelH ι u s‖ ^ 2 := by
          refine setIntegral_mono_on
            ((hw_sub.mul (hv_sub.norm.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (hdiss.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
              (Ici_subset_Ici.mpr ht0_nn)))) measurableSet_Ioc fun s hs ↦ ?_
          have hs1 : 1 ≤ 1 + s := by linarith [ht0_nn, hs.1]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith))
            (sq_nonneg _)
      _ ≤ D := by
          refine setIntegral_mono_set hdiss ?_
            (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
              (Ici_subset_Ici.mpr ht0_nn))).eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
          exact mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (sq_nonneg _)
  have h_g_bound : ∫ s in t0..t, w s * (‖g s‖ * Real.sqrt (2 * p s)) ≤
      C_u * ∫ s in Ici (0 : ℝ), ‖g s‖ := by
    have hint_rhs : IntervalIntegrable (fun s ↦ C_u * ‖g s‖) volume t0 t :=
      intervalIntegrable_continuousOn_mul_integrableOn ht0_nn ht continuousOn_const hg.norm
    calc ∫ s in t0..t, w s * (‖g s‖ * Real.sqrt (2 * p s))
        ≤ ∫ s in t0..t, C_u * ‖g s‖ := by
          refine intervalIntegral.integral_mono_on ht hint_wg hint_rhs fun s hs ↦ ?_
          have hs_nn : 0 ≤ s := ht0_nn.trans hs.1
          have hp_sqrt : Real.sqrt (2 * p s) = ‖ι (u s - u_bar)‖ := by
            dsimp only [p]
            rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
              Real.sqrt_sq (norm_nonneg _)]
          rw [hp_sqrt]
          have hle1 : w s * ‖ι (u s - u_bar)‖ ≤ C_u := by
            have hmul := mul_le_mul_of_nonneg_left (hnorm_sub_le s hs_nn)
              (Real.rpow_nonneg (by linarith : 0 ≤ 1 + s) (-β))
            have hcancel : w s * (C_u * (1 + s) ^ β) = C_u := by
              dsimp only [w]
              rw [mul_left_comm, ← Real.rpow_add (by linarith : 0 < 1 + s),
                neg_add_cancel, Real.rpow_zero, mul_one]
            linarith
          calc w s * (‖g s‖ * ‖ι (u s - u_bar)‖) = (w s * ‖ι (u s - u_bar)‖) * ‖g s‖ := by ring
            _ ≤ C_u * ‖g s‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
      _ ≤ C_u * ∫ s in Ici (0 : ℝ), ‖g s‖ := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht]
          refine mul_le_mul_of_nonneg_left ?_ hC_u_nn
          exact setIntegral_mono_set hg.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
              (Ici_subset_Ici.mpr ht0_nn))).eventuallySubset
  have h_p_coeff_nonpos : ∀ᵐ s ∂volume.restrict (Ioc t0 t),
      (-w'' s + (w' s * γ s + w s * γ' s)) * p s ≤ 0 := by
    have hae_γ := ae_restrict_of_ae_restrict_of_subset
      (show Ioc t0 t ⊆ Ioi t0 from Ioc_subset_Ioi_self) hγ.ae_deriv_formula
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_γ] with s hs hγs
    have hs_nn : 0 ≤ s := ht0_nn.trans hs.1.le
    have h1s : 0 < 1 + s := by linarith
    have hp_nn : 0 ≤ p s := mul_nonneg (by positivity) (sq_nonneg _)
    have hw''_nn : 0 ≤ w'' s :=
      mul_nonneg (by nlinarith [hβ_pos]) (Real.rpow_nonneg h1s.le _)
    have hwγ'_le : w' s * γ s + w s * γ' s ≤ 0 := by
      have hpow_neg : 0 < (1 + s) ^ (-(β + α)) := Real.rpow_pos_of_pos h1s _
      have hidentity : w' s * γ s + w s * γ' s =
          (1 + s) ^ (-(β + α)) * (α * (1 + s) ^ (α - 1) * γ s + (1 + s) ^ α * γ' s) -
            (β + α) * (1 + s) ^ (-β - 1) * γ s := by
        have h1 : (1 + s) ^ (-(β + α)) * (α * (1 + s) ^ (α - 1)) =
            α * (1 + s) ^ (-β - 1) := by
          rw [mul_left_comm, ← Real.rpow_add h1s]; congr 2; ring
        have h2 : (1 + s) ^ (-(β + α)) * (1 + s) ^ α = (1 + s) ^ (-β) := by
          rw [← Real.rpow_add h1s]; congr 1; ring
        dsimp only [w, w']
        rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]
        ring
      rw [hidentity]
      have hterm1 : (1 + s) ^ (-(β + α)) *
          (α * (1 + s) ^ (α - 1) * γ s + (1 + s) ^ α * γ' s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpow_neg.le hγs
      have hterm2 : 0 ≤ (β + α) * (1 + s) ^ (-β - 1) * γ s :=
        mul_nonneg (mul_nonneg (by linarith [hγ.alpha_nonneg]) (Real.rpow_nonneg h1s.le _))
          (hγ.nonneg hs_nn)
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hp_nn
  have h_p_int_nonpos : ∫ s in t0..t, (-w'' s + (w' s * γ s + w s * γ' s)) * p s ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht]
    exact integral_nonpos_of_ae h_p_coeff_nonpos
  have h_bdry_le : -(w t * p' t) + w' t * p t - w t * γ t * p t ≤ C_u * Real.sqrt (2 * ME) := by
    have hvel_le : ‖solVelH ι u t‖ ≤ Real.sqrt (2 * ME) :=
      (norm_solVelH_le_sqrt_two_energyFn ⟨u_bar, hu_bar⟩ u t).trans
        (Real.sqrt_le_sqrt (by linarith [hME t ht_nn]))
    have hp'_abs : -(w t * p' t) ≤ w t * (‖solVelH ι u t‖ * ‖ι (u t - u_bar)‖) := by
      have hw_t : 0 ≤ w t := Real.rpow_nonneg (by linarith) _
      have hcs : -p' t ≤ ‖solVelH ι u t‖ * ‖ι (u t - u_bar)‖ := by
        dsimp only [p']; exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      calc -(w t * p' t) = w t * (-p' t) := by ring
        _ ≤ w t * (‖solVelH ι u t‖ * ‖ι (u t - u_bar)‖) := mul_le_mul_of_nonneg_left hcs hw_t
    have h1 : w t * (‖solVelH ι u t‖ * ‖ι (u t - u_bar)‖) ≤ C_u * Real.sqrt (2 * ME) := by
      have hmul_sub : w t * ‖ι (u t - u_bar)‖ ≤ C_u := by
        have hw_t : 0 ≤ w t := Real.rpow_nonneg (by linarith) _
        have hle := mul_le_mul_of_nonneg_left (hnorm_sub_le t ht_nn) hw_t
        have hcancel : w t * (C_u * (1 + t) ^ β) = C_u := by
          dsimp only [w]
          rw [mul_left_comm, ← Real.rpow_add (by linarith : 0 < 1 + t),
            neg_add_cancel, Real.rpow_zero, mul_one]
        linarith
      calc w t * (‖solVelH ι u t‖ * ‖ι (u t - u_bar)‖) =
            (w t * ‖ι (u t - u_bar)‖) * ‖solVelH ι u t‖ := by ring
        _ ≤ C_u * Real.sqrt (2 * ME) := mul_le_mul hmul_sub hvel_le (norm_nonneg _) hC_u_nn
    have h2 : w' t * p t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ_pos.le)
        (Real.rpow_nonneg (by linarith) _)) (by positivity)
    have h3 : 0 ≤ w t * γ t * p t :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (hγ.nonneg ht_nn)) (by positivity)
    linarith
  have hint_w''p : IntervalIntegrable (fun s ↦ w'' s * p s) volume t0 t :=
    (((continuousOn_one_add_rpow (-β - 2) ht0_nn).mono Icc_subset_Ici_self |>.const_mul
      (-β * (-β - 1))).mul hp_sub).intervalIntegrable_of_Icc ht
  have hint_wγp : IntervalIntegrable (fun s ↦ (w' s * γ s + w s * γ' s) * p s) volume t0 t :=
    (hwγ_w11.intervalIntegrable ht0_nn ht_nn).mul_continuousOn (uIcc_of_le ht ▸ hp_sub)
  have h_p_combine : -(∫ s in t0..t, w'' s * p s) +
      ∫ s in t0..t, (w' s * γ s + w s * γ' s) * p s =
      ∫ s in t0..t, (-w'' s + (w' s * γ s + w s * γ' s)) * p s := by
    rw [neg_add_eq_sub, ← intervalIntegral.integral_sub hint_wγp hint_w''p]
    refine intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [intervalIntegral.integral_add ((hint_vel.sub hint_wp'').sub hint_wγp') hint_wg,
    intervalIntegral.integral_sub (hint_vel.sub hint_wp'') hint_wγp',
    intervalIntegral.integral_sub hint_vel hint_wp'', hwp''_ibp, hwγp'_ibp] at hmono_int
  have h1 : ∫ s in t0..t, w s * energyFn ι A F u s ≤
      (3 / 2 : ℝ) * D - (w t * p' t - w' t * p t + w t * γ t * p t) +
        (w t0 * p' t0 - w' t0 * p t0 + w t0 * γ t0 * p t0) +
        (-(∫ s in t0..t, w'' s * p s) + ∫ s in t0..t, (w' s * γ s + w s * γ' s) * p s) +
        C_u * ∫ s in Ici (0 : ℝ), ‖g s‖ := by
    dsimp only [w, p, p'] at hmono_int h_vel_bound h_g_bound ⊢
    dsimp only [w', w''] at ⊢
    linarith [hmono_int, h_vel_bound, h_g_bound]
  rw [h_p_combine] at h1
  have h_bdry_le' : -(w t * p' t - w' t * p t + w t * γ t * p t) ≤ C_u * Real.sqrt (2 * ME) := by
    linarith [h_bdry_le]
  dsimp only [β, w, K_int, C_bnd] at *
  linarith [h1, h_p_int_nonpos, h_bdry_le']

/-- Boundary energy decay and weighted dissipation (`ν = 0`): if `g ∈ L¹([0, ∞); H)`, then
`\int_0^\infty (1 + t)^{-α} ‖solVelH ι u t‖^2 dt < \infty` and `\mathcal{E}(t) → 0` as `t → ∞`. -/
theorem energy_decay_and_dissipation_zero {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ}
    {K t0 α : ℝ} {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty)
    (hg : IntegrableOn g (Ici 0))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    IntegrableOn (fun t ↦ (1 + t) ^ (-α) * ‖solVelH ι u t‖ ^ 2) (Ici 0) ∧
      Tendsto (energyFn ι A F u) atTop (𝓝 0) := by
  have := hsol.energySolutionClass.completeSpace_V
  have := hsol.energySolutionClass.completeSpace_H
  have hdiss := (hsol.integrableOn_damping_mul_vel_sq hγ hA hF hne hg).2
  refine ⟨hdiss, ?_⟩
  obtain ⟨ME, _, hME⟩ := hsol.bddAbove_energyFn hγ hA hF hne hg
  have hg_loc : ∀ T > 0, IntegrableOn g (Ioo 0 T) := fun T _ ↦
    hg.mono_set (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)
  have hE_w11 := hsol.isLocallyW11On_energyFn hA.symm hF hγ.w11.continuousOn hg_loc
  have hE_lim_ex : ∃ m : ℝ, Tendsto (energyFn ι A F u) atTop (𝓝 m) := by
    refine ODE.exists_tendsto_of_ae_deriv_le_integrableOn
      (fun a b ha hab ↦ hE_w11.absolutelyContinuousOnInterval ha hab)
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact energyFn_nonneg hne u t⟩
      (hg.norm.const_mul (Real.sqrt (2 * ME))) ?_
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    filter_upwards [hsol.ae_deriv_energyFn hA.symm hF hγ.w11.continuousOn hg_loc,
      ae_restrict_mem measurableSet_Ioi] with t hdt ht
    rw [hdt]
    have hγt : 0 ≤ γ t := hγ.nonneg ht.le
    have hvel_le : ‖solVelH ι u t‖ ≤ Real.sqrt (2 * ME) :=
      (norm_solVelH_le_sqrt_two_energyFn hne u t).trans
        (Real.sqrt_le_sqrt (by linarith [hME t ht.le]))
    have hcs : ⟪g t, solVelH ι u t⟫_ℝ ≤ Real.sqrt (2 * ME) * ‖g t‖ :=
      (real_inner_le_norm _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hvel_le (norm_nonneg _))
    have hneg : -γ t * ‖solVelH ι u t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγt) (sq_nonneg _)
    linarith
  obtain ⟨m, hm⟩ := hE_lim_ex
  have hm_nn : 0 ≤ m := ge_of_tendsto hm (Eventually.of_forall fun t ↦ energyFn_nonneg hne u t)
  rcases hm_nn.eq_or_lt with rfl | hm_pos
  · exact hm
  · exfalso
    have ⟨u_bar, hu_bar⟩ := hne
    let β : ℝ := (1 + α) / 2
    have hβ_lt_1 : β < 1 := by dsimp [β]; linarith [hγ.alpha_lt_one]
    obtain ⟨hC_u_nn, hnorm_sub_le⟩ :=
      norm_embed_sub_le_rpow_beta hsol.energySolutionClass hγ.alpha_nonneg u_bar hdiss
    obtain ⟨C_bnd, hw_int_bound⟩ := weighted_energy_integral_bound_zero hγ hA hF hu_bar hg
      hsol hME hdiss hC_u_nn hnorm_sub_le
    obtain ⟨T1, hT1⟩ := eventually_atTop.mp (hm.eventually (lt_mem_nhds (by linarith : m / 2 < m)))
    have hT1' : ∀ s ≥ T1, m / 2 ≤ energyFn ι A F u s := fun s hs ↦ (hT1 s hs).le
    set a0 : ℝ := max t0 T1
    have ha0_t0 : t0 ≤ a0 := le_max_left t0 T1
    have ha0_T1 : T1 ≤ a0 := le_max_right t0 T1
    have ha0_nn : 0 ≤ a0 := hγ.t0_nonneg.trans ha0_t0
    have hdiv_infty : ∃ t ≥ a0,
        C_bnd < (m / 2) * (((1 + t) ^ (1 - β) - (1 + a0) ^ (1 - β)) / (1 - β)) := by
      have h1β : 0 < 1 - β := sub_pos.mpr hβ_lt_1
      have hlim_pow : Tendsto (fun t : ℝ ↦ (1 + t) ^ (1 - β)) atTop atTop :=
        (tendsto_rpow_atTop h1β).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
      have hlim_rhs : Tendsto
          (fun t : ℝ ↦ (m / 2) * (((1 + t) ^ (1 - β) - (1 + a0) ^ (1 - β)) / (1 - β)))
          atTop atTop :=
        ((hlim_pow.atTop_add tendsto_const_nhds).atTop_div_const h1β).const_mul_atTop
          (by positivity)
      obtain ⟨T2, hT2⟩ := eventually_atTop.mp
        ((hlim_rhs.eventually_gt_atTop C_bnd).and (eventually_ge_atTop a0))
      exact ⟨T2, (hT2 T2 le_rfl).2, (hT2 T2 le_rfl).1⟩
    obtain ⟨t, hta0, hgt_C⟩ := hdiv_infty
    have h1 : (m / 2) * (((1 + t) ^ (1 - β) - (1 + a0) ^ (1 - β)) / (1 - β)) =
        ∫ s in a0..t, (m / 2) * (1 + s) ^ (-β) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ (1 + s) ^ (1 - β) / (1 - β)) (fun s hs ↦ ?_)
        (((continuousOn_one_add_rpow (-β) ha0_nn).mono
          Icc_subset_Ici_self).intervalIntegrable_of_Icc hta0)]
      · ring
      · rw [uIcc_of_le hta0] at hs
        have hpos_s : 0 < 1 + s := by linarith [ha0_nn, hs.1]
        have hne1 : 1 - β ≠ 0 := (sub_pos.mpr hβ_lt_1).ne'
        have hd := (((hasDerivAt_id' s).const_add 1).rpow_const (p := 1 - β)
          (Or.inl hpos_s.ne')).div_const (1 - β)
        refine hd.congr_deriv ?_
        have hsub1 : 1 - β - 1 = -β := by ring
        rw [hsub1, one_mul, mul_div_cancel_left₀ _ hne1]
    have h2 : ∫ s in a0..t, (m / 2) * (1 + s) ^ (-β) ≤
        ∫ s in a0..t, (1 + s) ^ (-β) * energyFn ι A F u s := by
      have hw_a0t : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ (-β)) (Icc a0 t) :=
        (continuousOn_one_add_rpow (-β) ha0_nn).mono Icc_subset_Ici_self
      have hE_a0t : ContinuousOn (energyFn ι A F u) (Icc a0 t) :=
        hE_w11.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha0_nn))
      refine intervalIntegral.integral_mono_on hta0
        ((hw_a0t.const_mul (m / 2)).intervalIntegrable_of_Icc hta0)
        ((hw_a0t.mul hE_a0t).intervalIntegrable_of_Icc hta0) fun s hs ↦ ?_
      have hw_s : 0 ≤ (1 + s) ^ (-β) := Real.rpow_nonneg (by linarith [ha0_nn, hs.1]) _
      have hEs : m / 2 ≤ energyFn ι A F u s := hT1' s (ha0_T1.trans hs.1)
      calc (m / 2) * (1 + s) ^ (-β) ≤ energyFn ι A F u s * (1 + s) ^ (-β) :=
            mul_le_mul_of_nonneg_right hEs hw_s
        _ = (1 + s) ^ (-β) * energyFn ι A F u s := mul_comm _ _
    have h3 : ∫ s in a0..t, (1 + s) ^ (-β) * energyFn ι A F u s ≤
        ∫ s in t0..t, (1 + s) ^ (-β) * energyFn ι A F u s := by
      have hint_t0a0 : IntervalIntegrable (fun s ↦ (1 + s) ^ (-β) * energyFn ι A F u s)
          volume t0 a0 :=
        (((continuousOn_one_add_rpow (-β) hγ.t0_nonneg).mono Icc_subset_Ici_self).mul
          (hE_w11.continuousOn.mono (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr hγ.t0_nonneg)))).intervalIntegrable_of_Icc ha0_t0
      have hint_a0t : IntervalIntegrable (fun s ↦ (1 + s) ^ (-β) * energyFn ι A F u s)
          volume a0 t :=
        (((continuousOn_one_add_rpow (-β) ha0_nn).mono Icc_subset_Ici_self).mul
          (hE_w11.continuousOn.mono (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr ha0_nn)))).intervalIntegrable_of_Icc hta0
      have hnn_t0a0 : 0 ≤ ∫ s in t0..a0, (1 + s) ^ (-β) * energyFn ι A F u s :=
        intervalIntegral.integral_nonneg ha0_t0 fun s hs ↦ mul_nonneg
          (Real.rpow_nonneg (by linarith [hγ.t0_nonneg, hs.1]) _)
          (energyFn_nonneg (ι := ι) hne u s)
      linarith [intervalIntegral.integral_add_adjacent_intervals hint_t0a0 hint_a0t]
    linarith [hw_int_bound t (ha0_t0.trans hta0)]

end ZeroCase

end Papers.arxiv_1608_08760

end
