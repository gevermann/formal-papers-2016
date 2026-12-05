module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mounir Balti and Ramzi May, "Asymptotic for a semilinear hyperbolic equation with asymptotically
vanishing damping term, convex potential, and integrable source", arXiv:1608.08760v2,
https://arxiv.org/abs/1608.08760. Original paper copyright (c) 2016 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1608_08760.Defs

import PaperLib.Analysis.ODE.ContinuousOpial
import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Coercivity Bridges, Identities, and Global Energy Bounds (`arXiv:1608.08760v2`, §2)

Formalization of the Cabot–Frankel coercivity and strong convergence bridges, the local `W^{1,1}`
and `W^{2,1}` differential identities for the energy functional `\mathcal{E}` and squared
equilibrium distance `p`, and global energy and dissipation boundedness for `g ∈ L¹([0, ∞); H)`
from Balti and May (`arXiv:1608.08760v2`, Section 2).

## Main declarations

- `IsLocallyW11On` calculus helpers:
  `IsLocallyW11On.sub_const`, `IsLocallyW11On.mul_real`, `isLocallyW11On_one_add_rpow`.
- Cabot–Frankel coercivity and strong convergence bridges:
  `potential_sub_minEnergy_ge`, `norm_sub_sq_le_potential_sub_add_norm_sq`,
  `bddAbove_norm_of_bddAbove_potential`, `tendsto_of_tendsto_embed_of_tendsto_potential`.
- Differential identities for `\mathcal{E}(t)` and `p(t) = \frac{1}{2} |u(t) - \bar{u}|^2`:
  `IsDampedHyperbolicSol.isLocallyW11On_energyFn`, `IsDampedHyperbolicSol.ae_deriv_energyFn`,
  `IsEnergySolutionClass.isLocallyW11On_half_norm_sub_sq`,
  `IsEnergySolutionClass.isLocallyW11On_inner_vel_sub`,
  `IsDampedHyperbolicSol.ae_p_second_deriv_le`,
  `IsDampedHyperbolicSol.ae_p_second_deriv_mono_le`.
- Global energy boundedness and `L¹`-dissipation for `ν = 0`:
  `norm_solVelH_le_sqrt_two_energyFn`, `IsDampedHyperbolicSol.bddAbove_energyFn`,
  `IsDampedHyperbolicSol.integrableOn_damping_mul_vel_sq`,
  `tendsto_rpow_mul_energyFn_of_tendsto_one_add_rpow_mul`.

## Source correspondence

- `main.tex` (§1, lines 92–102; §2, lines 265–310):
  - Cabot–Frankel `[CF, Remark 3.4]` & `[CF, Corollary 3.6]`:
    `bddAbove_norm_of_bddAbove_potential`, `tendsto_of_tendsto_embed_of_tendsto_potential`.
  - Differential identity `(\ref{He})` and differential inequality `(\ref{H})`:
    `IsDampedHyperbolicSol.isLocallyW11On_energyFn`, `IsDampedHyperbolicSol.ae_deriv_energyFn`,
    `IsDampedHyperbolicSol.ae_p_second_deriv_le`,
    `IsDampedHyperbolicSol.ae_p_second_deriv_mono_le`.
  - Global energy boundedness and `(1 + t)^{-α} |u'|^2 ∈ L¹`:
    `IsDampedHyperbolicSol.bddAbove_energyFn`,
    `IsDampedHyperbolicSol.integrableOn_damping_mul_vel_sq`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped InnerProductSpace

namespace Papers.arxiv_1608_08760

/-! ### 1. `IsLocallyW11On` Calculus and Shared Measure Helpers -/

section W11Helpers

/-- Subtracting a constant preserves `IsLocallyW11On`. -/
theorem IsLocallyW11On.sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (hf : IsLocallyW11On f f') (c : E) :
    IsLocallyW11On (fun t ↦ f t - c) f' := by
  have := hf.completeSpace
  refine IsLocallyW11On.of_integral_eq_sub (hf.continuousOn.sub continuousOn_const)
    (fun _ hT ↦ hf.integrableOn hT) (fun t ht ↦ ?_)
  simpa only [sub_sub_sub_cancel_right] using (hf.integral_eq_sub le_rfl ht.le).symm

/-- Product of two scalar functions in `W^{1,1}_{loc}([0, ∞); ℝ)` belongs to
`W^{1,1}_{loc}([0, ∞); ℝ)`. -/
theorem IsLocallyW11On.mul_real {f f' g g' : ℝ → ℝ}
    (hf : IsLocallyW11On f f') (hg : IsLocallyW11On g g') :
    IsLocallyW11On (fun t ↦ f t * g t) (fun t ↦ f' t * g t + f t * g' t) := by
  have hae_uIoc : ∀ {h h' : ℝ → ℝ} (_hh : IsLocallyW11On h h') {t : ℝ}, 0 ≤ t →
      ∀ᵐ r, r ∈ uIoc 0 t → HasDerivAt h (h' r) r := by
    intro h h' hh t _
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by assumption)]
    exact ae_restrict_of_ae_restrict_of_subset (fun _ hr ↦ hr.1) hh.ae_hasDerivAt
  refine IsLocallyW11On.of_integral_eq_sub (hf.continuousOn.mul hg.continuousOn)
    (fun T hT ↦ ?_) (fun t ht ↦ ?_)
  · have hint1 : IntervalIntegrable (fun s ↦ f' s * g s) volume 0 T :=
      (hf.intervalIntegrable le_rfl hT.le).mul_continuousOn
        (uIcc_of_le hT.le ▸ hg.continuousOn.mono Icc_subset_Ici_self)
    have hint2 : IntervalIntegrable (fun s ↦ f s * g' s) volume 0 T :=
      (hg.intervalIntegrable le_rfl hT.le).continuousOn_mul
        (uIcc_of_le hT.le ▸ hf.continuousOn.mono Icc_subset_Ici_self)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp (hint1.add hint2)
  · have hac_f := hf.absolutelyContinuousOnInterval le_rfl ht.le
    have h := hac_f.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hg.absolutelyContinuousOnInterval le_rfl ht.le)
      (hae_uIoc hf ht.le) (hae_uIoc hg ht.le)
    have hint1 : IntervalIntegrable (fun r ↦ f' r * g r) volume 0 t :=
      (hf.intervalIntegrable le_rfl ht.le).mul_continuousOn
        (uIcc_of_le ht.le ▸ hg.continuousOn.mono Icc_subset_Ici_self)
    have hint2 : IntervalIntegrable (fun r ↦ f r * g' r) volume 0 t :=
      (hg.intervalIntegrable le_rfl ht.le).continuousOn_mul
        (uIcc_of_le ht.le ▸ hf.continuousOn.mono Icc_subset_Ici_self)
    rw [intervalIntegral.integral_add hint1 hint2]
    linarith

/-- For every `r : ℝ`, `t ↦ (1 + t)^r` lies in `W^{1,1}_{loc}([0, ∞); ℝ)` with weak derivative
`t ↦ r * (1 + t)^(r - 1)`. -/
theorem isLocallyW11On_one_add_rpow (r : ℝ) :
    IsLocallyW11On (fun t : ℝ ↦ (1 + t) ^ r) (fun t : ℝ ↦ r * (1 + t) ^ (r - 1)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ r) (Ici 0) :=
    ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn fun t ht ↦
      Or.inl (by dsimp; linarith [mem_Ici.mp ht])
  have hcont' : ContinuousOn (fun t : ℝ ↦ r * (1 + t) ^ (r - 1)) (Ici 0) :=
    continuousOn_const.mul (ContinuousOn.rpow_const
      (continuous_const.add continuous_id).continuousOn fun t ht ↦
        Or.inl (by dsimp; linarith [mem_Ici.mp ht]))
  refine IsLocallyW11On.of_integral_eq_sub hcont (fun T _ ↦ ?_) (fun t ht ↦ ?_)
  · exact (hcont'.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ (1 + s) ^ r)]
    · intro s hs
      rw [uIcc_of_le ht.le] at hs
      have hpos : 0 < 1 + s := by linarith [hs.1]
      simpa only [one_mul] using ((hasDerivAt_id' s).const_add 1).rpow_const (Or.inl hpos.ne')
    · exact (hcont'.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le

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
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hnh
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

end W11Helpers

/-! ### 2. Cabot–Frankel Coercivity and Strong Convergence Bridges -/

section CoercivityBridges

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Convexity and symmetry lower bound around any stationary minimizer `u_bar ∈ \arg\min Φ`:
`(1 / 2) A (v - u_bar) (v - u_bar) ≤ Φ(v) - Φ(u_bar)`. -/
theorem potential_sub_minEnergy_ge {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V}
    {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    {u_bar : V} (hu_bar : u_bar ∈ argMinSet (potential A F)) (v : V) :
    (1 / 2 : ℝ) * A (v - u_bar) (v - u_bar) ≤ potential A F v - potential A F u_bar := by
  have hstat : A u_bar + f u_bar = 0 := by
    rw [argMinSet_potential_eq_stationary hA.symm hA.nonneg hF] at hu_bar
    exact hu_bar
  have hF_sub : f u_bar (v - u_bar) ≤ F v - F u_bar := by
    have h0 := potential_sub_potential_ge_fderiv (A := (0 : V →L[ℝ] StrongDual ℝ V))
      (fun _ _ ↦ rfl) (fun _ ↦ le_rfl) hF u_bar v
    simp only [potential_apply, zero_apply, mul_zero, zero_add] at h0
    linarith
  have hA_expand : (1 / 2 : ℝ) * A v v - (1 / 2 : ℝ) * A u_bar u_bar =
      (1 / 2 : ℝ) * A (v - u_bar) (v - u_bar) + A u_bar (v - u_bar) := by
    simp only [map_sub, sub_apply, hA.symm v u_bar]
    ring
  have hstat_eval : (A u_bar + f u_bar) (v - u_bar) = 0 := by rw [hstat, zero_apply]
  rw [add_apply] at hstat_eval
  simp only [potential_apply]
  linarith

/-- Semi-coercivity bound around any minimizer `u_bar ∈ \arg\min Φ`:
`μ ‖v - u_bar‖^2 ≤ 2 (Φ(v) - Φ^*) + λ ‖ι v - ι u_bar‖^2`. -/
theorem norm_sub_sq_le_potential_sub_add_norm_sq {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V}
    {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    {u_bar : V} (hu_bar : u_bar ∈ argMinSet (potential A F)) :
    ∃ (lam mu : ℝ), 0 ≤ lam ∧ 0 < mu ∧ ∀ v : V,
      mu * ‖v - u_bar‖ ^ 2 ≤
        2 * (potential A F v - minEnergy (potential A F)) + lam * ‖ι v - ι u_bar‖ ^ 2 := by
  obtain ⟨lam, mu, hlam, hmu, hcoerc⟩ := hA.exists_coercive_const
  refine ⟨lam, mu, hlam, hmu, fun v ↦ ?_⟩
  have hmin := energyStar_eq_of_mem_argMinSet hu_bar
  have hpot := potential_sub_minEnergy_ge hA hF hu_bar v
  have hAv := hcoerc (v - u_bar)
  rw [ι.map_sub] at hAv
  linarith

/-- Coercivity boundedness criterion: if `Φ(u(t))` is bounded above on `[0, ∞)` and `ι ∘ u` is
bounded in `H` on `[0, ∞)`, then `u` is bounded in `V` on `[0, ∞)`. -/
theorem bddAbove_norm_of_bddAbove_potential {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V}
    {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty)
    {u : ℝ → V} {Mφ MH : ℝ}
    (hΦ_bdd : ∀ t ≥ 0, potential A F (u t) ≤ Mφ)
    (hH_bdd : ∀ t ≥ 0, ‖ι (u t)‖ ≤ MH) :
    ∃ MV : ℝ, ∀ t ≥ 0, ‖u t‖ ≤ MV := by
  obtain ⟨u_bar, hu_bar⟩ := hne
  obtain ⟨lam, mu, hlam, hmu, hbound⟩ := norm_sub_sq_le_potential_sub_add_norm_sq hA hF hu_bar
  set Φ_star : ℝ := minEnergy (potential A F)
  set C : ℝ := max (2 * (Mφ - Φ_star) + lam * (max MH 0 + ‖ι u_bar‖) ^ 2) 0
  refine ⟨‖u_bar‖ + Real.sqrt (C / mu), fun t ht ↦ ?_⟩
  have hsub_H : ‖ι (u t) - ι u_bar‖ ≤ max MH 0 + ‖ι u_bar‖ := by
    calc ‖ι (u t) - ι u_bar‖ ≤ ‖ι (u t)‖ + ‖ι u_bar‖ := norm_sub_le _ _
      _ ≤ max MH 0 + ‖ι u_bar‖ := by gcongr; exact (hH_bdd t ht).trans (le_max_left _ _)
  have hsq_H : ‖ι (u t) - ι u_bar‖ ^ 2 ≤ (max MH 0 + ‖ι u_bar‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsub_H 2
  have hmu_sq : mu * ‖u t - u_bar‖ ^ 2 ≤ C := by
    have hb := hbound (u t)
    have hpot_le : potential A F (u t) - Φ_star ≤ Mφ - Φ_star := sub_le_sub_right (hΦ_bdd t ht) _
    have hlam_le : lam * ‖ι (u t) - ι u_bar‖ ^ 2 ≤ lam * (max MH 0 + ‖ι u_bar‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_H hlam
    exact (hb.trans (by linarith)).trans (le_max_left _ _)
  have hnorm_sub : ‖u t - u_bar‖ ≤ Real.sqrt (C / mu) := by
    have hle : ‖u t - u_bar‖ ^ 2 ≤ C / mu := (le_div_iff₀' hmu).mpr hmu_sq
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle
  calc ‖u t‖ = ‖(u t - u_bar) + u_bar‖ := by rw [sub_add_cancel]
    _ ≤ ‖u t - u_bar‖ + ‖u_bar‖ := norm_add_le _ _
    _ ≤ ‖u_bar‖ + Real.sqrt (C / mu) := by linarith

/-- Coercivity strong convergence criterion: if `u_inf ∈ argMinSet (potential A F)`,
`ι (u t) → ι u_inf` strongly in `H`, and `Φ(u(t)) → Φ^*`, then `u(t) → u_inf` strongly in `V`. -/
theorem tendsto_of_tendsto_embed_of_tendsto_potential {ι : V →L[ℝ] H}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    {u_inf : V} (hu_inf : u_inf ∈ argMinSet (potential A F)) {u : ℝ → V}
    (hH_lim : Tendsto (fun t ↦ ι (u t)) atTop (𝓝 (ι u_inf)))
    (hΦ_lim : Tendsto (fun t ↦ potential A F (u t)) atTop (𝓝 (minEnergy (potential A F)))) :
    Tendsto u atTop (𝓝 u_inf) := by
  obtain ⟨lam, mu, hlam, hmu, hbound⟩ := norm_sub_sq_le_potential_sub_add_norm_sq hA hF hu_inf
  have hrhs_lim : Tendsto (fun t ↦
      (2 * (potential A F (u t) - minEnergy (potential A F)) + lam * ‖ι (u t) - ι u_inf‖ ^ 2) /
        mu) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ 2 * (potential A F (u t) - minEnergy (potential A F)))
        atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using
        (hΦ_lim.sub_const (minEnergy (potential A F))).const_mul 2
    have h2 : Tendsto (fun t ↦ lam * ‖ι (u t) - ι u_inf‖ ^ 2) atTop (𝓝 0) := by
      have hdiff : Tendsto (fun t ↦ ι (u t) - ι u_inf) atTop (𝓝 0) := by
        simpa only [sub_self] using hH_lim.sub_const (ι u_inf)
      simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        using (hdiff.norm.pow 2).const_mul lam
    simpa only [add_zero, zero_div] using (h1.add h2).div_const mu
  have hsq_lim : Tendsto (fun t ↦ ‖u t - u_inf‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun t ↦ sq_nonneg _) (fun t ↦ (le_div_iff₀' hmu).mpr (hbound (u t))) hrhs_lim
  have hsqrt_lim : Tendsto (fun t ↦ Real.sqrt (‖u t - u_inf‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hsq_lim.sqrt
  have hnorm_lim : Tendsto (fun t ↦ ‖u t - u_inf‖) atTop (𝓝 0) :=
    hsqrt_lim.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

end CoercivityBridges

/-! ### 3. Local `W^{1,1}` and `W^{2,1}` Identities for `\mathcal{E}` and `p` -/

section DifferentialIdentities

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under `IsDampedHyperbolicSol` and `g ∈ L¹_{loc}([0, ∞); H)`, the energy function
`\mathcal{E}(t)` belongs to `W^{1,1}_{loc}([0, ∞); ℝ)` with weak derivative
`-γ(t) ‖solVelH ι u t‖^2 + ⟪g t, solVelH ι u t⟫_ℝ`. -/
theorem IsDampedHyperbolicSol.isLocallyW11On_energyFn {ι : V →L[ℝ] H} {γ : ℝ → ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hAsymm : ∀ v w : V, A v w = A w v) (hF : IsConvexPotential f F)
    (hγ_cont : ContinuousOn γ (Ici 0)) (hg_loc : ∀ T > 0, IntegrableOn g (Ioo 0 T))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    IsLocallyW11On (energyFn ι A F u)
      (fun t ↦ -γ t * ‖solVelH ι u t‖ ^ 2 + ⟪g t, solVelH ι u t⟫_ℝ) := by
  have := hsol.energySolutionClass.completeSpace_V
  have := hsol.energySolutionClass.completeSpace_H
  have hE_cont := IsEnergySolutionClass.continuousOn_energyFn (A := A) hsol.energySolutionClass
    hF.contDiff
  have hv_cont := hsol.energySolutionClass.2.1.continuousOn
  refine IsLocallyW11On.of_integral_eq_sub hE_cont (fun T hT ↦ ?_) (fun t ht ↦ ?_)
  · have hsub_T : Ioo 0 T ⊆ Ici 0 := Ioo_subset_Icc_self.trans Icc_subset_Ici_self
    have hcont_kin : ContinuousOn (fun s ↦ -γ s * ‖solVelH ι u s‖ ^ 2) (Icc 0 T) :=
      ((hγ_cont.mono Icc_subset_Ici_self).neg).mul ((hv_cont.mono Icc_subset_Ici_self).norm.pow 2)
    have hint1 : IntegrableOn (fun s ↦ -γ s * ‖solVelH ι u s‖ ^ 2) (Ioo 0 T) :=
      hcont_kin.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv_cont.mono Icc_subset_Ici_self)
    have hint2 : IntegrableOn (fun s ↦ ⟪g s, solVelH ι u s⟫_ℝ) (Ioo 0 T) := by
      refine Integrable.mono' ((hg_loc T hT).norm.const_mul (max M 0)) ?_ ?_
      · exact continuous_inner.comp_aestronglyMeasurable
          ((hg_loc T hT).aestronglyMeasurable.prodMk
            ((hv_cont.mono hsub_T).aestronglyMeasurable measurableSet_Ioo))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, mul_comm]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
            (norm_nonneg (g s)))
    exact hint1.add hint2
  · have hu_ac : AbsolutelyContinuousOnInterval u 0 t :=
      hsol.energySolutionClass.1.absolutelyContinuousOnInterval le_rfl ht.le
    have hv_ac : AbsolutelyContinuousOnInterval (solVelH ι u) 0 t :=
      hsol.energySolutionClass.2.1.absolutelyContinuousOnInterval le_rfl ht.le
    have hkin_eq : (1 / 2 : ℝ) * ‖solVelH ι u t‖ ^ 2 - (1 / 2 : ℝ) * ‖solVelH ι u 0‖ ^ 2 =
        ∫ r in (0 : ℝ)..t, ⟪u'' r, solVelH ι u r⟫_ℝ := by
      have hid := AbsolutelyContinuousOnInterval.integral_inner_deriv_eq_sub hv_ac hv_ac
        (ae_restrict_Ioi_of_uIoc hsol.energySolutionClass.2.1.ae_hasDerivAt le_rfl ht.le)
        (ae_restrict_Ioi_of_uIoc hsol.energySolutionClass.2.1.ae_hasDerivAt le_rfl ht.le)
      have hsame : ∫ r in (0 : ℝ)..t, (⟪u'' r, solVelH ι u r⟫_ℝ + ⟪solVelH ι u r, u'' r⟫_ℝ) =
          ∫ r in (0 : ℝ)..t, 2 * ⟪u'' r, solVelH ι u r⟫_ℝ := by
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [real_inner_comm (solVelH ι u r) (u'' r)]
        ring
      rw [hsame, intervalIntegral.integral_const_mul, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at hid
      linarith
    have hpot_eq : potential A F (u t) - potential A F (u 0) =
        ∫ r in (0 : ℝ)..t, (A (u r) + f (u r)) (u' r) := by
      have hftc := hu_ac.integral_fderiv_apply_eq_sub
        (ae_restrict_Ioi_of_uIoc hsol.energySolutionClass.1.ae_hasDerivAt le_rfl ht.le)
        (potential_contDiff A hF.contDiff)
      refine Eq.trans hftc.symm (intervalIntegral.integral_congr fun r _ ↦ ?_)
      rw [fderiv_potential_eq hAsymm hF]
    have hsub_eq : energyFn ι A F u t - energyFn ι A F u 0 =
        ∫ r in (0 : ℝ)..t, (⟪u'' r, solVelH ι u r⟫_ℝ + (A (u r) + f (u r)) (u' r)) := by
      have hsub_t : uIcc 0 t ⊆ Ici 0 := uIcc_of_le ht.le ▸ Icc_subset_Ici_self
      have hint_kin : IntervalIntegrable (fun r ↦ ⟪u'' r, solVelH ι u r⟫_ℝ) volume 0 t := by
        have hint_u'' : IntervalIntegrable u'' volume 0 t :=
          hsol.energySolutionClass.2.1.intervalIntegrable le_rfl ht.le
        have hv_sub : ContinuousOn (solVelH ι u) (uIoc 0 t) :=
          hv_cont.mono (uIoc_subset_uIcc.trans hsub_t)
        obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hv_cont.mono hsub_t)
        refine IntervalIntegrable.mono_fun' (hint_u''.norm.const_mul (max M 0)) ?_ ?_
        · exact continuous_inner.comp_aestronglyMeasurable
            (hint_u''.aestronglyMeasurable_restrict_uIoc.prodMk
              (hv_sub.aestronglyMeasurable measurableSet_uIoc))
        · filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
          rw [Real.norm_eq_abs, mul_comm]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left
              ((hM r (uIoc_subset_uIcc hr)).trans (le_max_left M 0)) (norm_nonneg (u'' r)))
      have hint_pot : IntervalIntegrable (fun r ↦ (A (u r) + f (u r)) (u' r)) volume 0 t := by
        have hint_u' : IntervalIntegrable u' volume 0 t :=
          hsol.energySolutionClass.1.intervalIntegrable le_rfl ht.le
        have hgrad_cont : ContinuousOn (fun r ↦ A (u r) + f (u r)) (uIcc 0 t) :=
          (A.continuous.add hF.continuous).comp_continuousOn
            (hsol.energySolutionClass.1.continuousOn.mono hsub_t)
        obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hgrad_cont
        refine IntervalIntegrable.mono_fun' (hint_u'.norm.const_mul (max M 0)) ?_ ?_
        · have hpair := ((hgrad_cont.mono uIoc_subset_uIcc).aestronglyMeasurable
            measurableSet_uIoc).prodMk hint_u'.aestronglyMeasurable_restrict_uIoc
          exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable hpair
        · filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
          rw [Real.norm_eq_abs]
          exact ((A (u r) + f (u r)).le_opNorm (u' r)).trans
            (mul_le_mul_of_nonneg_right
              ((hM r (uIoc_subset_uIcc hr)).trans (le_max_left M 0)) (norm_nonneg (u' r)))
      have hadd := intervalIntegral.integral_add hint_kin hint_pot
      rw [hadd, ← hkin_eq, ← hpot_eq]
      simp only [energyFn_apply]
      ring
    refine hsub_eq.trans (intervalIntegral.integral_congr_ae ?_)
    have hae_sol : ∀ᵐ r, r ∈ uIoc 0 t →
        ι.gelfandDual (u'' r + γ r • solVelH ι u r) + (A (u r) + f (u r)) =
          ι.gelfandDual (g r) :=
      ae_restrict_Ioi_of_uIoc hsol.ae_eq le_rfl ht.le
    have hae_vel : ∀ᵐ r, r ∈ uIoc 0 t → solVelH ι u r = ι (u' r) :=
      ae_restrict_Ioi_of_uIoc hsol.energySolutionClass.2.2 le_rfl ht.le
    filter_upwards [hae_sol, hae_vel] with r hsol_r hvel_r hmem
    have heval := DFunLike.congr_fun (hsol_r hmem) (u' r)
    simp only [add_apply, ι.gelfandDual_apply] at heval
    have hinner_eq : (A (u r) + f (u r)) (u' r) =
        ⟪g r, solVelH ι u r⟫_ℝ - (⟪u'' r, solVelH ι u r⟫_ℝ + γ r * ‖solVelH ι u r‖ ^ 2) := by
      have heval' : ⟪u'' r + γ r • solVelH ι u r, solVelH ι u r⟫_ℝ + (A (u r) + f (u r)) (u' r) =
          ⟪g r, solVelH ι u r⟫_ℝ := by
        simpa only [← hvel_r hmem, add_apply] using heval
      rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq] at heval'
      linarith
    rw [hinner_eq]
    ring

/-- Almost-everywhere derivative formula for `\mathcal{E}` on `(0, ∞)`:
`\mathcal{E}'(t) = -γ(t) ‖solVelH ι u t‖^2 + ⟪g t, solVelH ι u t⟫_ℝ`. -/
theorem IsDampedHyperbolicSol.ae_deriv_energyFn {ι : V →L[ℝ] H} {γ : ℝ → ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hAsymm : ∀ v w : V, A v w = A w v) (hF : IsConvexPotential f F)
    (hγ_cont : ContinuousOn γ (Ici 0)) (hg_loc : ∀ T > 0, IntegrableOn g (Ioo 0 T))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      deriv (energyFn ι A F u) t = -γ t * ‖solVelH ι u t‖ ^ 2 + ⟪g t, solVelH ι u t⟫_ℝ :=
  (hsol.isLocallyW11On_energyFn hAsymm hF hγ_cont hg_loc).ae_deriv_eq

/-- The squared equilibrium distance `p(t) = (1 / 2) ‖ι (u t - u_bar)‖^2` lies in
`W^{1,1}_{loc}([0, ∞); ℝ)` with weak derivative `p'(t) = ⟪solVelH ι u t, ι (u t - u_bar)⟫_ℝ`. -/
theorem IsEnergySolutionClass.isLocallyW11On_half_norm_sub_sq {ι : V →L[ℝ] H}
    {u u' : ℝ → V} {u'' : ℝ → H} (hu : IsEnergySolutionClass ι u u' u'') (u_bar : V) :
    IsLocallyW11On (fun t ↦ (1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2)
      (fun t ↦ ⟪solVelH ι u t, ι (u t - u_bar)⟫_ℝ) := by
  have := hu.completeSpace_V
  have := hu.completeSpace_H
  have hw : IsLocallyW11On (fun t ↦ ι (u t - u_bar)) (fun t ↦ ι (u' t)) :=
    (hu.1.sub_const u_bar).comp_clm ι
  have hp_cont : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2) (Ici 0) :=
    continuousOn_const.mul (hw.continuousOn.norm.pow 2)
  have hv_cont := hu.2.1.continuousOn
  refine IsLocallyW11On.of_integral_eq_sub hp_cont (fun T _ ↦ ?_) (fun t ht ↦ ?_)
  · exact (hv_cont.inner hw.continuousOn).mono Icc_subset_Ici_self |>.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  · have hw_ac := hw.absolutelyContinuousOnInterval le_rfl ht.le
    have hid := AbsolutelyContinuousOnInterval.integral_inner_deriv_eq_sub hw_ac hw_ac
      (ae_restrict_Ioi_of_uIoc hw.ae_hasDerivAt le_rfl ht.le)
      (ae_restrict_Ioi_of_uIoc hw.ae_hasDerivAt le_rfl ht.le)
    have hsame : ∫ r in (0 : ℝ)..t, (⟪ι (u' r), ι (u r - u_bar)⟫_ℝ +
          ⟪ι (u r - u_bar), ι (u' r)⟫_ℝ) =
        ∫ r in (0 : ℝ)..t, 2 * ⟪solVelH ι u r, ι (u r - u_bar)⟫_ℝ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_restrict_Ioi_of_uIoc hu.2.2 le_rfl ht.le] with r hr hmem
      rw [← hr hmem, real_inner_comm (ι (u r - u_bar)) (solVelH ι u r)]
      ring
    rw [hsame, intervalIntegral.integral_const_mul, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hid
    linarith

/-- The velocity inner product `p'(t) = ⟪solVelH ι u t, ι (u t - u_bar)⟫_ℝ` lies in
`W^{1,1}_{loc}([0, ∞); ℝ)` with weak derivative `⟪u'' t, ι (u t - u_bar)⟫_ℝ + ‖solVelH ι u t‖^2`. -/
theorem IsEnergySolutionClass.isLocallyW11On_inner_vel_sub {ι : V →L[ℝ] H}
    {u u' : ℝ → V} {u'' : ℝ → H} (hu : IsEnergySolutionClass ι u u' u'') (u_bar : V) :
    IsLocallyW11On (fun t ↦ ⟪solVelH ι u t, ι (u t - u_bar)⟫_ℝ)
      (fun t ↦ ⟪u'' t, ι (u t - u_bar)⟫_ℝ + ‖solVelH ι u t‖ ^ 2) := by
  have := hu.completeSpace_V
  have := hu.completeSpace_H
  have hw : IsLocallyW11On (fun t ↦ ι (u t - u_bar)) (fun t ↦ ι (u' t)) :=
    (hu.1.sub_const u_bar).comp_clm ι
  have hp'_cont : ContinuousOn (fun t ↦ ⟪solVelH ι u t, ι (u t - u_bar)⟫_ℝ) (Ici 0) :=
    hu.2.1.continuousOn.inner hw.continuousOn
  refine IsLocallyW11On.of_integral_eq_sub hp'_cont (fun T hT ↦ ?_) (fun t ht ↦ ?_)
  · have hsub : Ioo 0 T ⊆ Ici 0 := Ioo_subset_Icc_self.trans Icc_subset_Ici_self
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hw.continuousOn.mono Icc_subset_Ici_self)
    have hint1 : IntegrableOn (fun s ↦ ⟪u'' s, ι (u s - u_bar)⟫_ℝ) (Ioo 0 T) := by
      refine Integrable.mono' ((hu.2.1.integrableOn hT).norm.const_mul (max M 0)) ?_ ?_
      · exact continuous_inner.comp_aestronglyMeasurable
          ((hu.2.1.integrableOn hT).aestronglyMeasurable.prodMk
            ((hw.continuousOn.mono hsub).aestronglyMeasurable measurableSet_Ioo))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, mul_comm]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
            (norm_nonneg _))
    have hint2 : IntegrableOn (fun s ↦ ‖solVelH ι u s‖ ^ 2) (Ioo 0 T) :=
      ((hu.2.1.continuousOn.mono Icc_subset_Ici_self).norm.pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    exact hint1.add hint2
  · have hv_ac := hu.2.1.absolutelyContinuousOnInterval le_rfl ht.le
    have hw_ac := hw.absolutelyContinuousOnInterval le_rfl ht.le
    have hid := AbsolutelyContinuousOnInterval.integral_inner_deriv_eq_sub hv_ac hw_ac
      (ae_restrict_Ioi_of_uIoc hu.2.1.ae_hasDerivAt le_rfl ht.le)
      (ae_restrict_Ioi_of_uIoc hw.ae_hasDerivAt le_rfl ht.le)
    refine hid.symm.trans (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [ae_restrict_Ioi_of_uIoc hu.2.2 le_rfl ht.le] with r hr hmem
    rw [← hr hmem, real_inner_self_eq_norm_sq]

/-- Energy-controlled second-order differential inequality for `p(t) = (1 / 2) ‖ι (u t - u_bar)‖^2`:
almost everywhere on `(0, ∞)`,
`p''(t) + γ(t) p'(t) ≤ (3 / 2) ‖solVelH ι u t‖^2 - \mathcal{E}(t) + ‖g(t)‖ √(2 p(t))`. -/
theorem IsDampedHyperbolicSol.ae_p_second_deriv_le {ι : V →L[ℝ] H} {γ : ℝ → ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hAsymm : ∀ v w : V, A v w = A w v) (hAnonneg : ∀ v : V, 0 ≤ A v v)
    (hF : IsConvexPotential f F) {u_bar : V} (hu_bar : u_bar ∈ argMinSet (potential A F))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      deriv (fun s ↦ ⟪solVelH ι u s, ι (u s - u_bar)⟫_ℝ) t +
        γ t * ⟪solVelH ι u t, ι (u t - u_bar)⟫_ℝ ≤
        (3 / 2 : ℝ) * ‖solVelH ι u t‖ ^ 2 - energyFn ι A F u t +
          ‖g t‖ * Real.sqrt (2 * ((1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2)) := by
  have hp'_deriv := (hsol.energySolutionClass.isLocallyW11On_inner_vel_sub u_bar).ae_deriv_eq
  filter_upwards [hp'_deriv, hsol.ae_eq] with t hdt hsol_t
  rw [hdt]
  have heval := DFunLike.congr_fun hsol_t (u t - u_bar)
  simp only [add_apply, ι.gelfandDual_apply, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial] at heval
  have hconv := potential_sub_potential_ge_fderiv hAsymm hAnonneg hF (u t) u_bar
  have hsub_vec : u_bar - u t = -(u t - u_bar) := by abel
  rw [hsub_vec, map_neg, add_apply] at hconv
  have hmin : minEnergy (potential A F) = potential A F u_bar :=
    energyStar_eq_of_mem_argMinSet hu_bar
  have hcs : ⟪g t, ι (u t - u_bar)⟫_ℝ ≤
      ‖g t‖ * Real.sqrt (2 * ((1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2)) := by
    have hsqrt : Real.sqrt (2 * ((1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2)) = ‖ι (u t - u_bar)‖ := by
      rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
        Real.sqrt_sq (norm_nonneg _)]
    rw [hsqrt]
    exact real_inner_le_norm _ _
  rw [energyFn_apply, hmin]
  linarith

/-- Monotonicity-only second-order differential inequality for
`p(t) = (1 / 2) ‖ι (u t - u_bar)‖^2`: almost everywhere on `(0, ∞)`,
`p''(t) + γ(t) p'(t) ≤ ‖solVelH ι u t‖^2 + ‖g(t)‖ √(2 p(t))`. -/
theorem IsDampedHyperbolicSol.ae_p_second_deriv_mono_le {ι : V →L[ℝ] H} {γ : ℝ → ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hAsymm : ∀ v w : V, A v w = A w v) (hAnonneg : ∀ v : V, 0 ≤ A v v)
    (hF : IsConvexPotential f F) {u_bar : V} (hu_bar : u_bar ∈ argMinSet (potential A F))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      deriv (fun s ↦ ⟪solVelH ι u s, ι (u s - u_bar)⟫_ℝ) t +
        γ t * ⟪solVelH ι u t, ι (u t - u_bar)⟫_ℝ ≤
        ‖solVelH ι u t‖ ^ 2 +
          ‖g t‖ * Real.sqrt (2 * ((1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2)) := by
  have hp'_deriv := (hsol.energySolutionClass.isLocallyW11On_inner_vel_sub u_bar).ae_deriv_eq
  have hstat : A u_bar + f u_bar = 0 := by
    rw [argMinSet_potential_eq_stationary hAsymm hAnonneg hF] at hu_bar
    exact hu_bar
  filter_upwards [hp'_deriv, hsol.ae_eq] with t hdt hsol_t
  rw [hdt]
  have heval := DFunLike.congr_fun hsol_t (u t - u_bar)
  simp only [add_apply, ι.gelfandDual_apply, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial] at heval
  have hmono := fderiv_potential_mono hAsymm hAnonneg hF (u t) u_bar
  simp only [hstat, sub_zero, add_apply] at hmono
  have hcs : ⟪g t, ι (u t - u_bar)⟫_ℝ ≤
      ‖g t‖ * Real.sqrt (2 * ((1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2)) := by
    have hsqrt : Real.sqrt (2 * ((1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2)) = ‖ι (u t - u_bar)‖ := by
      rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
        Real.sqrt_sq (norm_nonneg _)]
    rw [hsqrt]
    exact real_inner_le_norm _ _
  linarith

end DifferentialIdentities

/-! ### 4. Global Energy Boundedness and `L¹`-Dissipation (`ν = 0`) -/

section GlobalEnergyBounds

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Kinetic energy bound on velocity: `‖solVelH ι u t‖ ≤ √(2 * \mathcal{E}(t))` whenever
`\arg\min Φ` is nonempty. -/
theorem norm_solVelH_le_sqrt_two_energyFn {ι : V →L[ℝ] H}
    {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ}
    (hne : (argMinSet (potential A F)).Nonempty) (u : ℝ → V) (t : ℝ) :
    ‖solVelH ι u t‖ ≤ Real.sqrt (2 * energyFn ι A F u t) := by
  have hpot_nn : 0 ≤ potential A F (u t) - minEnergy (potential A F) :=
    sub_nonneg.mpr (energyStar_le_potential hne (u t))
  have h1 : ‖solVelH ι u t‖ ^ 2 ≤ 2 * energyFn ι A F u t := by rw [energyFn_apply]; linarith
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h1

/-- Global energy boundedness when `g ∈ L¹([0, ∞); H)`: `\mathcal{E}(t)` is uniformly bounded on
`[0, ∞)`. -/
theorem IsDampedHyperbolicSol.bddAbove_energyFn {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ}
    {K t0 α : ℝ} {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty)
    (hg : IntegrableOn g (Ici 0))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    ∃ ME : ℝ, 0 < ME ∧ ∀ t ≥ 0, energyFn ι A F u t ≤ ME := by
  have hg_loc : ∀ T > 0, IntegrableOn g (Ioo 0 T) := fun T _ ↦
    hg.mono_set (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)
  have hE_w11 := hsol.isLocallyW11On_energyFn hA.symm hF hγ.w11.continuousOn hg_loc
  let C0 : ℝ := energyFn ι A F u 0 + ∫ s in Ici (0 : ℝ), ‖g s‖
  have hC0_nn : 0 ≤ C0 :=
    add_nonneg (energyFn_nonneg hne u 0)
      (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ norm_nonneg _)
  let ME : ℝ := max (C0 * Real.exp (∫ s in Ici (0 : ℝ), ‖g s‖)) 1
  refine ⟨ME, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h1 : 1 ≤ Real.exp (∫ s in Ici (0 : ℝ), ‖g s‖) :=
      Real.one_le_exp (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ norm_nonneg _)
    have hE0_le : energyFn ι A F u 0 ≤ C0 :=
      le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ norm_nonneg _)
    calc energyFn ι A F u 0 ≤ C0 := hE0_le
      _ ≤ C0 * Real.exp (∫ s in Ici (0 : ℝ), ‖g s‖) := le_mul_of_one_le_right hC0_nn h1
      _ ≤ ME := le_max_left _ _
  · let T : ℝ := t + 1
    have hT : 0 < T := by linarith
    have hE_ineq : ∀ s ∈ Icc (0 : ℝ) T,
        energyFn ι A F u s ≤ C0 + ∫ r in Ioo 0 s, ‖g r‖ * energyFn ι A F u r := by
      intro s hs
      have hftc := hE_w11.integral_eq_sub le_rfl hs.1
      have hae : ∀ᵐ r ∂volume.restrict (Ioc 0 s),
          -γ r * ‖solVelH ι u r‖ ^ 2 + ⟪g r, solVelH ι u r⟫_ℝ ≤
            ‖g r‖ * (1 + energyFn ι A F u r) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hγr : 0 ≤ γ r := hγ.nonneg hr.1.le
        have hpot_nn : 0 ≤ potential A F (u r) - minEnergy (potential A F) :=
          sub_nonneg.mpr (energyStar_le_potential hne (u r))
        have hvel_le : ‖solVelH ι u r‖ ^ 2 ≤ 2 * energyFn ι A F u r := by
          rw [energyFn_apply]; linarith
        have hsqrt_le : ‖solVelH ι u r‖ ≤ Real.sqrt (2 * energyFn ι A F u r) := by
          simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hvel_le
        have h1_le : Real.sqrt (2 * energyFn ι A F u r) ≤ 1 + energyFn ι A F u r := by
          have hnn : 0 ≤ energyFn ι A F u r := energyFn_nonneg hne u r
          have hsq : 2 * energyFn ι A F u r ≤ (1 + energyFn ι A F u r) ^ 2 := by
            nlinarith [sq_nonneg (energyFn ι A F u r)]
          simpa only [Real.sqrt_sq (by linarith : 0 ≤ 1 + energyFn ι A F u r)] using
            Real.sqrt_le_sqrt hsq
        have hcs : ⟪g r, solVelH ι u r⟫_ℝ ≤ ‖g r‖ * (1 + energyFn ι A F u r) :=
          (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hsqrt_le.trans h1_le) (norm_nonneg _))
        have hneg : -γ r * ‖solVelH ι u r‖ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγr) (sq_nonneg _)
        linarith
      have hint_lhs : IntervalIntegrable
          (fun r ↦ -γ r * ‖solVelH ι u r‖ ^ 2 + ⟪g r, solVelH ι u r⟫_ℝ) volume 0 s :=
        hE_w11.intervalIntegrable le_rfl hs.1
      have hint_rhs : IntervalIntegrable (fun r ↦ ‖g r‖ * (1 + energyFn ι A F u r)) volume 0 s := by
        have hcont_fac : ContinuousOn (fun r ↦ 1 + energyFn ι A F u r) (Icc 0 s) :=
          continuousOn_const.add (hE_w11.continuousOn.mono Icc_subset_Ici_self)
        exact (intervalIntegrable_continuousOn_mul_integrableOn le_rfl hs.1 hcont_fac hg.norm).congr
          fun _ _ ↦ mul_comm _ _
      have hmono := intervalIntegral_mono_Ioc hs.1 hint_lhs hint_rhs hae
      have heq_rhs : ∫ r in (0 : ℝ)..s, ‖g r‖ * (1 + energyFn ι A F u r) =
          (∫ r in (0 : ℝ)..s, ‖g r‖) + ∫ r in Ioo 0 s, ‖g r‖ * energyFn ι A F u r := by
        have hg_s' : IntervalIntegrable (fun r ↦ ‖g r‖) volume 0 s :=
          (intervalIntegrable_continuousOn_mul_integrableOn
            le_rfl hs.1 (continuousOn_const (c := (1 : ℝ))) hg.norm).congr
            fun _ _ ↦ one_mul _
        have hge_s : IntervalIntegrable (fun r ↦ ‖g r‖ * energyFn ι A F u r) volume 0 s :=
          (hint_rhs.sub hg_s').congr fun _ _ ↦ by
            change ‖g _‖ * (1 + energyFn ι A F u _) - ‖g _‖ = ‖g _‖ * energyFn ι A F u _
            ring
        have hadd := intervalIntegral.integral_add hg_s' hge_s
        have hcongr : ∫ r in (0 : ℝ)..s, ‖g r‖ * (1 + energyFn ι A F u r) =
            ∫ r in (0 : ℝ)..s, (‖g r‖ + ‖g r‖ * energyFn ι A F u r) :=
          intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [hcongr, hadd]
        refine congrArg₂ (· + ·) rfl ?_
        rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
      have hg_le_all : ∫ r in (0 : ℝ)..s, ‖g r‖ ≤ ∫ r in Ici (0 : ℝ), ‖g r‖ := by
        rw [intervalIntegral.integral_of_le hs.1]
        exact setIntegral_mono_set hg.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Ioc_subset_Icc_self.trans Icc_subset_Ici_self).eventuallySubset
      linarith
    obtain ⟨MT, hMT⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hE_w11.continuousOn.mono Icc_subset_Ici_self : ContinuousOn (energyFn ι A F u) (Icc 0 T))
    have hgron := ae_le_mul_exp_of_ae_le_add_setIntegral hC0_nn
      (Eventually.of_forall fun r ↦ energyFn_nonneg hne u r)
      ⟨max MT 0, by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hle := hMT r (Ioo_subset_Icc_self hr)
        rw [Real.norm_of_nonneg (energyFn_nonneg hne u r)] at hle
        exact hle.trans (le_max_left MT 0)⟩
      (IntegrableOn.mono_set hg.norm (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact hE_ineq s (Ioo_subset_Icc_self hs))
    have hae_sub : ∀ᵐ r ∂volume.restrict (Ioo 0 T), 0 ≤ ME - energyFn ι A F u r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hgron] with r hr hrle
      have hexp_le : ∫ s in Ioo 0 r, max ‖g s‖ 0 ≤ ∫ s in Ici (0 : ℝ), ‖g s‖ := by
        have hpos_eq : (fun s ↦ max ‖g s‖ 0) = (fun s ↦ ‖g s‖) := by
          ext s; exact max_eq_left (norm_nonneg _)
        rw [hpos_eq]
        exact setIntegral_mono_set hg.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((Ioo_subset_Ioo_right hr.2.le).trans (Ioo_subset_Icc_self.trans
            Icc_subset_Ici_self)).eventuallySubset
      have hle_ME : energyFn ι A F u r ≤ ME := by
        calc energyFn ι A F u r ≤ C0 * Real.exp (∫ s in Ioo 0 r, max ‖g s‖ 0) := hrle
          _ ≤ C0 * Real.exp (∫ s in Ici (0 : ℝ), ‖g s‖) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC0_nn
          _ ≤ ME := le_max_left _ _
      linarith
    have hnn := nonneg_of_ae_nonneg_continuousOn hT ⟨ht_pos.le, by linarith⟩
      (continuousOn_const.sub (hE_w11.continuousOn.mono Icc_subset_Ici_self)) hae_sub
    have hnn' : 0 ≤ ME - energyFn ι A F u t := hnn
    linarith

/-- Global `L¹([0, ∞))` integrability of `γ(t) ‖u'(t)‖^2` and `(1 + t)^{-α} ‖u'(t)‖^2` when
`g ∈ L¹([0, ∞); H)`. -/
theorem IsDampedHyperbolicSol.integrableOn_damping_mul_vel_sq {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ}
    {K t0 α : ℝ} {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty)
    (hg : IntegrableOn g (Ici 0))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    IntegrableOn (fun t ↦ γ t * ‖solVelH ι u t‖ ^ 2) (Ici 0) ∧
      IntegrableOn (fun t ↦ (1 + t) ^ (-α) * ‖solVelH ι u t‖ ^ 2) (Ici 0) := by
  obtain ⟨ME, _, hME⟩ := hsol.bddAbove_energyFn hγ hA hF hne hg
  have hg_loc : ∀ T > 0, IntegrableOn g (Ioo 0 T) := fun T _ ↦
    hg.mono_set (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)
  have hE_w11 := hsol.isLocallyW11On_energyFn hA.symm hF hγ.w11.continuousOn hg_loc
  have hv_cont := hsol.energySolutionClass.2.1.continuousOn
  set I0 : ℝ := energyFn ι A F u 0 + Real.sqrt (2 * ME) * ∫ s in Ici (0 : ℝ), ‖g s‖
  have hγ_int : IntegrableOn (fun t ↦ γ t * ‖solVelH ι u t‖ ^ 2) (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded I0 0 (fun T : ℕ ↦ ?_)
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun T : ℕ ↦ ?_)
    · have hcont_T : ContinuousOn (fun t ↦ γ t * ‖solVelH ι u t‖ ^ 2) (Icc 0 T) :=
        (hγ.w11.continuousOn.mono Icc_subset_Ici_self).mul
          ((hv_cont.mono Icc_subset_Ici_self).norm.pow 2)
      exact hcont_T.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
      have hftc := hE_w11.integral_eq_sub le_rfl hT0
      have hint_w : IntervalIntegrable
          (fun t ↦ -γ t * ‖solVelH ι u t‖ ^ 2 + ⟪g t, solVelH ι u t⟫_ℝ) volume 0 T :=
        hE_w11.intervalIntegrable le_rfl hT0
      have hint_γ : IntervalIntegrable (fun t ↦ γ t * ‖solVelH ι u t‖ ^ 2) volume 0 T :=
        ((hγ.w11.continuousOn.mono Icc_subset_Ici_self).mul
          ((hv_cont.mono Icc_subset_Ici_self).norm.pow 2)).intervalIntegrable_of_Icc hT0
      have hint_g : IntervalIntegrable (fun t ↦ ⟪g t, solVelH ι u t⟫_ℝ) volume 0 T :=
        (hint_w.add hint_γ).congr fun _ _ ↦ by ring
      have hE_diff : energyFn ι A F u T - energyFn ι A F u 0 =
          -(∫ t in (0 : ℝ)..T, γ t * ‖solVelH ι u t‖ ^ 2) +
            ∫ t in (0 : ℝ)..T, ⟪g t, solVelH ι u t⟫_ℝ := by
        have hcongr : ∫ t in (0 : ℝ)..T, (-γ t * ‖solVelH ι u t‖ ^ 2 + ⟪g t, solVelH ι u t⟫_ℝ) =
            ∫ t in (0 : ℝ)..T, ((-fun t ↦ γ t * ‖solVelH ι u t‖ ^ 2) t + ⟪g t, solVelH ι u t⟫_ℝ) :=
          intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [Pi.neg_apply]; ring
        have hneg_eq : ∫ t in (0 : ℝ)..T, (-fun t ↦ γ t * ‖solVelH ι u t‖ ^ 2) t =
            -(∫ t in (0 : ℝ)..T, γ t * ‖solVelH ι u t‖ ^ 2) :=
          intervalIntegral.integral_neg (f := fun t ↦ γ t * ‖solVelH ι u t‖ ^ 2)
        rw [← hftc, hcongr, intervalIntegral.integral_add hint_γ.neg hint_g, hneg_eq]
      have hg_bound : ∫ t in (0 : ℝ)..T, ⟪g t, solVelH ι u t⟫_ℝ ≤
          Real.sqrt (2 * ME) * ∫ s in Ici (0 : ℝ), ‖g s‖ := by
        have hcs : ∫ t in (0 : ℝ)..T, ⟪g t, solVelH ι u t⟫_ℝ ≤
            ∫ t in (0 : ℝ)..T, Real.sqrt (2 * ME) * ‖g t‖ := by
          refine intervalIntegral.integral_mono_on hT0 hint_g
            (intervalIntegrable_continuousOn_mul_integrableOn le_rfl hT0
              (continuousOn_const (c := Real.sqrt (2 * ME))) hg.norm) fun t ht ↦ ?_
          have hvel_le : ‖solVelH ι u t‖ ≤ Real.sqrt (2 * ME) := by
            have hpot_nn : 0 ≤ potential A F (u t) - minEnergy (potential A F) :=
              sub_nonneg.mpr (energyStar_le_potential hne (u t))
            have h1 : ‖solVelH ι u t‖ ^ 2 ≤ 2 * energyFn ι A F u t := by
              rw [energyFn_apply]; linarith
            simpa only [Real.sqrt_sq (norm_nonneg _)] using
              Real.sqrt_le_sqrt (h1.trans (by linarith [hME t ht.1]))
          calc ⟪g t, solVelH ι u t⟫_ℝ ≤ ‖g t‖ * ‖solVelH ι u t‖ := real_inner_le_norm _ _
            _ ≤ ‖g t‖ * Real.sqrt (2 * ME) := mul_le_mul_of_nonneg_left hvel_le (norm_nonneg _)
            _ = Real.sqrt (2 * ME) * ‖g t‖ := mul_comm _ _
        refine hcs.trans ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT0]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact setIntegral_mono_set hg.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Ioc_subset_Icc_self.trans Icc_subset_Ici_self).eventuallySubset
      have hnorm_eq : ∫ t in (0 : ℝ)..T, ‖γ t * ‖solVelH ι u t‖ ^ 2‖ =
          ∫ t in (0 : ℝ)..T, γ t * ‖solVelH ι u t‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hT0] at ht
        exact Real.norm_of_nonneg (mul_nonneg (hγ.nonneg ht.1) (sq_nonneg _))
      rw [hnorm_eq]
      linarith [energyFn_nonneg (ι := ι) hne u (T : ℝ)]
  have hγ_ici : IntegrableOn (fun t ↦ γ t * ‖solVelH ι u t‖ ^ 2) (Ici 0) :=
    hγ_int.congr_set_ae Ioi_ae_eq_Ici.symm
  refine ⟨hγ_ici, ?_⟩
  have hcont_t0 : ContinuousOn (fun t ↦ (1 + t) ^ (-α) * ‖solVelH ι u t‖ ^ 2) (Icc 0 t0) :=
    ((continuousOn_one_add_rpow (-α) le_rfl).mono Icc_subset_Ici_self).mul
      ((hv_cont.mono Icc_subset_Ici_self).norm.pow 2)
  have hint_t0 : IntegrableOn (fun t ↦ (1 + t) ^ (-α) * ‖solVelH ι u t‖ ^ 2) (Icc 0 t0) :=
    hcont_t0.integrableOn_Icc
  have hint_tail : IntegrableOn (fun t ↦ (1 + t) ^ (-α) * ‖solVelH ι u t‖ ^ 2) (Ici t0) := by
    refine ((hγ_ici.mono_set (Ici_subset_Ici.mpr hγ.t0_nonneg)).const_mul K⁻¹).mono' ?_ ?_
    · exact (((continuousOn_one_add_rpow (-α) hγ.t0_nonneg)).mul
        ((hv_cont.mono (Ici_subset_Ici.mpr hγ.t0_nonneg)).norm.pow 2)).aestronglyMeasurable
          measurableSet_Ici
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht_nn : 0 ≤ t := hγ.t0_nonneg.trans ht
      have h1t : 0 < 1 + t := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1t.le _) (sq_nonneg _))]
      have hlb : K * (1 + t) ^ (-α) ≤ γ t := by
        simpa only [Real.rpow_neg h1t.le, div_eq_mul_inv] using hγ.lower_bound ht
      have hinv : (1 + t) ^ (-α) ≤ K⁻¹ * γ t := by
        rw [← inv_mul_cancel_left₀ hγ.K_pos.ne' ((1 + t) ^ (-α))]
        exact mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hγ.K_pos.le)
      calc (1 + t) ^ (-α) * ‖solVelH ι u t‖ ^ 2 ≤ (K⁻¹ * γ t) * ‖solVelH ι u t‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
        _ = K⁻¹ * (γ t * ‖solVelH ι u t‖ ^ 2) := by ring
  have hunion : Ici (0 : ℝ) ⊆ Icc 0 t0 ∪ Ici t0 := fun t ht ↦ by
    rcases le_or_gt t t0 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h.le
  exact (hint_t0.union hint_tail).mono_set hunion

/-- Helper converting `(1 + t)^ν * E(t) → 0` into `t^ν * E(t) → 0` for `ν ≥ 0` and `E ≥ 0`. -/
theorem tendsto_rpow_mul_energyFn_of_tendsto_one_add_rpow_mul {ν : ℝ} (hν : 0 ≤ ν)
    {E : ℝ → ℝ} (hE_nn : ∀ t ≥ 0, 0 ≤ E t)
    (hlim : Tendsto (fun t ↦ (1 + t) ^ ν * E t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ t ^ ν * E t) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht ν) (hE_nn t ht)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht (by linarith) hν) (hE_nn t ht)

end GlobalEnergyBounds

end Papers.arxiv_1608_08760

end
