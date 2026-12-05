module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mounir Balti and Ramzi May, "Asymptotic for a semilinear hyperbolic equation with asymptotically
vanishing damping term, convex potential, and integrable source", arXiv:1608.08760v2,
https://arxiv.org/abs/1608.08760. Original paper copyright (c) 2016 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_1608_08760.EnergyBounds

import PaperLib.Analysis.ODE.ContinuousOpial
import PaperLib.Analysis.ODE.LebesgueGronwall
import PaperLib.Analysis.ODE.QuasiFejer
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Damped Kernel Integrability and Weak Convergence (`arXiv:1608.08760v2`, §2)

Formalization of Lemma 2.2 (`\label{le1}`), the equilibrium distance convergence and `V`-boundedness
intermediate step, and Proposition 2.2 (`\label{pr2}`) from Balti and May (`arXiv:1608.08760v2`,
Section 2, lines 483–604), applying Lemma 2.1 (Opial's lemma, lines 497–510).

## Main declarations

- `dampedKernel_integrableOn`: Lemma 2.2 (`\label{le1}`), explicit threshold `τ₀ ≥ t0` and
  exponential kernel tail bound `\int_τ^∞ exp(-∫_τ^t γ(s) ds) dt ≤ (2 / K) (1 + τ)^α`.
- `exists_tendsto_norm_embed_sub_of_mem_argMinSet`: given `(1 + t)^α |g| ∈ L¹`,
  `(1 + t)^α |u'|² ∈ L¹`, and `Φ(u(t)) → Φ^*`, both `u ∈ L^\infty([0, ∞); H)` and
  `\lim_{t → ∞} |ι (u t - u_bar)|` exists for every `u_bar ∈ \arg\min Φ`.
- `bddAbove_norm_embed_of_dissipation`: `V`-boundedness `∃ MV, ∀ t ≥ 0, ‖u t‖ ≤ MV` and `H`-norm
  limit convergence under Proposition 2.2 hypotheses.
- `weak_tendsto_of_dissipation`: Proposition 2.2 (`\label{pr2}`), weak convergence `u(t) ⇀ u_∞` in
  `V` as `t → ∞` toward some `u_∞ ∈ \arg\min Φ`.

## Source correspondence

- `main.tex` (Section 2, lines 483–604):
  - Lemma 2.1 (Opial's lemma, lines 497–510): `ODE.exists_mem_tendsto_toWeakSpace_of_opial` and
    `ODE.exists_mem_tendsto_toWeakSpace_of_opial_ge` (`PaperLib.Analysis.ODE.ContinuousOpial`).
  - Lemma 2.2 (`\label{le1}`, lines 512–534): `dampedKernel_integrableOn`.
  - Proposition 2.2 (`\label{pr2}`, lines 483–604):
    `exists_tendsto_norm_embed_sub_of_mem_argMinSet`,
    `bddAbove_norm_embed_of_dissipation`, `weak_tendsto_of_dissipation`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped InnerProductSpace

namespace Papers.arxiv_1608_08760

section Helpers

private lemma continuousOn_one_add_rpow (r : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun t : ℝ ↦ (1 + t) ^ r) (Ici a) :=
  ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn fun t ht ↦
    Or.inl (by dsimp; linarith [ha, mem_Ici.mp ht])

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

private lemma nonneg_of_ae_nonneg_continuousOn {f : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b) (hf : ContinuousOn f (Icc a b))
    (hae : ∀ᵐ r ∂volume.restrict (Ioo a b), 0 ≤ f r) : 0 ≤ f t := by
  by_contra hlt
  push Not at hlt
  have hnh := (hf.continuousWithinAt ht).preimage_mem_nhdsWithin (Iio_mem_nhds hlt)
  obtain ⟨δ, _, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hnh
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

private lemma integrableOn_Ici_of_rpow_alpha_norm_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ} (hα : 0 ≤ α) {g : ℝ → E}
    (hg : IntegrableOn (fun t ↦ (1 + t) ^ α • g t) (Ici 0)) :
    IntegrableOn (fun t ↦ (1 + t) ^ α * ‖g t‖) (Ici 0) ∧ IntegrableOn g (Ici 0) := by
  have hg_norm : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖g t‖) (Ici 0) := by
    refine hg.norm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp ht]) _)]
  have hg_l1 : IntegrableOn g (Ici 0) := by
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ici 0)) := by
      have hsm : AEStronglyMeasurable (fun t ↦ (1 + t) ^ (-α) • ((1 + t) ^ α • g t))
          (volume.restrict (Ici 0)) :=
        ((continuousOn_one_add_rpow (-α) le_rfl).aestronglyMeasurable measurableSet_Ici).smul
          hg.aestronglyMeasurable
      refine hsm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have h1t : 0 < 1 + t := by linarith [mem_Ici.mp ht]
      rw [smul_smul, ← Real.rpow_add h1t, neg_add_cancel, Real.rpow_zero, one_smul]
    refine Integrable.mono' hg_norm hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have h1t : 1 ≤ 1 + t := by linarith [mem_Ici.mp ht]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow h1t hα)
  exact ⟨hg_norm, hg_l1⟩

private lemma bddBelow_potential_of_argMinSet {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V}
    {f : V → StrongDual ℝ V} {F : V → ℝ}
    (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty) {v : V} {s : ℕ → ℝ} {u : ℝ → V}
    (hs_top : Tendsto s atTop atTop)
    (hlim_w : Tendsto (fun k ↦ toWeakSpace ℝ V (u (s k))) atTop (𝓝 (toWeakSpace ℝ V v)))
    (hΦ_lim : Tendsto (fun t ↦ potential A F (u t)) atTop (𝓝 (minEnergy (potential A F)))) :
    v ∈ argMinSet (potential A F) := by
  have hsub : ∀ k : ℕ, potential A F v + (A v + f v) (u (s k) - v) ≤ potential A F (u (s k)) :=
    fun k ↦ potential_sub_potential_ge_fderiv hA.symm hA.nonneg hF v (u (s k))
  have hlin : Tendsto (fun k ↦ (A v + f v) (u (s k) - v)) atTop (𝓝 0) := by
    have hev : Tendsto (fun k ↦ (A v + f v) (u (s k))) atTop (𝓝 ((A v + f v) v)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim_w) (A v + f v)
    simpa only [map_sub, sub_self] using hev.sub_const ((A v + f v) v)
  have hlhs : Tendsto (fun k ↦ potential A F v + (A v + f v) (u (s k) - v))
      atTop (𝓝 (potential A F v)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hlin
  have hrhs : Tendsto (fun k ↦ potential A F (u (s k))) atTop
      (𝓝 (minEnergy (potential A F))) :=
    hΦ_lim.comp hs_top
  have hΦ_le : potential A F v ≤ minEnergy (potential A F) := le_of_tendsto_of_tendsto hlhs hrhs
    (Eventually.of_forall hsub)
  rw [mem_argMinSet_iff_forall_le]
  exact fun w ↦ hΦ_le.trans (energyStar_le_potential hne w)

end Helpers

/-! ### 1. Damped Kernel Integrability (Lemma 2.2, `\label{le1}`) -/

section DampedKernel

/-- Damped exponential kernel integrability: there exists `τ₀ ≥ t0` such that for all `τ ≥ τ₀`,
`t ↦ Real.exp (-∫ s in τ..t, γ s)` is integrable on `Ioi τ` and satisfies
`∫ t in τ..R, Real.exp (-∫ s in τ..t, γ s) ≤ (2 / K) * (1 + τ) ^ α` for all `R ≥ τ` and
`∫ t in Ioi τ, Real.exp (-∫ s in τ..t, γ s) ≤ (2 / K) * (1 + τ) ^ α`. -/
theorem dampedKernel_integrableOn {γ γ' : ℝ → ℝ} {K t0 α : ℝ}
    (hγ : IsDamping γ γ' K t0 α) :
    ∃ τ₀ ≥ t0,
      ∀ τ ≥ τ₀,
        IntegrableOn (fun t ↦ Real.exp (-∫ s in τ..t, γ s)) (Ioi τ) ∧
        (∀ R ≥ τ, ∫ t in τ..R, Real.exp (-∫ s in τ..t, γ s) ≤ (2 / K) * (1 + τ) ^ α) ∧
        ∫ t in Ioi τ, Real.exp (-∫ s in τ..t, γ s) ≤ (2 / K) * (1 + τ) ^ α := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hγ.alpha_lt_one
  have hlim0 : Tendsto (fun t : ℝ ↦ α / (K * (1 + t) ^ (1 - α))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ ↦ ((1 + t) ^ (1 - α))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop h1α_pos).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))
    simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_zero] using
      hinv.const_mul (α * K⁻¹)
  obtain ⟨T, hT⟩ :=
    eventually_atTop.mp (hlim0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨max t0 (max T 0), le_max_left _ _, fun τ hτ ↦ ?_⟩
  have hτ_t0 : t0 ≤ τ := (le_max_left _ _).trans hτ
  have hτ_T : T ≤ τ := ((le_max_left T 0).trans (le_max_right _ _)).trans hτ
  have hτ_nn : 0 ≤ τ := ((le_max_right T 0).trans (le_max_right _ _)).trans hτ
  have h1τ : 0 < 1 + τ := by linarith
  have hhalf : α / (K * (1 + τ) ^ (1 - α)) ≤ 1 / 2 := (hT τ hτ_T).le
  have hbound_R : ∀ R ≥ τ,
      ∫ t in τ..R, Real.exp (-∫ s in τ..t, γ s) ≤ (2 / K) * (1 + τ) ^ α := by
    intro R hτR
    rcases hτR.eq_or_lt with rfl | hτR_lt
    · rw [intervalIntegral.integral_same]
      have hK_pos := hγ.K_pos
      positivity
    let E : ℝ → ℝ := fun t ↦ Real.exp (-∫ s in τ..t, γ s)
    have hγ_sub : ContinuousOn γ (Icc τ R) :=
      hγ.w11.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ_nn))
    have hγ_int : IntervalIntegrable γ volume τ R := hγ_sub.intervalIntegrable_of_Icc hτR
    have hE_cont : ContinuousOn E (Icc τ R) := by
      have hG : ContinuousOn (fun t ↦ ∫ s in τ..t, γ s) (Icc τ R) := by
        simpa only [uIcc_of_le hτR] using
          intervalIntegral.continuousOn_primitive_interval' hγ_int left_mem_uIcc
      exact Real.continuous_exp.comp_continuousOn hG.neg
    have hE_deriv : ∀ t ∈ Ioo τ R, HasDerivAt E (-γ t * E t) t := by
      intro t ht
      have hsub : ContinuousAt γ t := hγ_sub.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hG_deriv : HasDerivAt (fun u ↦ ∫ s in τ..u, γ s) (γ t) t := by
        have ht_uIcc : t ∈ uIcc τ R := uIcc_of_le hτR ▸ Ioo_subset_Icc_self ht
        have hstrong : StronglyMeasurableAtFilter γ (𝓝 t) := by
          rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)]
          exact hγ_sub.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
        exact intervalIntegral.integral_hasDerivAt_right
          (hγ_int.mono_set (uIcc_subset_uIcc_left ht_uIcc)) hstrong hsub
      have hexp := hG_deriv.neg.exp
      refine hexp.congr_deriv ?_
      dsimp only [Pi.neg_apply, E]
      ring
    have hw_deriv : ∀ t ∈ Ioo τ R,
        HasDerivAt (fun u ↦ (1 + u) ^ α * E u)
          (α * (1 + t) ^ (α - 1) * E t - (1 + t) ^ α * γ t * E t) t := by
      intro t ht
      have h1t : 0 < 1 + t := by linarith [hτ_nn, ht.1]
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      have hp : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ α) (α * (1 + t) ^ (α - 1)) t := by
        simpa only [one_mul] using hlin.rpow_const (Or.inl h1t.ne')
      refine (hp.mul (hE_deriv t ht)).congr_deriv ?_
      ring
    have hint_ibp : IntervalIntegrable (fun t ↦ α * (1 + t) ^ (α - 1) * E t -
        (1 + t) ^ α * γ t * E t) volume τ R := by
      have hc1 : ContinuousOn (fun t ↦ α * (1 + t) ^ (α - 1) * E t) (Icc τ R) :=
        (((continuousOn_one_add_rpow (α - 1) hτ_nn).mono Icc_subset_Ici_self).const_mul α).mul
          hE_cont
      have hc2 : ContinuousOn (fun t ↦ (1 + t) ^ α * γ t * E t) (Icc τ R) :=
        (((continuousOn_one_add_rpow α hτ_nn).mono Icc_subset_Ici_self).mul hγ_sub).mul hE_cont
      exact (hc1.sub hc2).intervalIntegrable_of_Icc hτR
    have hftc : ∫ t in τ..R, (α * (1 + t) ^ (α - 1) * E t - (1 + t) ^ α * γ t * E t) =
        (1 + R) ^ α * E R - (1 + τ) ^ α := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτR
        (((continuousOn_one_add_rpow α hτ_nn).mono Icc_subset_Ici_self).mul hE_cont)
        hw_deriv hint_ibp
      simpa only [E, Pi.mul_apply, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
        mul_one] using h
    have hsplit : ∫ t in τ..R, (1 + t) ^ α * γ t * E t =
        (1 + τ) ^ α - (1 + R) ^ α * E R + ∫ t in τ..R, α * (1 + t) ^ (α - 1) * E t := by
      have hc1 : IntervalIntegrable (fun t ↦ α * (1 + t) ^ (α - 1) * E t) volume τ R :=
        ((((continuousOn_one_add_rpow (α - 1) hτ_nn).mono Icc_subset_Ici_self).const_mul α).mul
          hE_cont).intervalIntegrable_of_Icc hτR
      have hc2 : IntervalIntegrable (fun t ↦ (1 + t) ^ α * γ t * E t) volume τ R :=
        ((((continuousOn_one_add_rpow α hτ_nn).mono Icc_subset_Ici_self).mul hγ_sub).mul
          hE_cont).intervalIntegrable_of_Icc hτR
      rw [intervalIntegral.integral_sub hc1 hc2] at hftc
      linarith
    have h1_le : ∫ t in τ..R, K * E t ≤ ∫ t in τ..R, (1 + t) ^ α * γ t * E t := by
      have hintL : IntervalIntegrable (fun t ↦ K * E t) volume τ R :=
        (continuousOn_const.mul hE_cont).intervalIntegrable_of_Icc hτR
      have hintR : IntervalIntegrable (fun t ↦ (1 + t) ^ α * γ t * E t) volume τ R :=
        ((((continuousOn_one_add_rpow α hτ_nn).mono Icc_subset_Ici_self).mul hγ_sub).mul
          hE_cont).intervalIntegrable_of_Icc hτR
      refine intervalIntegral.integral_mono_on hτR hintL hintR fun t ht ↦ ?_
      have h1t : 0 < 1 + t := by linarith [hτ_nn, ht.1]
      have hlb : K ≤ (1 + t) ^ α * γ t :=
        (div_le_iff₀' (Real.rpow_pos_of_pos h1t α)).mp (hγ.lower_bound (hτ_t0.trans ht.1))
      exact mul_le_mul_of_nonneg_right hlb (Real.exp_pos _).le
    have h2_le : ∫ t in τ..R, α * (1 + t) ^ (α - 1) * E t ≤
        (α * (1 + τ) ^ (α - 1)) * ∫ t in τ..R, E t := by
      rw [← intervalIntegral.integral_const_mul]
      have hintL : IntervalIntegrable (fun t ↦ α * (1 + t) ^ (α - 1) * E t) volume τ R :=
        ((((continuousOn_one_add_rpow (α - 1) hτ_nn).mono Icc_subset_Ici_self).const_mul α).mul
          hE_cont).intervalIntegrable_of_Icc hτR
      have hintR : IntervalIntegrable (fun t ↦ α * (1 + τ) ^ (α - 1) * E t) volume τ R :=
        (continuousOn_const.mul hE_cont).intervalIntegrable_of_Icc hτR
      refine intervalIntegral.integral_mono_on hτR hintL hintR fun t ht ↦ ?_
      have hpow_le : (1 + t) ^ (α - 1) ≤ (1 + τ) ^ (α - 1) := by
        rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (by linarith [hτ_nn, ht.1]),
          Real.rpow_neg h1τ.le, inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith [hτ_nn, ht.1]) _)
            (Real.rpow_pos_of_pos h1τ _)]
        exact Real.rpow_le_rpow h1τ.le (by linarith [ht.1]) h1α_pos.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le hγ.alpha_nonneg) (Real.exp_pos _).le
    have hER_nn : 0 ≤ (1 + R) ^ α * E R :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
    have hK_int : K * ∫ t in τ..R, E t ≤
        (1 + τ) ^ α + (α * (1 + τ) ^ (α - 1)) * ∫ t in τ..R, E t := by
      rw [← intervalIntegral.integral_const_mul]
      linarith
    have hcoef_le : α * (1 + τ) ^ (α - 1) ≤ K / 2 := by
      have hrpow_pos : 0 < (1 + τ) ^ (1 - α) := Real.rpow_pos_of_pos h1τ _
      have hinv : (1 + τ) ^ (α - 1) = ((1 + τ) ^ (1 - α))⁻¹ := by
        rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg h1τ.le]
      rw [hinv, ← div_eq_mul_inv]
      rw [div_le_iff₀ (mul_pos hγ.K_pos hrpow_pos)] at hhalf
      rw [div_le_iff₀ hrpow_pos]
      linarith
    have hE_int_nn : 0 ≤ ∫ t in τ..R, E t :=
      intervalIntegral.integral_nonneg hτR fun _ _ ↦ (Real.exp_pos _).le
    have hhalf_K : (K / 2) * ∫ t in τ..R, E t ≤ (1 + τ) ^ α := by
      nlinarith [mul_le_mul_of_nonneg_right hcoef_le hE_int_nn]
    have hdiv := (le_div_iff₀' (by have := hγ.K_pos; positivity : (0 : ℝ) < K / 2)).mpr hhalf_K
    simpa only [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm ((1 + τ) ^ α) 2] using
      hdiv.trans_eq (by ring)
  have hint_Ioi : IntegrableOn (fun t ↦ Real.exp (-∫ s in τ..t, γ s)) (Ioi τ) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((2 / K) * (1 + τ) ^ α) τ
      (fun n : ℕ ↦ ?_) tendsto_natCast_atTop_atTop ?_
    · have hc : ContinuousOn (fun t ↦ Real.exp (-∫ s in τ..t, γ s)) (Icc τ (max τ n)) := by
        have hγ_sub : ContinuousOn γ (Icc τ (max τ n)) :=
          hγ.w11.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ_nn))
        have hγ_int : IntervalIntegrable γ volume τ (max τ n) :=
          hγ_sub.intervalIntegrable_of_Icc (le_max_left _ _)
        have hG : ContinuousOn (fun t ↦ ∫ s in τ..t, γ s) (Icc τ (max τ n)) := by
          simpa only [uIcc_of_le (le_max_left τ (n : ℝ))] using
            intervalIntegral.continuousOn_primitive_interval' hγ_int left_mem_uIcc
        exact Real.continuous_exp.comp_continuousOn hG.neg
      exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set
        (Ioc_subset_Ioc_right (le_max_right _ _))
    · filter_upwards [eventually_ge_atTop (Nat.ceil τ)] with n hn
      have hτn : τ ≤ (n : ℝ) := (Nat.le_ceil τ).trans (by exact_mod_cast hn)
      have hnorm_eq : ∫ t in τ..(n : ℝ), ‖Real.exp (-∫ s in τ..t, γ s)‖ =
          ∫ t in τ..(n : ℝ), Real.exp (-∫ s in τ..t, γ s) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        exact Real.norm_of_nonneg (Real.exp_pos _).le
      rw [hnorm_eq]
      exact hbound_R n hτn
  refine ⟨hint_Ioi, hbound_R, ?_⟩
  have hlim : Tendsto (fun R : ℝ ↦ ∫ t in τ..R, Real.exp (-∫ s in τ..t, γ s)) atTop
      (𝓝 (∫ t in Ioi τ, Real.exp (-∫ s in τ..t, γ s))) :=
    intervalIntegral_tendsto_integral_Ioi τ hint_Ioi tendsto_id
  exact le_of_tendsto hlim (eventually_ge_atTop τ |>.mono fun R hR ↦ hbound_R R hR)

end DampedKernel

/-! ### 2. `H`-Norm Limit and `V`-Boundedness (Proposition 2.2 Intermediate Step) -/

section WeakConvergence

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equilibrium distance convergence and `H`-boundedness: under weighted dissipation and source
integrability assumptions, `ι ∘ u` is bounded in `H` on `[0, ∞)` and `‖ι (u t - z)‖` converges
to a finite limit as `t → ∞` for every `z ∈ argMinSet (potential A F)`. -/
theorem exists_tendsto_norm_embed_sub_of_mem_argMinSet
    {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ} {K t0 α : ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty)
    (hg : IntegrableOn (fun t ↦ (1 + t) ^ α • g t) (Ici 0))
    (hdiss : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖solVelH ι u t‖ ^ 2) (Ici 0))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    (∃ MH : ℝ, ∀ t ≥ 0, ‖ι (u t)‖ ≤ MH) ∧
      ∀ z ∈ argMinSet (potential A F),
        ∃ l : ℝ, Tendsto (fun t ↦ ‖ι (u t - z)‖) atTop (𝓝 l) := by
  have := hsol.energySolutionClass.completeSpace_V
  have := hsol.energySolutionClass.completeSpace_H
  obtain ⟨hg_norm_w, _⟩ := integrableOn_Ici_of_rpow_alpha_norm_smul hγ.alpha_nonneg hg
  obtain ⟨τ₀, hτ₀_t0, hkernel⟩ := dampedKernel_integrableOn hγ
  have hτ₀_nn : 0 ≤ τ₀ := hγ.t0_nonneg.trans hτ₀_t0
  have hp_bound_of : ∀ z ∈ argMinSet (potential A F),
      (∃ Mp : ℝ, ∀ t ≥ τ₀, (1 / 2 : ℝ) * ‖ι (u t - z)‖ ^ 2 ≤ Mp) ∧
        IntegrableOn (fun t ↦ max (⟪solVelH ι u t, ι (u t - z)⟫_ℝ) 0) (Ioi τ₀) := by
    intro z hz
    let p : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖ι (u t - z)‖ ^ 2
    let p' : ℝ → ℝ := fun t ↦ ⟪solVelH ι u t, ι (u t - z)⟫_ℝ
    let ρ : ℝ → ℝ := fun t ↦ ‖solVelH ι u t‖ ^ 2 + ‖g t‖ * Real.sqrt (2 * p t)
    have hp_w11 := hsol.energySolutionClass.isLocallyW11On_half_norm_sub_sq z
    have hp'_w11 := hsol.energySolutionClass.isLocallyW11On_inner_vel_sub z
    have hγ_cont : ContinuousOn γ (Ici τ₀) := hγ.w11.continuousOn.mono (Ici_subset_Ici.mpr hτ₀_nn)
    have hp'_ac : ∀ b > τ₀, AbsolutelyContinuousOnInterval p' τ₀ b := fun b hb ↦
      hp'_w11.absolutelyContinuousOnInterval hτ₀_nn hb.le
    have hρ_loc : LocallyIntegrableOn ρ (Ici τ₀) := by
      have hv_cont : ContinuousOn (fun t ↦ ‖solVelH ι u t‖ ^ 2) (Ici τ₀) :=
        ((hsol.energySolutionClass.2.1.continuousOn.mono (Ici_subset_Ici.mpr hτ₀_nn)).norm.pow 2)
      have hp_sqrt_cont : ContinuousOn (fun t ↦ Real.sqrt (2 * p t)) (Ici τ₀) :=
        Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.mul (hp_w11.continuousOn.mono (Ici_subset_Ici.mpr hτ₀_nn)))
      have hg_loc_0 : LocallyIntegrableOn g (Ici 0) :=
        (integrableOn_Ici_of_rpow_alpha_norm_smul hγ.alpha_nonneg hg).2.locallyIntegrableOn
      have hmul_loc : LocallyIntegrableOn (fun t ↦ ‖g t‖ * Real.sqrt (2 * p t)) (Ici τ₀) := by
        intro t ht
        refine ⟨Ioo (t - 1) (t + 1) ∩ Ici τ₀,
          inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
            self_mem_nhdsWithin, ?_⟩
        let a : ℝ := τ₀
        let b : ℝ := t + 1
        have hab : a ≤ b := by dsimp [a, b]; linarith [mem_Ici.mp ht]
        have hint_ab : IntegrableOn (fun s ↦ ‖g s‖ * Real.sqrt (2 * p s)) (Icc a b) := by
          have hc : ContinuousOn (fun s ↦ Real.sqrt (2 * p s)) (Icc a b) :=
            hp_sqrt_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl))
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
            ((intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn hab hc
              (integrableOn_Ici_of_rpow_alpha_norm_smul hγ.alpha_nonneg hg).2.norm).congr
              fun _ _ ↦ mul_comm _ _)
        refine hint_ab.mono_set fun s hs ↦ ?_
        exact ⟨hs.2, by dsimp [b]; linarith [hs.1.2]⟩
      exact (hv_cont.locallyIntegrableOn measurableSet_Ici).add hmul_loc
    have hineq_p : ∀ᵐ t ∂volume.restrict (Ioi τ₀), deriv p' t + γ t * p' t ≤ ρ t :=
      ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hτ₀_nn)
        (hsol.ae_p_second_deriv_mono_le hA.symm hA.nonneg hF hz)
    have hp'_comp : ∀ t ≥ τ₀,
        p' t ≤ Real.exp (-∫ s in τ₀..t, γ s) * p' τ₀ +
          ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) * ρ s := fun t ht ↦
      ODE.damped_deriv_le_of_ac_second_order hγ_cont hp'_ac hρ_loc hineq_p ht
    have hk_bound : ∀ t ≥ τ₀,
        ∫ s in τ₀..t, max (p' s) 0 ≤
          (2 / K) * (1 + τ₀) ^ α * |p' τ₀| +
            (2 / K) * ∫ s in τ₀..t, (1 + s) ^ α * ρ s := by
      intro t ht
      have hγ_int : IntervalIntegrable γ volume τ₀ t :=
        (hγ_cont.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr le_rfl))).intervalIntegrable_of_Icc ht
      have hG : ContinuousOn (fun u ↦ ∫ r in τ₀..u, γ r) (Icc τ₀ t) := by
        simpa only [uIcc_of_le ht] using
          intervalIntegral.continuousOn_primitive_interval' hγ_int left_mem_uIcc
      have hE0_cont : ContinuousOn (fun u ↦ Real.exp (-∫ r in τ₀..u, γ r)) (Icc τ₀ t) :=
        Real.continuous_exp.comp_continuousOn hG.neg
      have hρ_icc : IntegrableOn ρ (Icc τ₀ t) :=
        hρ_loc.integrableOn_compact_subset (fun _ hs ↦ hs.1) isCompact_Icc
      have hswap_int : ContinuousOn (fun u ↦
          ∫ s in τ₀..u, Real.exp (-∫ r in s..u, γ r) * ρ s) (Icc τ₀ t) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval'
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hρ_icc |>.continuousOn_mul
            (uIcc_of_le ht ▸ Real.continuous_exp.comp_continuousOn hG)) left_mem_uIcc
        rw [uIcc_of_le ht] at hprim
        refine (hE0_cont.mul hprim).congr fun u hu ↦ ?_
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hsIcc : s ∈ Icc τ₀ t := uIcc_subset_Icc (left_mem_Icc.mpr ht) hu hs
        have hsub : (∫ r in τ₀..s, γ r) - ∫ r in τ₀..u, γ r = -∫ r in s..u, γ r := by
          have h := intervalIntegral.integral_interval_sub_left
            (hγ_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht ▸ hu)))
            (hγ_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht ▸ hsIcc)))
          linarith
        rw [← mul_assoc, ← Real.exp_add]
        congr 1
        exact congrArg Real.exp (by linarith)
      have hω_cont : ContinuousOn (fun u ↦
          Real.exp (-∫ s in τ₀..u, γ s) * |p' τ₀| +
            ∫ s in τ₀..u, Real.exp (-∫ r in s..u, γ r) * ρ s) (Icc τ₀ t) :=
        (hE0_cont.mul_const |p' τ₀|).add hswap_int
      have hp'_pos_int : IntervalIntegrable (fun u ↦ max (p' u) 0) volume τ₀ t :=
        ((hp'_w11.continuousOn.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr hτ₀_nn))).sup continuousOn_const).intervalIntegrable_of_Icc ht
      have hle_ω : ∫ u in τ₀..t, max (p' u) 0 ≤
          ∫ u in τ₀..t, (Real.exp (-∫ s in τ₀..u, γ s) * |p' τ₀| +
            ∫ s in τ₀..u, Real.exp (-∫ r in s..u, γ r) * ρ s) := by
        refine intervalIntegral.integral_mono_on ht hp'_pos_int
          (hω_cont.intervalIntegrable_of_Icc ht) fun u hu ↦ ?_
        have h1 : 0 ≤ Real.exp (-∫ s in τ₀..u, γ s) * |p' τ₀| +
            ∫ s in τ₀..u, Real.exp (-∫ r in s..u, γ r) * ρ s := by
          have hnn1 : 0 ≤ Real.exp (-∫ s in τ₀..u, γ s) * |p' τ₀| :=
            mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
          have hnn2 : 0 ≤ ∫ s in τ₀..u, Real.exp (-∫ r in s..u, γ r) * ρ s :=
            intervalIntegral.integral_nonneg hu.1 fun s _ ↦
              mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _)
                (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
          linarith
        have h2 : p' u ≤ Real.exp (-∫ s in τ₀..u, γ s) * |p' τ₀| +
            ∫ s in τ₀..u, Real.exp (-∫ r in s..u, γ r) * ρ s := by
          have hc := hp'_comp u hu.1
          have h_le : Real.exp (-∫ s in τ₀..u, γ s) * p' τ₀ ≤
              Real.exp (-∫ s in τ₀..u, γ s) * |p' τ₀| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
          linarith
        exact max_le h2 h1
      have hadd_ω : ∫ u in τ₀..t, (Real.exp (-∫ s in τ₀..u, γ s) * |p' τ₀| +
            ∫ s in τ₀..u, Real.exp (-∫ r in s..u, γ r) * ρ s) =
          (∫ u in τ₀..t, Real.exp (-∫ s in τ₀..u, γ s)) * |p' τ₀| +
            ∫ u in τ₀..t, ∫ s in τ₀..u, Real.exp (-∫ r in s..u, γ r) * ρ s := by
        rw [intervalIntegral.integral_add
            ((hE0_cont.mul_const |p' τ₀|).intervalIntegrable_of_Icc ht)
            (hswap_int.intervalIntegrable_of_Icc ht), intervalIntegral.integral_mul_const]
      have hswap := ODE.intervalIntegral_exp_mul_swap ht hγ_int hρ_icc
      have hterm1 : (∫ u in τ₀..t, Real.exp (-∫ s in τ₀..u, γ s)) * |p' τ₀| ≤
          (2 / K) * (1 + τ₀) ^ α * |p' τ₀| :=
        mul_le_mul_of_nonneg_right ((hkernel τ₀ le_rfl).2.1 t ht) (abs_nonneg _)
      have hterm2 : ∫ s in τ₀..t, (∫ u in s..t, Real.exp (-∫ r in s..u, γ r)) * ρ s ≤
          (2 / K) * ∫ s in τ₀..t, (1 + s) ^ α * ρ s := by
        rw [← intervalIntegral.integral_const_mul]
        have hint_L : IntervalIntegrable (fun s ↦
            (∫ u in s..t, Real.exp (-∫ r in s..u, γ r)) * ρ s) volume τ₀ t := by
          have hker_cont : ContinuousOn (fun s ↦ ∫ u in s..t, Real.exp (-∫ r in s..u, γ r))
              (Icc τ₀ t) := by
            have heq : EqOn (fun s ↦ ∫ u in s..t, Real.exp (-∫ r in s..u, γ r))
                (fun s ↦ Real.exp (∫ r in τ₀..s, γ r) *
                  ∫ u in s..t, Real.exp (-∫ r in τ₀..u, γ r)) (Icc τ₀ t) := fun s hs ↦ by
              dsimp only
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun u hu ↦ ?_
              have huIcc : u ∈ Icc τ₀ t := uIcc_subset_Icc hs (right_mem_Icc.mpr ht) hu
              have hsub : (∫ r in τ₀..s, γ r) - ∫ r in τ₀..u, γ r = -∫ r in s..u, γ r := by
                have h := intervalIntegral.integral_interval_sub_left
                  (hγ_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht ▸ huIcc)))
                  (hγ_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht ▸ hs)))
                linarith
              rw [← Real.exp_add]
              exact congrArg Real.exp (by linarith)
            have hprim2 : ContinuousOn (fun s ↦ ∫ u in s..t, Real.exp (-∫ r in τ₀..u, γ r))
                (Icc τ₀ t) := by
              have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
                (uIcc_of_le ht ▸ hE0_cont.integrableOn_Icc)
              simpa only [uIcc_of_le ht] using h
            exact ((Real.continuous_exp.comp_continuousOn hG).mul hprim2).congr heq
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
            (hρ_icc.continuousOn_mul hker_cont isCompact_Icc)
        have hint_R : IntervalIntegrable (fun s ↦ ((2 / K) * (1 + s) ^ α) * ρ s) volume τ₀ t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
            (hρ_icc.continuousOn_mul (((continuousOn_one_add_rpow α hτ₀_nn).mono
              Icc_subset_Ici_self).const_mul (2 / K)) isCompact_Icc)
        refine (intervalIntegral.integral_mono_ae_restrict ht hint_L hint_R ?_).trans_eq
          (intervalIntegral.integral_congr fun _ _ ↦ by ring)
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hs_ρ : 0 ≤ ρ s := add_nonneg (sq_nonneg _)
          (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
        have hkb := (hkernel s hs.1).2.1 t hs.2
        exact mul_le_mul_of_nonneg_right hkb hs_ρ
      linarith
    have hρ_bound_t : ∀ t ≥ τ₀,
        p t ≤ p τ₀ + (2 / K) * (1 + τ₀) ^ α * |p' τ₀| +
          (2 / K) * (∫ s in τ₀..t, (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2) +
          (2 / K) * (∫ s in τ₀..t, (1 + s) ^ α * (‖g s‖ * Real.sqrt (2 * p s))) := by
      intro t ht
      have hp_ftc := hp_w11.integral_eq_sub hτ₀_nn (hτ₀_nn.trans ht)
      have hp_le_max : p t - p τ₀ ≤ ∫ s in τ₀..t, max (p' s) 0 := by
        rw [← hp_ftc]
        have hp'c : ContinuousOn p' (Icc τ₀ t) := hp'_w11.continuousOn.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ₀_nn))
        exact intervalIntegral.integral_mono_on ht (hp'c.intervalIntegrable_of_Icc ht)
          ((hp'c.sup continuousOn_const).intervalIntegrable_of_Icc ht) fun _ _ ↦ le_max_left _ _
      have hint_ρ : ∫ s in τ₀..t, (1 + s) ^ α * ρ s =
          (∫ s in τ₀..t, (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2) +
            ∫ s in τ₀..t, (1 + s) ^ α * (‖g s‖ * Real.sqrt (2 * p s)) := by
        have hc1 : IntervalIntegrable (fun s ↦ (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2) volume τ₀ t :=
          (((continuousOn_one_add_rpow α hτ₀_nn).mono Icc_subset_Ici_self).mul
            (((hsol.energySolutionClass.2.1.continuousOn.mono (Icc_subset_Ici_self.trans
              (Ici_subset_Ici.mpr hτ₀_nn))).norm.pow 2))).intervalIntegrable_of_Icc ht
        have hc2 : IntervalIntegrable (fun s ↦ (1 + s) ^ α * (‖g s‖ * Real.sqrt (2 * p s)))
            volume τ₀ t := by
          have hc_fac : ContinuousOn (fun s ↦ (1 + s) ^ α * Real.sqrt (2 * p s)) (Icc τ₀ t) :=
            ((continuousOn_one_add_rpow α hτ₀_nn).mono Icc_subset_Ici_self).mul
              (Real.continuous_sqrt.comp_continuousOn
                ((continuousOn_const (c := (2 : ℝ))).mul
                  (hp_w11.continuousOn.mono (Icc_subset_Ici_self.trans
                    (Ici_subset_Ici.mpr hτ₀_nn)))))
          exact (intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn ht hc_fac
            (integrableOn_Ici_of_rpow_alpha_norm_smul hγ.alpha_nonneg hg).2.norm).congr
            fun _ _ ↦ by ring
        have hcongr : ∫ s in τ₀..t, (1 + s) ^ α * ρ s =
            ∫ s in τ₀..t, ((1 + s) ^ α * ‖solVelH ι u s‖ ^ 2 +
              (1 + s) ^ α * (‖g s‖ * Real.sqrt (2 * p s))) :=
          intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ρ]; ring
        rw [hcongr, intervalIntegral.integral_add hc1 hc2]
      have hk := hk_bound t ht
      rw [hint_ρ, mul_add] at hk
      linarith
    let c0 : ℝ := p τ₀ + (2 / K) * (1 + τ₀) ^ α * |p' τ₀| +
      (2 / K) * ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2
    let c1 : ℝ := c0 + (2 / K) * ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖g s‖
    have hc1_nn : 0 ≤ c1 := by
      have hp_nn : 0 ≤ p τ₀ := mul_nonneg (by positivity) (sq_nonneg _)
      have hK_nn : 0 ≤ 2 / K := by have := hγ.K_pos; positivity
      have hr1 : 0 ≤ ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Ici fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (sq_nonneg _)
      have hr2 : 0 ≤ ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖g s‖ :=
        setIntegral_nonneg measurableSet_Ici fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _)
      have hpow_nn : 0 ≤ (1 + τ₀) ^ α := Real.rpow_nonneg (by linarith) _
      have hc0_nn : 0 ≤ c0 :=
        add_nonneg (add_nonneg hp_nn (mul_nonneg (mul_nonneg hK_nn hpow_nn) (abs_nonneg _)))
          (mul_nonneg hK_nn hr1)
      exact add_nonneg hc0_nn (mul_nonneg hK_nn hr2)
    let IGα : ℝ := ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖g s‖
    let Mp : ℝ := c1 * Real.exp ((4 / K) * IGα)
    have hMp_ge : ∀ t ≥ τ₀, p t ≤ Mp := by
      intro t ht
      rcases ht.eq_or_lt with rfl | ht_gt
      · have hp_le_c1 : p τ₀ ≤ c1 := by
          have hK_nn : 0 ≤ 2 / K := by have := hγ.K_pos; positivity
          have hr1 : 0 ≤ ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2 :=
            setIntegral_nonneg measurableSet_Ici fun s hs ↦
              mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (sq_nonneg _)
          have hr2 : 0 ≤ ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖g s‖ :=
            setIntegral_nonneg measurableSet_Ici fun s hs ↦
              mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _)
          have hpow_nn : 0 ≤ (1 + τ₀) ^ α := Real.rpow_nonneg (by linarith) _
          have hrem1 : 0 ≤ (2 / K) * (1 + τ₀) ^ α * |p' τ₀| :=
            mul_nonneg (mul_nonneg hK_nn hpow_nn) (abs_nonneg _)
          have hrem2 : 0 ≤ (2 / K) * ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2 :=
            mul_nonneg hK_nn hr1
          have hrem3 : 0 ≤ (2 / K) * ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖g s‖ :=
            mul_nonneg hK_nn hr2
          dsimp only [c1, c0]
          linarith
        have hexp_ge : 1 ≤ Real.exp ((4 / K) * IGα) := by
          have hK_nn : 0 ≤ 4 / K := by have := hγ.K_pos; positivity
          have hIG_nn : 0 ≤ IGα := setIntegral_nonneg measurableSet_Ici fun s hs ↦
            mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _)
          exact Real.one_le_exp (mul_nonneg hK_nn hIG_nn)
        exact hp_le_c1.trans (le_mul_of_one_le_right hc1_nn hexp_ge)
      · let T : ℝ := t + 1
        have hτ₀T : τ₀ < T := by linarith
        have hgron_ineq : ∀ s ∈ Icc τ₀ T,
            p s ≤ c1 + ∫ r in Ioo τ₀ s, ((4 / K) * ((1 + r) ^ α * ‖g r‖)) * p r := by
          intro s hs
          have hρ_s := hρ_bound_t s hs.1
          have h_diss_le : ∫ r in τ₀..s, (1 + r) ^ α * ‖solVelH ι u r‖ ^ 2 ≤
              ∫ r in Ici (0 : ℝ), (1 + r) ^ α * ‖solVelH ι u r‖ ^ 2 := by
            rw [intervalIntegral.integral_of_le hs.1]
            exact setIntegral_mono_set hdiss
              ((ae_restrict_mem measurableSet_Ici).mono fun r hr ↦
                mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hr]) _) (sq_nonneg _))
              (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
                (Ici_subset_Ici.mpr hτ₀_nn))).eventuallySubset
          have hsqrt_le : ∀ r, Real.sqrt (2 * p r) ≤ 1 + 2 * p r := fun r ↦ by
            have hp_nn : 0 ≤ p r := mul_nonneg (by positivity) (sq_nonneg _)
            have hsq : 2 * p r ≤ (1 + 2 * p r) ^ 2 := by nlinarith [sq_nonneg (2 * p r)]
            simpa only [Real.sqrt_sq (by linarith : 0 ≤ 1 + 2 * p r)] using Real.sqrt_le_sqrt hsq
          have hint_a : IntervalIntegrable (fun r ↦ (1 + r) ^ α * ‖g r‖) volume τ₀ s :=
            intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn hs.1
              ((continuousOn_one_add_rpow α hτ₀_nn).mono Icc_subset_Ici_self)
              (integrableOn_Ici_of_rpow_alpha_norm_smul hγ.alpha_nonneg hg).2.norm
          have hint_b : IntervalIntegrable (fun r ↦ 2 * ((1 + r) ^ α * ‖g r‖) * p r) volume τ₀ s :=
            (intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn hs.1
              ((continuousOn_const (c := (2 : ℝ))).mul (hp_w11.continuousOn.mono
                (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ₀_nn))))
              hg_norm_w).congr fun _ _ ↦ by dsimp only [Pi.mul_apply]; ring
          have h_g_le : ∫ r in τ₀..s, (1 + r) ^ α * (‖g r‖ * Real.sqrt (2 * p r)) ≤
              (∫ r in Ici (0 : ℝ), (1 + r) ^ α * ‖g r‖) +
                ∫ r in Ioo τ₀ s, 2 * ((1 + r) ^ α * ‖g r‖) * p r := by
            have hintL : IntervalIntegrable (fun r ↦ (1 + r) ^ α * (‖g r‖ * Real.sqrt (2 * p r)))
                volume τ₀ s :=
              (intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn hs.1
                (((continuousOn_one_add_rpow α hτ₀_nn).mono Icc_subset_Ici_self).mul
                  (Real.continuous_sqrt.comp_continuousOn
                    ((continuousOn_const (c := (2 : ℝ))).mul
                      (hp_w11.continuousOn.mono (Icc_subset_Ici_self.trans
                        (Ici_subset_Ici.mpr hτ₀_nn))))))
                (integrableOn_Ici_of_rpow_alpha_norm_smul hγ.alpha_nonneg hg).2.norm).congr
                fun _ _ ↦ by dsimp only [Pi.mul_apply, Function.comp_apply]; ring
            have h1 : ∫ r in τ₀..s, (1 + r) ^ α * (‖g r‖ * Real.sqrt (2 * p r)) ≤
                ∫ r in τ₀..s, ((1 + r) ^ α * ‖g r‖ + 2 * ((1 + r) ^ α * ‖g r‖) * p r) := by
              refine intervalIntegral.integral_mono_on hs.1 hintL (hint_a.add hint_b) fun r hr ↦ ?_
              have h1r : 0 ≤ (1 + r) ^ α := Real.rpow_nonneg (by linarith [hτ₀_nn, hr.1]) _
              have hmul := mul_le_mul_of_nonneg_left (hsqrt_le r)
                (mul_nonneg h1r (norm_nonneg (g r)))
              linarith
            rw [intervalIntegral.integral_add hint_a hint_b] at h1
            have h2 : ∫ r in τ₀..s, (1 + r) ^ α * ‖g r‖ ≤
                ∫ r in Ici (0 : ℝ), (1 + r) ^ α * ‖g r‖ := by
              rw [intervalIntegral.integral_of_le hs.1]
              exact setIntegral_mono_set hg_norm_w
                ((ae_restrict_mem measurableSet_Ici).mono fun r hr ↦
                  mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hr]) _) (norm_nonneg _))
                (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
                  (Ici_subset_Ici.mpr hτ₀_nn))).eventuallySubset
            have h3 : ∫ r in τ₀..s, 2 * ((1 + r) ^ α * ‖g r‖) * p r =
                ∫ r in Ioo τ₀ s, 2 * ((1 + r) ^ α * ‖g r‖) * p r := by
              rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
            linarith
          have h4_eq : ∫ r in Ioo τ₀ s, ((4 / K) * ((1 + r) ^ α * ‖g r‖)) * p r =
              (2 / K) * ∫ r in Ioo τ₀ s, 2 * ((1 + r) ^ α * ‖g r‖) * p r := by
            rw [← MeasureTheory.integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
          have hK_nn : 0 ≤ 2 / K := by have := hγ.K_pos; positivity
          have hstep_diss := mul_le_mul_of_nonneg_left h_diss_le hK_nn
          have hstep_g := mul_le_mul_of_nonneg_left h_g_le hK_nn
          rw [mul_add] at hstep_g
          dsimp only [c1, c0]
          linarith
        have hp_cont : ContinuousOn p (Icc τ₀ T) :=
          hp_w11.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ₀_nn))
        obtain ⟨MT, hMT⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
        have hgron := ae_le_mul_exp_of_ae_le_add_setIntegral (y := p) hc1_nn
          (Eventually.of_forall fun r ↦ mul_nonneg (by positivity) (sq_nonneg _))
          ⟨max MT 0, by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            have hp_nn : 0 ≤ p r := mul_nonneg (by positivity) (sq_nonneg _)
            have hle := hMT r (Ioo_subset_Icc_self hr)
            rw [Real.norm_of_nonneg hp_nn] at hle
            exact hle.trans (le_max_left MT 0)⟩
          ((hg_norm_w.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr hτ₀_nn)))).const_mul (4 / K))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              exact hgron_ineq s (Ioo_subset_Icc_self hs))
        have hae_sub : ∀ᵐ r ∂volume.restrict (Ioo τ₀ T), 0 ≤ Mp - p r := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hgron] with r hr hrle
          have hexp_le : ∫ s in Ioo τ₀ r, max ((4 / K) * ((1 + s) ^ α * ‖g s‖)) 0 ≤
              (4 / K) * IGα := by
            have hK_nn : 0 ≤ 4 / K := by have := hγ.K_pos; positivity
            have hpos_eq : ∫ s in Ioo τ₀ r, max ((4 / K) * ((1 + s) ^ α * ‖g s‖)) 0 =
                ∫ s in Ioo τ₀ r, (4 / K) * ((1 + s) ^ α * ‖g s‖) := by
              refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ max_eq_left ?_
              exact mul_nonneg hK_nn (mul_nonneg
                (Real.rpow_nonneg (by linarith [hτ₀_nn, hs.1.le]) _) (norm_nonneg _))
            rw [hpos_eq, MeasureTheory.integral_const_mul]
            refine mul_le_mul_of_nonneg_left ?_ hK_nn
            exact setIntegral_mono_set hg_norm_w
              ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦
                mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hs]) _) (norm_nonneg _))
              ((Ioo_subset_Ioo_right hr.2.le).trans (Ioo_subset_Icc_self.trans
                (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ₀_nn)))).eventuallySubset
          have hle_M : p r ≤ Mp :=
            hrle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hc1_nn)
          linarith
        have hcont_sub : ContinuousOn (fun s ↦ Mp - p s) (Icc τ₀ T) :=
          continuousOn_const.sub hp_cont
        have hnn : 0 ≤ Mp - p t :=
          nonneg_of_ae_nonneg_continuousOn (t := t) hτ₀T ⟨ht, by dsimp [T]; linarith⟩
            hcont_sub hae_sub
        linarith
    have hint_pos : IntegrableOn (fun t ↦ max (p' t) 0) (Ioi τ₀) := by
      let B_p : ℝ := c0 + (2 / K) * Real.sqrt (2 * max Mp 0) * IGα
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B_p τ₀
        (fun N : ℕ ↦ ?_) tendsto_natCast_atTop_atTop ?_
      · have hc : ContinuousOn (fun t ↦ max (p' t) 0) (Icc τ₀ (max τ₀ N)) :=
          (hp'_w11.continuousOn.mono (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr hτ₀_nn))).sup continuousOn_const
        exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set
          (Ioc_subset_Ioc_right (le_max_right _ _))
      · filter_upwards [eventually_ge_atTop (Nat.ceil τ₀)] with N hN
        have hτN : τ₀ ≤ (N : ℝ) := (Nat.le_ceil τ₀).trans (by exact_mod_cast hN)
        have hnorm_eq : ∫ t in τ₀..(N : ℝ), ‖max (p' t) 0‖ = ∫ t in τ₀..(N : ℝ), max (p' t) 0 := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          exact Real.norm_of_nonneg (le_max_right _ _)
        rw [hnorm_eq]
        have hk := hk_bound N hτN
        have h_diss_le : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2 ≤
            ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2 := by
          rw [intervalIntegral.integral_of_le hτN]
          exact setIntegral_mono_set hdiss
            ((ae_restrict_mem measurableSet_Ici).mono fun r hr ↦
              mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hr]) _) (sq_nonneg _))
            (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
              (Ici_subset_Ici.mpr hτ₀_nn))).eventuallySubset
        have hint_ρ : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ρ s =
            (∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2) +
              ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * (‖g s‖ * Real.sqrt (2 * p s)) := by
          have hc1 : IntervalIntegrable (fun s ↦ (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2) volume τ₀ N :=
            (((continuousOn_one_add_rpow α hτ₀_nn).mono Icc_subset_Ici_self).mul
              (((hsol.energySolutionClass.2.1.continuousOn.mono (Icc_subset_Ici_self.trans
                (Ici_subset_Ici.mpr hτ₀_nn))).norm.pow 2))).intervalIntegrable_of_Icc hτN
          have hc2 : IntervalIntegrable (fun s ↦ (1 + s) ^ α * (‖g s‖ * Real.sqrt (2 * p s)))
              volume τ₀ N := by
            have hc_fac : ContinuousOn (fun s ↦ (1 + s) ^ α * Real.sqrt (2 * p s)) (Icc τ₀ N) :=
              ((continuousOn_one_add_rpow α hτ₀_nn).mono Icc_subset_Ici_self).mul
                (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul
                  (hp_w11.continuousOn.mono (Icc_subset_Ici_self.trans
                    (Ici_subset_Ici.mpr hτ₀_nn)))))
            exact (intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn hτN hc_fac
              (integrableOn_Ici_of_rpow_alpha_norm_smul hγ.alpha_nonneg hg).2.norm).congr
              fun _ _ ↦ by ring
          have hcongr : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ρ s =
              ∫ s in τ₀..(N : ℝ), ((1 + s) ^ α * ‖solVelH ι u s‖ ^ 2 +
                (1 + s) ^ α * (‖g s‖ * Real.sqrt (2 * p s))) :=
            intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ρ]; ring
          rw [hcongr, intervalIntegral.integral_add hc1 hc2]
        have h_g_le : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * (‖g s‖ * Real.sqrt (2 * p s)) ≤
            Real.sqrt (2 * max Mp 0) * IGα := by
          have hintL : IntervalIntegrable (fun s ↦ (1 + s) ^ α * (‖g s‖ * Real.sqrt (2 * p s)))
              volume τ₀ N := by
            have hc_fac : ContinuousOn (fun s ↦ (1 + s) ^ α * Real.sqrt (2 * p s)) (Icc τ₀ N) :=
              ((continuousOn_one_add_rpow α hτ₀_nn).mono Icc_subset_Ici_self).mul
                (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul
                  (hp_w11.continuousOn.mono (Icc_subset_Ici_self.trans
                    (Ici_subset_Ici.mpr hτ₀_nn)))))
            exact (intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn hτN hc_fac
              (integrableOn_Ici_of_rpow_alpha_norm_smul hγ.alpha_nonneg hg).2.norm).congr
              fun _ _ ↦ by ring
          have hintR : IntervalIntegrable (fun s ↦ Real.sqrt (2 * max Mp 0) *
              ((1 + s) ^ α * ‖g s‖)) volume τ₀ N :=
            intervalIntegrable_continuousOn_mul_integrableOn hτ₀_nn hτN
              (continuousOn_const (c := Real.sqrt (2 * max Mp 0))) hg_norm_w
          have h1 : ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * (‖g s‖ * Real.sqrt (2 * p s)) ≤
              ∫ s in τ₀..(N : ℝ), Real.sqrt (2 * max Mp 0) * ((1 + s) ^ α * ‖g s‖) := by
            refine intervalIntegral.integral_mono_on hτN hintL hintR fun s hs ↦ ?_
            have hsqrt : Real.sqrt (2 * p s) ≤ Real.sqrt (2 * max Mp 0) :=
              Real.sqrt_le_sqrt (by linarith [hMp_ge s hs.1, le_max_left Mp 0])
            calc (1 + s) ^ α * (‖g s‖ * Real.sqrt (2 * p s))
                = Real.sqrt (2 * p s) * ((1 + s) ^ α * ‖g s‖) := by ring
              _ ≤ Real.sqrt (2 * max Mp 0) * ((1 + s) ^ α * ‖g s‖) :=
                  mul_le_mul_of_nonneg_right hsqrt
                    (mul_nonneg (Real.rpow_nonneg (by linarith [hτ₀_nn, hs.1]) _) (norm_nonneg _))
          refine h1.trans ?_
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hτN]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          exact setIntegral_mono_set hg_norm_w
            ((ae_restrict_mem measurableSet_Ici).mono fun r hr ↦
              mul_nonneg (Real.rpow_nonneg (by linarith [mem_Ici.mp hr]) _) (norm_nonneg _))
            (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans
              (Ici_subset_Ici.mpr hτ₀_nn))).eventuallySubset
        have hK_nn : 0 ≤ 2 / K := by have := hγ.K_pos; positivity
        rw [hint_ρ, mul_add] at hk
        have hstep1 : (2 / K) * ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2 ≤
            (2 / K) * ∫ s in Ici (0 : ℝ), (1 + s) ^ α * ‖solVelH ι u s‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h_diss_le hK_nn
        have hstep2 : (2 / K) * ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * (‖g s‖ * Real.sqrt (2 * p s)) ≤
            (2 / K) * Real.sqrt (2 * max Mp 0) * IGα := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h_g_le hK_nn
        have hp0_nn : 0 ≤ p τ₀ := mul_nonneg (by positivity) (sq_nonneg _)
        dsimp only [B_p, c0]
        linarith
    exact ⟨⟨Mp, hMp_ge⟩, hint_pos⟩
  obtain ⟨u_bar, hu_bar⟩ := hne
  obtain ⟨⟨Mp, hMp⟩, _⟩ := hp_bound_of u_bar hu_bar
  have hH_bdd : ∃ MH : ℝ, ∀ t ≥ 0, ‖ι (u t)‖ ≤ MH := by
    have hcont0 : ContinuousOn (fun t ↦ ‖ι (u t)‖) (Icc 0 τ₀) :=
      ((ι.continuous.comp_continuousOn hsol.energySolutionClass.1.continuousOn).norm).mono
        Icc_subset_Ici_self
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont0
    let Mtail : ℝ := Real.sqrt (2 * max Mp 0) + ‖ι u_bar‖
    refine ⟨max M0 Mtail, fun t ht ↦ ?_⟩
    rcases le_or_gt t τ₀ with hle | hgt
    · have hb := hM0 t ⟨ht, hle⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_left _ _)
    · have hp_le : (1 / 2 : ℝ) * ‖ι (u t - u_bar)‖ ^ 2 ≤ Mp := hMp t hgt.le
      have hsq : ‖ι (u t - u_bar)‖ ^ 2 ≤ 2 * max Mp 0 := by linarith [le_max_left Mp 0]
      have hsub : ‖ι (u t - u_bar)‖ ≤ Real.sqrt (2 * max Mp 0) := by
        simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
      have htri : ‖ι (u t)‖ ≤ ‖ι (u t - u_bar)‖ + ‖ι u_bar‖ := by
        calc ‖ι (u t)‖ = ‖ι (u t - u_bar) + ι u_bar‖ := by rw [map_sub, sub_add_cancel]
          _ ≤ ‖ι (u t - u_bar)‖ + ‖ι u_bar‖ := norm_add_le _ _
      have hle_tail : ‖ι (u t - u_bar)‖ + ‖ι u_bar‖ ≤ Mtail := by
        dsimp only [Mtail]; gcongr
      exact (htri.trans hle_tail).trans (le_max_right _ _)
  refine ⟨hH_bdd, fun z hz ↦ ?_⟩
  obtain ⟨_, hp'_pos_int⟩ := hp_bound_of z hz
  have hp_w11 := hsol.energySolutionClass.isLocallyW11On_half_norm_sub_sq z
  have hlim_p : ∃ l : ℝ, Tendsto (fun t ↦ (1 / 2 : ℝ) * ‖ι (u t - z)‖ ^ 2) atTop (𝓝 l) := by
    refine ODE.exists_tendsto_of_ae_deriv_le_integrableOn (t₀ := τ₀)
      (fun a b ha hab ↦ hp_w11.absolutelyContinuousOnInterval (hτ₀_nn.trans ha) hab)
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact mul_nonneg (by positivity) (sq_nonneg _)⟩
      (hp'_pos_int.congr_set_ae Ioi_ae_eq_Ici.symm) ?_
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hτ₀_nn) hp_w11.ae_deriv_eq]
      with t hdt
    rw [hdt]
    exact le_max_left _ _
  obtain ⟨l, hl⟩ := hlim_p
  refine ⟨Real.sqrt (2 * l), ?_⟩
  have hl2 : Tendsto (fun t ↦ ‖ι (u t - z)‖ ^ 2) atTop (𝓝 (2 * l)) := by
    have hmul := hl.const_mul (2 : ℝ)
    simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using hmul
  have hsqrt := hl2.sqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)

/-- Global `V`-boundedness and `H`-norm equilibrium limit convergence under weighted dissipation,
source integrability, and potential energy convergence. -/
theorem bddAbove_norm_embed_of_dissipation
    {ι : V →L[ℝ] H} {γ γ' : ℝ → ℝ} {K t0 α : ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty)
    (hg : IntegrableOn (fun t ↦ (1 + t) ^ α • g t) (Ici 0))
    (hdiss : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖solVelH ι u t‖ ^ 2) (Ici 0))
    (hΦ : Tendsto (fun t ↦ potential A F (u t)) atTop (𝓝 (minEnergy (potential A F))))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    (∃ MV : ℝ, ∀ t ≥ 0, ‖u t‖ ≤ MV) ∧
      ∀ z ∈ argMinSet (potential A F),
        ∃ l : ℝ, Tendsto (fun t ↦ ‖ι (u t - z)‖) atTop (𝓝 l) := by
  have := hsol.energySolutionClass.completeSpace_V
  have := hsol.energySolutionClass.completeSpace_H
  obtain ⟨⟨MH, hMH⟩, hdist⟩ :=
    exists_tendsto_norm_embed_sub_of_mem_argMinSet hγ hA hF hne hg hdiss hsol
  obtain ⟨T_Φ, hT_Φ⟩ := eventually_atTop.mp (hΦ.eventually (gt_mem_nhds
    (lt_add_one (minEnergy (potential A F)))))
  have hΦ_cont : ContinuousOn (fun t ↦ potential A F (u t)) (Icc 0 (max T_Φ 0)) :=
    ((potential_contDiff A hF.contDiff).continuous.comp_continuousOn
      hsol.energySolutionClass.1.continuousOn).mono Icc_subset_Ici_self
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_cont
  let Mφ : ℝ := max (max M0 (minEnergy (potential A F) + 1)) 0
  have hΦ_bdd : ∀ t ≥ 0, potential A F (u t) ≤ Mφ := fun t ht ↦ by
    rcases le_or_gt t (max T_Φ 0) with hle | hgt
    · exact ((Real.le_norm_self _).trans (hM0 t ⟨ht, hle⟩)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hT_Φ t ((le_max_left T_Φ 0).trans hgt.le)).le.trans
        ((le_max_right _ _).trans (le_max_left _ _))
  exact ⟨bddAbove_norm_of_bddAbove_potential hA hF hne hΦ_bdd hMH, hdist⟩

end WeakConvergence

section WeakConvergenceHilbert

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak convergence in `V` from weighted dissipation and potential energy convergence: let `u`
satisfy `IsDampedHyperbolicSol` with `argMinSet (potential A F)` nonempty and `ι : V →L[ℝ] H`
injective. Assume `(1 + t)^α • g ∈ L¹([0, ∞); H)`, `(1 + t)^α ‖solVelH ι u‖^2 ∈ L¹([0, ∞))`,
and `potential A F (u t) → minEnergy (potential A F)` as `t → ∞`. Then there exists
`u_inf ∈ argMinSet (potential A F)` such that `u(t)` converges weakly in `V` to `u_inf`. -/
theorem weak_tendsto_of_dissipation
    {ι : V →L[ℝ] H} (hι : Function.Injective ι) {γ γ' : ℝ → ℝ} {K t0 α : ℝ}
    {A : V →L[ℝ] StrongDual ℝ V} {f : V → StrongDual ℝ V} {F : V → ℝ}
    {g : ℝ → H} {u u' : ℝ → V} {u'' : ℝ → H}
    (hγ : IsDamping γ γ' K t0 α) (hA : IsSemiCoercive ι A) (hF : IsConvexPotential f F)
    (hne : (argMinSet (potential A F)).Nonempty)
    (hg : IntegrableOn (fun t ↦ (1 + t) ^ α • g t) (Ici 0))
    (hdiss : IntegrableOn (fun t ↦ (1 + t) ^ α * ‖solVelH ι u t‖ ^ 2) (Ici 0))
    (hΦ : Tendsto (fun t ↦ potential A F (u t)) atTop (𝓝 (minEnergy (potential A F))))
    (hsol : IsDampedHyperbolicSol ι γ A f g u u' u'') :
    ∃ u_inf ∈ argMinSet (potential A F),
      Tendsto (fun t ↦ toWeakSpace ℝ V (u t)) atTop (𝓝 (toWeakSpace ℝ V u_inf)) := by
  have := hsol.energySolutionClass.completeSpace_V
  have := hsol.energySolutionClass.completeSpace_H
  obtain ⟨⟨MV, hMV⟩, hdist⟩ :=
    bddAbove_norm_embed_of_dissipation hγ hA hF hne hg hdiss hΦ hsol
  let S_H : Set H := ι '' argMinSet (potential A F)
  have hS_ne : S_H.Nonempty := hne.image ι
  have hcluster : ∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∀ y : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (ι (u (s k)))) atTop (𝓝 (toWeakSpace ℝ H y)) → y ∈ S_H := by
    intro s hs y hy
    obtain ⟨T0, hT0⟩ := eventually_atTop.mp (hs.eventually (eventually_ge_atTop (0 : ℝ)))
    let φ : ℕ → ℕ := fun k ↦ k + T0
    have hφ_top : Tendsto (s ∘ φ) atTop atTop := hs.comp (tendsto_add_atTop_nat T0)
    have hbdd_s : Bornology.IsBounded (Set.range (u ∘ s ∘ φ)) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨MV, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact hMV (s (k + T0)) (hT0 (k + T0) (Nat.le_add_left _ _))
    have hlim_φ : Tendsto (fun k ↦ toWeakSpace ℝ H (ι ((u ∘ s ∘ φ) k))) atTop
        (𝓝 (toWeakSpace ℝ H y)) := hy.comp (tendsto_add_atTop_nat T0)
    obtain ⟨z, hιz, ψ, hψ, hlim_V⟩ :=
      ι.exists_mem_tendsto_toWeakSpace_subseq_of_bounded hbdd_s hlim_φ
    have hz_min : z ∈ argMinSet (potential A F) :=
      bddBelow_potential_of_argMinSet hA hF hne (hφ_top.comp hψ.tendsto_atTop) hlim_V hΦ
    exact ⟨z, hz_min, hιz⟩
  have hnorm_S : ∀ y ∈ S_H, ∃ l : ℝ, Tendsto (fun t ↦ ‖ι (u t) - y‖) atTop (𝓝 l) := by
    rintro y ⟨z, hz, rfl⟩
    simpa only [← ι.map_sub] using hdist z hz
  obtain ⟨y_inf, hy_inf, hlim_H⟩ :=
    ODE.exists_mem_tendsto_toWeakSpace_of_opial hS_ne hcluster hnorm_S
  obtain ⟨u_inf, hu_inf_min, rfl⟩ := hy_inf
  obtain ⟨z, hιz, hlim_V⟩ := ι.tendsto_toWeakSpace_of_injective_of_bounded hι
    ⟨MV, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hMV t ht⟩ hlim_H
  have hzu : z = u_inf := hι hιz
  exact ⟨u_inf, hu_inf_min, hzu ▸ hlim_V⟩

end WeakConvergenceHilbert

end Papers.arxiv_1608_08760

end

