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
public import Papers.arxiv_1608_08760.EnergyDecay
public import Papers.arxiv_1608_08760.WeakConvergence

import PaperLib.Analysis.ODE.ContinuousOpial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Damped Variation and Tail-Integral Estimates (`arXiv:1608.08760v2`, §3)

Reusable analytic estimates for damped variation-of-parameters bounds, weighted tail integrals,
energy-to-potential convergence, and weak-strong embedding compatibility used in the proofs of
Theorems 1.1–1.4 of Balti and May (`arXiv:1608.08760v2`).

## Main declarations

- `ae_restrict_Ioi_of_uIoc`, `continuousOn_one_add_rpow`,
  `intervalIntegrable_continuousOn_mul_integrableOn`, `complete_square_neg_add_le`:
  interval-measure restrictions, polynomial weight continuity, and quadratic completion bounds.
- `integrableOn_Ici_of_rpow_alpha_norm_smul`, `integrableOn_rpow_mul_sq_of_le`:
  weighted `L¹` and `L²` comparison estimates on `[0, ∞)`.
- `tendsto_potential_of_tendsto_rpow_energyFn`, `strong_embed_eq_of_weak_tendsto`:
  extraction of `Φ(u(t)) → Φ^*` from energy decay and identification of strong `H`-limits with
  weak `V`-limits across the Gelfand embedding.
- `tail_integral_w11`, `continuousOn_damped_variation`,
  `integrableOn_damped_variation_of_rpow_bound`:
  `W^{1,1}_{loc}` regularity of tail integrals and `L¹`-integrability of damped kernel variations.

## Source correspondence

- `main.tex` (Section 3, lines 623–825):
  - Tail integral regularity and damped variation kernel estimates (`\label{S}`, `\label{es}`,
    `\label{W}`): `tail_integral_w11`, `continuousOn_damped_variation`,
    `integrableOn_damped_variation_of_rpow_bound`.
  - Potential convergence and weak-strong limit compatibility:
    `tendsto_potential_of_tendsto_rpow_energyFn`, `strong_embed_eq_of_weak_tendsto`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped InnerProductSpace

namespace Papers.arxiv_1608_08760

section DampedVariationEstimates

/-- Restricts an a.e. property on `(0, ∞)` to `uIoc a b` whenever `0 ≤ a ≤ b`. -/
lemma ae_restrict_Ioi_of_uIoc {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), P t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ᵐ t, t ∈ uIoc a b → P t := by
  rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
  exact ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ lt_of_le_of_lt ha ht.1) h

/-- Continuity of `t ↦ (1 + t) ^ r` on `[a, ∞)` for `a ≥ 0`. -/
lemma continuousOn_one_add_rpow (r : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun t : ℝ ↦ (1 + t) ^ r) (Ici a) :=
  ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn fun t ht ↦
    Or.inl (by dsimp; linarith [ha, mem_Ici.mp ht])

/-- Product of a continuous function on `[a, b]` and an integrable function on `[0, ∞)` is
interval integrable on `[a, b]` when `0 ≤ a ≤ b`. -/
lemma intervalIntegrable_continuousOn_mul_integrableOn {f g : ℝ → ℝ} {a b : ℝ}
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

/-- Completing the square upper bound `-a x² + b x ≤ b² / (4 a)` for `a > 0`. -/
lemma complete_square_neg_add_le {a b x : ℝ} (ha : 0 < a) :
    -a * x ^ 2 + b * x ≤ b ^ 2 / (4 * a) := by
  have hsq : 0 ≤ (Real.sqrt a * x - b / (2 * Real.sqrt a)) ^ 2 := sq_nonneg _
  have hne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hid : (Real.sqrt a * x - b / (2 * Real.sqrt a)) ^ 2 =
      a * x ^ 2 - b * x + b ^ 2 / (4 * a) := by
    field_simp [hne, ha.ne']
    rw [Real.sq_sqrt ha.le]
    ring
  linarith

/-- Extracts scalar `(1 + t)^α ‖g t‖ ∈ L¹([0, ∞))` and unweighted `g ∈ L¹([0, ∞); E)` from
`(1 + t)^α • g ∈ L¹([0, ∞); E)` for `α ≥ 0`. -/
lemma integrableOn_Ici_of_rpow_alpha_norm_smul {E : Type*} [NormedAddCommGroup E]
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

/-- Monotonicity of weighted `L²` integrability `(1 + t)^p ‖g t‖² ∈ L¹([0, ∞))` in the
exponent `p ≤ q`. -/
lemma integrableOn_rpow_mul_sq_of_le {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {p q : ℝ} (hpq : p ≤ q)
    (hg : IntegrableOn (fun t ↦ (1 + t) ^ q * ‖g t‖ ^ 2) (Ici 0)) :
    IntegrableOn (fun t ↦ (1 + t) ^ p * ‖g t‖ ^ 2) (Ici 0) := by
  have hmeas : AEStronglyMeasurable (fun t ↦ (1 + t) ^ p * ‖g t‖ ^ 2)
      (volume.restrict (Ici 0)) := by
    have hsm : AEStronglyMeasurable (fun t ↦ (1 + t) ^ (p - q) * ((1 + t) ^ q * ‖g t‖ ^ 2))
        (volume.restrict (Ici 0)) :=
      ((continuousOn_one_add_rpow (p - q) le_rfl).aestronglyMeasurable
        measurableSet_Ici).mul hg.aestronglyMeasurable
    refine hsm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have h1t : 0 < 1 + t := by linarith [mem_Ici.mp ht]
    rw [← mul_assoc, ← Real.rpow_add h1t, sub_add_cancel]
  refine Integrable.mono' hg hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have h1t : 1 ≤ 1 + t := by linarith [mem_Ici.mp ht]
  have hpow : (1 + t) ^ p ≤ (1 + t) ^ q := Real.rpow_le_rpow_of_exponent_le h1t hpq
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

/-- Extracts `Φ(u(t)) → Φ^*` from `(1 + t)^ν \mathcal{E}(t) → 0` for `ν ≥ 0`. -/
lemma tendsto_potential_of_tendsto_rpow_energyFn
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {F : V → ℝ}
    (hne : (argMinSet (potential A F)).Nonempty) {u : ℝ → V} {ν : ℝ} (hν : 0 ≤ ν)
    (hlim : Tendsto (fun t ↦ (1 + t) ^ ν * energyFn ι A F u t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ potential A F (u t)) atTop (𝓝 (minEnergy (potential A F))) := by
  have hE_lim : Tendsto (fun t ↦ energyFn ι A F u t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      exact energyFn_nonneg hne u t
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h1t : 1 ≤ (1 + t) ^ ν := Real.one_le_rpow (by linarith) hν
      exact le_mul_of_one_le_left (energyFn_nonneg hne u t) h1t
  have hsub_lim : Tendsto (fun t ↦ potential A F (u t) - minEnergy (potential A F))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE_lim ?_ ?_
    · filter_upwards with t
      exact sub_nonneg.mpr (energyStar_le_potential hne (u t))
    · filter_upwards with t
      rw [energyFn_apply]
      linarith [show 0 ≤ (1 / 2 : ℝ) * ‖solVelH ι u t‖ ^ 2 by positivity]
  simpa only [sub_add_cancel, zero_add] using hsub_lim.add_const (minEnergy (potential A F))

/-- Identifies a strong `H`-limit of `ι (u t)` with `ι u_inf` when `u t ⇀ u_inf` weakly
in `V`. -/
lemma strong_embed_eq_of_weak_tendsto
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {u : ℝ → V} {u_inf : V} {h_lim : H}
    (hw : Tendsto (fun t ↦ toWeakSpace ℝ V (u t)) atTop (𝓝 (toWeakSpace ℝ V u_inf)))
    (hs : Tendsto (fun t ↦ ι (u t)) atTop (𝓝 h_lim)) :
    h_lim = ι u_inf := by
  have hinner : ∀ y : H, ⟪y, h_lim⟫_ℝ = ⟪y, ι u_inf⟫_ℝ := fun y ↦ by
    have h1 : Tendsto (fun t ↦ ⟪y, ι (u t)⟫_ℝ) atTop (𝓝 ⟪y, h_lim⟫_ℝ) :=
      tendsto_const_nhds.inner hs
    have h2 : Tendsto (fun t ↦ (ι.gelfandDual y) (u t)) atTop (𝓝 ((ι.gelfandDual y) u_inf)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (ι.gelfandDual y)
    simp only [ι.gelfandDual_apply] at h2
    exact tendsto_nhds_unique h1 h2
  have hzero : ⟪h_lim - ι u_inf, h_lim - ι u_inf⟫_ℝ = 0 := by
    rw [inner_sub_right, hinner (h_lim - ι u_inf), sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hzero)

/-- Tail integral `G(t) = ∫_t^∞ ψ(s) ds` of an `L¹([0, ∞))` function belongs to
`W^{1,1}_{loc}([0, ∞); ℝ)` with weak derivative `-ψ`. -/
lemma tail_integral_w11 {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Ici 0)) :
    let G : ℝ → ℝ := fun t ↦ ∫ s in Ioi t, ψ s
    (∀ t ≥ 0, G t = (∫ s in Ioi (0 : ℝ), ψ s) - ∫ s in (0 : ℝ)..t, ψ s) ∧
      IsLocallyW11On G (fun t ↦ -ψ t) := by
  intro G
  have hIoi0 : IntegrableOn ψ (Ioi 0) := hψ.mono_set Ioi_subset_Ici_self
  have hG_eq : ∀ t ≥ 0, G t = (∫ s in Ioi (0 : ℝ), ψ s) - ∫ s in (0 : ℝ)..t, ψ s := by
    intro t ht
    have hunion : Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t := by
      ext s
      simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro hs
        rcases le_or_gt s t with h | h
        · exact Or.inl ⟨hs, h⟩
        · exact Or.inr h
      · rintro (⟨hs, _⟩ | hs)
        · exact hs
        · exact ht.trans_lt hs
    have hdisj : Disjoint (Ioc 0 t) (Ioi t) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hsplit : ∫ s in Ioi (0 : ℝ), ψ s = (∫ s in Ioc 0 t, ψ s) + ∫ s in Ioi t, ψ s := by
      conv_lhs => rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioi
        (hIoi0.mono_set Ioc_subset_Ioi_self) (hIoi0.mono_set (Ioi_subset_Ioi ht))
    rw [intervalIntegral.integral_of_le ht]
    dsimp only [G]
    linarith
  have hcont : ContinuousOn G (Ici 0) := by
    have hprim : ContinuousOn (fun t : ℝ ↦ (∫ s in Ioi (0 : ℝ), ψ s) - ∫ s in (0 : ℝ)..t, ψ s)
        (Ici 0) := by
      refine continuousOn_const.sub fun t ht ↦ ?_
      let T : ℝ := t + 1
      have hT : 0 < T := by dsimp [T]; linarith [mem_Ici.mp ht]
      have hint : IntervalIntegrable ψ volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
          (hψ.mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self))
      have hc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
      rw [uIcc_of_le hT.le] at hc
      have hnh : Ico 0 T ∈ 𝓝[Ici 0] t := by
        rw [show Ico (0 : ℝ) T = Ici 0 ∩ Iio T by ext s; simp [Ico, Ici, Iio]]
        exact inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds (by dsimp [T]; linarith)))
      exact ((hc.mono Ico_subset_Icc_self).continuousWithinAt
        ⟨mem_Ici.mp ht, by dsimp [T]; linarith⟩).mono_of_mem_nhdsWithin hnh
    exact hprim.congr fun t ht ↦ hG_eq t ht
  have hw11 : IsLocallyW11On G (fun t ↦ -ψ t) := by
    refine IsLocallyW11On.of_integral_eq_sub hcont (fun T _ ↦ ?_) (fun t ht ↦ ?_)
    · exact (hψ.mono_set (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).neg
    · rw [hG_eq t ht.le, hG_eq 0 le_rfl, intervalIntegral.integral_same, sub_zero,
        intervalIntegral.integral_neg]
      ring
  exact ⟨hG_eq, hw11⟩

/-- Continuity of the damped variation-of-parameters function on `[τ₀, b]`. -/
lemma continuousOn_damped_variation {γ ψ : ℝ → ℝ} {τ₀ b Q0 : ℝ}
    (hγ_nn : 0 ≤ τ₀) (hτ₀b : τ₀ ≤ b)
    (hγ_cont : ContinuousOn γ (Ici 0)) (hψ_icc : IntegrableOn ψ (Icc τ₀ b)) :
    ContinuousOn (fun t ↦ Real.exp (-∫ s in τ₀..t, γ s) * Q0 +
      ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) * ψ s) (Icc τ₀ b) := by
  have hγ_int : IntervalIntegrable γ volume τ₀ b :=
    (hγ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hγ_nn))).intervalIntegrable_of_Icc
      hτ₀b
  have hG_int : ContinuousOn (fun s ↦ ∫ r in τ₀..s, γ r) (Icc τ₀ b) := by
    simpa only [uIcc_of_le hτ₀b] using
      intervalIntegral.continuousOn_primitive_interval' hγ_int left_mem_uIcc
  have hE0_cont : ContinuousOn (fun s ↦ Real.exp (-∫ r in τ₀..s, γ r)) (Icc τ₀ b) :=
    Real.continuous_exp.comp_continuousOn hG_int.neg
  have hswap_cont : ContinuousOn (fun s ↦
      ∫ r in τ₀..s, Real.exp (-∫ u in r..s, γ u) * ψ r) (Icc τ₀ b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ₀b).mpr hψ_icc |>.continuousOn_mul
        (uIcc_of_le hτ₀b ▸ Real.continuous_exp.comp_continuousOn hG_int)) left_mem_uIcc
    rw [uIcc_of_le hτ₀b] at hprim
    refine (hE0_cont.mul hprim).congr fun s hs ↦ ?_
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hrIcc : r ∈ Icc τ₀ b := uIcc_subset_Icc (left_mem_Icc.mpr hτ₀b) hs hr
    have hsub : (∫ u in τ₀..r, γ u) - ∫ u in τ₀..s, γ u = -∫ u in r..s, γ u := by
      have h := intervalIntegral.integral_interval_sub_left
        (hγ_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hτ₀b ▸ hs)))
        (hγ_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hτ₀b ▸ hrIcc)))
      linarith
    rw [← mul_assoc, ← Real.exp_add]
    exact congrArg (fun x ↦ Real.exp x * ψ r) (by linarith)
  exact (hE0_cont.mul_const Q0).add hswap_cont

/-- Integrability on `(τ₀, ∞)` of the damped variation-of-parameters bound from a weighted
`L¹` bound `(1 + s)^α ψ(s)` and the exponential tail kernel bound. -/
lemma integrableOn_damped_variation_of_rpow_bound
    {γ γ' ψ : ℝ → ℝ} {K t0 α τ₀ Q0 B_ψ : ℝ}
    (hγ : IsDamping γ γ' K t0 α) (hτ₀_t0 : t0 ≤ τ₀)
    (hkernel : ∀ τ ≥ τ₀, ∀ R ≥ τ, ∫ t in τ..R, Real.exp (-∫ s in τ..t, γ s) ≤ (2 / K) * (1 + τ) ^ α)
    (hQ0_nn : 0 ≤ Q0) (hψ_nn : ∀ t ≥ τ₀, 0 ≤ ψ t)
    (hψ_loc : LocallyIntegrableOn ψ (Ici τ₀))
    (hψ_bd : ∀ N : ℕ, τ₀ ≤ N → ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ψ s ≤ B_ψ) :
    IntegrableOn (fun t ↦ Real.exp (-∫ s in τ₀..t, γ s) * Q0 +
      ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) * ψ s) (Ioi τ₀) := by
  have hτ₀_nn : 0 ≤ τ₀ := hγ.t0_nonneg.trans hτ₀_t0
  let κ : ℝ → ℝ := fun t ↦ Real.exp (-∫ s in τ₀..t, γ s) * Q0 +
    ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) * ψ s
  have hκ_nn : ∀ t ≥ τ₀, 0 ≤ κ t := fun t ht ↦
    add_nonneg (mul_nonneg (Real.exp_pos _).le hQ0_nn)
      (intervalIntegral.integral_nonneg ht fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (hψ_nn s hs.1))
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    ((2 / K) * (1 + τ₀) ^ α * Q0 + (2 / K) * B_ψ) τ₀ (fun N : ℕ ↦ ?_)
    tendsto_natCast_atTop_atTop ?_
  · rcases le_or_gt τ₀ N with h | h
    · have hψ_icc : IntegrableOn ψ (Icc τ₀ N) :=
        hψ_loc.integrableOn_compact_subset (fun _ hs ↦ hs.1) isCompact_Icc
      have hc := continuousOn_damped_variation (Q0 := Q0) hτ₀_nn h hγ.w11.continuousOn hψ_icc
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have h_empty : Ioc τ₀ (N : ℝ) = ∅ := Ioc_eq_empty (not_lt.mpr h.le)
      rw [h_empty]
      exact integrableOn_empty
  · filter_upwards [eventually_ge_atTop (Nat.ceil τ₀)] with N hN
    have hτ₀N : τ₀ ≤ (N : ℝ) := (Nat.le_ceil τ₀).trans (by exact_mod_cast hN)
    have hnorm_eq : ∫ t in τ₀..(N : ℝ), ‖κ t‖ = ∫ t in τ₀..(N : ℝ), κ t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hτ₀N] at ht
      exact Real.norm_of_nonneg (hκ_nn t ht.1)
    rw [hnorm_eq]
    have hγ_int : IntervalIntegrable γ volume τ₀ N :=
      (hγ.w11.continuousOn.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr hτ₀_nn))).intervalIntegrable_of_Icc hτ₀N
    have hG_int : ContinuousOn (fun s ↦ ∫ r in τ₀..s, γ r) (Icc τ₀ N) := by
      simpa only [uIcc_of_le hτ₀N] using
        intervalIntegral.continuousOn_primitive_interval' hγ_int left_mem_uIcc
    have hE0_cont : ContinuousOn (fun s ↦ Real.exp (-∫ r in τ₀..s, γ r)) (Icc τ₀ N) :=
      Real.continuous_exp.comp_continuousOn hG_int.neg
    have hψ_icc : IntegrableOn ψ (Icc τ₀ N) :=
      hψ_loc.integrableOn_compact_subset (fun _ hs ↦ hs.1) isCompact_Icc
    have hswap_cont : ContinuousOn (fun s ↦
        ∫ r in τ₀..s, Real.exp (-∫ u in r..s, γ u) * ψ r) (Icc τ₀ N) := by
      have hc := continuousOn_damped_variation (Q0 := 0) hτ₀_nn hτ₀N hγ.w11.continuousOn hψ_icc
      exact hc.congr fun _ _ ↦ by simp
    have hadd_κ : ∫ t in τ₀..(N : ℝ), κ t =
        (∫ t in τ₀..(N : ℝ), Real.exp (-∫ s in τ₀..t, γ s)) * Q0 +
          ∫ t in τ₀..(N : ℝ), ∫ s in τ₀..t, Real.exp (-∫ r in s..t, γ r) * ψ s := by
      rw [intervalIntegral.integral_add
        ((hE0_cont.mul_const Q0).intervalIntegrable_of_Icc hτ₀N)
        (hswap_cont.intervalIntegrable_of_Icc hτ₀N), intervalIntegral.integral_mul_const]
    have hterm1 : (∫ t in τ₀..(N : ℝ), Real.exp (-∫ s in τ₀..t, γ s)) * Q0 ≤
        (2 / K) * (1 + τ₀) ^ α * Q0 :=
      mul_le_mul_of_nonneg_right (hkernel τ₀ le_rfl N hτ₀N) hQ0_nn
    have hswap := ODE.intervalIntegral_exp_mul_swap hτ₀N hγ_int hψ_icc
    have hterm2 : ∫ s in τ₀..(N : ℝ), (∫ t in s..(N : ℝ), Real.exp (-∫ r in s..t, γ r)) * ψ s ≤
        (2 / K) * ∫ s in τ₀..(N : ℝ), (1 + s) ^ α * ψ s := by
      rw [← intervalIntegral.integral_const_mul]
      have hker_cont : ContinuousOn (fun s ↦ ∫ t in s..(N : ℝ), Real.exp (-∫ r in s..t, γ r))
          (Icc τ₀ N) := by
        have heq : EqOn (fun s ↦ ∫ t in s..(N : ℝ), Real.exp (-∫ r in s..t, γ r))
            (fun s ↦ Real.exp (∫ r in τ₀..s, γ r) *
              ∫ t in s..(N : ℝ), Real.exp (-∫ r in τ₀..t, γ r)) (Icc τ₀ N) := fun s hs ↦ by
          dsimp only
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          have htIcc : t ∈ Icc τ₀ N := uIcc_subset_Icc hs (right_mem_Icc.mpr hτ₀N) ht
          have hsub : (∫ r in τ₀..s, γ r) - ∫ r in τ₀..t, γ r = -∫ r in s..t, γ r := by
            have h := intervalIntegral.integral_interval_sub_left
              (hγ_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hτ₀N ▸ htIcc)))
              (hγ_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hτ₀N ▸ hs)))
            linarith
          rw [← Real.exp_add]
          exact congrArg Real.exp (by linarith)
        have hprim2 : ContinuousOn (fun s ↦ ∫ t in s..(N : ℝ), Real.exp (-∫ r in τ₀..t, γ r))
            (Icc τ₀ N) := by
          have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
            (uIcc_of_le hτ₀N ▸ hE0_cont.integrableOn_Icc)
          simpa only [uIcc_of_le hτ₀N] using h
        exact ((Real.continuous_exp.comp_continuousOn hG_int).mul hprim2).congr heq
      have hint_L : IntervalIntegrable (fun s ↦
          (∫ t in s..(N : ℝ), Real.exp (-∫ r in s..t, γ r)) * ψ s) volume τ₀ N :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₀N).mpr
          (hψ_icc.continuousOn_mul hker_cont isCompact_Icc)
      have hint_R : IntervalIntegrable (fun s ↦ ((2 / K) * (1 + s) ^ α) * ψ s) volume τ₀ N :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₀N).mpr
          (hψ_icc.continuousOn_mul (((continuousOn_one_add_rpow α hτ₀_nn).mono
            Icc_subset_Ici_self).const_mul (2 / K)) isCompact_Icc)
      refine (intervalIntegral.integral_mono_ae_restrict hτ₀N hint_L hint_R ?_).trans_eq
        (intervalIntegral.integral_congr fun _ _ ↦ by ring)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact mul_le_mul_of_nonneg_right (hkernel s hs.1 N hs.2) (hψ_nn s hs.1)
    have hK_nn : 0 ≤ 2 / K := by have := hγ.K_pos; positivity
    have h_bd := mul_le_mul_of_nonneg_left (hψ_bd N hτ₀N) hK_nn
    linarith

end DampedVariationEstimates

end Papers.arxiv_1608_08760

end
