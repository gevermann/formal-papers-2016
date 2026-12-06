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
public import Papers.arxiv_1610_09062.Supersolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_1610_09062.BrezisLionsHelpers
import Papers.arxiv_1610_09062.GreenKernel
import Papers.arxiv_1610_09062.GreenPotential
import Papers.arxiv_1610_09062.Nonexistence
import Papers.arxiv_1610_09062.SchauderUpgrade
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.ZerothOrderMaximumPrinciple
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Existence, Regularity, Pole Asymptotics, and Minimality of `minimalSingularSol`

This module completes the monotone Picard iteration, regularity, pole asymptotic Eq. (1.10),
distributional and classical minimality, and exterior `tauZero` bounds for `minimalSingularSol`
(Theorem 1.3) in Huyuan Chen and Feng Zhou, *"Isolated singularities of positive
solutions for Choquard equations in sublinear case"*, `arXiv:1610.09062`, in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `iterSeq_monotone_and_le_supersol`: positivity, monotonicity, domination by the supersolution
  barrier, punctured continuity, Riesz/Green integrability, and weak identity Eq. (3.10) for
  the Picard iterates `iterSeq N α p q k`.
* `minimalSingularSol_props_of_supersol`: distributional and classical punctured solution
  properties, integrability `u_k^p ∈ L¹(ℝ^N)`, Green representation, and pole asymptotic
  Eq. (1.10) of `minimalSingularSol` given a valid `supersolProfile` supersolution.
* `minimalSingularSol_le_of_distributional`: minimality of `minimalSingularSol` among all a.e.
  nonnegative distributional Dirac solutions (`∀ᵐ x, u_k x ≤ u x` and, under punctured continuity,
  `∀ x ≠ 0, u_k x ≤ u x`).
* `exists_minimal_singular_sol_of_strictSubcritical`: threshold `kStar > 0` and uniform `tauZero`
  exterior constant `C_w > 0` yielding positive minimal distributional/classical punctured
  solutions for all `k ∈ (0, kStar)` in `IsStrictSubcriticalExistRegime`.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.2 (Eqs. (3.10), (3.11), Proof of Theorem 1.3):
  `iterSeq_monotone_and_le_supersol`, `minimalSingularSol_props_of_supersol`,
  `minimalSingularSol_le_of_distributional`.
* Theorem 1.3 (Eqs. (1.10), (3.12)):
  `exists_minimal_singular_sol_of_strictSubcritical`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti TopologicalSpace
  Topology
open scoped ContDiff Convolution ENNReal NNReal

section Helpers

private lemma dim_propsM {N : ℕ} (hN : 3 ≤ N) :
    0 < N ∧ (3 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N ∧
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have hNpos : 0 < N := by omega
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨hNpos, hN3, by linarith, by simp,
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])⟩

private lemma ae_ne_zeroM {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

private lemma measurable_of_continuousOn_compl_zeroM {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N)))) :
    Measurable f :=
  measurable_of_restrict_of_restrict_compl (measurableSet_singleton 0) Measurable.of_discrete
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable

private lemma iSup_nonneg_of_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) : 0 ≤ ⨆ n, f n := by
  by_cases hbdd : BddAbove (Set.range f)
  · exact (hf 0).trans (le_ciSup hbdd 0)
  · rw [Real.iSup_of_not_bddAbove hbdd]

private lemma locallyIntegrable_of_ae_norm_le {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_loc : LocallyIntegrable g volume)
    (hle : ∀ᵐ y ∂volume, ‖f y‖ ≤ ‖g y‖) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (hg_loc.integrableOn_isCompact hK).norm.mono' hf_meas.restrict (ae_restrict_of_ae hle)

private lemma integrable_mul_of_locM {N : ℕ} {u ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : LocallyIntegrable u volume) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x ↦ u x * ψ x) volume :=
  (hu.integrable_smul_right_of_hasCompactSupport hψ hψc).congr
    (ae_of_all _ fun _ ↦ by simp [smul_eq_mul])

private lemma le_on_open_of_ae_le {N : ℕ} {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hle : ∀ᵐ y ∂volume, f y ≤ g y) :
    ∀ x ∈ U, f x ≤ g x := fun x hx ↦ by
  by_contra hlt
  push Not at hlt
  have h_open : IsOpen (U ∩ {y | 0 < (f - g) y}) :=
    (hf.sub hg).isOpen_inter_preimage hU (isOpen_Ioi (a := (0 : ℝ)))
  have h_pos : 0 < volume (U ∩ {y | 0 < (f - g) y}) :=
    h_open.measure_pos volume ⟨x, hx, sub_pos.mpr hlt⟩
  have h_null : volume {y : EuclideanSpace ℝ (Fin N) | ¬ f y ≤ g y} = 0 := ae_iff.mp hle
  have h_sub : U ∩ {y | 0 < (f - g) y} ⊆ {y : EuclideanSpace ℝ (Fin N) | ¬ f y ≤ g y} :=
    fun y hy ↦ not_le.mpr (sub_pos.mp hy.2)
  exact h_pos.ne' (measure_mono_null h_sub h_null)

private lemma choquard_source_props_of_le_supersol {N : ℕ} (hN : 3 ≤ N)
    {α p q τ a₀ r₀ τ₀ k : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p)
    (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2)) (hq₀ : 0 < q) (hτ_low : 2 - (N : ℝ) < τ)
    (hτ_neg : τ < 0) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hτ₀_le : τ₀ ≤ 2 - (N : ℝ))
    (hτ₀p : τ₀ * p < -(N : ℝ)) (hk₀ : 0 < k)
    (hsup : IsClassicalPuncturedChoquardSupersol α p q
      (supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k)))
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_le : ∀ x ≠ 0, g x ≤ supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k) x) :
    let w := supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k)
    let fw : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x = 0 then 0 else -Δ w x + w x
    let f_g : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ rieszPotentialReal α (fun z ↦ g z ^ p) y * g y ^ q
    Integrable (fun y ↦ g y ^ p) volume ∧
      (∀ x ≠ 0, IsRieszIntegrableAt α (fun y ↦ g y ^ p) x) ∧
      ContinuousOn (rieszPotentialReal α (fun z ↦ g z ^ p)) ({0}ᶜ) ∧
      Measurable f_g ∧
      (∀ y, 0 ≤ f_g y) ∧
      (∀ y ≠ 0, f_g y ≤ fw y) ∧
      LocallyIntegrable f_g volume ∧
      (∃ R M : ℝ, ∀ᵐ y ∂volume, R ≤ ‖y‖ → |f_g y| ≤ M) ∧
      (∀ x₀ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))), ∃ r > 0, ∃ C : ℝ,
        ball x₀ r ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
        ∀ᵐ y ∂volume.restrict (ball x₀ r), |f_g y| ≤ C) ∧
      (∀ x ≠ 0, IsGreenIntegrableAt f_g x) ∧
      ContDiffOn ℝ 1 (greenPotential f_g) ({0}ᶜ) ∧
      (∀ x ≠ 0, greenPotential f_g x + k * greenKernel x ≤ w x) ∧
      LocallyIntegrable (fun x ↦ greenPotential f_g x + k * greenKernel x) volume ∧
      (∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
        ∫ x, ((greenPotential f_g x + k * greenKernel x) * (-Δ ξ x) +
          (greenPotential f_g x + k * greenKernel x) * ξ x - f_g x * ξ x) = k * ξ 0) := by
  obtain ⟨hNpos, _, _, _, _⟩ := dim_propsM hN
  let t : ℝ := newtonianConst N * k
  have ht : 0 < t := mul_pos (newtonianConst_pos hN) hk₀
  let w := supersolProfile N τ a₀ r₀ τ₀ t
  let fw : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x = 0 then 0 else -Δ w x + w x
  let f_g : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ g z ^ p) y * g y ^ q
  obtain ⟨hw_cd, hw_loc, _, hw_rpow_int, hfw_cont, hfw_loc, _, ⟨M_far, _, hfw_far⟩⟩ :=
    supersolProfile_props hN hαN hp₀ hp_crit hτ_low hτ_neg ha₀ hr₀ hτ₀_le hτ₀p ht
  obtain ⟨hw_pt, _, hfw_int, _⟩ := supersolProfile_eq_greenPotential_add hN hα₀ hαN hp₀ hp_crit
    hτ_low hτ_neg ha₀ hr₀ hτ₀_le hτ₀p hk₀ hsup
  have hgp_int : Integrable (fun y ↦ g y ^ p) volume := by
    refine hw_rpow_int.mono' (hg_meas.pow_const p).aestronglyMeasurable ?_
    filter_upwards [ae_ne_zeroM hNpos] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn y) p)]
    exact Real.rpow_le_rpow (hg_nn y) (hg_le y hy) hp₀.le
  have hgp_riesz : ∀ x ≠ 0, IsRieszIntegrableAt α (fun y ↦ g y ^ p) x := fun x hx ↦
    isRieszIntegrableAt_of_nonneg_le_ae (hg_meas.pow_const p).aestronglyMeasurable
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (hg_nn y) p)
      ((ae_ne_zeroM hNpos).mono fun y hy ↦ Real.rpow_le_rpow (hg_nn y) (hg_le y hy) hp₀.le)
      (hsup.rieszIntegrable hx)
  have hIp_cont : ContinuousOn (rieszPotentialReal α (fun z ↦ g z ^ p)) ({0}ᶜ) := by
    intro x₀ hx₀
    have hx₀_ne : x₀ ≠ 0 := mem_compl_singleton_iff.mp hx₀
    let r : ℝ := ‖x₀‖ / 4
    have hr : 0 < r := by positivity
    have hsub : closedBall x₀ (2 * r) ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun z hz ↦
      mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
        have := norm_sub_norm_le x₀ z; have := mem_closedBall_iff_norm.mp hz
        rw [norm_sub_rev] at this; dsimp [r] at *; linarith))
    obtain ⟨Cw, hCw⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn
      (hw_cd.continuousOn.mono hsub)
    obtain ⟨H, hH⟩ := holderOnWith_rieszPotentialReal_of_integrable_bdd hN hα₀ hαN hr
      (by positivity : 0 ≤ (max Cw 0) ^ p) hgp_int x₀
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ by
        have hz0 : z ≠ 0 := mem_compl_singleton_iff.mp (hsub (ball_subset_closedBall hz))
        rw [abs_of_nonneg (Real.rpow_nonneg (hg_nn z) p)]
        exact Real.rpow_le_rpow (hg_nn z) ((hg_le z hz0).trans ((le_abs_self _).trans
          ((hCw z (ball_subset_closedBall hz)).trans (le_max_left _ _)))) hp₀.le)
    have hγ_pos : (0 : ℝ≥0) < ⟨min (1 / 2 : ℝ) (α / 2), by positivity⟩ :=
      Subtype.mk_lt_mk.mpr (lt_min (by norm_num) (half_pos hα₀))
    exact ((hH.continuousOn hγ_pos).continuousAt (ball_mem_nhds x₀ hr)).continuousWithinAt
  have hfg_meas : Measurable f_g :=
    (measurable_of_continuousOn_compl_zeroM hIp_cont).mul (hg_meas.pow_const q)
  have hfg_nn : ∀ y, 0 ≤ f_g y := fun y ↦
    mul_nonneg (rieszPotentialReal_nonneg fun z ↦ Real.rpow_nonneg (hg_nn z) p)
      (Real.rpow_nonneg (hg_nn y) q)
  have hfg_le_fw : ∀ y ≠ 0, f_g y ≤ fw y := fun y hy ↦ by
    have hIp_le : rieszPotentialReal α (fun z ↦ g z ^ p) y ≤
        rieszPotentialReal α (fun z ↦ w z ^ p) y :=
      rieszPotentialReal_mono (hg_meas.pow_const p).aestronglyMeasurable
        (ae_of_all _ fun z ↦ Real.rpow_nonneg (hg_nn z) p)
        ((ae_ne_zeroM hNpos).mono fun z hz ↦ Real.rpow_le_rpow (hg_nn z) (hg_le z hz) hp₀.le)
        (hsup.rieszIntegrable hy)
    have hgq_le : g y ^ q ≤ w y ^ q := Real.rpow_le_rpow (hg_nn y) (hg_le y hy) hq₀.le
    have hfw_y : fw y = -Δ w y + w y := ite_eq_right_iff.mpr fun h ↦ absurd h hy
    calc f_g y ≤ rieszPotentialReal α (fun z ↦ w z ^ p) y * w y ^ q :=
          mul_le_mul hIp_le hgq_le (Real.rpow_nonneg (hg_nn y) q)
            (rieszPotentialReal_nonneg fun z ↦ Real.rpow_nonneg (supersolProfile_nonneg ha₀.le
              hr₀.le ht.le z) p)
      _ ≤ -Δ w y + w y := hsup.ineq hy
      _ = fw y := hfw_y.symm
  have hfg_loc : LocallyIntegrable f_g volume :=
    locallyIntegrable_of_ae_norm_le hfg_meas.aestronglyMeasurable hfw_loc
      ((ae_ne_zeroM hNpos).mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (hfg_nn y), Real.norm_eq_abs]
        exact (hfg_le_fw y hy).trans (le_abs_self _))
  have hfg_far : ∃ R M : ℝ, ∀ᵐ y ∂volume, R ≤ ‖y‖ → |f_g y| ≤ M := by
    refine ⟨1, M_far, (ae_ne_zeroM hNpos).mono fun y hy hy1 ↦ ?_⟩
    rw [abs_of_nonneg (hfg_nn y)]
    exact (hfg_le_fw y hy).trans ((le_abs_self _).trans (hfw_far y hy1))
  have hfg_bdd_U : ∀ x₀ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))), ∃ r > 0, ∃ C : ℝ,
      ball x₀ r ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
      ∀ᵐ y ∂volume.restrict (ball x₀ r), |f_g y| ≤ C := fun x₀ hx₀ ↦ by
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
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_ne_zeroM hNpos)] with y hy hy0
    rw [abs_of_nonneg (hfg_nn y)]
    exact (hfg_le_fw y hy0).trans ((le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using hC y (ball_subset_closedBall hy)))
  have hfg_green : ∀ x ≠ 0, IsGreenIntegrableAt f_g x := fun x hx ↦
    isGreenIntegrableAt_of_nonneg_le_ae hfg_meas.aestronglyMeasurable
      (ae_of_all _ hfg_nn) ((ae_ne_zeroM hNpos).mono fun y hy ↦ hfg_le_fw y hy) (hfw_int x hx)
  have hgp_cd1 : ContDiffOn ℝ 1 (greenPotential f_g) ({0}ᶜ) :=
    contDiffOn_one_greenPotential_of_locallyBdd hN isOpen_compl_singleton hfg_loc hfg_far
      hfg_bdd_U
  have hgp_le_w : ∀ x ≠ 0, greenPotential f_g x + k * greenKernel x ≤ w x := fun x hx ↦ by
    have hmono := greenPotential_mono hfg_meas.aestronglyMeasurable (ae_of_all _ hfg_nn)
      ((ae_ne_zeroM hNpos).mono fun y hy ↦ hfg_le_fw y hy) (hfw_int x hx)
    linarith [hw_pt x hx]
  have hgp_loc : LocallyIntegrable (fun x ↦ greenPotential f_g x + k * greenKernel x) volume := by
    have hgp_meas : Measurable (greenPotential f_g) :=
      measurable_of_continuousOn_compl_zeroM hgp_cd1.continuousOn
    have hgp_only_loc : LocallyIntegrable (greenPotential f_g) volume :=
      locallyIntegrable_of_ae_norm_le hgp_meas.aestronglyMeasurable hw_loc
        ((ae_ne_zeroM hNpos).mono fun x hx ↦ by
          have hk_nn : 0 ≤ k * greenKernel x := mul_nonneg hk₀.le (greenKernel_nonneg x)
          have hgp_nn : 0 ≤ greenPotential f_g x := greenPotential_nonneg hfg_nn
          rw [Real.norm_of_nonneg hgp_nn,
            Real.norm_of_nonneg (supersolProfile_nonneg ha₀.le hr₀.le ht.le x)]
          linarith [hgp_le_w x hx])
    exact hgp_only_loc.add (integrable_greenKernel.const_mul k).locallyIntegrable
  have hweak : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ x, ((greenPotential f_g x + k * greenKernel x) * (-Δ ξ x) +
        (greenPotential f_g x + k * greenKernel x) * ξ x - f_g x * ξ x) = k * ξ 0 := by
    intro ξ hξ hξc
    have hξ2 : ContDiff ℝ 2 ξ := hξ.of_le (by simp)
    let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -Δ ξ x + ξ x
    have hψ_cont : Continuous ψ := hξ2.continuous_laplacian.neg.add hξ.continuous
    have hψ_supp : HasCompactSupport ψ := hξc.laplacian.neg.add hξc
    have hgp_only_loc : LocallyIntegrable (greenPotential f_g) volume := by
      have hgp_meas : Measurable (greenPotential f_g) :=
        measurable_of_continuousOn_compl_zeroM hgp_cd1.continuousOn
      exact locallyIntegrable_of_ae_norm_le hgp_meas.aestronglyMeasurable hw_loc
        ((ae_ne_zeroM hNpos).mono fun x hx ↦ by
          have hk_nn : 0 ≤ k * greenKernel x := mul_nonneg hk₀.le (greenKernel_nonneg x)
          have hgp_nn : 0 ≤ greenPotential f_g x := greenPotential_nonneg hfg_nn
          rw [Real.norm_of_nonneg hgp_nn,
            Real.norm_of_nonneg (supersolProfile_nonneg ha₀.le hr₀.le ht.le x)]
          linarith [hgp_le_w x hx])
    have hint_gp := integrable_mul_of_locM hgp_only_loc hψ_cont hψ_supp
    have hint_ker := integrable_mul_of_locM
      (integrable_greenKernel (N := N) |>.const_mul k).locallyIntegrable hψ_cont hψ_supp
    have hint_f := integrable_mul_of_locM hfg_loc hξ.continuous hξc
    have h1 := integral_greenPotential_mul_neg_laplacian_add hfg_loc hfg_far hξ2 hξc
    have h2 : ∫ x, (k * greenKernel x) * ψ x = k * ξ 0 := by
      rw [show (fun x ↦ (k * greenKernel x) * ψ x) = fun x ↦ k * (greenKernel x * ψ x) from
        funext fun x ↦ by ring, integral_const_mul,
        integral_greenKernel_mul_neg_laplacian_add hξ2 hξc]
    have heq : (fun x ↦ (greenPotential f_g x + k * greenKernel x) * (-Δ ξ x) +
          (greenPotential f_g x + k * greenKernel x) * ξ x - f_g x * ξ x) =
        fun x ↦ (greenPotential f_g x * ψ x + (k * greenKernel x) * ψ x) - f_g x * ξ x :=
      funext fun x ↦ by dsimp [ψ]; ring
    have hsub := integral_sub (hint_gp.add hint_ker) hint_f
    have hadd := integral_add hint_gp hint_ker
    simp only [Pi.add_apply] at hsub hadd
    rw [heq, hsub, hadd, h1, h2]
    ring
  exact ⟨hgp_int, hgp_riesz, hIp_cont, hfg_meas, hfg_nn, hfg_le_fw, hfg_loc, hfg_far, hfg_bdd_U,
    hfg_green, hgp_cd1, hgp_le_w, hgp_loc, hweak⟩

end Helpers

section IterationAndExistence

/-- Positivity, monotonicity, domination by the barrier `w`, punctured continuity, Riesz/Green
integrability, and weak identity Eq. (3.10) for the Picard iteration `iterSeq N α p q k`. -/
theorem iterSeq_monotone_and_le_supersol {N : ℕ} (hN : 3 ≤ N)
    {α p q τ a₀ r₀ τ₀ k : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p)
    (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2)) (hq₀ : 0 < q) (hτ_low : 2 - (N : ℝ) < τ)
    (hτ_neg : τ < 0) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hτ₀_le : τ₀ ≤ 2 - (N : ℝ))
    (hτ₀p : τ₀ * p < -(N : ℝ)) (hk₀ : 0 < k)
    (hsup : IsClassicalPuncturedChoquardSupersol α p q
      (supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k))) :
    ∀ n : ℕ,
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < iterSeq N α p q k n x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), 0 ≤ iterSeq N α p q k n x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
        iterSeq N α p q k n x ≤ iterSeq N α p q k (n + 1) x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
        iterSeq N α p q k n x ≤ supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k) x) ∧
      ContinuousOn (iterSeq N α p q k n) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
        IsRieszIntegrableAt α (fun y ↦ iterSeq N α p q k n y ^ p) x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
        IsGreenIntegrableAt (fun y ↦
          rieszPotentialReal α (fun z ↦ iterSeq N α p q k n z ^ p) y *
            iterSeq N α p q k n y ^ q) x) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
        ∫ x : EuclideanSpace ℝ (Fin N), (iterSeq N α p q k (n + 1) x * (-Δ ξ x) +
          iterSeq N α p q k (n + 1) x * ξ x -
          (rieszPotentialReal α (fun z ↦ iterSeq N α p q k n z ^ p) x *
            iterSeq N α p q k n x ^ q) * ξ x) = k * ξ 0) := by
  obtain ⟨hNpos, _, _, _, _⟩ := dim_propsM hN
  let w := supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k)
  let v := iterSeq N α p q k
  obtain ⟨_, hk_le_w, _, _⟩ := supersolProfile_eq_greenPotential_add hN hα₀ hαN hp₀ hp_crit
    hτ_low hτ_neg ha₀ hr₀ hτ₀_le hτ₀p hk₀ hsup
  have hbase : ∀ n : ℕ,
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < v n x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), 0 ≤ v n x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → v n x ≤ w x) ∧
      ContinuousOn (v n) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := by
    intro n
    induction n with
    | zero =>
        refine ⟨fun x hx ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, ?_⟩
        · dsimp only [v]; rw [iterSeq_zero]; exact mul_pos hk₀ (greenKernel_pos_of_ne_zero hN hx)
        · dsimp only [v]; rw [iterSeq_zero]; exact mul_nonneg hk₀.le (greenKernel_nonneg x)
        · dsimp only [v, w]; rw [iterSeq_zero]; exact hk_le_w x hx
        · rw [show v 0 = fun x ↦ k * greenKernel x from funext (iterSeq_zero N α p q k)]
          exact continuousOn_const.mul contDiffOn_greenKernel.continuousOn
    | succ m ih =>
        obtain ⟨_, hm_nn, hm_le, hm_cont⟩ := ih
        obtain ⟨_, _, _, _, hfm_nn, _, _, _, _, _, hgp_cd1, hgp_le_w, _, _⟩ :=
          choquard_source_props_of_le_supersol hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low hτ_neg ha₀ hr₀
            hτ₀_le hτ₀p hk₀ hsup (measurable_of_continuousOn_compl_zeroM hm_cont) hm_nn hm_le
        refine ⟨fun x hx ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, ?_⟩
        · dsimp only [v]; rw [iterSeq_succ]
          linarith [greenPotential_nonneg (x := x) hfm_nn,
            mul_pos hk₀ (greenKernel_pos_of_ne_zero hN hx)]
        · dsimp only [v]; rw [iterSeq_succ]
          exact add_nonneg (greenPotential_nonneg hfm_nn) (mul_nonneg hk₀.le (greenKernel_nonneg x))
        · dsimp only [v, w]; rw [iterSeq_succ]
          exact hgp_le_w x hx
        · rw [show v (m + 1) = fun x ↦ greenPotential (fun y ↦
              rieszPotentialReal α (fun z ↦ v m z ^ p) y * v m y ^ q) x + k * greenKernel x from
            funext (iterSeq_succ N α p q k m)]
          exact hgp_cd1.continuousOn.add
            (continuousOn_const.mul contDiffOn_greenKernel.continuousOn)
  have hmono : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → v n x ≤ v (n + 1) x := by
    intro n
    induction n with
    | zero =>
        intro x _
        obtain ⟨_, h0_nn, h0_le, h0_cont⟩ := hbase 0
        obtain ⟨_, _, _, _, hf0_nn, _, _, _, _, _, _, _, _, _⟩ :=
          choquard_source_props_of_le_supersol hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low hτ_neg ha₀ hr₀
            hτ₀_le hτ₀p hk₀ hsup (measurable_of_continuousOn_compl_zeroM h0_cont) h0_nn h0_le
        dsimp only [v]; rw [iterSeq_zero, iterSeq_succ]
        linarith [greenPotential_nonneg (x := x) hf0_nn]
    | succ m ih =>
        intro x hx
        obtain ⟨_, hm_nn, hm_le, hm_cont⟩ := hbase m
        obtain ⟨_, hm1_nn, hm1_le, hm1_cont⟩ := hbase (m + 1)
        obtain ⟨_, _, _, hfm_meas, hfm_nn, _, _, _, _, _, _, _, _, _⟩ :=
          choquard_source_props_of_le_supersol hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low hτ_neg ha₀ hr₀
            hτ₀_le hτ₀p hk₀ hsup (measurable_of_continuousOn_compl_zeroM hm_cont) hm_nn hm_le
        obtain ⟨_, hm1_riesz, _, _, _, _, _, _, _, hm1_green, _, _, _, _⟩ :=
          choquard_source_props_of_le_supersol hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low hτ_neg ha₀ hr₀
            hτ₀_le hτ₀p hk₀ hsup (measurable_of_continuousOn_compl_zeroM hm1_cont) hm1_nn hm1_le
        have hfm_le : ∀ᵐ y ∂volume,
            rieszPotentialReal α (fun z ↦ v m z ^ p) y * v m y ^ q ≤
            rieszPotentialReal α (fun z ↦ v (m + 1) z ^ p) y * v (m + 1) y ^ q := by
          filter_upwards [ae_ne_zeroM hNpos] with y hy
          have hIp : rieszPotentialReal α (fun z ↦ v m z ^ p) y ≤
              rieszPotentialReal α (fun z ↦ v (m + 1) z ^ p) y :=
            rieszPotentialReal_mono ((measurable_of_continuousOn_compl_zeroM hm_cont).pow_const
              p).aestronglyMeasurable (ae_of_all _ fun z ↦ Real.rpow_nonneg (hm_nn z) p)
              ((ae_ne_zeroM hNpos).mono fun z hz ↦
                Real.rpow_le_rpow (hm_nn z) (ih z hz) hp₀.le)
              (hm1_riesz y hy)
          have hvq : v m y ^ q ≤ v (m + 1) y ^ q :=
            Real.rpow_le_rpow (hm_nn y) (ih y hy) hq₀.le
          exact mul_le_mul hIp hvq (Real.rpow_nonneg (hm_nn y) q)
            (rieszPotentialReal_nonneg fun z ↦ Real.rpow_nonneg (hm1_nn z) p)
        have hgp := greenPotential_mono hfm_meas.aestronglyMeasurable (ae_of_all _ hfm_nn) hfm_le
          (hm1_green x hx)
        dsimp only [v]; rw [iterSeq_succ, iterSeq_succ]
        linarith
  intro n
  obtain ⟨hn_pos, hn_nn, hn_le, hn_cont⟩ := hbase n
  obtain ⟨_, hn_riesz, _, _, _, _, _, _, _, hn_green, _, _, _, hn_weak⟩ :=
    choquard_source_props_of_le_supersol hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low hτ_neg ha₀ hr₀
      hτ₀_le hτ₀p hk₀ hsup (measurable_of_continuousOn_compl_zeroM hn_cont) hn_nn hn_le
  refine ⟨hn_pos, hn_nn, hmono n, hn_le, hn_cont, hn_riesz, hn_green, fun ξ hξ hξc ↦ ?_⟩
  have hn_w := hn_weak ξ hξ hξc
  dsimp only [v] at hn_w
  simpa only [iterSeq_succ N α p q k n] using hn_w

private lemma minimalSingularSol_props_base {N : ℕ} (hN : 3 ≤ N)
    {α p q τ a₀ r₀ τ₀ k : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p)
    (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2)) (hq₀ : 0 < q) (hτ_low : 2 - (N : ℝ) < τ)
    (hτ_neg : τ < 0) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hτ₀_le : τ₀ ≤ 2 - (N : ℝ))
    (hτ₀p : τ₀ * p < -(N : ℝ)) (hk₀ : 0 < k)
    (hsup : IsClassicalPuncturedChoquardSupersol α p q
      (supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k))) :
    let w := supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k)
    let u_k := minimalSingularSol N α p q k
    let f_u : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ rieszPotentialReal α (fun z ↦ u_k z ^ p) y * u_k y ^ q
    (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → k * greenKernel x ≤ u_k x ∧ u_k x ≤ w x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u_k x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), 0 ≤ u_k x) ∧
      Measurable u_k ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u_k y ^ p) volume ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → IsRieszIntegrableAt α (fun y ↦ u_k y ^ p) x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
        u_k x = greenPotential f_u x + k * greenKernel x) ∧
      ContinuousOn u_k ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
      LocallyIntegrable f_u volume ∧
      (∃ R M : ℝ, ∀ᵐ y ∂volume, R ≤ ‖y‖ → |f_u y| ≤ M) ∧
      IsDistributionalDiracChoquardSol α p q k u_k ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ u_k x * ‖x‖ ^ ((N : ℝ) - 2))
        (𝓝[≠] 0) (𝓝 (newtonianConst N * k)) := by
  obtain ⟨hNpos, _, _, _, _⟩ := dim_propsM hN
  let t : ℝ := newtonianConst N * k
  have ht : 0 < t := mul_pos (newtonianConst_pos hN) hk₀
  let w := supersolProfile N τ a₀ r₀ τ₀ t
  let fw : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x = 0 then 0 else -Δ w x + w x
  let v := iterSeq N α p q k
  let u_k := minimalSingularSol N α p q k
  let f_u : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u_k z ^ p) y * u_k y ^ q
  have hiter := iterSeq_monotone_and_le_supersol hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low hτ_neg ha₀ hr₀
    hτ₀_le hτ₀p hk₀ hsup
  obtain ⟨_, hw_loc, hw_tend, _, _, hfw_loc, ⟨C_near, _, hfw_near⟩, ⟨M_far, _, hfw_far⟩⟩ :=
    supersolProfile_props hN hαN hp₀ hp_crit hτ_low hτ_neg ha₀ hr₀ hτ₀_le hτ₀p ht
  obtain ⟨_, _, hfw_int, _⟩ := supersolProfile_eq_greenPotential_add hN hα₀ hαN hp₀ hp_crit
    hτ_low hτ_neg ha₀ hr₀ hτ₀_le hτ₀p hk₀ hsup
  have hbdd : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → BddAbove (Set.range fun n ↦ v n x) :=
    fun x hx ↦ ⟨w x, by rintro _ ⟨n, rfl⟩; exact (hiter n).2.2.2.1 x hx⟩
  have hbounds : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      k * greenKernel x ≤ u_k x ∧ u_k x ≤ w x := fun x hx ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [u_k]; rw [minimalSingularSol_def, ← iterSeq_zero N α p q k x]
      exact le_ciSup (hbdd x hx) 0
    · dsimp only [u_k]; rw [minimalSingularSol_def]
      exact ciSup_le fun n ↦ (hiter n).2.2.2.1 x hx
  have hu_pos : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u_k x := fun x hx ↦
    lt_of_lt_of_le (mul_pos hk₀ (greenKernel_pos_of_ne_zero hN hx)) (hbounds x hx).1
  have hu_nn : ∀ x : EuclideanSpace ℝ (Fin N), 0 ≤ u_k x := fun x ↦ by
    dsimp only [u_k]; rw [minimalSingularSol_def]
    exact iSup_nonneg_of_nonneg fun n ↦ (hiter n).2.1 x
  have hv_tend : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      Tendsto (fun n : ℕ ↦ v n x) atTop (𝓝 (u_k x)) := fun x hx ↦ by
    dsimp only [u_k]; rw [minimalSingularSol_def]
    exact tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ (hiter n).2.2.1 x hx) (hbdd x hx)
  have hu_meas : Measurable u_k := by
    let v' : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦ if x = 0 then 0 else v n x
    let u' : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ if x = 0 then 0 else u_k x
    have hv'_meas : ∀ n : ℕ, Measurable (v' n) := fun n ↦
      Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_of_continuousOn_compl_zeroM (hiter n).2.2.2.2.1)
    have hlim : Tendsto v' atTop (𝓝 u') := by
      rw [tendsto_pi_nhds]
      intro x
      by_cases hx : x = 0
      · simp [v', u', hx]
      · simp only [v', u', ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        exact hv_tend x hx
    have hu'_meas : Measurable u' := measurable_of_tendsto_metrizable hv'_meas hlim
    refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton 0)
      Measurable.of_discrete ?_
    have heq : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))).domRestrict u_k =
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))).domRestrict u' := by
      ext ⟨x, hx⟩
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (mem_compl_singleton_iff.mp hx)).symm
    rw [heq]
    exact hu'_meas.comp measurable_subtype_coe
  obtain ⟨hu_rpow_int, hu_riesz, _, _, hfu_nn, hfu_le_fw, hfu_loc, hfu_far, _, _, hgp_cd1,
      _, hgp_loc, hfu_weak⟩ :=
    choquard_source_props_of_le_supersol hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low hτ_neg ha₀ hr₀
      hτ₀_le hτ₀p hk₀ hsup hu_meas hu_nn fun x hx ↦ (hbounds x hx).2
  have hfn_tend : ∀ y : EuclideanSpace ℝ (Fin N), y ≠ 0 →
      Tendsto (fun n : ℕ ↦
        rieszPotentialReal α (fun z ↦ v n z ^ p) y * v n y ^ q) atTop (𝓝 (f_u y)) := by
    intro y hy
    have hIp_tend : Tendsto (fun n : ℕ ↦ rieszPotentialReal α (fun z ↦ v n z ^ p) y) atTop
        (𝓝 (rieszPotentialReal α (fun z ↦ u_k z ^ p) y)) := by
      simp_rw [rieszPotentialReal_def]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun z ↦ ‖y - z‖ ^ (α - (N : ℝ)) * w z ^ p) ?_
        ((isRieszIntegrableAt_iff _ _ _).mp (hsup.rieszIntegrable hy)) ?_ ?_
      · intro n
        exact ((continuous_const.sub continuous_id).norm.measurable.pow_const _ |>.mul
          ((measurable_of_continuousOn_compl_zeroM (hiter n).2.2.2.2.1).pow_const
            p)).aestronglyMeasurable
      · intro n
        filter_upwards [ae_ne_zeroM hNpos] with z hz
        have hnn : 0 ≤ ‖y - z‖ ^ (α - (N : ℝ)) * v n z ^ p :=
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg ((hiter n).2.1 z) p)
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ((hiter n).2.1 z) ((hiter n).2.2.2.1 z hz) hp₀.le)
          (Real.rpow_nonneg (norm_nonneg _) _)
      · filter_upwards [ae_ne_zeroM hNpos] with z hz
        exact ((Real.continuous_rpow_const hp₀.le).continuousAt.tendsto.comp
          (hv_tend z hz)).const_mul _
    have hvq_tend : Tendsto (fun n : ℕ ↦ v n y ^ q) atTop (𝓝 (u_k y ^ q)) :=
      (Real.continuous_rpow_const hq₀.le).continuousAt.tendsto.comp (hv_tend y hy)
    exact hIp_tend.mul hvq_tend
  have hu_eq : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      u_k x = greenPotential f_u x + k * greenKernel x := by
    intro x hx
    let f_n : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n y ↦
      rieszPotentialReal α (fun z ↦ v n z ^ p) y * v n y ^ q
    have hgp_tend : Tendsto (fun n : ℕ ↦ greenPotential (f_n n) x) atTop
        (𝓝 (greenPotential f_u x)) := by
      simp_rw [greenPotential_def]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun y ↦ greenKernel (x - y) * fw y) ?_
        ((isGreenIntegrableAt_iff _ _).mp (hfw_int x hx)) ?_ ?_
      · intro n
        have hn_meas := (choquard_source_props_of_le_supersol hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low
          hτ_neg ha₀ hr₀ hτ₀_le hτ₀p hk₀ hsup
          (measurable_of_continuousOn_compl_zeroM (hiter n).2.2.2.2.1) (hiter n).2.1
          (hiter n).2.2.2.1).2.2.2.1
        exact ((measurable_greenKernel.comp
          (measurable_const.sub measurable_id)).mul hn_meas).aestronglyMeasurable
      · intro n
        have hn_props := choquard_source_props_of_le_supersol hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low
          hτ_neg ha₀ hr₀ hτ₀_le hτ₀p hk₀ hsup
          (measurable_of_continuousOn_compl_zeroM (hiter n).2.2.2.2.1) (hiter n).2.1
          (hiter n).2.2.2.1
        filter_upwards [ae_ne_zeroM hNpos] with y hy
        have hnn : 0 ≤ greenKernel (x - y) * f_n n y :=
          mul_nonneg (greenKernel_nonneg _) (hn_props.2.2.2.2.1 y)
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hn_props.2.2.2.2.2.1 y hy) (greenKernel_nonneg _)
      · filter_upwards [ae_ne_zeroM hNpos] with y hy
        exact (hfn_tend y hy).const_mul _
    have h1 : Tendsto (fun n : ℕ ↦ v (n + 1) x) atTop (𝓝 (u_k x)) :=
      (hv_tend x hx).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ v (n + 1) x) atTop
        (𝓝 (greenPotential f_u x + k * greenKernel x)) := by
      simpa only [show ∀ n, v (n + 1) x = greenPotential (f_n n) x + k * greenKernel x from
        fun n ↦ iterSeq_succ N α p q k n x] using hgp_tend.add_const (k * greenKernel x)
    exact tendsto_nhds_unique h1 h2
  have hu_cont : ContinuousOn u_k ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
    (hgp_cd1.continuousOn.add ((continuousOn_const (c := k)).mul
      contDiffOn_greenKernel.continuousOn)).congr fun x hx ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply]
        exact hu_eq x (mem_compl_singleton_iff.mp hx)
  have hu_ae_eq : u_k =ᵐ[volume] fun x ↦ greenPotential f_u x + k * greenKernel x :=
    (ae_ne_zeroM hNpos).mono hu_eq
  have hu_loc : LocallyIntegrable u_k volume := hgp_loc.congr hu_ae_eq.symm
  have hu_tend : Tendsto u_k (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
    rw [tendsto_cocompact_iff_forall_norm_le]
    intro ε hε
    obtain ⟨R, _, hR⟩ := tendsto_cocompact_iff_forall_norm_le.mp hw_tend ε hε
    refine ⟨max R 1, by positivity, fun x hx ↦ ?_⟩
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [le_max_right R 1])
    have hw_x := hR x ((le_max_left R 1).trans hx)
    rw [sub_zero, abs_of_nonneg (supersolProfile_nonneg ha₀.le hr₀.le ht.le x)] at hw_x
    rw [sub_zero, abs_of_nonneg (hu_nn x)]
    exact (hbounds x hx0).2.trans_lt hw_x
  have hu_dist : IsDistributionalDiracChoquardSol α p q k u_k := by
    rw [isDistributionalDiracChoquardSol_iff]
    refine ⟨hu_loc, (ae_ne_zeroM hNpos).mono hu_riesz, hfu_loc, fun ξ hξ hξc ↦ ?_, hu_tend⟩
    have hae : (fun x ↦ u_k x * (-Δ ξ x) + u_k x * ξ x - f_u x * ξ x) =ᵐ[volume]
        fun x ↦ (greenPotential f_u x + k * greenKernel x) * (-Δ ξ x) +
          (greenPotential f_u x + k * greenKernel x) * ξ x - f_u x * ξ x :=
      hu_ae_eq.mono fun x hx ↦ by simp only [hx]
    rw [integral_congr_ae hae]
    exact hfu_weak ξ hξ hξc
  have hu_pole : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ u_k x * ‖x‖ ^ ((N : ℝ) - 2))
      (𝓝[≠] 0) (𝓝 (newtonianConst N * k)) := by
    have hlim_gp : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦
        ‖x‖ ^ ((N : ℝ) - 2) * greenPotential f_u x) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_norm_rpow_mul_greenPotential_zero_of_le_norm_rpow hN hfu_loc hfu_far
        (r₀ := 1) (C := C_near) (γ := max (2 - τ) ((N : ℝ) - 2)) one_pos
        (le_max_of_le_left (by linarith) : 0 ≤ max (2 - τ) ((N : ℝ) - 2))
        (max_lt (by linarith) (by linarith) : max (2 - τ) ((N : ℝ) - 2) < (N : ℝ)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (ae_ne_zeroM hNpos)] with y hy hy0
      have hy1 : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le
      rw [abs_of_nonneg (hfu_nn y)]
      have h1 : f_u y ≤ |fw y| := (hfu_le_fw y hy0).trans (le_abs_self _)
      have h2 := hfw_near y hy0 hy1
      simpa [show -(max (2 - τ) ((N : ℝ) - 2)) = min (τ - 2) (2 - (N : ℝ)) by
        simp only [max_def, min_def]; split_ifs <;> linarith] using h1.trans h2
    have hlim_ker : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦
        k * (greenKernel x * ‖x‖ ^ ((N : ℝ) - 2))) (𝓝[≠] 0) (𝓝 (k * newtonianConst N)) :=
      (tendsto_greenKernel_mul_norm_rpow_zero hN).const_mul k
    have hsum := hlim_gp.add hlim_ker
    rw [zero_add, mul_comm k (newtonianConst N)] at hsum
    refine hsum.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    dsimp only
    rw [hu_eq x (mem_compl_singleton_iff.mp hx)]
    ring
  exact ⟨hbounds, hu_pos, hu_nn, hu_meas, hu_rpow_int, hu_riesz, hu_eq, hu_cont, hfu_loc,
    hfu_far, hu_dist, hu_pole⟩

/-- Properties of `minimalSingularSol` given a valid `supersolProfile` supersolution: barrier
bounds, strict positivity, `u_k^p ∈ L¹(ℝ^N)`, distributional Dirac solution, Green potential
representation, classical punctured solution (`C²` away from `0`), and pole asymptotic
Eq. (1.10). -/
theorem minimalSingularSol_props_of_supersol {N : ℕ} (hN : 3 ≤ N)
    {α p q τ a₀ r₀ τ₀ k : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p)
    (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2)) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hτ_low : 2 - (N : ℝ) < τ) (hτ_neg : τ < 0) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hτ₀_le : τ₀ ≤ 2 - (N : ℝ)) (hτ₀p : τ₀ * p < -(N : ℝ)) (hk₀ : 0 < k)
    (hsup : IsClassicalPuncturedChoquardSupersol α p q
      (supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k))) :
    let w := supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k)
    let u_k := minimalSingularSol N α p q k
    (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → k * greenKernel x ≤ u_k x ∧ u_k x ≤ w x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u_k x) ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u_k y ^ p) volume ∧
      IsDistributionalDiracChoquardSol α p q k u_k ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
        u_k x = greenPotential (fun y ↦
          rieszPotentialReal α (fun z ↦ u_k z ^ p) y * u_k y ^ q) x + k * greenKernel x) ∧
      IsClassicalPuncturedChoquardSol α p q u_k ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ u_k x * ‖x‖ ^ ((N : ℝ) - 2))
        (𝓝[≠] 0) (𝓝 (newtonianConst N * k)) := by
  obtain ⟨hbounds, hu_pos, hu_nn, _, hu_rpow_int, hu_riesz, hu_eq, hu_cont, hfu_loc,
      hfu_far, hu_dist, hu_pole⟩ :=
    minimalSingularSol_props_base hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low hτ_neg ha₀ hr₀ hτ₀_le hτ₀p
      hk₀ hsup
  let u_k := minimalSingularSol N α p q k
  have hu_bdd_U : ∀ x₀ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))), ∃ r > 0, ∃ C : ℝ,
      ball x₀ r ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
      ∀ᵐ y ∂volume.restrict (ball x₀ r), |u_k y| ≤ C := fun x₀ hx₀ ↦ by
    have hx₀_ne : x₀ ≠ 0 := mem_compl_singleton_iff.mp hx₀
    let r : ℝ := ‖x₀‖ / 2
    have hr : 0 < r := half_pos (norm_pos_iff.mpr hx₀_ne)
    have hsub : closedBall x₀ r ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun y hy ↦
      mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
        have := norm_sub_norm_le x₀ y; have := mem_closedBall_iff_norm.mp hy
        rw [norm_sub_rev] at this; dsimp [r] at *; linarith))
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn (hu_cont.mono hsub)
    refine ⟨r, hr, C, ball_subset_closedBall.trans hsub, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simpa [Real.norm_eq_abs] using hC y (ball_subset_closedBall hy)
  obtain ⟨hu_cd2, hu_pde⟩ := contDiffOn_two_of_eqOn_greenPotential_add hN hα₀ hαN hp₀ hq₀ hq₁
    isOpen_compl_singleton (contDiffOn_const.mul (contDiffOn_greenKernel.of_le
      (WithTop.coe_le_coe.mpr le_top))) (fun y hy ↦ (hu_pos y hy).le) (Or.inl hu_rpow_int)
    hu_bdd_U hfu_loc hfu_far fun x hx ↦ hu_eq x (mem_compl_singleton_iff.mp hx)
  have hu_class : IsClassicalPuncturedChoquardSol α p q u_k := by
    rw [isClassicalPuncturedChoquardSol_iff]
    refine ⟨hu_cd2, hu_riesz, fun x hx ↦ ?_, hu_dist.tendsto_zero⟩
    have hker_at : ContDiffAt ℝ 2 (greenKernel (N := N)) x := contDiffAt_greenKernel hx 2
    have hΔk : Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ k * greenKernel y) x =
        k * greenKernel x := by
      have hsm : (fun y : EuclideanSpace ℝ (Fin N) ↦ k * greenKernel y) =
          k • (greenKernel (N := N)) := funext fun y ↦ by simp [smul_eq_mul]
      rw [hsm, laplacian_smul k hker_at, smul_eq_mul, laplacian_greenKernel hx]
    have h1 := hu_pde x (mem_compl_singleton_iff.mpr hx)
    rw [hΔk] at h1
    linarith
  exact ⟨hbounds, hu_pos, hu_rpow_int, hu_dist, hu_eq, hu_class, hu_pole⟩

end IterationAndExistence

section Minimality

private lemma tendsto_convolution_normedBump_cocompact {N : ℕ}
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh_loc : LocallyIntegrable h volume)
    (hh_tend : Tendsto h (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0))
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N))) :
    Tendsto (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h)
      (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
  rw [tendsto_cocompact_iff_forall_norm_le]
  intro ε hε
  obtain ⟨R₀, _, hR₀⟩ := tendsto_cocompact_iff_forall_norm_le.mp hh_tend (ε / 2) (half_pos hε)
  let ψ := φ.normed volume
  refine ⟨R₀ + φ.rOut, add_pos (by positivity) φ.rOut_pos, fun x hx ↦ ?_⟩
  have hint : Integrable (fun t ↦ ψ t * h (x - t)) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.contDiff_normed (n := (0 : ℕ∞))).continuous hh_loc x
  calc |(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x - 0|
      = |∫ t, ψ t * h (x - t)| := by
        simp only [sub_zero, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    _ ≤ ∫ t, |ψ t * h (x - t)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, (ε / 2) * ψ t := by
        refine integral_mono hint.abs (φ.integrable_normed.const_mul (ε / 2)) fun t ↦ ?_
        by_cases ht : t ∈ ball (0 : EuclideanSpace ℝ (Fin N)) φ.rOut
        · have hnorm_t : ‖t‖ < φ.rOut := mem_ball_zero_iff.mp ht
          have hxt : R₀ ≤ ‖x - t‖ := by
            have htri := norm_add_le (x - t) t; rw [sub_add_cancel] at htri; linarith
          have hh_le := (hR₀ (x - t) hxt).le
          rw [sub_zero] at hh_le
          rw [abs_mul, abs_of_nonneg (φ.nonneg_normed t), mul_comm (ε / 2)]
          exact mul_le_mul_of_nonneg_left hh_le (φ.nonneg_normed t)
        · have h0 : ψ t = 0 := by
            rw [← Function.notMem_support, φ.support_normed_eq]; exact ht
          simp [h0]
    _ = ε / 2 := by rw [integral_const_mul, φ.integral_normed, mul_one]
    _ < ε := half_lt_self hε

private lemma greenPotential_add_le_ae_of_subsol {N : ℕ} (hN : 3 ≤ N)
    {u f_u g : EuclideanSpace ℝ (Fin N) → ℝ} (hu_loc : LocallyIntegrable u volume)
    (hf_loc : LocallyIntegrable f_u volume)
    (hu_tend : Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0)) {k : ℝ}
    (hu_dist : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ x : EuclideanSpace ℝ (Fin N), (u x * (-Δ ξ x) + u x * ξ x - f_u x * ξ x) = k * ξ 0)
    {R : ℝ} (hR : 0 < R) (hg_int : Integrable g volume)
    (hg_supp : ∀ y : EuclideanSpace ℝ (Fin N), R < ‖y‖ → g y = 0)
    (hg_le : ∀ᵐ y ∂volume, g y ≤ f_u y) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, greenPotential g x + k * greenKernel x ≤ u x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := (dim_propsM hN).2.2.2.2
  let w_g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x - greenPotential g x - k * greenKernel x
  suffices hw_nn : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ w_g x from
    hw_nn.mono fun x hx ↦ by dsimp [w_g] at hx; linarith
  have hgp_loc : LocallyIntegrable (greenPotential g) volume :=
    (greenPotential_integrable_of_integrable hg_int).2.1.locallyIntegrable
  have hw_loc : LocallyIntegrable w_g volume :=
    (hu_loc.sub hgp_loc).sub ((integrable_greenKernel (N := N)).const_mul k).locallyIntegrable
  have hgp_tend : Tendsto (greenPotential g) (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
    rw [tendsto_cocompact_iff_forall_norm_le]
    intro ε hε
    let Ig : ℝ := ∫ y, |g y|
    have hIg_nn : 0 ≤ Ig := integral_nonneg fun _ ↦ abs_nonneg _
    let δ : ℝ := ε / (2 * (Ig + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨R₁, _, hR₁⟩ :=
      tendsto_cocompact_iff_forall_norm_le.mp (tendsto_greenKernel_atTop hN) δ hδ
    refine ⟨max (R₁ + R) (R + 1), by positivity, fun x hx ↦ ?_⟩
    have hx1 : R₁ + R ≤ ‖x‖ := (le_max_left _ _).trans hx
    have hbd : ∀ y : EuclideanSpace ℝ (Fin N), |greenKernel (x - y) * g y| ≤ δ * |g y| :=
      fun y ↦ by
        by_cases hy : R < ‖y‖
        · simp [hg_supp y hy]
        · push Not at hy
          have hxy : R₁ ≤ ‖x - y‖ := by
            have htri := norm_add_le (x - y) y; rw [sub_add_cancel] at htri; linarith
          have hky := hR₁ (x - y) hxy
          rw [sub_zero, abs_of_nonneg (greenKernel_nonneg _)] at hky
          rw [abs_mul, abs_of_nonneg (greenKernel_nonneg _)]
          exact mul_le_mul_of_nonneg_right hky.le (abs_nonneg _)
    have hint_x : Integrable (fun y ↦ greenKernel (x - y) * g y) volume :=
      (hg_int.abs.const_mul δ).mono'
        ((measurable_greenKernel.comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          hg_int.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hbd y)
    rw [sub_zero]
    calc |greenPotential g x| ≤ ∫ y, |greenKernel (x - y) * g y| := by
          rw [greenPotential_def]; exact abs_integral_le_integral_abs
      _ ≤ ∫ y, δ * |g y| := integral_mono hint_x.abs (hg_int.abs.const_mul δ) hbd
      _ = δ * Ig := integral_const_mul _ _
      _ = ε / 2 * (Ig / (Ig + 1)) := by
          dsimp [δ]; field_simp [(by linarith : Ig + 1 ≠ 0)]
      _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).mpr (by linarith)) (half_pos hε).le
      _ < ε := by rw [mul_one]; exact half_lt_self hε
  have hw_tend : Tendsto w_g (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
    have h1 := (hu_tend.sub hgp_tend).sub ((tendsto_greenKernel_atTop hN).const_mul k)
    simpa only [sub_zero, mul_zero] using h1
  have hw_dist_nn : ∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ ξ → HasCompactSupport ξ → (∀ y, 0 ≤ ξ y) →
      0 ≤ ∫ x : EuclideanSpace ℝ (Fin N), w_g x * (-Δ ξ x + ξ x) := by
    intro ξ hξ hξc hξ_nn
    have hξ2 : ContDiff ℝ 2 ξ := hξ.of_le (by simp)
    let ψ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -Δ ξ x + ξ x
    have hψ_cont : Continuous ψ := hξ2.continuous_laplacian.neg.add hξ.continuous
    have hψ_supp : HasCompactSupport ψ := hξc.laplacian.neg.add hξc
    have hint_u := integrable_mul_of_locM hu_loc hψ_cont hψ_supp
    have hint_gp := integrable_mul_of_locM hgp_loc hψ_cont hψ_supp
    have hint_ker := integrable_mul_of_locM
      ((integrable_greenKernel (N := N)).const_mul k).locallyIntegrable hψ_cont hψ_supp
    have hint_u1 := integrable_mul_of_locM hu_loc hξ2.continuous_laplacian.neg hξc.laplacian.neg
    have hint_u2 := integrable_mul_of_locM hu_loc hξ.continuous hξc
    have hint_fu := integrable_mul_of_locM hf_loc hξ.continuous hξc
    have hint_g := integrable_mul_of_locM hg_int.locallyIntegrable hξ.continuous hξc
    have h1 : ∫ x, u x * ψ x = (∫ x, f_u x * ξ x) + k * ξ 0 := by
      have hs1 : ∫ x, (u x * (-Δ ξ x) + u x * ξ x - f_u x * ξ x) =
          ((∫ x, u x * (-Δ ξ x)) + ∫ x, u x * ξ x) - ∫ x, f_u x * ξ x :=
        (integral_sub (hint_u1.add hint_u2) hint_fu).trans
          (by congr 1; exact integral_add hint_u1 hint_u2)
      calc ∫ x, u x * ψ x = ∫ x, (u x * (-Δ ξ x) + u x * ξ x) :=
            integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [ψ]; ring)
        _ = (∫ x, u x * (-Δ ξ x)) + ∫ x, u x * ξ x := integral_add hint_u1 hint_u2
        _ = (∫ x, (u x * (-Δ ξ x) + u x * ξ x - f_u x * ξ x)) + ∫ x, f_u x * ξ x := by linarith
        _ = (∫ x, f_u x * ξ x) + k * ξ 0 := by linarith [hu_dist ξ hξ hξc]
    have h2 : ∫ x, greenPotential g x * ψ x = ∫ y, g y * ξ y :=
      integral_greenPotential_mul_neg_laplacian_add_of_split (f₂ := 0) (M := 0)
        (fun y ↦ by simp) hg_int aestronglyMeasurable_zero (ae_of_all _ fun _ ↦ by simp) hξ2 hξc
    have h3 : ∫ x, (k * greenKernel x) * ψ x = k * ξ 0 := by
      rw [show (fun x ↦ (k * greenKernel x) * ψ x) = fun x ↦ k * (greenKernel x * ψ x) from
        funext fun x ↦ by ring, integral_const_mul,
        integral_greenKernel_mul_neg_laplacian_add hξ2 hξc]
    have h_diff : ∫ x, w_g x * ψ x = ∫ x, (f_u x - g x) * ξ x := by
      calc ∫ x, w_g x * ψ x = ∫ x, ((u x * ψ x - greenPotential g x * ψ x) -
            (k * greenKernel x) * ψ x) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [w_g]; ring)
        _ = ((∫ x, u x * ψ x) - ∫ x, greenPotential g x * ψ x) -
            ∫ x, (k * greenKernel x) * ψ x := by
          have hs1 := integral_sub hint_u hint_gp
          have hs2 := integral_sub (hint_u.sub hint_gp) hint_ker
          simp only [Pi.sub_apply] at hs1 hs2
          rw [hs2, hs1]
        _ = (∫ x, f_u x * ξ x) - ∫ y, g y * ξ y := by rw [h1, h2, h3]; ring
        _ = ∫ x, (f_u x * ξ x - g x * ξ x) := (integral_sub hint_fu hint_g).symm
        _ = ∫ x, (f_u x - g x) * ξ x :=
          integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [h_diff]
    exact integral_nonneg_of_ae (hg_le.mono fun x hx ↦
      mul_nonneg (sub_nonneg.mpr hx) (hξ_nn x))
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := fun m ↦
    ⟨1 / ((m : ℝ) + 1), 2 / ((m : ℝ) + 1), by positivity, by gcongr; norm_num⟩
  have hconv_nn : ∀ m : ℕ, ∀ x : EuclideanSpace ℝ (Fin N),
      0 ≤ ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_g) x := fun m x ↦ by
    let ψ := (φ m).normed volume
    have hψ_cd : ContDiff ℝ ∞ ψ := (φ m).contDiff_normed
    have hψ_supp : HasCompactSupport ψ := (φ m).hasCompactSupport_normed
    have hψ_nn : ∀ z, 0 ≤ ψ z := (φ m).nonneg_normed
    have hψ_neg : ∀ z, ψ (-z) = ψ z := (φ m).normed_neg
    let wm := ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_g
    have hwm_cd : ContDiff ℝ ∞ wm := hψ_supp.contDiff_convolution_left _ hψ_cd hw_loc
    have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
        ContinuousLinearMap.lsmul ℝ ℝ := by ext; simp
    have hwm_eq_flip : wm = w_g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ := funext fun z ↦ by
      rw [show wm = ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_g from rfl,
        ← convolution_flip, hflip]
    have hwm_super : ∀ z : EuclideanSpace ℝ (Fin N), Δ wm z ≤ 1 * wm z := fun z ↦ by
      have hΔ : Δ wm = w_g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Δ ψ := by
        rw [hwm_eq_flip]
        exact HasCompactSupport.laplacian_convolution_right _ hψ_supp hw_loc
          (hψ_cd.of_le (by simp))
      let ξ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ψ (z - y)
      have hξ_eq : ξ = fun y ↦ ψ (y - z) := funext fun y ↦ by
        dsimp [ξ]; rw [← hψ_neg (z - y), neg_sub]
      have hξ_cd : ContDiff ℝ ∞ ξ := hψ_cd.comp (contDiff_const.sub contDiff_id)
      have hξ_supp : HasCompactSupport ξ := by
        rw [hξ_eq]; exact hψ_supp.comp_homeomorph (Homeomorph.subRight z)
      have hΔξ : ∀ y, Δ ξ y = Δ ψ (z - y) := fun y ↦ by
        rw [hξ_eq]
        have h1 := congrFun (laplacian_comp_add_right ψ (-z)) y
        let e_neg : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
          { toFun := fun w ↦ -w, invFun := fun w ↦ -w, map_add' := neg_add,
            map_smul' := fun c w ↦ (smul_neg c w).symm,
            left_inv := neg_neg, right_inv := neg_neg, norm_map' := norm_neg }
        have hΔneg : Δ ψ (-(z - y)) = Δ ψ (z - y) := by
          have h2 := congrFun (laplacian_comp_linearIsometryEquiv_right e_neg ψ) (z - y)
          have hcomp_e : ψ ∘ e_neg = ψ := funext hψ_neg
          rw [hcomp_e] at h2; exact h2.symm
        rw [show y + -z = -(z - y) by abel] at h1; simpa [sub_eq_add_neg] using h1.trans hΔneg
      have hint1 := integrable_mul_of_locM hw_loc (hξ_cd.of_le (by simp)).continuous_laplacian.neg
        hξ_supp.laplacian.neg
      have hint2 := integrable_mul_of_locM hw_loc hξ_cd.continuous hξ_supp
      have hcalc : -Δ wm z + wm z = ∫ y, w_g y * (-Δ ξ y + ξ y) := by
        rw [hΔ, hwm_eq_flip]
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        calc -(∫ y, w_g y * Δ ψ (z - y)) + ∫ y, w_g y * ψ (z - y)
            = (∫ y, w_g y * (-Δ ξ y)) + ∫ y, w_g y * ξ y := by
              rw [← integral_neg]; congr 1
              exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hΔξ y, mul_neg])
          _ = ∫ y, (w_g y * (-Δ ξ y) + w_g y * ξ y) := (integral_add hint1 hint2).symm
          _ = ∫ y, w_g y * (-Δ ξ y + ξ y) := integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      have h0 : 0 ≤ -Δ wm z + wm z := by
        rw [hcalc]; exact hw_dist_nn ξ hξ_cd hξ_supp fun y ↦ hψ_nn (z - y)
      linarith
    have hwm_tend : Tendsto wm (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) :=
      tendsto_convolution_normedBump_cocompact hw_loc hw_tend (φ m)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨R₁, _, hR₁⟩ := tendsto_cocompact_iff_forall_norm_le.mp hwm_tend ε hε
    let M : ℝ := max R₁ (‖x‖ + 1)
    have hM_nn : 0 ≤ M := by positivity
    have h_ge := TauCeti.ge_of_laplacian_le_mul_ge_frontier (c := fun _ ↦ (1 : ℝ)) (f := wm)
      (m := -ε) (isCompact_closedBall 0 M) (by linarith) hwm_cd.continuous.continuousOn
      (fun y _ ↦ (hwm_cd.of_le (by simp)).contDiffAt) (fun _ _ ↦ zero_le_one)
      (fun y _ ↦ hwm_super y) (fun y hy ↦ by
        have hy_cl : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) M := by
          simpa [isClosed_closedBall.closure_eq] using hy.1
        have hy_not_ball : y ∉ ball (0 : EuclideanSpace ℝ (Fin N)) M := fun h ↦
          hy.2 (interior_maximal ball_subset_closedBall isOpen_ball h)
        have hy_ge : M ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hy_not_ball
        have hy_R₁ : R₁ ≤ ‖y‖ := (le_max_left R₁ (‖x‖ + 1)).trans hy_ge
        have h_abs := hR₁ y hy_R₁
        rw [sub_zero, abs_lt] at h_abs
        exact h_abs.1.le)
      (mem_closedBall_zero_iff.mpr ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)))
    linarith
  have hphi_zero : Tendsto (fun m : ℕ ↦ (φ m).rOut) atTop (𝓝 0) := by
    rw [show (fun m : ℕ ↦ (φ m).rOut) = fun m : ℕ ↦ 2 / ((m : ℝ) + 1) from rfl]
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hball_ae : ∀ k_rad : ℕ,
      ∀ᵐ x ∂volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin N)) (k_rad : ℝ)),
        0 ≤ w_g x := fun k_rad ↦ by
    let K : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 (k_rad : ℝ)
    have hK_cp : IsCompact K := isCompact_closedBall 0 (k_rad : ℝ)
    have ht := TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hphi_zero hw_loc hK_cp
    have hle : ∀ m : ℕ, ∫⁻ x in K, ‖max (-w_g x) 0‖ₑ ≤
        ∫⁻ x in K, ‖((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_g) x -
          w_g x‖ₑ := fun m ↦ by
      refine setLIntegral_mono_ae' hK_cp.measurableSet (ae_of_all _ fun x _ ↦ ?_)
      have hwm_nn := hconv_nn m x
      have h_real : |max (-w_g x) 0| ≤
          |((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w_g) x - w_g x| := by
        rw [abs_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (abs_nonneg _)
        linarith [le_abs_self (((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          w_g) x - w_g x)]
      simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal h_real
    have hconst_tend : Tendsto (fun _ : ℕ ↦ ∫⁻ x in K, ‖max (-w_g x) 0‖ₑ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ ↦ bot_le) hle
    have hzero : ∫⁻ x in K, ‖max (-w_g x) 0‖ₑ = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hconst_tend
    have hm_neg : AEStronglyMeasurable (fun x ↦ max (-w_g x) 0) (volume.restrict K) :=
      (hw_loc.aestronglyMeasurable.neg.sup aestronglyMeasurable_const).restrict
    rw [lintegral_eq_zero_iff' hm_neg.eNorm] at hzero
    filter_upwards [hzero] with x hx
    have hmax0 : max (-w_g x) 0 = 0 := by simpa using hx
    linarith [le_max_left (-w_g x) 0]
  have hae_all : ∀ᵐ x ∂volume, ∀ k_rad : ℕ,
      x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (k_rad : ℝ) → 0 ≤ w_g x :=
    ae_all_iff.mpr fun k_rad ↦ (ae_restrict_iff' measurableSet_closedBall).mp (hball_ae k_rad)
  filter_upwards [hae_all] with x hx
  obtain ⟨k_rad, hk_rad⟩ := exists_nat_ge ‖x‖
  exact hx k_rad (mem_closedBall_zero_iff.mpr hk_rad)

/-- Minimality of `minimalSingularSol` among all a.e. nonnegative distributional Dirac solutions
`IsDistributionalDiracChoquardSol α p q k u`: `u_k ≤ᵐ u`, and if `u` is continuous on `ℝ^N \ {0}`,
then `u_k x ≤ u x` for all `x ≠ 0`. -/
theorem minimalSingularSol_le_of_distributional {N : ℕ} (hN : 3 ≤ N)
    {α p q τ a₀ r₀ τ₀ k : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hp₀ : 0 < p)
    (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2)) (hq₀ : 0 < q) (hτ_low : 2 - (N : ℝ) < τ)
    (hτ_neg : τ < 0) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hτ₀_le : τ₀ ≤ 2 - (N : ℝ))
    (hτ₀p : τ₀ * p < -(N : ℝ)) (hk₀ : 0 < k)
    (hsup : IsClassicalPuncturedChoquardSupersol α p q
      (supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k)))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDistributionalDiracChoquardSol α p q k u)
    (hu_nn : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ u x) :
    (∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, minimalSingularSol N α p q k x ≤ u x) ∧
      (ContinuousOn u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) →
        ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → minimalSingularSol N α p q k x ≤ u x) := by
  obtain ⟨hNpos, _, _, _, _⟩ := dim_propsM hN
  let v := iterSeq N α p q k
  let u_k := minimalSingularSol N α p q k
  have hiter := iterSeq_monotone_and_le_supersol hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low hτ_neg ha₀ hr₀
    hτ₀_le hτ₀p hk₀ hsup
  obtain ⟨_, _, _, _, _, _, _, hu_k_cont, _, _, _, _⟩ := minimalSingularSol_props_base hN hα₀ hαN
    hp₀ hp_crit hq₀ hτ_low hτ_neg ha₀ hr₀ hτ₀_le hτ₀p hk₀ hsup
  let f_u : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
  have hfu_nn : ∀ᵐ y ∂volume, 0 ≤ f_u y := by
    filter_upwards [hu_nn] with y hy
    exact mul_nonneg (rieszPotentialReal_nonneg_of_ae (hu_nn.mono fun z hz ↦
      Real.rpow_nonneg hz p)) (Real.rpow_nonneg hy q)
  have hv_le : ∀ n : ℕ, ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, v n x ≤ u x := by
    intro n
    induction n with
    | zero =>
        have h0 := greenPotential_add_le_ae_of_subsol hN hu.locallyIntegrable
          hu.locallyIntegrable_nonlinearity hu.tendsto_zero (fun ξ hξ hξc ↦ hu.integral_eq hξ hξc)
          one_pos (integrable_zero _ _ _) (fun _ _ ↦ rfl) hfu_nn
        filter_upwards [h0] with x hx
        simpa [v, iterSeq_zero] using hx
    | succ n ih =>
        let f_n : EuclideanSpace ℝ (Fin N) → ℝ :=
          fun y ↦ rieszPotentialReal α (fun z ↦ v n z ^ p) y * v n y ^ q
        obtain ⟨_, _, _, hfn_meas, hfn_nn, _, hfn_loc, _, _, _, _, _, _, _⟩ :=
          choquard_source_props_of_le_supersol hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low hτ_neg ha₀ hr₀
            hτ₀_le hτ₀p hk₀ hsup (measurable_of_continuousOn_compl_zeroM (hiter n).2.2.2.2.1)
            (hiter n).2.1 (hiter n).2.2.2.1
        have hfn_le : ∀ᵐ y ∂volume, f_n y ≤ f_u y := by
          filter_upwards [hu.ae_rieszIntegrable, hu_nn, ih] with y hy_r hy_nn hy_le
          have hIp_le : rieszPotentialReal α (fun z ↦ v n z ^ p) y ≤
              rieszPotentialReal α (fun z ↦ u z ^ p) y :=
            rieszPotentialReal_mono ((measurable_of_continuousOn_compl_zeroM
              (hiter n).2.2.2.2.1).pow_const p).aestronglyMeasurable
              (ae_of_all _ fun z ↦ Real.rpow_nonneg ((hiter n).2.1 z) p)
              (ih.mono fun z hz ↦ Real.rpow_le_rpow ((hiter n).2.1 z) hz hp₀.le) hy_r
          have hvq_le : v n y ^ q ≤ u y ^ q :=
            Real.rpow_le_rpow ((hiter n).2.1 y) hy_le hq₀.le
          exact mul_le_mul hIp_le hvq_le (Real.rpow_nonneg ((hiter n).2.1 y) q)
            (rieszPotentialReal_nonneg_of_ae (hu_nn.mono fun z hz ↦ Real.rpow_nonneg hz p))
        have hg_le_u : ∀ m : ℕ, ∀ᵐ x ∂volume,
            greenPotential ((ball (0 : EuclideanSpace ℝ (Fin N)) ((m : ℝ) + 1)).indicator f_n) x +
              k * greenKernel x ≤ u x := fun m ↦ by
          let B : Set (EuclideanSpace ℝ (Fin N)) := ball 0 ((m : ℝ) + 1)
          have hB_int : Integrable (B.indicator f_n) volume :=
            ((hfn_loc.integrableOn_isCompact (isCompact_closedBall 0 ((m : ℝ) + 1))).mono_set
              ball_subset_closedBall).integrable_indicator measurableSet_ball
          have hB_supp : ∀ y : EuclideanSpace ℝ (Fin N), (m : ℝ) + 1 < ‖y‖ →
              B.indicator f_n y = 0 := fun y hy ↦
            Set.indicator_of_notMem (by simpa [B, mem_ball_zero_iff, not_lt] using hy.le) f_n
          have hB_le : ∀ᵐ y ∂volume, B.indicator f_n y ≤ f_u y := by
            filter_upwards [hfn_le, hfu_nn] with y hy1 hy2
            by_cases hyB : y ∈ B
            · rwa [Set.indicator_of_mem hyB]
            · rwa [Set.indicator_of_notMem hyB]
          exact greenPotential_add_le_ae_of_subsol hN hu.locallyIntegrable
            hu.locallyIntegrable_nonlinearity hu.tendsto_zero
            (fun ξ hξ hξc ↦ hu.integral_eq hξ hξc) (by positivity) hB_int hB_supp hB_le
        filter_upwards [ae_all_iff.mpr hg_le_u, ae_ne_zeroM hNpos] with x hx_m hx0
        have hgp_tend : Tendsto (fun m : ℕ ↦ greenPotential
            ((ball (0 : EuclideanSpace ℝ (Fin N)) ((m : ℝ) + 1)).indicator f_n) x) atTop
            (𝓝 (greenPotential f_n x)) := by
          simp_rw [greenPotential_def]
          refine tendsto_integral_of_dominated_convergence
            (bound := fun y ↦ greenKernel (x - y) * f_n y) ?_
            ((isGreenIntegrableAt_iff _ _).mp ((hiter n).2.2.2.2.2.2.1 x hx0)) ?_ ?_
          · intro m
            exact ((measurable_greenKernel.comp
              (measurable_const.sub measurable_id)).mul
              (hfn_meas.indicator measurableSet_ball)).aestronglyMeasurable
          · intro m
            refine ae_of_all _ fun y ↦ ?_
            have hind_nn :
                0 ≤ (ball (0 : EuclideanSpace ℝ (Fin N)) ((m : ℝ) + 1)).indicator f_n y :=
              Set.indicator_nonneg (fun z _ ↦ hfn_nn z) y
            rw [Real.norm_of_nonneg (mul_nonneg (greenKernel_nonneg _) hind_nn)]
            exact mul_le_mul_of_nonneg_left
              (by by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ((m : ℝ) + 1)
                  · rw [Set.indicator_of_mem hy]
                  · rw [Set.indicator_of_notMem hy]; exact hfn_nn y)
              (greenKernel_nonneg _)
          · refine ae_of_all _ fun y ↦ ?_
            obtain ⟨m₀, hm₀⟩ := exists_nat_gt ‖y‖
            refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
            have hy_mem : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ((m : ℝ) + 1) := by
              rw [mem_ball_zero_iff]
              have hm_real : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              linarith
            simp only [Set.indicator_of_mem hy_mem]
        have h_lim : Tendsto (fun m : ℕ ↦ greenPotential
            ((ball (0 : EuclideanSpace ℝ (Fin N)) ((m : ℝ) + 1)).indicator f_n) x +
              k * greenKernel x) atTop (𝓝 (v (n + 1) x)) := by
          simpa only [v, iterSeq_succ] using hgp_tend.add_const (k * greenKernel x)
        exact le_of_tendsto h_lim (Eventually.of_forall hx_m)
  have hu_k_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, u_k x ≤ u x := by
    filter_upwards [ae_all_iff.mpr hv_le, ae_ne_zeroM hNpos] with x hx _
    dsimp only [u_k]; rw [minimalSingularSol_def]; exact ciSup_le hx
  refine ⟨hu_k_ae, fun hu_cont x hx ↦ ?_⟩
  exact le_on_open_of_ae_le isOpen_compl_singleton hu_k_cont hu_cont hu_k_ae x
    (mem_compl_singleton_iff.mpr hx)

end Minimality

section MainExistenceTheorem

private lemma tauZero_mul_lt_neg_dimM {N : ℕ} (hN : 3 ≤ N) {α p q : ℝ}
    (hp₀ : 0 < p) (hq₁ : q < 1) (hreg : IsStrictSubcriticalExistRegime N α p q) :
    tauZero N α q * p < -(N : ℝ) := by
  obtain ⟨_, _, hN0, _, _⟩ := dim_propsM hN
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

/-- Theorem 1.3, existence, regularity, pole asymptotic, exterior `tauZero`
bounds, and minimality: in the strict subcritical existence regime `(1 - α / N) * p + q > 1`
and `p + q < (N + α) / (N - 2)` with `0 < α < N`, `0 < p < N / (N - 2)`, `0 < q < 1`, there
exist `kStar > 0` and `C_w > 0` such that for every `0 < k < kStar`, `minimalSingularSol N α p q k`
is a positive distributional Dirac solution and classical punctured solution with `u_k^p ∈ L¹`,
pole asymptotic Eq. (1.10), exterior `tauZero` lower and upper bounds (`C_w * k ‖x‖^τ₀`), and
minimality among nonnegative distributional solutions. -/
theorem exists_minimal_singular_sol_of_strictSubcritical {N : ℕ} (hN : 3 ≤ N)
    {α p q : ℝ} (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hp_crit : p < (N : ℝ) / ((N : ℝ) - 2))
    (hq₀ : 0 < q) (hq₁ : q < 1)
    (hreg : IsStrictSubcriticalExistRegime N α p q) :
    ∃ kStar > 0, ∃ C_w > 0, ∀ k : ℝ, 0 < k → k < kStar →
      let u_k := minimalSingularSol N α p q k
      IsDistributionalDiracChoquardSol α p q k u_k ∧
      IsClassicalPuncturedChoquardSol α p q u_k ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 < u_k x) ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u_k y ^ p) volume ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ u_k x * ‖x‖ ^ ((N : ℝ) - 2))
        (𝓝[≠] 0) (𝓝 (newtonianConst N * k)) ∧
      (∃ b₀ > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
        b₀ * ‖x‖ ^ tauZero N α q ≤ u_k x) ∧
      (∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
        u_k x ≤ C * ‖x‖ ^ tauZero N α q) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
        u_k x ≤ C_w * k * ‖x‖ ^ tauZero N α q) ∧
      (∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
        IsDistributionalDiracChoquardSol α p q k u →
        (∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ u x) →
        ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, u_k x ≤ u x) ∧
      (∀ u : EuclideanSpace ℝ (Fin N) → ℝ,
        IsDistributionalDiracChoquardSol α p q k u →
        ContinuousOn u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) →
        (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x) →
        ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → u_k x ≤ u x) := by
  obtain ⟨hNpos, hN3, _, _, _⟩ := dim_propsM hN
  let hi : ℝ := min 0 (2 + α - ((N : ℝ) - 2) * (p + q))
  let τ : ℝ := (2 - (N : ℝ) + hi) / 2
  have hlow_lt_hi : 2 - (N : ℝ) < hi := by
    have hpq : p + q < ((N : ℝ) + α) / ((N : ℝ) - 2) :=
      ((isStrictSubcriticalExistRegime_iff N α p q).mp hreg).2
    have hN2 : 0 < (N : ℝ) - 2 := by linarith
    have hmul : ((N : ℝ) - 2) * (p + q) < (N : ℝ) + α :=
      (mul_lt_mul_of_pos_left hpq hN2).trans_eq (mul_div_cancel₀ _ hN2.ne')
    exact lt_min (by linarith) (by linarith)
  have hτ_low : 2 - (N : ℝ) < τ := by dsimp [τ]; linarith
  have hτ_high : τ < hi := by dsimp [τ]; linarith
  have hτ_neg : τ < 0 := lt_of_lt_of_le hτ_high (min_le_left _ _)
  let τ₀ : ℝ := tauZero N α q
  let r₀ : ℝ := 2 * Real.sqrt (τ₀ * (τ₀ - 1))
  have hτ₀_le : τ₀ ≤ 2 - (N : ℝ) := tauZero_le_two_sub_dim N α q
  have hτ₀_neg : τ₀ < 0 := tauZero_neg hN α q
  have hprod_pos : 0 < τ₀ * (τ₀ - 1) := by nlinarith
  have hr₀ : 0 < r₀ := mul_pos two_pos (Real.sqrt_pos.mpr hprod_pos)
  have hτ₀p : τ₀ * p < -(N : ℝ) := tauZero_mul_lt_neg_dimM hN hp₀ hq₁ hreg
  obtain ⟨a₀, ha₀, t₀, ht₀, hsup_all⟩ :=
    exists_supersol_threshold_of_strictSubcritical hN hα₀ hαN hp₀ hp_crit hq₀ hq₁ hreg
      hτ_low hτ_high
  obtain ⟨C₁, hC₁, hdec₁⟩ :=
    exists_supersolProfile_le_const_mul_norm_rpow_tauZero (N := N) hN hτ_neg ha₀ hr₀ hτ₀_neg
      one_pos
  have hcN : 0 < newtonianConst N := newtonianConst_pos hN
  refine ⟨t₀ / newtonianConst N, div_pos ht₀ hcN, newtonianConst N * C₁, mul_pos hcN hC₁,
    fun k hk₀ hk_lt ↦ ?_⟩
  have hle_t₀ : newtonianConst N * k ≤ t₀ := by
    calc newtonianConst N * k ≤ newtonianConst N * (t₀ / newtonianConst N) :=
          mul_le_mul_of_nonneg_left hk_lt.le hcN.le
      _ = t₀ := mul_div_cancel₀ t₀ hcN.ne'
  have hsup := hsup_all (newtonianConst N * k) (mul_pos hcN hk₀) hle_t₀
  obtain ⟨hbounds, hu_pos, hu_rpow_int, hu_dist, _, hu_class, hu_pole⟩ :=
    minimalSingularSol_props_of_supersol hN hα₀ hαN hp₀ hp_crit hq₀ hq₁ hτ_low hτ_neg ha₀ hr₀
      hτ₀_le hτ₀p hk₀ hsup
  let u_k := minimalSingularSol N α p q k
  have hne : ∃ x₀ : EuclideanSpace ℝ (Fin N), x₀ ≠ 0 ∧ u_k x₀ ≠ 0 := by
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hNpos⟩ 1
    have he₀ : e₀ ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp ⟨0, hNpos⟩) h
      simp [e₀] at h0
    exact ⟨e₀, he₀, (hu_pos e₀ he₀).ne'⟩
  have hlow := exists_lower_bound_tauZero hN hαN hp₀ hq₀ hq₁ hu_class
    (fun x hx ↦ (hu_pos x hx).le) hne
  have hup : ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ ‖x‖ →
      u_k x ≤ (newtonianConst N * C₁) * k * ‖x‖ ^ τ₀ := fun x hx1 ↦ by
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hscale : supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k) x =
        (newtonianConst N * k) * supersolProfile N τ a₀ r₀ τ₀ 1 x := by
      simp only [supersolProfile_def, one_mul, mul_assoc]
    calc u_k x ≤ supersolProfile N τ a₀ r₀ τ₀ (newtonianConst N * k) x := (hbounds x hx0).2
      _ = (newtonianConst N * k) * supersolProfile N τ a₀ r₀ τ₀ 1 x := hscale
      _ ≤ (newtonianConst N * k) * (C₁ * ‖x‖ ^ τ₀) :=
          mul_le_mul_of_nonneg_left (hdec₁ x hx1) (mul_pos hcN hk₀).le
      _ = (newtonianConst N * C₁) * k * ‖x‖ ^ τ₀ := by ring
  refine ⟨hu_dist, hu_class, hu_pos, hu_rpow_int, hu_pole, hlow,
    ⟨(newtonianConst N * C₁) * k, mul_pos (mul_pos hcN hC₁) hk₀, hup⟩, hup,
    fun u hu hu_nn ↦ (minimalSingularSol_le_of_distributional hN hα₀ hαN hp₀ hp_crit hq₀ hτ_low
      hτ_neg ha₀ hr₀ hτ₀_le hτ₀p hk₀ hsup hu hu_nn).1,
    fun u hu hu_cont hu_nn_pt ↦ (minimalSingularSol_le_of_distributional hN hα₀ hαN hp₀ hp_crit
      hq₀ hτ_low hτ_neg ha₀ hr₀ hτ₀_le hτ₀p hk₀ hsup hu
      ((ae_ne_zeroM hNpos).mono hu_nn_pt)).2 hu_cont⟩

end MainExistenceTheorem

end Papers.arxiv_1610_09062
