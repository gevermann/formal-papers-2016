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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_1610_09062.BootstrapStep
import Papers.arxiv_1610_09062.BrezisLionsHelpers
import Papers.arxiv_1610_09062.Existence
import Papers.arxiv_1610_09062.GreenKernel
import Papers.arxiv_1610_09062.GreenPotential
import Papers.arxiv_1610_09062.SchauderUpgrade
import Papers.arxiv_1610_09062.SingularityClassification
import TauCeti.Topology.MetricSpace.Holder

/-!
# Regularity Bootstrap and Removable Singularity Upgrade (`k = 0`)

This module combines the `L^m(B_2)` Moser–HLS–Young iteration (`BootstrapStep.lean`) with the
`C^{2,γ}` Schauder–Green upgrade (`SchauderUpgrade.lean`) to prove that nonnegative classical
punctured solutions of `-Δ u + u = I_α[u^p] u^q` with zero distributional Dirac mass (`k = 0`)
in the subcritical regime Eq. (1.8) extend to classical `C²(ℝ^N)` whole-space solutions
(Theorem 1.2 part `(ii)`, case `k = 0`) in Huyuan Chen and Feng Zhou, *"Isolated singularities of
positive solutions for Choquard equations in sublinear case"*, `arXiv:1610.09062`, in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `exists_classicalWholeSpace_of_dirac_zero`: `L^m(B_2)` Moser/HLS/Young bootstrap to
  `L^∞(ℝ^N)` and `C²(ℝ^N)` when the Dirac mass vanishes (`k = 0`) in the subcritical regime
  Eq. (1.8) (`p < N / (N - 2)` and `p + q < (N + α) / (N - 2)`).

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Section 3.1 (Eq. (1.9), Proof of Theorem 1.2, case `k = 0`):
  `exists_classicalWholeSpace_of_dirac_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal NNReal

section SubcriticalDiracZeroBootstrap

private lemma dim_propsB {N : ℕ} (hN : 3 ≤ N) :
    0 < N ∧ (3 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = N ∧
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have hNpos : 0 < N := by omega
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨hNpos, hN3, by linarith, by simp,
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hNpos])⟩

private lemma ae_ne_zeroB {N : ℕ} (hN : 0 < N) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin N) ∂volume, z ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  exact compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin N)))

private lemma measurable_of_continuousOn_compl_zeroB {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N)))) :
    Measurable f :=
  measurable_of_restrict_of_restrict_compl (measurableSet_singleton 0) Measurable.of_discrete
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable

/-- Subcritical `L^m(B_2) → L^∞(ℝ^N) → C²(ℝ^N)` regularity bootstrap for `k = 0`:
if `u` is a nonnegative classical punctured solution of `-Δ u + u = I_α[u^p] u^q` in `ℝ^N \ {0}`
in the subcritical Dirac regime Eq. (1.8) (`p < N / (N - 2)`, `p + q < (N + α) / (N - 2)`)
with zero distributional Dirac mass (`k = 0`), and `u^p` satisfies either `(i) u^p ∈ L¹(ℝ^N)` or
`(ii) u^p ∈ L¹_loc(ℝ^N)` with bound `u(x)^p ≤ c₀ ‖x‖^{-ᾱ}` (`ᾱ ∈ (α, N)` for `‖x‖ > 1`), then
there exists a nonnegative classical whole-space solution `u_ext ∈ C²(ℝ^N)` agreeing with `u` on
`ℝ^N \ {0}`. -/
theorem exists_classicalWholeSpace_of_dirac_zero {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ))
    (hp₀ : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hreg : IsSubcriticalDiracRegime N α p q)
    (hu : IsClassicalPuncturedChoquardSol α p q u)
    (hnn : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ u x)
    (hup_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 < c₀ ∧
          ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → u x ^ p ≤ c₀ * ‖x‖ ^ (-αbar)))
    (hu_dirac : IsDistributionalDiracChoquardSol α p q 0 u) :
    ∃ u_ext : EuclideanSpace ℝ (Fin N) → ℝ,
      IsClassicalWholeSpaceChoquardSol α p q u_ext ∧
      (∀ x : EuclideanSpace ℝ (Fin N), 0 ≤ u_ext x) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → u_ext x = u x) := by
  obtain ⟨hNpos, hN3, hN0, hfin, _⟩ := dim_propsB hN
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hN_crit : 1 < (N : ℝ) / ((N : ℝ) - 2) := (one_lt_div hN2).mpr (by linarith)
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ rieszPotentialReal α (fun z ↦ u z ^ p) y * u y ^ q
  let uPos : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ max (u y) 0
  have huPos_eq : ∀ x ≠ 0, uPos x = u x := fun x hx ↦ max_eq_left (hnn x hx)
  have huPos_ae : uPos =ᵐ[volume] u := (ae_ne_zeroB hNpos).mono fun y hy ↦ huPos_eq y hy
  have huPos_nn : ∀ y, 0 ≤ uPos y := fun y ↦ le_max_right _ _
  have huPos_meas : Measurable uPos :=
    measurable_of_continuousOn_compl_zeroB
      (fun x hx ↦ (hu.contDiffOn.continuousOn x hx).sup continuousWithinAt_const)
  have hu_loc : LocallyIntegrable u volume := hu_dirac.locallyIntegrable
  have hf_loc : LocallyIntegrable f volume := hu_dirac.locallyIntegrable_nonlinearity
  obtain ⟨M_f, hM_f_pos, hf_far_pt⟩ :
      ∃ M_f > 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 < ‖x‖ → f x ≤ M_f := by
    rcases hup_decay with hup_int | ⟨hup_loc, αbar, c₀, hαbar₀, hαbarN, hc₀, hup_far⟩
    · exact (locallyIntegrable_and_bdd_far_nonlinearity_of_integrable hN hα₀ hαN hp₀ hq₀ hq₁ hu
        hnn hup_int).2.2.2
    · exact (locallyIntegrable_and_bdd_far_nonlinearity hN hα₀ hαN hp₀ hq₀ hq₁ hu hnn
        hup_loc ⟨αbar, c₀, hαbar₀, hαbarN, hc₀, hup_far⟩).2.2.2
  have hf_far :
      ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |f y| ≤ M := by
    refine ⟨2, M_f, ae_of_all _ fun y hy ↦ ?_⟩
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hf_nn : 0 ≤ f y := mul_nonneg
      (rieszPotentialReal_nonneg_of_ae ((ae_ne_zeroB hNpos).mono fun z hz ↦
        Real.rpow_nonneg (hnn z hz) p))
      (Real.rpow_nonneg (hnn y hy0) q)
    rw [abs_of_nonneg hf_nn]
    exact hf_far_pt y (by linarith)
  have hf_compl2 : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume,
      y ∉ ball (0 : EuclideanSpace ℝ (Fin N)) 2 → |f y| ≤ M_f := by
    refine ae_of_all _ fun y hy ↦ ?_
    have hy2 : 2 ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hy
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hf_nn : 0 ≤ f y := mul_nonneg
      (rieszPotentialReal_nonneg_of_ae ((ae_ne_zeroB hNpos).mono fun z hz ↦
        Real.rpow_nonneg (hnn z hz) p))
      (Real.rpow_nonneg (hnn y hy0) q)
    rw [abs_of_nonneg hf_nn]
    exact hf_far_pt y (by linarith)
  obtain ⟨M_out, hM_out_nn, hu_out⟩ :
      ∃ M_out ≥ 0, ∀ x : EuclideanSpace ℝ (Fin N), 1 / 2 ≤ ‖x‖ → |u x| ≤ M_out := by
    obtain ⟨R₁, _, hR₁⟩ :=
      tendsto_cocompact_iff_forall_norm_le.mp hu.tendsto_zero 1 zero_lt_one
    let R := max R₁ 1
    let K : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 R \ ball 0 (1 / 2)
    have hK_sub : K ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun x hx ↦
      mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
        have h : 1 / 2 ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx.2
        linarith))
    obtain ⟨C_K, hC_K⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).diff
      (isOpen_ball (x := 0) (ε := 1 / 2))).exists_bound_of_continuousOn
      (hu.contDiffOn.continuousOn.mono hK_sub)
    refine ⟨max C_K 1, by positivity, fun x hx ↦ ?_⟩
    by_cases hxR : ‖x‖ ≤ R
    · have hmem : x ∈ K := ⟨mem_closedBall_zero_iff.mpr hxR,
        by simpa [mem_ball_zero_iff, not_lt] using hx⟩
      have hC_x : |u x| ≤ C_K := by simpa [Real.norm_eq_abs] using hC_K x hmem
      exact hC_x.trans (le_max_left _ _)
    · push Not at hxR
      have h1 := hR₁ x ((le_max_left R₁ 1).trans hxR.le)
      rw [sub_zero] at h1
      exact h1.le.trans (le_max_right _ _)
  have hu_far :
      ∃ R M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, R ≤ ‖y‖ → |u y| ≤ M :=
    ⟨1, M_out, ae_of_all _ fun y hy ↦ hu_out y (by linarith)⟩
  have hu_ae_gp : u =ᵐ[volume] greenPotential f := by
    have h := ae_eq_greenPotential_add_const_mul_greenKernel_of_distributional hN hu_loc hf_loc
      hu_far hf_far (k := 0) (fun _ hξ hξc ↦ hu_dirac.integral_eq hξ hξc)
    simpa only [zero_mul, add_zero] using h
  have huPos_ae_gp : uPos =ᵐ[volume] greenPotential f := huPos_ae.trans hu_ae_gp
  have hup_decay' : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 ≤ c₀ ∧
          ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → u y ^ p ≤ c₀ * ‖y‖ ^ (-αbar)) := by
    rcases hup_decay with h | ⟨h1, αbar, c₀, h2, h3, h4, h5⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, αbar, c₀, h2, h3, h4.le, h5⟩
  obtain ⟨C_far, hC_far_nn, hC_far⟩ :=
    exists_rieszPotentialReal_compl_ball4_bdd hN hα₀ hαN hp₀ hnn hup_decay'
  let L_m : ℝ := max (max 1 p)
    (max ((p + q) / (1 + α / (N : ℝ))) ((N : ℝ) * (p + q - 1) / (α + 2)))
  have hL_m_lt : L_m < (N : ℝ) / ((N : ℝ) - 2) := by
    obtain ⟨hpq_crit, hp_crit⟩ := (isSubcriticalDiracRegime_iff N α p q).mp hreg
    have h1 : (p + q) / (1 + α / (N : ℝ)) < (N : ℝ) / ((N : ℝ) - 2) := by
      have h1α : 1 + α / (N : ℝ) = ((N : ℝ) + α) / (N : ℝ) := by field_simp [hN0.ne']
      rw [h1α, div_lt_iff₀ (by positivity)]
      calc p + q < ((N : ℝ) + α) / ((N : ℝ) - 2) := hpq_crit
        _ = (N : ℝ) / ((N : ℝ) - 2) * (((N : ℝ) + α) / (N : ℝ)) := by
            field_simp [hN0.ne', hN2.ne']
    have h2 : (N : ℝ) * (p + q - 1) / (α + 2) < (N : ℝ) / ((N : ℝ) - 2) := by
      rw [div_lt_iff₀ (by positivity)]
      have hsub : p + q - 1 < (α + 2) / ((N : ℝ) - 2) := by
        have : ((N : ℝ) + α) / ((N : ℝ) - 2) - 1 = (α + 2) / ((N : ℝ) - 2) := by
          field_simp [hN2.ne']; ring
        linarith
      calc (N : ℝ) * (p + q - 1)
          < (N : ℝ) * ((α + 2) / ((N : ℝ) - 2)) := mul_lt_mul_of_pos_left hsub hN0
        _ = (N : ℝ) / ((N : ℝ) - 2) * (α + 2) := by ring
    exact max_lt (max_lt hN_crit hp_crit) (max_lt h1 h2)
  let m₀ : ℝ := (L_m + (N : ℝ) / ((N : ℝ) - 2)) / 2
  have hm0_gt_Lm : L_m < m₀ := by dsimp [m₀]; linarith
  have hm0_lt_crit : m₀ < (N : ℝ) / ((N : ℝ) - 2) := by dsimp [m₀]; linarith
  have hm0_gt_1 : 1 < m₀ := ((le_max_left 1 p).trans (le_max_left _ _)).trans_lt hm0_gt_Lm
  have hp_lt_m0 : p < m₀ := ((le_max_right 1 p).trans (le_max_left _ _)).trans_lt hm0_gt_Lm
  have hpq_m0 : (p + q) / m₀ < 1 + α / (N : ℝ) := by
    have h1 : (p + q) / (1 + α / (N : ℝ)) < m₀ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm0_gt_Lm
    rw [div_lt_iff₀ (by positivity : 0 < m₀)]
    calc p + q = (p + q) / (1 + α / (N : ℝ)) * (1 + α / (N : ℝ)) := by
          field_simp [(by positivity : 1 + α / (N : ℝ) ≠ 0)]
      _ < m₀ * (1 + α / (N : ℝ)) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = (1 + α / (N : ℝ)) * m₀ := by ring
  let gap₀ : ℝ := (α + 2) / (N : ℝ) - max 0 ((p + q - 1) / m₀)
  have hgap0_pos : 0 < gap₀ := by
    have h1 : (p + q - 1) / m₀ < (α + 2) / (N : ℝ) := by
      have h0 : (N : ℝ) * (p + q - 1) / (α + 2) < m₀ :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hm0_gt_Lm
      have hmul : (N : ℝ) * (p + q - 1) < m₀ * (α + 2) := (div_lt_iff₀ (by positivity)).mp h0
      rw [div_lt_div_iff₀ (by positivity : 0 < m₀) hN0]
      nlinarith
    dsimp [gap₀]; exact sub_pos.mpr (max_lt (by positivity) h1)
  let δ₀ : ℝ := min (1 / (2 * (N : ℝ))) (gap₀ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (half_pos hgap0_pos)
  have hm_init : MemLp uPos (ENNReal.ofReal m₀)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) :=
    memLp_uPos_ball2_init hN huPos_meas hf_loc hf_compl2 huPos_ae_gp hm0_gt_1.le hm0_lt_crit
  have h_ind : ∀ k : ℕ,
      (∃ C_near ≥ 0, ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2),
        |uPos x| ≤ C_near) ∨
      ∃ inv_m : ℝ, 0 < inv_m ∧ inv_m ≤ 1 / m₀ - (k : ℝ) * δ₀ ∧
        MemLp uPos (ENNReal.ofReal inv_m⁻¹)
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2)) := fun k ↦ by
    induction k with
    | zero =>
        right
        refine ⟨1 / m₀, by positivity, by simp, ?_⟩
        simpa [one_div] using hm_init
    | succ k ih =>
        rcases ih with h_done | ⟨inv_m, hinv_pos, hinv_le_k, hmem_k⟩
        · exact Or.inl h_done
        · have hinv_le : inv_m ≤ 1 / m₀ :=
            hinv_le_k.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg k) hδ₀_pos.le))
          have hstep := bootstrap_step hN hα₀ hαN hp₀ hq₀ hq₁ hm0_gt_1 hp_lt_m0 hpq_m0 rfl
            hδ₀_pos le_rfl hM_out_nn hM_f_pos.le hC_far_nn hinv_pos hinv_le huPos_meas
            huPos_nn huPos_eq hf_loc (fun _ hx ↦ rfl) hf_compl2 hu_out huPos_ae_gp hC_far
            hmem_k
          rcases hstep with h_done | ⟨inv_m_next, hnext_pos, hnext_drop, hnext_mem⟩
          · exact Or.inl h_done
          · right
            refine ⟨inv_m_next, hnext_pos, ?_, hnext_mem⟩
            push_cast; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((1 / m₀) / δ₀)
  obtain ⟨C_near, hC_near_nn, hC_near⟩ : ∃ C_near ≥ 0,
      ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 2), |uPos x| ≤ C_near := by
    rcases h_ind K with h_done | ⟨inv_m, hinv_pos, hinv_le, _⟩
    · exact h_done
    · exfalso
      have h1 : 1 / m₀ < (K : ℝ) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp hK
      linarith
  let C_u : ℝ := max C_near M_out
  have hC_u_nn : 0 ≤ C_u := le_max_of_le_left hC_near_nn
  have hu_bdd_all : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, |u x| ≤ C_u := by
    have h_b2 := (ae_restrict_iff' measurableSet_ball).mp hC_near
    filter_upwards [h_b2, ae_ne_zeroB hNpos] with x hx hx0
    by_cases hx2 : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2
    · rw [← huPos_eq x hx0]; exact (hx hx2).trans (le_max_left _ _)
    · have hge2 : 2 ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx2
      exact (hu_out x (by linarith)).trans (le_max_right _ _)
  let u_ext : EuclideanSpace ℝ (Fin N) → ℝ := greenPotential f
  have hf_nn_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ f y :=
    (ae_ne_zeroB hNpos).mono fun y hy ↦ mul_nonneg
      (rieszPotentialReal_nonneg_of_ae ((ae_ne_zeroB hNpos).mono fun z hz ↦
        Real.rpow_nonneg (hnn z hz) p))
      (Real.rpow_nonneg (hnn y hy) q)
  have hu_ext_nn : ∀ x : EuclideanSpace ℝ (Fin N), 0 ≤ u_ext x :=
    fun x ↦ greenPotential_nonneg_of_ae hf_nn_ae
  have hu_ext_eq : ∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → u_ext x = u x := by
    have hf_bdd_U : ∀ x₀ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))), ∃ r > 0, ∃ C : ℝ,
        ball x₀ r ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
        ∀ᵐ y ∂volume.restrict (ball x₀ r), |f y| ≤ C := fun x₀ hx₀ ↦ by
      have hx₀_ne : x₀ ≠ 0 := mem_compl_singleton_iff.mp hx₀
      let r : ℝ := ‖x₀‖ / 4
      have hr : 0 < r := by positivity
      have h2r_cb : closedBall x₀ (2 * r) ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := fun y hy ↦
        mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (by
          have := norm_sub_norm_le x₀ y; have := mem_closedBall_iff_norm.mp hy
          rw [norm_sub_rev] at this; dsimp [r] at *; linarith))
      obtain ⟨Cu, hCu⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn
        (hu.contDiffOn.continuousOn.mono h2r_cb)
      have hCu_nn : 0 ≤ max Cu 0 := le_max_right _ _
      have hup_near : ∀ᵐ y ∂volume.restrict (ball x₀ (2 * r)), |u y ^ p| ≤ (max Cu 0) ^ p := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        have hy_cb : y ∈ closedBall x₀ (2 * r) := ball_subset_closedBall hy
        have hy_ne : y ≠ 0 := mem_compl_singleton_iff.mp (h2r_cb hy_cb)
        rw [abs_of_nonneg (Real.rpow_nonneg (hnn y hy_ne) p)]
        have hCu_y : |u y| ≤ Cu := by simpa [Real.norm_eq_abs] using hCu y hy_cb
        exact Real.rpow_le_rpow (hnn y hy_ne)
          ((le_abs_self _).trans (hCu_y.trans (le_max_left _ _))) hp₀.le
      obtain ⟨H, hH⟩ : ∃ H : ℝ≥0, HolderOnWith H ⟨min (1 / 2 : ℝ) (α / 2), by positivity⟩
          (rieszPotentialReal α (fun z ↦ u z ^ p)) (ball x₀ r) := by
        rcases hup_decay' with hup_int | ⟨hup_loc, αbar, c₀, hαbar₀, hαbarN, hc₀, hup_far⟩
        · exact holderOnWith_rieszPotentialReal_of_integrable_bdd hN hα₀ hαN hr (by positivity)
            hup_int x₀ hup_near
        · refine holderOnWith_rieszPotentialReal_of_locallyIntegrable_bdd_and_rpow_le
            hN hα₀ hαN hαbar₀ hαbarN hc₀ hr (by positivity) hup_loc x₀ hup_near fun y hy1 ↦ ?_
          rw [abs_of_nonneg (Real.rpow_nonneg (hnn y (norm_ne_zero_iff.mp (by linarith))) p)]
          exact hup_far y hy1
      have hγ_pos : (0 : ℝ≥0) < ⟨min (1 / 2 : ℝ) (α / 2), by positivity⟩ :=
        Subtype.mk_lt_mk.mpr (lt_min (by norm_num) (half_pos hα₀))
      obtain ⟨CI, hCI⟩ := (isCompact_closedBall x₀ (r / 2)).exists_bound_of_continuousOn
        ((hH.continuousOn hγ_pos).mono (closedBall_subset_ball (half_lt_self hr)))
      have hCI_nn : 0 ≤ CI := (norm_nonneg _).trans (hCI x₀ (mem_closedBall_self (by positivity)))
      refine ⟨r / 2, by positivity, CI * (max Cu 0) ^ q,
        (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans h2r_cb), ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hy_cb : y ∈ closedBall x₀ (2 * r) :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy)
      have hy_ne : y ≠ 0 := mem_compl_singleton_iff.mp (h2r_cb hy_cb)
      have hI_y : |rieszPotentialReal α (fun z ↦ u z ^ p) y| ≤ CI := by
        simpa [Real.norm_eq_abs] using hCI y (ball_subset_closedBall hy)
      have hu_y : |u y ^ q| ≤ (max Cu 0) ^ q := by
        rw [abs_of_nonneg (Real.rpow_nonneg (hnn y hy_ne) q)]
        have hCu_y : |u y| ≤ Cu := by simpa [Real.norm_eq_abs] using hCu y hy_cb
        exact Real.rpow_le_rpow (hnn y hy_ne)
          ((le_abs_self _).trans (hCu_y.trans (le_max_left _ _))) hq₀.le
      rw [abs_mul]
      exact mul_le_mul hI_y hu_y (abs_nonneg _) hCI_nn
    have hgp_cd1 : ContDiffOn ℝ 1 u_ext ({0}ᶜ) :=
      contDiffOn_one_greenPotential_of_locallyBdd hN isOpen_compl_singleton hf_loc hf_far hf_bdd_U
    intro x hx
    have h_pt := eqOn_greenPotential_add_const_mul_greenKernel_of_continuousOn
      (k := 0) (by simpa only [zero_mul, add_zero] using hu_ae_gp) hu.contDiffOn.continuousOn
      hgp_cd1.continuousOn x hx
    simpa only [zero_mul, add_zero] using h_pt.symm
  have hu_ext_rpow_ae : (fun y ↦ u_ext y ^ p) =ᵐ[volume] (fun y ↦ u y ^ p) :=
    (ae_ne_zeroB hNpos).mono fun y hy ↦ by dsimp only; rw [hu_ext_eq y hy]
  have hf_ext_ae : (fun y ↦ rieszPotentialReal α (fun z ↦ u_ext z ^ p) y * u_ext y ^ q) =ᵐ[volume]
      f :=
    (ae_ne_zeroB hNpos).mono fun y hy ↦ by
      dsimp only [f]
      rw [rieszPotentialReal_congr_ae hu_ext_rpow_ae, hu_ext_eq y hy]
  have hgp_ext_eq : ∀ x, u_ext x =
      greenPotential (fun y ↦ rieszPotentialReal α (fun z ↦ u_ext z ^ p) y * u_ext y ^ q) x +
        (0 : EuclideanSpace ℝ (Fin N) → ℝ) x := fun x ↦ by
    simp only [Pi.zero_apply, add_zero]
    change greenPotential f x = _
    rw [greenPotential_def, greenPotential_def]
    exact (integral_congr_ae (hf_ext_ae.mono fun y hy ↦ by dsimp only at hy; rw [hy])).symm
  have hup_ext_decay : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u_ext y ^ p) volume ∨
      (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u_ext y ^ p) volume ∧
        ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 ≤ c₀ ∧
          ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → u_ext y ^ p ≤ c₀ * ‖y‖ ^ (-αbar)) := by
    rcases hup_decay' with hup_int | ⟨hup_loc, αbar, c₀, hαbar₀, hαbarN, hc₀, hup_far⟩
    · exact Or.inl (hup_int.congr hu_ext_rpow_ae.symm)
    · refine Or.inr ⟨hup_loc.congr hu_ext_rpow_ae.symm, αbar, c₀, hαbar₀, hαbarN, hc₀,
        fun y hy ↦ ?_⟩
      rw [hu_ext_eq y (norm_ne_zero_iff.mp (by linarith))]
      exact hup_far y hy
  have hu_ext_bdd_U : ∀ x₀ ∈ (univ : Set (EuclideanSpace ℝ (Fin N))), ∃ r > 0, ∃ C : ℝ,
      ball x₀ r ⊆ univ ∧ ∀ᵐ y ∂volume.restrict (ball x₀ r), |u_ext y| ≤ C := fun x₀ _ ↦ by
    refine ⟨1, one_pos, C_u, subset_univ _, ?_⟩
    filter_upwards [ae_restrict_of_ae hu_bdd_all, ae_restrict_of_ae (ae_ne_zeroB hNpos)]
      with y hy hy0
    rwa [hu_ext_eq y hy0]
  obtain ⟨hu_ext_cd2, hu_ext_pde⟩ := contDiffOn_two_of_eqOn_greenPotential_add hN hα₀ hαN hp₀
    hq₀ hq₁ isOpen_univ (contDiffOn_const (c := (0 : ℝ))) (fun y _ ↦ hu_ext_nn y)
    hup_ext_decay hu_ext_bdd_U (hf_loc.congr hf_ext_ae.symm)
    (let ⟨R, M, hM⟩ := hf_far; ⟨R, M, by
      filter_upwards [hM, hf_ext_ae] with y hy hyeq hR; rw [hyeq]; exact hy hR⟩)
    (fun x hx ↦ hgp_ext_eq x)
  have hu_ext_riesz : ∀ x : EuclideanSpace ℝ (Fin N),
      IsRieszIntegrableAt α (fun y ↦ u_ext y ^ p) x := fun x ↦ by
    have hdecay_abs : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u_ext y ^ p) volume ∨
        (LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin N) ↦ u_ext y ^ p) volume ∧
          ∃ αbar c₀ : ℝ, α < αbar ∧ αbar < (N : ℝ) ∧ 0 ≤ c₀ ∧
            ∀ y : EuclideanSpace ℝ (Fin N), 1 < ‖y‖ → |u_ext y ^ p| ≤ c₀ * ‖y‖ ^ (-αbar)) := by
      rcases hup_ext_decay with h1 | ⟨h1, αbar, c₀, h2, h3, h4, h5⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h1, αbar, c₀, h2, h3, h4, fun y hy ↦ ?_⟩
        rw [abs_of_nonneg (Real.rpow_nonneg (hu_ext_nn y) p)]
        exact h5 y hy
    refine isRieszIntegrableAt_of_ball_bdd_of_decay hN hα₀ hαN one_pos (M := C_u ^ p)
      hdecay_abs x ?_
    filter_upwards [ae_restrict_of_ae hu_bdd_all, ae_restrict_of_ae (ae_ne_zeroB hNpos)]
      with y hy hy0
    rw [abs_of_nonneg (Real.rpow_nonneg (hu_ext_nn y) p)]
    exact Real.rpow_le_rpow (hu_ext_nn y) (by
      rw [hu_ext_eq y hy0]; exact (le_abs_self _).trans hy) hp₀.le
  have hu_ext_tend : Tendsto u_ext (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) := by
    rw [tendsto_cocompact_iff_forall_norm_le]
    intro ε hε
    obtain ⟨R, hR, hR_u⟩ := tendsto_cocompact_iff_forall_norm_le.mp hu.tendsto_zero ε hε
    refine ⟨max R 1, by positivity, fun x hx ↦ ?_⟩
    rw [hu_ext_eq x (norm_ne_zero_iff.mp (by linarith [le_max_right R 1]))]
    exact hR_u x ((le_max_left R 1).trans hx)
  refine ⟨u_ext, (isClassicalWholeSpaceChoquardSol_iff α p q u_ext).mpr
      ⟨contDiffOn_univ.mp hu_ext_cd2, hu_ext_riesz, fun x ↦ ?_, hu_ext_tend⟩,
    hu_ext_nn, hu_ext_eq⟩
  have hpde := hu_ext_pde x (mem_univ x)
  simpa [show Δ (0 : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 from by
    change Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) x = 0; rw [laplacian_const]; rfl]
    using hpde

end SubcriticalDiracZeroBootstrap

end Papers.arxiv_1610_09062
