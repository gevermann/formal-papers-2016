module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Champagnat, Denis Villemonais,
   "Uniform convergence to the Q-process", arXiv:1611.02473v2,
   https://arxiv.org/abs/1611.02473. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_02473.EigenfunctionConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Exponential Ergodicity of the $Q$-Process and Conditional Ergodic Theorems

This module formalizes Corollaries 2.2 and 2.3, the exponential ergodicity (Eq. (1.5)) of the
$Q$-process toward $\beta(dx) = \eta(x)\alpha(dx)$, and the optimal deterministic sampling time
bound (Section 2, lines 260–262) of Nicolas Champagnat and Denis Villemonais, *Uniform
convergence to the $Q$-process* (`arXiv:1611.02473v2`, `Q-proc-complement-v2.tex`).

## Main declarations

* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.betaQSD`: doubly limiting quasi-stationary
  distribution $\beta(dx) = \eta(x)\alpha(dx)$ (Section 1, line 183).
* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.qProcess_state_ergodic`: exponential
  ergodicity $\|\mathbb{Q}_x(X_t \in \cdot) - \beta\|_{\mathrm{TV}} \le C' e^{-\gamma t}$
  (Eq. (1.5)).
* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.cor_cor0`: Corollary 2.2 (Eq. (2.3)) for
  arbitrary sampling measures $\mu_T$ on $[0, T]$.
* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.cor_cor1`: Corollary 2.3 (Eq. (1.6)),
  $O(1/T)$ conditional ergodic theorem for time averages.
* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.cor_optimal_dirac_bound`: optimal Dirac
  sampling bound at $t_0 = \gamma T / (\gamma + \gamma')$ (Section 2, lines 260–262).

## Source correspondence

* `Q-proc-complement-v2.tex` (`arXiv:1611.02473v2`):
  * lines 181–189 (Eq. (1.5)): `betaQSD`, `qProcess_state_ergodic`.
  * lines 228–237 (Corollary 2.2, Eq. (2.3)): `cor_cor0`.
  * lines 250–256 (Corollary 2.3, unnumbered display matching Eq. (1.6)): `cor_cor1`.
  * lines 260–262: `cor_optimal_dirac_bound`.
-/

@[expose] public section

namespace Papers.arxiv_1611_02473

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Interval

section ForwardConvergence

private lemma measurableSet_cemetery {E : Type*} [MeasurableSpace E] :
    MeasurableSet ({Sum.inr ()} : Set (E ⊕ Unit)) :=
  measurableSet_sum_iff.mpr
    ⟨by convert MeasurableSet.empty; ext x; simp,
     by convert MeasurableSet.univ; ext u; cases u; simp⟩

private lemma measurableSet_inl_image {E : Type*} [MeasurableSpace E]
    {B : Set E} (hB : MeasurableSet B) :
    MeasurableSet (Sum.inl '' B : Set (E ⊕ Unit)) :=
  measurableSet_sum_iff.mpr
    ⟨by convert hB; ext x; simp,
     by convert MeasurableSet.empty; ext u; simp⟩

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq (by simp [Measure.real])

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

namespace AbsorbedMarkovProcess

variable (proc : AbsorbedMarkovProcess E Ω)

/-- **Doubly limiting quasi-stationary distribution** $\beta(dx) := \eta(x)\alpha(dx)$
(`line 183`). -/
noncomputable def betaQSD (α : Measure E) (lam0 : ℝ) : Measure E :=
  α.withDensity (fun x ↦ ENNReal.ofReal (proc.limitEta lam0 x))

/-- Under `UniformExpConvQSD`, $\beta(dx) = \eta(x)\alpha(dx)$ is a probability measure on $E$. -/
theorem isProbabilityMeasure_betaQSD {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ))) :
    IsProbabilityMeasure (proc.betaQSD α lam0) := by
  obtain ⟨heta_pos, M_lim, hMlim_pos, heta_bdd⟩ := proc.limitEta_pos_and_bdd hconv hlam0
  have heta_meas : Measurable (proc.limitEta lam0) := proc.measurable_limitEta hconv hlam0
  rcases hconv with ⟨hα_prob, hC, hγ, hbound⟩
  have hconv' : proc.UniformExpConvQSD α C γ := ⟨hα_prob, hC, hγ, hbound⟩
  have hint : Integrable (proc.limitEta lam0) α :=
    Integrable.mono' (integrable_const M_lim) heta_meas.aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (heta_pos x)]
        exact heta_bdd x)
  refine ⟨?_⟩
  rw [betaQSD, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h1 := ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ (heta_pos x).le)
  rw [← h1, proc.integral_limitEta_qsd hconv' hlam0, ENNReal.ofReal_one]

/-- Integration against $\beta(dx) = \eta(x)\alpha(dx)$. -/
theorem integral_betaQSD {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ)))
    (f : E → ℝ) :
    ∫ y, f y ∂(proc.betaQSD α lam0) = ∫ y, proc.limitEta lam0 y * f y ∂α := by
  obtain ⟨heta_pos, _, _, _⟩ := proc.limitEta_pos_and_bdd hconv hlam0
  have heta_meas : Measurable (proc.limitEta lam0) := proc.measurable_limitEta hconv hlam0
  have hcoe : (fun x ↦ ENNReal.ofReal (proc.limitEta lam0 x)) =
      fun x ↦ (Real.toNNReal (proc.limitEta lam0 x) : ℝ≥0∞) := by
    ext x
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (heta_pos x).le]
  rw [betaQSD, hcoe, integral_withDensity_eq_integral_smul heta_meas.real_toNNReal]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (heta_pos y).le]

/-- **Exponential ergodicity of the $Q$-process** (Eq. (1.5), lines 185–189):
there exists $C' > 0$ such that $\|\mathbb{Q}_x(X_t \in \cdot) - \beta\|_{\mathrm{TV}} \le
C' e^{-\gamma t}$ for all $x \in E$ and $t \ge 0$. -/
theorem qProcess_state_ergodic {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ)))
    {Q : E → Measure Ω} (hQ : proc.IsQProcess Q) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (x : E) (t : ℝ≥0),
      tvDist (((Q x).map (proc.X t)).comap Sum.inl) (proc.betaQSD α lam0) ≤
        C' * Real.exp (-γ * (t : ℝ)) := by
  obtain ⟨a1, ha1_pos, heta_b⟩ := proc.thm_main1_eta_bound hconv hlam0
  obtain ⟨heta_pos, M_lim, hMlim_pos, heta_bdd⟩ := proc.limitEta_pos_and_bdd hconv hlam0
  have heta_meas : Measurable (proc.limitEta lam0) := proc.measurable_limitEta hconv hlam0
  have : IsProbabilityMeasure (proc.betaQSD α lam0) :=
    proc.isProbabilityMeasure_betaQSD hconv hlam0
  rcases hconv with ⟨hα_prob, hC, hγ, hbound⟩
  have hconv' : proc.UniformExpConvQSD α C γ := ⟨hα_prob, hC, hγ, hbound⟩
  let K0 : ℝ := max (Real.log (4 * a1) / γ) 0 + 1
  have ha1_small : ∀ u : ℝ, K0 ≤ u → a1 * Real.exp (-γ * u) ≤ 1 / 4 := by
    intro u hu
    have hgt : Real.log (4 * a1) / γ < u := by
      dsimp [K0] at hu; linarith [le_max_left (Real.log (4 * a1) / γ) 0]
    have hlog : Real.log (4 * a1) < γ * u := by linarith [(div_lt_iff₀ hγ).mp hgt]
    have hexp : 4 * a1 < Real.exp (γ * u) := by
      have h := Real.exp_lt_exp.mpr hlog
      rwa [Real.exp_log (by positivity)] at h
    have hneg : Real.exp (-γ * u) = (Real.exp (γ * u))⁻¹ := by rw [neg_mul, Real.exp_neg]
    rw [hneg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  let C' : ℝ := max (8 * a1 + 4 * M_lim * C) (2 * Real.exp (γ * K0))
  refine ⟨C', lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x t ↦ ?_⟩
  have : IsProbabilityMeasure (Q x) := hQ.1 x
  have hQx_state_prob : IsProbabilityMeasure (((Q x).map (proc.X t)).comap Sum.inl) := by
    refine ⟨?_⟩
    rw [Measure.comap_apply Sum.inl Sum.inl_injective (fun _ hs ↦ measurableSet_inl_image hs) _
      MeasurableSet.univ, Measure.map_apply (proc.measurable_X t)
      (measurableSet_inl_image MeasurableSet.univ)]
    have hmeas_ev : MeasurableSet[proc.filt t] {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ} := by
      have hset : {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ} = survEvent proc.X t := by
        ext ω
        rw [mem_ofPred_eq, proc.mem_survEvent_iff_ne_cemetery t ω, Set.image_univ, Set.mem_range]
        cases proc.X t ω with
        | inl y => simp
        | inr u => cases u; simp
      rw [hset]
      exact proc.measurableSet_filt_survEvent t
    have hreal1 : (Q x).real {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ} = 1 := by
      rw [proc.qProcess_eq_qProcessPred hconv' hlam0 hQ x t hmeas_ev]
      rw [qProcessPred_def]
      have hset : {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ} = survEvent proc.X t := by
        ext ω
        rw [mem_ofPred_eq, proc.mem_survEvent_iff_ne_cemetery t ω, Set.image_univ, Set.mem_range]
        cases proc.X t ω with
        | inl y => simp
        | inr u => cases u; simp
      have hint_eq : (∫ ω in survEvent proc.X t,
          sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x))) =
          ∫ ω, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x)) := by
        rw [← integral_indicator (proc.measurableSet_survEvent t)]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ survEvent proc.X t
        · rw [indicator_of_mem hω]
        · rw [indicator_of_notMem hω]
          have hc : proc.X t ω = Sum.inr () := by
            by_contra hne; exact hω ((proc.mem_survEvent_iff_ne_cemetery t ω).mpr hne)
          simp [hc]
      rw [hset, hint_eq, proc.integral_limitEta_markov hconv' hlam0 x t,
        ← mul_assoc, ← Real.exp_add]
      ring_nf
      rw [Real.exp_zero, one_mul, mul_inv_cancel₀ (heta_pos x).ne']
    exact (ENNReal.toReal_eq_one_iff _).mp hreal1
  by_cases hlarge : K0 ≤ (t : ℝ)
  · have h1_t : a1 * Real.exp (-γ * (t : ℝ)) ≤ 1 / 4 := ha1_small (t : ℝ) hlarge
    have hetv : etvDist (((Q x).map (proc.X t)).comap Sum.inl) (proc.betaQSD α lam0) ≤
        2 * ENNReal.ofReal ((4 * a1 + 2 * M_lim * C) * Real.exp (-γ * (t : ℝ))) := by
      refine (etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_
      have hmeas_ev : MeasurableSet[proc.filt t] {ω : Ω | proc.X t ω ∈ Sum.inl '' A} :=
        (proc.adapted_X t) (measurableSet_inl_image hA)
      have hQxA : (((Q x).map (proc.X t)).comap Sum.inl).real A =
          (proc.etaApprox lam0 t x / proc.limitEta lam0 x) *
            ∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t) := by
        rw [Measure.real, Measure.comap_apply Sum.inl Sum.inl_injective
          (fun _ hs ↦ measurableSet_inl_image hs) _ hA,
          Measure.map_apply (proc.measurable_X t) (measurableSet_inl_image hA)]
        change (Q x).real {ω : Ω | proc.X t ω ∈ Sum.inl '' A} = _
        rw [proc.qProcess_eq_qProcessPred hconv' hlam0 hQ x t hmeas_ev]
        rw [qProcessPred_def]
        have hpos_t : 0 < (proc.P (Sum.inl x)) (survEvent proc.X t) := proc.prob_surv_pos x t
        have : IsProbabilityMeasure (proc.condSurvLaw (proc.P (Sum.inl x)) t) :=
          proc.isProbabilityMeasure_condSurvLaw hpos_t
        have hcond_ind :
            (∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)) =
            ∫ y, Set.indicator A (proc.limitEta lam0) y
              ∂(proc.condStateDist (proc.P (Sum.inl x)) t) :=
          (integral_indicator hA).symm
        rw [hcond_ind, proc.integral_condStateDist hpos_t (heta_meas.indicator hA)
          (fun y ↦ by
            by_cases hy : y ∈ A
            · rw [indicator_of_mem hy, abs_of_pos (heta_pos y)]; exact heta_bdd y
            · rw [indicator_of_notMem hy, abs_zero]; exact hMlim_pos.le)]
        rw [condSurvLaw_def, ProbabilityTheory.cond, integral_smul_measure]
        simp only [ENNReal.toReal_inv, smul_eq_mul]
        have hint_match :
            (∫ ω in survEvent proc.X t,
              sumExtend (Set.indicator A (proc.limitEta lam0)) (proc.X t ω)
              ∂(proc.P (Sum.inl x))) =
            ∫ ω in {ω : Ω | proc.X t ω ∈ Sum.inl '' A},
              sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x)) := by
          change (∫ ω in survEvent proc.X t,
              sumExtend (Set.indicator A (proc.limitEta lam0)) (proc.X t ω)
              ∂(proc.P (Sum.inl x))) =
            ∫ ω in proc.X t ⁻¹' (Sum.inl '' A),
              sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x))
          rw [← integral_indicator (proc.measurableSet_survEvent t),
            ← integral_indicator ((proc.measurable_X t) (measurableSet_inl_image hA))]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          cases hval : proc.X t ω with
          | inr u =>
            cases u
            have h1 : ω ∉ survEvent proc.X t := by
              rw [proc.mem_survEvent_iff_ne_cemetery t ω]; simp [hval]
            have h2 : ω ∉ proc.X t ⁻¹' (Sum.inl '' A) := by simp [hval]
            rw [indicator_of_notMem h1, indicator_of_notMem h2]
          | inl y =>
            have h1 : ω ∈ survEvent proc.X t := by
              rw [proc.mem_survEvent_iff_ne_cemetery t ω]; simp [hval]
            rw [indicator_of_mem h1]
            by_cases hy : y ∈ A
            · have h2 : ω ∈ proc.X t ⁻¹' (Sum.inl '' A) := by simp [hval, hy]
              rw [indicator_of_mem h2]; simp [hval, hy]
            · have h2 : ω ∉ proc.X t ⁻¹' (Sum.inl '' A) := by simp [hval, hy]
              rw [indicator_of_notMem h2]; simp [hval, hy]
        rw [hint_match]
        dsimp [etaApprox_def, Measure.real]
        have h1 : ((proc.P (Sum.inl x)) (survEvent proc.X t)).toReal ≠ 0 :=
          (proc.probReal_survEvent_pos x t).ne'
        have h2 : proc.limitEta lam0 x ≠ 0 := (heta_pos x).ne'
        field_simp [h1, h2]
      have hbetaA : (proc.betaQSD α lam0).real A = ∫ y in A, proc.limitEta lam0 y ∂α := by
        have hint_eta : Integrable (proc.limitEta lam0) α :=
          Integrable.mono' (integrable_const M_lim) heta_meas.aestronglyMeasurable
            (.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (heta_pos y)]
              exact heta_bdd y)
        rw [betaQSD, Measure.real, withDensity_apply _ hA,
          ← ofReal_integral_eq_lintegral_ofReal hint_eta.integrableOn
            (.of_forall fun y ↦ (heta_pos y).le),
          ENNReal.toReal_ofReal (setIntegral_nonneg hA fun y _ ↦ (heta_pos y).le)]
      have : IsProbabilityMeasure (proc.condStateDist (proc.P (Sum.inl x)) t) :=
        proc.isProbabilityMeasure_condStateDist (proc.prob_surv_pos x t)
      have hterm2 :
          |(∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)) -
            (∫ y in A, proc.limitEta lam0 y ∂α)| ≤
          2 * M_lim * C * Real.exp (-γ * (t : ℝ)) := by
        rw [← integral_indicator hA, ← integral_indicator hA]
        have htv : tvDist (proc.condStateDist (proc.P (Sum.inl x)) t) α ≤
            C * Real.exp (-γ * (t : ℝ)) := by
          have h := hbound (Measure.dirac x) inferInstance t
          rwa [proc.initLaw_dirac x] at h
        calc |(∫ y, Set.indicator A (proc.limitEta lam0) y
                ∂(proc.condStateDist (proc.P (Sum.inl x)) t)) -
              (∫ y, Set.indicator A (proc.limitEta lam0) y ∂α)|
            ≤ 2 * M_lim * tvDist (proc.condStateDist (proc.P (Sum.inl x)) t) α :=
              abs_integral_sub_le_tvDist _ _ (heta_meas.indicator hA) (M := M_lim) hMlim_pos.le
                (fun y ↦ by
                  by_cases hy : y ∈ A
                  · rw [indicator_of_mem hy, abs_of_pos (heta_pos y)]; exact heta_bdd y
                  · rw [indicator_of_notMem hy, abs_zero]; exact hMlim_pos.le)
          _ ≤ 2 * M_lim * (C * Real.exp (-γ * (t : ℝ))) :=
              mul_le_mul_of_nonneg_left htv (by positivity)
          _ = 2 * M_lim * C * Real.exp (-γ * (t : ℝ)) := by ring
      have hratio_η : |proc.etaApprox lam0 t x / proc.limitEta lam0 x - 1| ≤
          2 * a1 * Real.exp (-γ * (t : ℝ)) := by
        rw [div_sub_one (heta_pos x).ne', abs_div, abs_of_pos (heta_pos x),
          div_le_iff₀ (heta_pos x)]
        have h_etab := heta_b x t
        have hpos_t := proc.etaApprox_pos lam0 t x
        have hle2 : proc.etaApprox lam0 t x ≤ 2 * proc.limitEta lam0 x := by
          have hsub : proc.etaApprox lam0 t x - proc.limitEta lam0 x ≤
              (1 / 2) * proc.etaApprox lam0 t x := by
            calc proc.etaApprox lam0 t x - proc.limitEta lam0 x
                ≤ |proc.etaApprox lam0 t x - proc.limitEta lam0 x| := le_abs_self _
              _ ≤ a1 * proc.etaApprox lam0 t x * Real.exp (-γ * (t : ℝ)) := h_etab
              _ = (a1 * Real.exp (-γ * (t : ℝ))) * proc.etaApprox lam0 t x := by ring
              _ ≤ (1 / 2) * proc.etaApprox lam0 t x :=
                  mul_le_mul_of_nonneg_right (by linarith) hpos_t.le
          linarith
        calc |proc.etaApprox lam0 t x - proc.limitEta lam0 x|
            ≤ a1 * proc.etaApprox lam0 t x * Real.exp (-γ * (t : ℝ)) := h_etab
          _ ≤ a1 * (2 * proc.limitEta lam0 x) * Real.exp (-γ * (t : ℝ)) := by gcongr
          _ = 2 * a1 * Real.exp (-γ * (t : ℝ)) * proc.limitEta lam0 x := by ring
      have hint_le2 :
          (∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)) ≤ 2 := by
        have h2a1 : 2 * a1 * Real.exp (-γ * (t : ℝ)) ≤ 1 / 2 := by
          have hassoc : 2 * a1 * Real.exp (-γ * (t : ℝ)) =
              2 * (a1 * Real.exp (-γ * (t : ℝ))) := by ring
          linarith
        have hge_half : 1 / 2 ≤ proc.etaApprox lam0 t x / proc.limitEta lam0 x := by
          linarith [(neg_le_abs _).trans hratio_η, h2a1]
        have hprod_le1 : (proc.etaApprox lam0 t x / proc.limitEta lam0 x) *
            (∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)) ≤ 1 := by
          rw [← hQxA]
          exact measureReal_le_one_of_prob _ _
        have hint_nonneg : 0 ≤ ∫ y in A, proc.limitEta lam0 y
            ∂(proc.condStateDist (proc.P (Sum.inl x)) t) :=
          setIntegral_nonneg hA fun y _ ↦ (heta_pos y).le
        have hnonneg_eta : 0 ≤ proc.etaApprox lam0 t x / proc.limitEta lam0 x :=
          div_nonneg (proc.etaApprox_pos lam0 t x).le (heta_pos x).le
        nlinarith
      have hterm1 :
          |(proc.etaApprox lam0 t x / proc.limitEta lam0 x - 1) *
            ∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)| ≤
          4 * a1 * Real.exp (-γ * (t : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (setIntegral_nonneg hA fun y _ ↦ (heta_pos y).le)]
        calc |proc.etaApprox lam0 t x / proc.limitEta lam0 x - 1| *
                ∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)
            ≤ (2 * a1 * Real.exp (-γ * (t : ℝ))) * 2 :=
              mul_le_mul hratio_η hint_le2 (setIntegral_nonneg hA fun y _ ↦ (heta_pos y).le)
                (by positivity)
          _ = 4 * a1 * Real.exp (-γ * (t : ℝ)) := by ring
      have habs_A : |(((Q x).map (proc.X t)).comap Sum.inl).real A -
          (proc.betaQSD α lam0).real A| ≤
          (4 * a1 + 2 * M_lim * C) * Real.exp (-γ * (t : ℝ)) := by
        rw [hQxA, hbetaA]
        have hsplit : (proc.etaApprox lam0 t x / proc.limitEta lam0 x) *
              (∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)) -
              (∫ y in A, proc.limitEta lam0 y ∂α) =
            (proc.etaApprox lam0 t x / proc.limitEta lam0 x - 1) *
              (∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)) +
            ((∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)) -
              (∫ y in A, proc.limitEta lam0 y ∂α)) := by ring
        rw [hsplit]
        calc |(proc.etaApprox lam0 t x / proc.limitEta lam0 x - 1) *
                (∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)) +
              ((∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)) -
                (∫ y in A, proc.limitEta lam0 y ∂α))|
            ≤ |(proc.etaApprox lam0 t x / proc.limitEta lam0 x - 1) *
                (∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t))| +
              |(∫ y in A, proc.limitEta lam0 y ∂(proc.condStateDist (proc.P (Sum.inl x)) t)) -
                (∫ y in A, proc.limitEta lam0 y ∂α)| := abs_add_le _ _
          _ ≤ 4 * a1 * Real.exp (-γ * (t : ℝ)) + 2 * M_lim * C * Real.exp (-γ * (t : ℝ)) :=
              add_le_add hterm1 hterm2
          _ = (4 * a1 + 2 * M_lim * C) * Real.exp (-γ * (t : ℝ)) := by ring
      have hsub : (((Q x).map (proc.X t)).comap Sum.inl).real A ≤
          (proc.betaQSD α lam0).real A +
            (4 * a1 + 2 * M_lim * C) * Real.exp (-γ * (t : ℝ)) := by
        linarith [(le_abs_self _).trans habs_A]
      have h1 := ENNReal.ofReal_le_ofReal hsub
      have hnonneg : 0 ≤ (4 * a1 + 2 * M_lim * C) * Real.exp (-γ * (t : ℝ)) := by positivity
      rwa [ENNReal.ofReal_add measureReal_nonneg hnonneg, ofReal_measureReal,
        ofReal_measureReal] at h1
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    have hnonneg : 0 ≤ (4 * a1 + 2 * M_lim * C) * Real.exp (-γ * (t : ℝ)) := by positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hnonneg, ← tvDist] at htr
    have hC'_le : 2 * (4 * a1 + 2 * M_lim * C) ≤ C' := by
      have : 8 * a1 + 4 * M_lim * C ≤ C' := le_max_left _ _
      linarith
    calc tvDist (((Q x).map (proc.X t)).comap Sum.inl) (proc.betaQSD α lam0)
        ≤ 2 * ((4 * a1 + 2 * M_lim * C) * Real.exp (-γ * (t : ℝ))) := htr
      _ = (2 * (4 * a1 + 2 * M_lim * C)) * Real.exp (-γ * (t : ℝ)) := by ring
      _ ≤ C' * Real.exp (-γ * (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hC'_le (Real.exp_nonneg _)
  · push Not at hlarge
    have htv_le2 :
        tvDist (((Q x).map (proc.X t)).comap Sum.inl) (proc.betaQSD α lam0) ≤ 2 := by
      have hetv :
          etvDist (((Q x).map (proc.X t)).comap Sum.inl) (proc.betaQSD α lam0) ≤ 2 * 1 := by
        refine (etvDist_le_two_mul_iff (by simp)).mpr fun A _ ↦ ?_
        have h1 : (((Q x).map (proc.X t)).comap Sum.inl).real A ≤
            (proc.betaQSD α lam0).real A + 1 := by
          linarith [measureReal_le_one_of_prob (((Q x).map (proc.X t)).comap Sum.inl) A,
            (measureReal_nonneg : 0 ≤ (proc.betaQSD α lam0).real A)]
        have h2 := ENNReal.ofReal_le_ofReal h1
        rwa [ENNReal.ofReal_add measureReal_nonneg zero_le_one, ofReal_measureReal,
          ofReal_measureReal, ENNReal.ofReal_one] at h2
      have htr :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.one_ne_top) hetv
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one, ← tvDist] at htr
      linarith
    have hexp_ge : 1 ≤ Real.exp (γ * K0) * Real.exp (-γ * (t : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [hlarge.le])
    have hC'_ge : 2 * Real.exp (γ * K0) ≤ C' := le_max_right _ _
    calc tvDist (((Q x).map (proc.X t)).comap Sum.inl) (proc.betaQSD α lam0)
        ≤ 2 := htv_le2
      _ ≤ 2 * (Real.exp (γ * K0) * Real.exp (-γ * (t : ℝ))) := by linarith
      _ = (2 * Real.exp (γ * K0)) * Real.exp (-γ * (t : ℝ)) := by ring
      _ ≤ C' * Real.exp (-γ * (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hC'_ge (Real.exp_nonneg _)

/-- **Corollary 2.2** (Eq. (2.3), lines 228–237):
under `UniformExpConvQSD`, there exist $a_3 > 0$ and $\gamma' > 0$ such that for all $x \in E$,
$T > 0$, probability measures $\mu_T$ on $[0, T]$, and bounded measurable functions $f : E \to
\mathbb{R}$,
$\left|\mathbb{E}_x\left(\int_0^T f(X_t) \, \mu_T(dt) \mid T < \tau_\partial\right) -
\int_E f \, d\beta\right| \le a_3 \|f\|_\infty \int_0^T \left(e^{-\gamma' t} +
e^{-\gamma(T - t)}\right) \mu_T(dt)$. -/
theorem cor_cor0 {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ)))
    {Q : E → Measure Ω} (hQ : proc.IsQProcess Q) :
    ∃ (a3 γ' : ℝ), 0 < a3 ∧ 0 < γ' ∧
      ∀ (x : E) (T : ℝ≥0), 0 < T →
        ∀ (μT : Measure ℝ≥0), IsProbabilityMeasure μT → μT (Set.Iic T)ᶜ = 0 →
        ∀ (f : E → ℝ), Measurable f → ∀ {M : ℝ}, 0 ≤ M → (∀ y : E, |f y| ≤ M) →
          |(∫ ω, (∫ t, sumExtend f (proc.X t ω) ∂μT)
              ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) -
            ∫ y, f y ∂(proc.betaQSD α lam0)| ≤
          a3 * M * ∫ t, (Real.exp (-γ' * (t : ℝ)) +
            Real.exp (-γ * ((T : ℝ) - (t : ℝ)))) ∂μT := by
  obtain ⟨a2, ha2_pos, hq_rate⟩ := proc.thm_main1_qproc_tv_rate hconv hlam0 hQ
  obtain ⟨C', hC'_pos, hq_erg⟩ := proc.qProcess_state_ergodic hconv hlam0 hQ
  have : IsProbabilityMeasure (proc.betaQSD α lam0) :=
    proc.isProbabilityMeasure_betaQSD hconv hlam0
  rcases hconv with ⟨hα_prob, hC, hγ, hbound⟩
  have hconv' : proc.UniformExpConvQSD α C γ := ⟨hα_prob, hC, hγ, hbound⟩
  refine ⟨2 * max a2 C', γ, by positivity, hγ,
    fun x T hT μT hμT_prob hsupp f hf M hM hf_bdd ↦ ?_⟩
  have : IsProbabilityMeasure (Q x) := hQ.1 x
  have : IsProbabilityMeasure (proc.condSurvLaw (proc.P (Sum.inl x)) T) :=
    proc.isProbabilityMeasure_condSurvLaw (proc.prob_surv_pos x T)
  have hjoint_meas : Measurable (fun p : Ω × ℝ≥0 ↦ sumExtend f (proc.X p.2 p.1)) :=
    (measurable_sumExtend hf).comp (proc.measurable_uncurry_X.comp measurable_swap)
  have hjoint_bdd : ∀ p : Ω × ℝ≥0, |sumExtend f (proc.X p.2 p.1)| ≤ M := by
    rintro ⟨ω, t⟩
    cases proc.X t ω with
    | inr u => cases u; simp [hM]
    | inl y => simp [hf_bdd y]
  have hjoint_int : Integrable (fun p : Ω × ℝ≥0 ↦ sumExtend f (proc.X p.2 p.1))
      ((proc.condSurvLaw (proc.P (Sum.inl x)) T).prod μT) :=
    Integrable.mono' (integrable_const M) hjoint_meas.aestronglyMeasurable
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hjoint_bdd p)
  have hfubini :
      (∫ ω, (∫ t, sumExtend f (proc.X t ω) ∂μT)
        ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) =
      ∫ t, (∫ ω, sumExtend f (proc.X t ω)
        ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) ∂μT :=
    integral_integral_swap hjoint_int
  rw [hfubini]
  have hconst_beta : (∫ y, f y ∂(proc.betaQSD α lam0)) =
      ∫ _ : ℝ≥0, (∫ y, f y ∂(proc.betaQSD α lam0)) ∂μT := by
    rw [integral_const, probReal_univ, one_smul]
  rw [hconst_beta]
  have hint_t1 : Integrable (fun t : ℝ≥0 ↦
      ∫ ω, sumExtend f (proc.X t ω) ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) μT :=
    hjoint_int.integral_prod_right
  have hint_t2 : Integrable (fun _ : ℝ≥0 ↦ ∫ y, f y ∂(proc.betaQSD α lam0)) μT :=
    integrable_const _
  rw [← integral_sub hint_t1 hint_t2]
  have hpt_bound : ∀ᵐ t ∂μT,
      |(∫ ω, sumExtend f (proc.X t ω) ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) -
        (∫ y, f y ∂(proc.betaQSD α lam0))| ≤
      2 * max a2 C' * M *
        (Real.exp (-γ * (t : ℝ)) + Real.exp (-γ * ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)))) := by
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hsupp
    simp only [mem_compl_iff, mem_ofPred_eq] at ht ⊢
    intro ht_le
    have h1_diff :
        |(∫ ω, sumExtend f (proc.X t ω) ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) -
          (∫ ω, sumExtend f (proc.X t ω) ∂(Q x))| ≤
        2 * M * (a2 * Real.exp (-γ * ((T : ℝ) - (t : ℝ)))) := by
      have htrim_C : @IsProbabilityMeasure Ω (proc.filt t)
          ((proc.condSurvLaw (proc.P (Sum.inl x)) T).trim (proc.filt.le t)) :=
        ⟨by rw [trim_measurableSet_eq (proc.filt.le t)
          (@MeasurableSet.univ Ω (proc.filt t)), measure_univ]⟩
      have htrim_Q : @IsProbabilityMeasure Ω (proc.filt t) ((Q x).trim (proc.filt.le t)) :=
        ⟨by rw [trim_measurableSet_eq (proc.filt.le t)
          (@MeasurableSet.univ Ω (proc.filt t)), measure_univ]⟩
      have hmeas_Ft : @Measurable Ω ℝ (proc.filt t) _
          (fun ω ↦ sumExtend f (proc.X t ω)) :=
        (measurable_sumExtend hf).comp (proc.adapted_X t)
      have htv_est := @abs_integral_sub_le_tvDist Ω (proc.filt t)
        ((proc.condSurvLaw (proc.P (Sum.inl x)) T).trim (proc.filt.le t))
        ((Q x).trim (proc.filt.le t)) htrim_C htrim_Q
        (fun ω ↦ sumExtend f (proc.X t ω)) hmeas_Ft (M := M) hM
        (fun ω ↦ hjoint_bdd (ω, t))
      rw [(integral_trim (proc.filt.le t) hmeas_Ft.stronglyMeasurable).symm,
        (integral_trim (proc.filt.le t) hmeas_Ft.stronglyMeasurable).symm,
        @tvDist_comm Ω (proc.filt t)] at htv_est
      exact htv_est.trans (mul_le_mul_of_nonneg_left (hq_rate x t T ht_le).1 (by positivity))
    have h2_diff :
        |(∫ ω, sumExtend f (proc.X t ω) ∂(Q x)) -
          (∫ y, f y ∂(proc.betaQSD α lam0))| ≤
        2 * M * (C' * Real.exp (-γ * (t : ℝ))) := by
      have : IsProbabilityMeasure (((Q x).map (proc.X t)).comap Sum.inl) := by
        refine ⟨?_⟩
        rw [Measure.comap_apply Sum.inl Sum.inl_injective
          (fun _ hs ↦ measurableSet_inl_image hs) _ MeasurableSet.univ,
          Measure.map_apply (proc.measurable_X t) (measurableSet_inl_image MeasurableSet.univ)]
        have hmeas_u : MeasurableSet[proc.filt t]
            {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ} := by
          have hset : {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ} = survEvent proc.X t := by
            ext ω
            rw [mem_ofPred_eq, proc.mem_survEvent_iff_ne_cemetery t ω, Set.image_univ,
              Set.mem_range]
            cases proc.X t ω with
            | inl y => simp
            | inr u => cases u; simp
          rw [hset]; exact proc.measurableSet_filt_survEvent t
        have hreal1 : (Q x).real {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ} = 1 := by
          rw [proc.qProcess_eq_qProcessPred hconv' hlam0 hQ x t hmeas_u]
          rw [qProcessPred_def]
          have hset : {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ} = survEvent proc.X t := by
            ext ω
            rw [mem_ofPred_eq, proc.mem_survEvent_iff_ne_cemetery t ω, Set.image_univ,
              Set.mem_range]
            cases proc.X t ω with
            | inl y => simp
            | inr u => cases u; simp
          have hint_eq : (∫ ω in survEvent proc.X t,
              sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x))) =
              ∫ ω, sumExtend (proc.limitEta lam0) (proc.X t ω) ∂(proc.P (Sum.inl x)) := by
            rw [← integral_indicator (proc.measurableSet_survEvent t)]
            refine integral_congr_ae (.of_forall fun ω ↦ ?_)
            by_cases hω : ω ∈ survEvent proc.X t
            · rw [indicator_of_mem hω]
            · rw [indicator_of_notMem hω]
              have hc : proc.X t ω = Sum.inr () := by
                by_contra hne; exact hω ((proc.mem_survEvent_iff_ne_cemetery t ω).mpr hne)
              simp [hc]
          rw [hset, hint_eq, proc.integral_limitEta_markov hconv' hlam0 x t,
            ← mul_assoc, ← Real.exp_add]
          ring_nf
          rw [Real.exp_zero, one_mul,
            mul_inv_cancel₀ ((proc.limitEta_pos_and_bdd hconv' hlam0).1 x).ne']
        exact (ENNReal.toReal_eq_one_iff _).mp hreal1
      have hstate_int :
          (∫ ω, sumExtend f (proc.X t ω) ∂(Q x)) =
          ∫ y, f y ∂(((Q x).map (proc.X t)).comap Sum.inl) := by
        have hmap_eq : Measure.map Sum.inl (((Q x).map (proc.X t)).comap Sum.inl) =
            (Q x).map (proc.X t) := by
          refine Measure.ext fun S hS ↦ ?_
          rw [Measure.map_apply measurable_inl hS,
            Measure.comap_apply Sum.inl Sum.inl_injective
              (fun _ hs ↦ measurableSet_inl_image hs) _ (measurable_inl hS),
            Measure.map_apply (proc.measurable_X t)
              (measurableSet_inl_image (measurable_inl hS)),
            Measure.map_apply (proc.measurable_X t) hS]
          have hnull : (Q x) {ω : Ω | proc.X t ω = Sum.inr ()} = 0 := by
            have h1 : (Q x) {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ} = 1 := by
              have h := ‹IsProbabilityMeasure (((Q x).map (proc.X t)).comap Sum.inl)›.measure_univ
              rw [Measure.comap_apply Sum.inl Sum.inl_injective
                (fun _ hs ↦ measurableSet_inl_image hs) _ MeasurableSet.univ,
                Measure.map_apply (proc.measurable_X t)
                  (measurableSet_inl_image MeasurableSet.univ)] at h
              exact h
            have hcompl : {ω : Ω | proc.X t ω = Sum.inr ()} =
                {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ}ᶜ := by
              ext ω
              simp only [mem_compl_iff, mem_ofPred_eq, mem_image, mem_univ, true_and]
              cases proc.X t ω with
              | inl y => simp
              | inr u => cases u; simp
            have hmeas_inl_univ : MeasurableSet {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ} :=
              (proc.measurable_X t) (measurableSet_inl_image MeasurableSet.univ)
            rw [hcompl, prob_compl_eq_one_sub hmeas_inl_univ, h1, tsub_self]
          have heq : {ω : Ω | proc.X t ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)} ∪
              ({ω : Ω | proc.X t ω ∈ S} ∩ {ω : Ω | proc.X t ω = Sum.inr ()}) =
              {ω : Ω | proc.X t ω ∈ S} := by
            ext ω
            simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_image, mem_preimage]
            constructor
            · rintro (⟨y, hyS, hyeq⟩ | ⟨hSω, _⟩)
              · rwa [← hyeq]
              · exact hSω
            · intro hSω
              cases hval : proc.X t ω with
              | inl y => left; refine ⟨y, ?_, rfl⟩; rwa [hval] at hSω
              | inr u => cases u; right; exact ⟨by rwa [hval] at hSω, rfl⟩
          calc (Q x) {ω : Ω | proc.X t ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)}
              = (Q x) {ω : Ω | proc.X t ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)} +
                  (Q x) ({ω : Ω | proc.X t ω ∈ S} ∩ {ω : Ω | proc.X t ω = Sum.inr ()}) := by
                rw [measure_mono_null inter_subset_right hnull, add_zero]
            _ = (Q x) ({ω : Ω | proc.X t ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)} ∪
                  ({ω : Ω | proc.X t ω ∈ S} ∩ {ω : Ω | proc.X t ω = Sum.inr ()})) := by
                refine (measure_union ?_
                  ((proc.measurable_X t hS).inter
                    (proc.measurable_X t measurableSet_cemetery))).symm
                rw [Set.disjoint_left]
                rintro ω ⟨y, _, hyeq⟩ ⟨_, hnone⟩
                simp only [mem_preimage, mem_singleton_iff] at hnone
                rw [hnone] at hyeq
                cases hyeq
            _ = (Q x) {ω : Ω | proc.X t ω ∈ S} := by rw [heq]
        have hint_sum : Integrable (sumExtend f) ((Q x).map (proc.X t)) :=
          Integrable.mono' (integrable_const M) (measurable_sumExtend hf).aestronglyMeasurable
            (.of_forall fun z ↦ by
              cases z with
              | inr u => cases u; simp [hM]
              | inl y => simp [hf_bdd y])
        calc (∫ ω, sumExtend f (proc.X t ω) ∂(Q x))
            = ∫ z, sumExtend f z ∂((Q x).map (proc.X t)) :=
              (integral_map (proc.measurable_X t).aemeasurable
                (measurable_sumExtend hf).aestronglyMeasurable).symm
          _ = ∫ z, sumExtend f z
                ∂(Measure.map Sum.inl (((Q x).map (proc.X t)).comap Sum.inl)) := by
              rw [hmap_eq]
          _ = ∫ y, f y ∂(((Q x).map (proc.X t)).comap Sum.inl) := by
              rw [← hmap_eq] at hint_sum
              rw [integral_map measurable_inl.aemeasurable hint_sum.aestronglyMeasurable]
              rfl
      rw [hstate_int]
      exact (abs_integral_sub_le_tvDist (((Q x).map (proc.X t)).comap Sum.inl)
        (proc.betaQSD α lam0) hf (M := M) hM hf_bdd).trans
        (mul_le_mul_of_nonneg_left (hq_erg x t) (by positivity))
    have htot :
        |(∫ ω, sumExtend f (proc.X t ω) ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) -
          (∫ y, f y ∂(proc.betaQSD α lam0))| ≤
        2 * max a2 C' * M *
          (Real.exp (-γ * (t : ℝ)) + Real.exp (-γ * ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)))) := by
      have ha2_le : a2 ≤ max a2 C' := le_max_left _ _
      have hC'_le : C' ≤ max a2 C' := le_max_right _ _
      have hmin_eq : min t T = t := min_eq_left ht_le
      rw [hmin_eq]
      calc |(∫ ω, sumExtend f (proc.X t ω) ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) -
              (∫ y, f y ∂(proc.betaQSD α lam0))|
          ≤ |(∫ ω, sumExtend f (proc.X t ω) ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) -
              (∫ ω, sumExtend f (proc.X t ω) ∂(Q x))| +
            |(∫ ω, sumExtend f (proc.X t ω) ∂(Q x)) -
              (∫ y, f y ∂(proc.betaQSD α lam0))| := abs_sub_le _ _ _
        _ ≤ 2 * M * (a2 * Real.exp (-γ * ((T : ℝ) - (t : ℝ)))) +
              2 * M * (C' * Real.exp (-γ * (t : ℝ))) := add_le_add h1_diff h2_diff
        _ ≤ 2 * M * (max a2 C' * Real.exp (-γ * ((T : ℝ) - (t : ℝ)))) +
              2 * M * (max a2 C' * Real.exp (-γ * (t : ℝ))) := by gcongr
        _ = 2 * max a2 C' * M *
              (Real.exp (-γ * (t : ℝ)) + Real.exp (-γ * ((T : ℝ) - (t : ℝ)))) := by ring
    exact ht htot
  have hint_rhs : Integrable (fun t : ℝ≥0 ↦
      2 * max a2 C' * M *
        (Real.exp (-γ * (t : ℝ)) + Real.exp (-γ * ((T : ℝ) - ((min t T : ℝ≥0) : ℝ))))) μT := by
    have hcont : Continuous (fun t : ℝ≥0 ↦
        2 * max a2 C' * M *
          (Real.exp (-γ * (t : ℝ)) + Real.exp (-γ * ((T : ℝ) - ((min t T : ℝ≥0) : ℝ))))) := by
      fun_prop
    refine Integrable.mono'
      (integrable_const (2 * max a2 C' * M * (1 + 1)))
      hcont.measurable.aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : Real.exp (-γ * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hγ, t.coe_nonneg])
    have hmin_le : ((min t T : ℝ≥0) : ℝ) ≤ (T : ℝ) :=
      NNReal.coe_le_coe.mpr (min_le_right _ _)
    have h2 : Real.exp (-γ * ((T : ℝ) - ((min t T : ℝ≥0) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
  have hint_ae_eq :
      (∫ t, (Real.exp (-γ * (t : ℝ)) + Real.exp (-γ * ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)))) ∂μT) =
      ∫ t, (Real.exp (-γ * (t : ℝ)) + Real.exp (-γ * ((T : ℝ) - (t : ℝ)))) ∂μT := by
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hsupp
    simp only [mem_compl_iff, mem_ofPred_eq, Set.mem_Iic] at ht ⊢
    intro ht_le
    apply ht
    rw [min_eq_left ht_le]
  rw [← Real.norm_eq_abs, ← hint_ae_eq]
  calc ‖(∫ t, ((∫ ω, sumExtend f (proc.X t ω)
          ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) -
        (∫ y, f y ∂(proc.betaQSD α lam0))) ∂μT)‖
      ≤ ∫ t, ‖(∫ ω, sumExtend f (proc.X t ω)
          ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) -
        (∫ y, f y ∂(proc.betaQSD α lam0))‖ ∂μT :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, 2 * max a2 C' * M *
          (Real.exp (-γ * (t : ℝ)) + Real.exp (-γ * ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)))) ∂μT :=
        integral_mono_ae (hint_t1.sub hint_t2).norm hint_rhs (by
          filter_upwards [hpt_bound] with t ht
          rw [Real.norm_eq_abs]
          exact ht)
    _ = 2 * max a2 C' * M * ∫ t, (Real.exp (-γ * (t : ℝ)) +
          Real.exp (-γ * ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)))) ∂μT :=
        integral_const_mul _ _

/-- **Corollary 2.3** (Eq. (1.6), lines 250–256):
choosing $\mu_T$ to be the uniform distribution on $[0, T]$ in `cor_cor0`, there exists $a_4 > 0$
such that for all $x \in E$, $T > 0$, and bounded measurable functions $f : E \to \mathbb{R}$,
$\left|\mathbb{E}_x\left(\frac{1}{T} \int_0^T f(X_t) \, dt \mid T < \tau_\partial\right) -
\int_E f \, d\beta\right| \le \frac{a_4 \|f\|_\infty}{T}$. -/
theorem cor_cor1 {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ)))
    {Q : E → Measure Ω} (hQ : proc.IsQProcess Q) :
    ∃ a4 : ℝ, 0 < a4 ∧
      ∀ (x : E) (T : ℝ≥0), 0 < T →
        ∀ (f : E → ℝ), Measurable f → ∀ {M : ℝ}, 0 ≤ M → (∀ y : E, |f y| ≤ M) →
          |(∫ ω, ((T : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(T : ℝ),
              sumExtend f (proc.X (Real.toNNReal t) ω))
              ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) -
            ∫ y, f y ∂(proc.betaQSD α lam0)| ≤
          a4 * M / (T : ℝ) := by
  obtain ⟨a3, γ', ha3_pos, hγ'_pos, hcor0⟩ := proc.cor_cor0 hconv hlam0 hQ
  rcases hconv with ⟨_, _, hγ, _⟩
  refine ⟨a3 * (1 / γ' + 1 / γ), by positivity, fun x T hT f hf M hM hf_bdd ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  let baseUnif : Measure ℝ≥0 :=
    (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))).comap NNReal.toReal
  let μT : Measure ℝ≥0 := (ENNReal.ofReal (T : ℝ))⁻¹ • baseUnif
  have h_emb : MeasurableEmbedding (NNReal.toReal : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hbase_univ : baseUnif Set.univ = ENNReal.ofReal (T : ℝ) := by
    rw [Measure.comap_apply NNReal.toReal NNReal.coe_injective
      (fun _ hs ↦ h_emb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      Measure.restrict_apply (h_emb.measurableSet_image.mpr MeasurableSet.univ)]
    have himg : (NNReal.toReal '' (Set.univ : Set ℝ≥0)) ∩ Set.Ioc (0 : ℝ) (T : ℝ) =
        Set.Ioc (0 : ℝ) (T : ℝ) := by
      ext r
      simp only [mem_inter_iff, mem_Ioc, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
      rintro ⟨hr0, _⟩
      exact ⟨⟨r, hr0.le⟩, rfl⟩
    rw [himg, Real.volume_Ioc, sub_zero]
  have hμT_prob : IsProbabilityMeasure μT :=
    ⟨by
      simp only [μT, _root_.smul_apply, smul_eq_mul, hbase_univ]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT_pos).ne' ENNReal.ofReal_ne_top⟩
  have hsupp : μT (Set.Iic T)ᶜ = 0 := by
    simp only [μT, _root_.smul_apply, smul_eq_mul]
    have h0 : baseUnif (Set.Iic T)ᶜ = 0 := by
      rw [Measure.comap_apply NNReal.toReal NNReal.coe_injective
        (fun _ hs ↦ h_emb.measurableSet_image.mpr hs) _ (measurableSet_Iic.compl),
        Measure.restrict_apply (h_emb.measurableSet_image.mpr measurableSet_Iic.compl)]
      have hemp : (NNReal.toReal '' (Set.Iic T)ᶜ) ∩ Set.Ioc (0 : ℝ) (T : ℝ) = ∅ := by
        ext r; simp only [mem_inter_iff, mem_image, mem_compl_iff, mem_Iic, mem_Ioc,
          mem_empty_iff_false, iff_false, not_and]
        rintro ⟨t, ht_not, rfl⟩ _ hrT
        exact ht_not (NNReal.coe_le_coe.mp hrT)
      rw [hemp, measure_empty]
    rw [h0, mul_zero]
  have h_int_unif : ∀ (g : ℝ≥0 → ℝ), Measurable g → (∀ t, |g t| ≤ M + 2) →
      (∫ t, g t ∂μT) = (T : ℝ)⁻¹ * ∫ r in (0 : ℝ)..(T : ℝ), g (Real.toNNReal r) := by
    intro g hg hg_bdd
    have hint_g : Integrable g baseUnif := by
      have hfin_base : IsFiniteMeasure baseUnif :=
        ⟨by rw [hbase_univ]; exact ENNReal.ofReal_lt_top⟩
      exact Integrable.mono' (integrable_const (M + 2)) hg.aestronglyMeasurable
        (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hg_bdd t)
    have hmap_base : Measure.map NNReal.toReal baseUnif =
        volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) := by
      refine Measure.ext fun S hS ↦ ?_
      rw [Measure.map_apply h_emb.measurable hS,
        Measure.comap_apply NNReal.toReal NNReal.coe_injective
          (fun _ hs ↦ h_emb.measurableSet_image.mpr hs) _ (h_emb.measurable hS),
        Measure.restrict_apply (h_emb.measurableSet_image.mpr (h_emb.measurable hS)),
        Measure.restrict_apply hS]
      congr 1
      ext r
      simp only [mem_inter_iff, mem_image, mem_preimage, mem_Ioc]
      constructor
      · rintro ⟨⟨t, htS, rfl⟩, hr0, hrT⟩
        exact ⟨htS, hr0, hrT⟩
      · rintro ⟨hrS, hr0, hrT⟩
        exact ⟨⟨⟨r, hr0.le⟩, hrS, rfl⟩, hr0, hrT⟩
    have heq_map : (∫ t, g t ∂baseUnif) =
        ∫ r in Set.Ioc (0 : ℝ) (T : ℝ), g (Real.toNNReal r) := by
      have h1 : (∫ r, g (Real.toNNReal r) ∂(Measure.map NNReal.toReal baseUnif)) =
          ∫ t, g (Real.toNNReal (t : ℝ)) ∂baseUnif :=
        integral_map h_emb.measurable.aemeasurable
          (hg.comp measurable_real_toNNReal).aestronglyMeasurable
      rw [hmap_base] at h1
      have h2 : (fun t : ℝ≥0 ↦ g (Real.toNNReal (t : ℝ))) = g := funext fun t ↦ by simp
      rw [h2] at h1
      exact h1.symm
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT_pos.le,
      smul_eq_mul, heq_map, intervalIntegral.integral_of_le hT_pos.le]
  have h_lhs_eq :
      (∫ ω, (∫ t, sumExtend f (proc.X t ω) ∂μT)
        ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) =
      ∫ ω, ((T : ℝ)⁻¹ * ∫ r in (0 : ℝ)..(T : ℝ),
        sumExtend f (proc.X (Real.toNNReal r) ω))
        ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T) := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have hmeas_Xω : Measurable (fun t : ℝ≥0 ↦ proc.X t ω) :=
      proc.measurable_uncurry_X.comp (Measurable.prodMk measurable_id (measurable_const (a := ω)))
    exact h_int_unif (fun t ↦ sumExtend f (proc.X t ω))
      ((measurable_sumExtend hf).comp hmeas_Xω)
      (fun t ↦ by
        cases proc.X t ω with
        | inr u => cases u; simp only [sumExtend_inr, abs_zero]; linarith
        | inl y => simp only [sumExtend_inl]; linarith [hf_bdd y])
  have h_rhs_le :
      (∫ t, (Real.exp (-γ' * (t : ℝ)) + Real.exp (-γ * ((T : ℝ) - (t : ℝ)))) ∂μT) ≤
      (1 / γ' + 1 / γ) / (T : ℝ) := by
    let wTrunc : ℝ≥0 → ℝ := fun t ↦
      Real.exp (-γ' * (t : ℝ)) + Real.exp (-γ * ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)))
    have hw_ae : (fun t : ℝ≥0 ↦
        Real.exp (-γ' * (t : ℝ)) + Real.exp (-γ * ((T : ℝ) - (t : ℝ)))) =ᵐ[μT] wTrunc := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_) hsupp
      simp only [mem_compl_iff, mem_ofPred_eq] at ht ⊢
      intro ht_le
      apply ht
      have hm : min t T = t := min_eq_left ht_le
      dsimp [wTrunc]
      rw [hm]
    rw [integral_congr_ae hw_ae]
    rw [h_int_unif wTrunc (by dsimp [wTrunc]; fun_prop) (fun t ↦ by
      dsimp [wTrunc]
      rw [abs_of_nonneg (by positivity)]
      have h1 : Real.exp (-γ' * (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
      have hmin_le : ((min t T : ℝ≥0) : ℝ) ≤ (T : ℝ) :=
        NNReal.coe_le_coe.mpr (min_le_right _ _)
      have h2 : Real.exp (-γ * ((T : ℝ) - ((min t T : ℝ≥0) : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      linarith)]
    have hcongr_Icc : EqOn (fun r : ℝ ↦ wTrunc (Real.toNNReal r))
        (fun r : ℝ ↦ Real.exp (-γ' * r) + Real.exp (-γ * ((T : ℝ) - r)))
        (Set.uIcc 0 (T : ℝ)) := by
      intro r hr
      rw [Set.uIcc_of_le hT_pos.le, Set.mem_Icc] at hr
      dsimp [wTrunc]
      have hmin_eq : min (Real.toNNReal r) T = Real.toNNReal r :=
        min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)
      rw [hmin_eq, Real.coe_toNNReal r hr.1, max_eq_left hr.1]
    rw [intervalIntegral.integral_congr hcongr_Icc]
    let F : ℝ → ℝ := fun r ↦
      -(γ')⁻¹ * Real.exp (-γ' * r) + γ⁻¹ * Real.exp (-γ * ((T : ℝ) - r))
    have hF_deriv : ∀ r ∈ Set.uIcc 0 (T : ℝ),
        HasDerivAt F (Real.exp (-γ' * r) + Real.exp (-γ * ((T : ℝ) - r))) r := by
      intro r _
      have hd1 : HasDerivAt (fun x : ℝ ↦ -(γ')⁻¹ * Real.exp (-γ' * x))
          (Real.exp (-γ' * r)) r := by
        have h :=
          HasDerivAt.const_mul (-(γ')⁻¹)
            (HasDerivAt.exp (HasDerivAt.const_mul (-γ') (hasDerivAt_id r)))
        convert h using 1
        · rfl
        · simp only [id_eq]; field_simp [hγ'_pos.ne']
      have hd2 : HasDerivAt (fun x : ℝ ↦ γ⁻¹ * Real.exp (-γ * ((T : ℝ) - x)))
          (Real.exp (-γ * ((T : ℝ) - r))) r := by
        have h :=
          HasDerivAt.const_mul γ⁻¹
            (HasDerivAt.exp (HasDerivAt.const_mul (-γ)
              ((hasDerivAt_const r (T : ℝ)).sub (hasDerivAt_id r))))
        convert h using 1
        · rfl
        · dsimp only [Pi.sub_apply, id_eq]; field_simp [hγ.ne']; ring
      exact hd1.add hd2
    have hF_int : IntervalIntegrable
        (fun r : ℝ ↦ Real.exp (-γ' * r) + Real.exp (-γ * ((T : ℝ) - r))) volume 0 (T : ℝ) :=
      (by fun_prop : Continuous
        (fun r : ℝ ↦ Real.exp (-γ' * r) + Real.exp (-γ * ((T : ℝ) - r)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int]
    dsimp [F]
    have hsub_le :
        (-(γ')⁻¹ * Real.exp (-γ' * (T : ℝ)) +
            γ⁻¹ * Real.exp (-γ * ((T : ℝ) - (T : ℝ)))) -
          (-(γ')⁻¹ * Real.exp (-γ' * 0) +
            γ⁻¹ * Real.exp (-γ * ((T : ℝ) - 0))) ≤
        1 / γ' + 1 / γ := by
      simp only [mul_zero, Real.exp_zero, mul_one, sub_self, sub_zero]
      have h1 : 0 ≤ (γ')⁻¹ * Real.exp (-γ' * (T : ℝ)) := by positivity
      have h2 : 0 ≤ γ⁻¹ * Real.exp (-γ * (T : ℝ)) := by positivity
      rw [one_div, one_div]
      linarith
    rw [div_eq_mul_inv, mul_comm _ (T : ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr hT_pos.le)
  rw [← h_lhs_eq]
  calc |(∫ ω, (∫ t, sumExtend f (proc.X t ω) ∂μT)
          ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) -
        ∫ y, f y ∂(proc.betaQSD α lam0)|
      ≤ a3 * M * ∫ t, (Real.exp (-γ' * (t : ℝ)) +
          Real.exp (-γ * ((T : ℝ) - (t : ℝ)))) ∂μT :=
        hcor0 x T hT μT hμT_prob hsupp f hf hM hf_bdd
    _ ≤ a3 * M * ((1 / γ' + 1 / γ) / (T : ℝ)) :=
        mul_le_mul_of_nonneg_left h_rhs_le (by positivity)
    _ = a3 * (1 / γ' + 1 / γ) * M / (T : ℝ) := by ring

/-- **Optimal deterministic sampling time bound** (`lines 260–262`):
choosing $\mu_T = \delta_{t_0}$ with $t_0 = \frac{\gamma}{\gamma + \gamma'} T \in [0, T]$ in
`cor_cor0` balances both exponential error terms at rate
$\exp\left(-\frac{\gamma \gamma'}{\gamma + \gamma'} T\right)$. -/
theorem cor_optimal_dirac_bound {α : Measure E} {C γ lam0 : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ)
    (hlam0 : ∀ t : ℝ≥0, (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam0 * (t : ℝ)))
    {Q : E → Measure Ω} (hQ : proc.IsQProcess Q) :
    ∃ (a3 γ' : ℝ), 0 < a3 ∧ 0 < γ' ∧
      ∀ (x : E) (T : ℝ≥0), 0 < T →
        ∀ (f : E → ℝ), Measurable f → ∀ {M : ℝ}, 0 ≤ M → (∀ y : E, |f y| ≤ M) →
          |(∫ ω, sumExtend f (proc.X (Real.toNNReal ((γ / (γ + γ')) * (T : ℝ))) ω)
              ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) -
            ∫ y, f y ∂(proc.betaQSD α lam0)| ≤
          2 * a3 * M * Real.exp (-(γ * γ' / (γ + γ')) * (T : ℝ)) := by
  obtain ⟨a3, γ', ha3_pos, hγ'_pos, hcor0⟩ := proc.cor_cor0 hconv hlam0 hQ
  rcases hconv with ⟨_, _, hγ, _⟩
  refine ⟨a3, γ', ha3_pos, hγ'_pos, fun x T hT f hf M hM hf_bdd ↦ ?_⟩
  let t0 : ℝ≥0 := Real.toNNReal ((γ / (γ + γ')) * (T : ℝ))
  have ht0_nonneg : 0 ≤ (γ / (γ + γ')) * (T : ℝ) :=
    mul_nonneg (div_nonneg hγ.le (add_pos hγ hγ'_pos).le) T.coe_nonneg
  have ht0_coe : (t0 : ℝ) = (γ / (γ + γ')) * (T : ℝ) := Real.coe_toNNReal _ ht0_nonneg
  have ht0_le_T : t0 ≤ T := by
    rw [← NNReal.coe_le_coe, ht0_coe]
    have hfrac : γ / (γ + γ') ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [T.coe_nonneg]
  have hsupp : (Measure.dirac t0) (Set.Iic T)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iic.compl, Set.indicator_of_notMem]
    simp [ht0_le_T]
  have h1 := hcor0 x T hT (Measure.dirac t0) inferInstance hsupp f hf hM hf_bdd
  have h_lhs : (∫ ω, (∫ t, sumExtend f (proc.X t ω) ∂(Measure.dirac t0))
      ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) =
      ∫ ω, sumExtend f (proc.X t0 ω) ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T) := by
    simp [integral_dirac]
  have h_rhs :
      (∫ t, (Real.exp (-γ' * (t : ℝ)) + Real.exp (-γ * ((T : ℝ) - (t : ℝ))))
        ∂(Measure.dirac t0)) =
      2 * Real.exp (-(γ * γ' / (γ + γ')) * (T : ℝ)) := by
    rw [integral_dirac, ht0_coe]
    have heq1 : -γ' * ((γ / (γ + γ')) * (T : ℝ)) = -(γ * γ' / (γ + γ')) * (T : ℝ) := by ring
    have heq2 : -γ * ((T : ℝ) - (γ / (γ + γ')) * (T : ℝ)) =
        -(γ * γ' / (γ + γ')) * (T : ℝ) := by
      have hne : γ + γ' ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [heq1, heq2, two_mul]
  rw [h_lhs, h_rhs] at h1
  calc |(∫ ω, sumExtend f (proc.X t0 ω)
          ∂(proc.condSurvLaw (proc.P (Sum.inl x)) T)) -
        ∫ y, f y ∂(proc.betaQSD α lam0)|
      ≤ a3 * M * (2 * Real.exp (-(γ * γ' / (γ + γ')) * (T : ℝ))) := h1
    _ = 2 * a3 * M * Real.exp (-(γ * γ' / (γ + γ')) * (T : ℝ)) := by ring

end AbsorbedMarkovProcess

end ForwardConvergence

end Papers.arxiv_1611_02473
