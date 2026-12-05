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

public import Papers.arxiv_1611_02473.AbsorbedProcess
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovProcess.TwoParameterSemigroup

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Converse Theorem: Uniform Convergence of the $Q$-Process Implies Exponential QSD Mixing

This module formalizes Theorem 2.4 (Eqs. (2.4)–(2.5), Section 2, lines 273–286 and Section 3.2,
lines 379–404) of Nicolas Champagnat and Denis Villemonais, *Uniform convergence to the
$Q$-process* (`arXiv:1611.02473v2`, `Q-proc-complement-v2.tex`):

1. **Conditioned marginal state distributions and two-parameter semigroup** ($R_{s,t}^T$):
   `AbsorbedMarkovProcess.condMarginalStateDist`
   ($\mathbb{P}_\mu(X_t \in \cdot \mid T < \tau_\partial)$ for $0 \le t \le T$) and
   `AbsorbedMarkovProcess.condTransitionKernel`
   ($\delta_x R_{s,t}^T = \mathbb{P}_x(X_{t - s} \in \cdot \mid T - s < \tau_\partial)$ for
   $0 \le s \le t \le T$), together with time-shift invariance
   `condTransitionKernel_shift` (Section 3.2, unnumbered display on lines 392–396), terminal
   identity `condTransitionKernel_zero_self`, and forward Chapman–Kolmogorov semigroup identity
   `condTransitionKernel_comp` (`R_{s,u}^T = R_{t,u}^T ∘ₖ R_{s,t}^T`).
2. **Dobrushin contraction and iterated exponential decay**:
   `exists_step_dobrushinCoeff_le` ($\delta(R_{s, s+t_1}^T) \le 1/4$ for
   $T \ge s + T_1$ via `ProbabilityTheory.dobrushinCoeff_le_iff`, Eq. (3.4)), iterated semigroup
   contraction `dobrushinCoeff_condTransitionKernel_zero_self_le`
   ($\delta(R_{0,T}^T) \le (1/4)^{\lfloor (T - T_1)/t_1 \rfloor}$ via
   `ProbabilityTheory.dobrushinCoeff_comp_le`), and uniform exponential bound
   `dobrushinCoeff_condTransitionKernel_zero_self_exp_le`
   ($\delta(R_{0,T}^T) \le C_0 e^{-\gamma T}$).
3. **Existence, uniqueness, and uniform exponential convergence to the QSD** (`thm_conv_res`):
   lifting `dobrushinCoeff (R_{0,T}^T)` to arbitrary initial distributions $\mu$ via
   `ProbabilityTheory.tvDist_comp_le_mul_dobrushinCoeff`, proving total-variation Cauchy convergence
   of $T \mapsto \mathbb{P}_{x_0}(X_T \in \cdot \mid T < \tau_\partial)$ to a limiting probability
   measure $\alpha$ constructed via `Measure.ofMeasurable`, and establishing `UniformExpConvQSD`
   and uniqueness of $\alpha$.

## Main declarations

* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.condMarginalStateDist`: conditioned state
  distribution $\mathbb{P}_\mu(X_t \in \cdot \mid T < \tau_\partial)$ at intermediate time
  $t \le T$.
* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.condTransitionKernel`: conditioned two-parameter
  Markov semigroup kernel $R_{s,t}^T$ (Section 3.2, lines 391–397).
* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.condTransitionKernel_zero_self`,
  `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.condTransitionKernel_shift`,
  `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.condTransitionKernel_comp`: terminal identity,
  time-shift invariance, and Chapman–Kolmogorov composition for $R_{s,t}^T$.
* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.exists_step_dobrushinCoeff_le`,
  `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.dobrushinCoeff_condTransitionKernel_zero_self_le`:
  one-step (Eq. (3.4)) and iterated (line 400) Dobrushin contraction bounds for $R_{s,t}^T$.
* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess.thm_conv_res`: Theorem 2.4 (Eqs. (2.4)–(2.5)),
  existence and uniqueness of a quasi-stationary distribution $\alpha$ with uniform exponential
  convergence `UniformExpConvQSD` (Eq. (1.2)).

## Source correspondence

* `Q-proc-complement-v2.tex` (`arXiv:1611.02473v2`, Section 2 & Section 3.2):
  * lines 273–286 (Theorem 2.4, Eqs. (2.4)–(2.5)): `thm_conv_res`.
  * lines 381–390 (Eq. (3.4)): `exists_step_dobrushinCoeff_le`.
  * lines 391–397 (unnumbered display): `condTransitionKernel`, `condTransitionKernel_zero_self`,
    `condTransitionKernel_shift`, `condTransitionKernel_comp`.
  * lines 398–403: `dobrushinCoeff_condTransitionKernel_zero_self_le`,
    `dobrushinCoeff_condTransitionKernel_zero_self_exp_le`, `thm_conv_res`.
-/

@[expose] public section

namespace Papers.arxiv_1611_02473

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section ConverseErgodicity

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

private lemma measurableSet_inl_image {B : Set E} (hB : MeasurableSet B) :
    MeasurableSet (Sum.inl '' B : Set (E ⊕ Unit)) :=
  measurableSet_sum_iff.mpr
    ⟨by convert hB; ext x; simp,
     by convert MeasurableSet.empty; ext u; simp⟩

private lemma measurableSet_cemetery : MeasurableSet ({Sum.inr ()} : Set (E ⊕ Unit)) :=
  measurableSet_sum_iff.mpr
    ⟨by convert MeasurableSet.empty; ext x; simp,
     by convert MeasurableSet.univ; ext u; cases u; simp⟩

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq (by simp [Measure.real])

private lemma tvDist_le_two_of_univ_le_one {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    (hμ : μ Set.univ ≤ 1) (hν : ν Set.univ ≤ 1) : tvDist μ ν ≤ 2 := by
  have hetv : etvDist μ ν ≤ 2 :=
    etvDist_le_add.trans ((add_le_add hμ hν).trans_eq one_add_one_eq_two)
  have htr := ENNReal.toReal_mono (by norm_num) hetv
  rwa [ENNReal.toReal_ofNat, ← tvDist] at htr

namespace AbsorbedMarkovProcess

variable (proc : AbsorbedMarkovProcess E Ω)

/-! ### 1. Conditioned Marginal State Distributions and Two-Parameter Semigroup $R_{s,t}^T$ -/

/-- **Conditioned marginal state distribution**
$\mathbb{P}_\mu(X_t \in \cdot \mid T < \tau_\partial)$ on $E$ at an intermediate time $t \le T$. -/
noncomputable def condMarginalStateDist (μ : Measure Ω) (t T : ℝ≥0) : Measure E :=
  ((proc.condSurvLaw μ T).map (proc.X t)).comap Sum.inl

/-- At $t = T$, `condMarginalStateDist μ T T` coincides with `condStateDist μ T`. -/
theorem condMarginalStateDist_self (μ : Measure Ω) (T : ℝ≥0) :
    proc.condMarginalStateDist μ T T = proc.condStateDist μ T := rfl

/-- Evaluation of `condMarginalStateDist μ t T` on a measurable set $A \subseteq E$. -/
theorem condMarginalStateDist_apply (μ : Measure Ω) (t T : ℝ≥0) {A : Set E} (hA : MeasurableSet A) :
    (proc.condMarginalStateDist μ t T) A =
      (proc.condSurvLaw μ T) {ω : Ω | proc.X t ω ∈ Sum.inl '' A} := by
  rw [condMarginalStateDist, Measure.comap_apply Sum.inl Sum.inl_injective
    (fun _ hs ↦ measurableSet_inl_image hs) _ hA,
    Measure.map_apply (proc.measurable_X t) (measurableSet_inl_image hA)]
  rfl

/-- Explicit conditioning formula for `condMarginalStateDist` when $t \le T$. -/
theorem condMarginalStateDist_apply_eq (μ : Measure Ω) (t T : ℝ≥0)
    {A : Set E} (hA : MeasurableSet A) :
    (proc.condMarginalStateDist μ t T) A =
      (μ (survEvent proc.X T))⁻¹ *
        μ ({ω : Ω | proc.X t ω ∈ Sum.inl '' A} ∩ survEvent proc.X T) := by
  rw [proc.condMarginalStateDist_apply μ t T hA, condSurvLaw_def,
    ProbabilityTheory.cond_apply (proc.measurableSet_survEvent T), inter_comm]

/-- Real-valued version of `condMarginalStateDist_apply_eq`. -/
theorem condMarginalStateDist_real_apply_eq (μ : Measure Ω) (t T : ℝ≥0)
    {A : Set E} (hA : MeasurableSet A) :
    (proc.condMarginalStateDist μ t T).real A =
      (μ.real (survEvent proc.X T))⁻¹ *
        μ.real ({ω : Ω | proc.X t ω ∈ Sum.inl '' A} ∩ survEvent proc.X T) := by
  simp only [Measure.real, proc.condMarginalStateDist_apply_eq μ t T hA, ENNReal.toReal_mul,
    ENNReal.toReal_inv]

/-- When $t \le T$ and $\mu(T < \tau_\partial) > 0$, `condMarginalStateDist μ t T` is a probability
measure on $E$. -/
theorem isProbabilityMeasure_condMarginalStateDist {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t T : ℝ≥0} (hpos : 0 < μ (survEvent proc.X T)) (htT : t ≤ T) :
    IsProbabilityMeasure (proc.condMarginalStateDist μ t T) := by
  refine ⟨?_⟩
  rw [proc.condMarginalStateDist_apply_eq μ t T MeasurableSet.univ]
  have huniv : {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ} = survEvent proc.X t := by
    ext ω
    rw [mem_ofPred_eq, proc.mem_survEvent_iff_ne_cemetery t ω, Set.image_univ, Set.mem_range]
    cases proc.X t ω with
    | inl x => simp
    | inr u => cases u; simp
  rw [huniv, inter_eq_right.mpr (survEvent_anti proc.X htT)]
  exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)

/-- **Conditioned two-parameter Markov transition kernel** $R_{s,t}^T : \mathrm{Kernel}\,E\,E$
(`lines 391–397`): for $0 \le s \le t \le T$,
$\delta_x R_{s,t}^T = \mathbb{P}_x(X_{t-s} \in \cdot \mid T-s < \tau_\partial)$, extended by
`Measure.dirac x` outside $s \le t \le T$ so that `R_{s,t}^T` is a Markov kernel for all
$s, t, T \ge 0$. -/
noncomputable def condTransitionKernel (s t T : ℝ≥0) : Kernel E E where
  toFun x :=
    if s ≤ t ∧ t ≤ T then
      proc.condMarginalStateDist (proc.P (Sum.inl x)) (t - s) (T - s)
    else
      Measure.dirac x
  measurable' := by
    by_cases h : s ≤ t ∧ t ≤ T
    · simp only [h, and_self, ↓reduceIte]
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      have heq :
          (fun x : E ↦ proc.condMarginalStateDist (proc.P (Sum.inl x)) (t - s) (T - s) A) =
          fun x : E ↦ ((proc.P (Sum.inl x)) (survEvent proc.X (T - s)))⁻¹ *
            (proc.P (Sum.inl x))
              ({ω : Ω | proc.X (t - s) ω ∈ Sum.inl '' A} ∩ survEvent proc.X (T - s)) := by
        ext x; exact proc.condMarginalStateDist_apply_eq _ _ _ hA
      rw [heq]
      have hm1 : Measurable fun x : E ↦
          ((proc.P (Sum.inl x)) (survEvent proc.X (T - s)))⁻¹ :=
        ((proc.P.measurable_coe (proc.measurableSet_survEvent (T - s))).comp
          measurable_inl).inv
      have hm2 : Measurable fun x : E ↦
          (proc.P (Sum.inl x))
            ({ω : Ω | proc.X (t - s) ω ∈ Sum.inl '' A} ∩ survEvent proc.X (T - s)) :=
        (proc.P.measurable_coe
          (((proc.measurable_X (t - s)) (measurableSet_inl_image hA)).inter
            (proc.measurableSet_survEvent (T - s)))).comp measurable_inl
      exact hm1.mul hm2
    · simp only [h, ↓reduceIte]
      exact Measure.measurable_dirac

instance isMarkovKernel_condTransitionKernel (s t T : ℝ≥0) :
    IsMarkovKernel (proc.condTransitionKernel s t T) where
  isProbabilityMeasure x := by
    dsimp [condTransitionKernel]
    split_ifs with h
    · exact proc.isProbabilityMeasure_condMarginalStateDist
        (proc.prob_surv_pos x (T - s)) (tsub_le_tsub_right h.2 s)
    · exact Measure.dirac.isProbabilityMeasure

/-- Evaluation of `condTransitionKernel s t T x` for $s \le t \le T$. -/
theorem condTransitionKernel_apply {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) (x : E) :
    proc.condTransitionKernel s t T x =
      proc.condMarginalStateDist (proc.P (Sum.inl x)) (t - s) (T - s) := by
  simp [condTransitionKernel, hst, htT]

/-- At $s = 0$ and $t = T$, `condTransitionKernel 0 T T x` equals
$\mathbb{P}_x(X_T \in \cdot \mid T < \tau_\partial)$. -/
theorem condTransitionKernel_zero_self (T : ℝ≥0) (x : E) :
    proc.condTransitionKernel 0 T T x = proc.condStateDist (proc.P (Sum.inl x)) T := by
  rw [proc.condTransitionKernel_apply zero_le le_rfl x, tsub_zero]
  rfl

/-- **Time-shift invariance** (Section 3.2, unnumbered display on line 395): for $0 \le s \le t
\le T$, $R_{s,t}^T = R_{0, t-s}^{T-s}$. -/
theorem condTransitionKernel_shift {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    proc.condTransitionKernel s t T = proc.condTransitionKernel 0 (t - s) (T - s) := by
  ext x
  rw [proc.condTransitionKernel_apply hst htT x,
    proc.condTransitionKernel_apply zero_le (tsub_le_tsub_right htT s) x,
    tsub_zero, tsub_zero]

/-- Two-step Markov survival-intersection identity: for $x \in E$, $h_1, h_2 \ge 0$, $H \ge h_1$,
and measurable $A \subseteq E$,
$\mathbb{P}_x(\{X_{h_1 + h_2} \in \mathrm{inl}'' A\} \cap \{H < \tau_\partial\}) =
\mathbb{E}_x[\mathbf{1}_{\{h_1 < \tau_\partial\}}
\mathbb{P}_{X_{h_1}}(\{X_{h_2} \in \mathrm{inl}'' A\} \cap \{H - h_1 < \tau_\partial\})]$. -/
private lemma probReal_hit_inter_surv_add (x : E) (h1 h2 H : ℝ≥0) (hh1 : h1 ≤ H)
    {A : Set E} (hA : MeasurableSet A) :
    (proc.P (Sum.inl x)).real
        ({ω : Ω | proc.X (h1 + h2) ω ∈ Sum.inl '' A} ∩ survEvent proc.X H) =
      ∫ ω in survEvent proc.X h1,
        (proc.P (proc.X h1 ω)).real
          ({ω' : Ω | proc.X h2 ω' ∈ Sum.inl '' A} ∩ survEvent proc.X (H - h1))
        ∂(proc.P (Sum.inl x)) := by
  let S_path : Set (ℝ≥0 → E ⊕ Unit) :=
    {ξ : ℝ≥0 → E ⊕ Unit | ξ h2 ∈ Sum.inl '' A ∧ ξ (H - h1) ≠ Sum.inr ()}
  have hS_meas : MeasurableSet S_path := by
    change MeasurableSet (((fun f : ℝ≥0 → E ⊕ Unit ↦ f h2) ⁻¹' (Sum.inl '' A)) ∩
      ((fun f : ℝ≥0 → E ⊕ Unit ↦ f (H - h1)) ⁻¹' ({Sum.inr ()}ᶜ)))
    exact ((measurable_pi_apply h2) (measurableSet_inl_image hA)).inter
      ((measurable_pi_apply (H - h1)) measurableSet_cemetery.compl)
  let F : (ℝ≥0 → E ⊕ Unit) → ℝ := Set.indicator S_path (fun _ ↦ (1 : ℝ))
  have hF_meas : Measurable F := measurable_const.indicator hS_meas
  have hF_bdd : ∀ ξ, |F ξ| ≤ 1 := by
    intro ξ; dsimp [F]; by_cases hξ : ξ ∈ S_path <;> simp [hξ]
  have hshift := proc.markov_shift (Sum.inl x) h1
    (proc.measurableSet_filt_survEvent h1) hF_meas hF_bdd
  have hinner : ∀ ω : Ω,
      (∫ ω', F (fun u ↦ proc.X u ω') ∂(proc.P (proc.X h1 ω))) =
      (proc.P (proc.X h1 ω)).real
        ({ω' : Ω | proc.X h2 ω' ∈ Sum.inl '' A} ∩ survEvent proc.X (H - h1)) := by
    intro ω
    have hpre : {ω' : Ω | (fun u ↦ proc.X u ω') ∈ S_path} =
        {ω' : Ω | proc.X h2 ω' ∈ Sum.inl '' A} ∩ survEvent proc.X (H - h1) := by
      ext ω'
      simp only [S_path, mem_ofPred_eq, mem_inter_iff,
        proc.mem_survEvent_iff_ne_cemetery (H - h1) ω']
    change (∫ ω', Set.indicator {ω' : Ω | (fun u ↦ proc.X u ω') ∈ S_path} (fun _ ↦ (1 : ℝ)) ω'
      ∂(proc.P (proc.X h1 ω))) = _
    rw [hpre]
    change (∫ ω', Set.indicator (proc.X h2 ⁻¹' (Sum.inl '' A) ∩ survEvent proc.X (H - h1))
      (fun _ ↦ (1 : ℝ)) ω' ∂(proc.P (proc.X h1 ω))) = _
    rw [integral_indicator_const _
      (((proc.measurable_X h2) (measurableSet_inl_image hA)).inter
        (proc.measurableSet_survEvent (H - h1))), smul_eq_mul, mul_one]
    rfl
  simp_rw [hinner] at hshift
  have hlhs :
      (∫ ω in survEvent proc.X h1, F (fun u ↦ proc.X (h1 + u) ω) ∂(proc.P (Sum.inl x))) =
      (proc.P (Sum.inl x)).real
        ({ω : Ω | proc.X (h1 + h2) ω ∈ Sum.inl '' A} ∩ survEvent proc.X H) := by
    have hpre : {ω : Ω | (fun u ↦ proc.X (h1 + u) ω) ∈ S_path} =
        {ω : Ω | proc.X (h1 + h2) ω ∈ Sum.inl '' A} ∩ survEvent proc.X H := by
      ext ω
      simp only [S_path, mem_ofPred_eq, mem_inter_iff,
        proc.mem_survEvent_iff_ne_cemetery H ω, add_tsub_cancel_of_le hh1]
    change (∫ ω in survEvent proc.X h1,
      Set.indicator {ω : Ω | (fun u ↦ proc.X (h1 + u) ω) ∈ S_path} (fun _ ↦ (1 : ℝ)) ω
      ∂(proc.P (Sum.inl x))) = _
    have hmeas_ev : MeasurableSet
        ({ω : Ω | proc.X (h1 + h2) ω ∈ Sum.inl '' A} ∩ survEvent proc.X H) :=
      ((proc.measurable_X (h1 + h2)) (measurableSet_inl_image hA)).inter
        (proc.measurableSet_survEvent H)
    rw [hpre, integral_indicator hmeas_ev, Measure.restrict_restrict hmeas_ev,
      inter_eq_left.mpr (inter_subset_right.trans (survEvent_anti proc.X hh1))]
    simp
  exact hlhs.symm.trans hshift

/-- **Forward Chapman–Kolmogorov semigroup identity** (`line 397`): for $0 \le s \le t \le u \le T$,
$R_{s,u}^T = R_{t,u}^T \circ_k R_{s,t}^T$. -/
theorem condTransitionKernel_comp {s t u T : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u) (huT : u ≤ T) :
    proc.condTransitionKernel s u T =
      (proc.condTransitionKernel t u T) ∘ₖ (proc.condTransitionKernel s t T) := by
  ext x A hA
  rw [Kernel.comp_apply' _ _ x hA,
    proc.condTransitionKernel_apply (hst.trans htu) huT x,
    proc.condTransitionKernel_apply hst (htu.trans huT) x]
  have hp1 : IsProbabilityMeasure
      (proc.condMarginalStateDist (proc.P (Sum.inl x)) (u - s) (T - s)) :=
    proc.isProbabilityMeasure_condMarginalStateDist
      (proc.prob_surv_pos x (T - s)) (tsub_le_tsub_right huT s)
  have : IsProbabilityMeasure
      (proc.condMarginalStateDist (proc.P (Sum.inl x)) (t - s) (T - s)) :=
    proc.isProbabilityMeasure_condMarginalStateDist
      (proc.prob_surv_pos x (T - s)) (tsub_le_tsub_right (htu.trans huT) s)
  have hp2 : IsProbabilityMeasure
      ((proc.condMarginalStateDist (proc.P (Sum.inl x)) (t - s) (T - s)).bind
        (proc.condTransitionKernel t u T)) := inferInstance
  suffices hreal :
      (proc.condMarginalStateDist (proc.P (Sum.inl x)) (u - s) (T - s)).real A =
      ∫ y, (proc.condTransitionKernel t u T y).real A
        ∂(proc.condMarginalStateDist (proc.P (Sum.inl x)) (t - s) (T - s)) by
    have hbind := Measure.bind_apply_real
      (μ := proc.condMarginalStateDist (proc.P (Sum.inl x)) (t - s) (T - s))
      (proc.condTransitionKernel t u T).measurable.aemeasurable hA
      (.of_forall fun _ ↦ measure_ne_top _ _)
    rw [← hbind, Measure.real, Measure.real] at hreal
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal).trans
      (Measure.bind_apply hA (proc.condTransitionKernel t u T).measurable.aemeasurable)
  set h1 : ℝ≥0 := t - s
  set h2 : ℝ≥0 := u - t
  set H : ℝ≥0 := T - s
  have hh12 : u - s = h1 + h2 := by
    dsimp [h1, h2]
    exact (tsub_add_tsub_cancel htu hst).symm.trans (add_comm _ _)
  have hH1 : T - t = H - h1 := by
    dsimp [H, h1]
    rw [tsub_tsub_tsub_cancel_right hst]
  have hh1H : h1 ≤ H := tsub_le_tsub_right (htu.trans huT) s
  let g : E → ℝ := fun y ↦ (proc.condTransitionKernel t u T y).real A
  have hg_meas : Measurable g :=
    ((proc.condTransitionKernel t u T).measurable_coe hA).ennreal_toReal
  have hg_bdd : ∀ y, |g y| ≤ 1 := fun y ↦ by
    dsimp [g]
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one_of_prob _ _
  have hint_g :
      (∫ y, g y ∂(proc.condMarginalStateDist (proc.P (Sum.inl x)) h1 H)) =
      ((proc.P (Sum.inl x)).real (survEvent proc.X H))⁻¹ *
        ∫ ω in survEvent proc.X H, sumExtend g (proc.X h1 ω) ∂(proc.P (Sum.inl x)) := by
    have hmap_eq : Measure.map Sum.inl
        (proc.condMarginalStateDist (proc.P (Sum.inl x)) h1 H) =
        (proc.condSurvLaw (proc.P (Sum.inl x)) H).map (proc.X h1) := by
      refine Measure.ext fun S hS ↦ ?_
      rw [Measure.map_apply measurable_inl hS,
        proc.condMarginalStateDist_apply _ h1 H (measurable_inl hS),
        Measure.map_apply (proc.measurable_X h1) hS]
      have hnull : (proc.condSurvLaw (proc.P (Sum.inl x)) H)
          {ω : Ω | proc.X h1 ω = Sum.inr ()} = 0 := by
        rw [condSurvLaw_def, ProbabilityTheory.cond_apply (proc.measurableSet_survEvent H)]
        have hemp : survEvent proc.X H ∩ {ω : Ω | proc.X h1 ω = Sum.inr ()} = ∅ := by
          ext ω
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro hH hnone
          have hh1_surv : ω ∈ survEvent proc.X h1 := survEvent_anti proc.X hh1H hH
          rw [proc.mem_survEvent_iff_ne_cemetery h1 ω] at hh1_surv
          exact hh1_surv hnone
        rw [hemp, measure_empty, mul_zero]
      have heq : {ω : Ω | proc.X h1 ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)} ∪
          ({ω : Ω | proc.X h1 ω ∈ S} ∩ {ω : Ω | proc.X h1 ω = Sum.inr ()}) =
          {ω : Ω | proc.X h1 ω ∈ S} := by
        ext ω
        simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_image, mem_preimage]
        constructor
        · rintro (⟨y, hyS, hyeq⟩ | ⟨hSω, _⟩)
          · rwa [← hyeq]
          · exact hSω
        · intro hSω
          cases hval : proc.X h1 ω with
          | inl y => left; refine ⟨y, ?_, rfl⟩; rwa [hval] at hSω
          | inr u => cases u; right; exact ⟨by rwa [hval] at hSω, rfl⟩
      calc (proc.condSurvLaw (proc.P (Sum.inl x)) H)
              {ω : Ω | proc.X h1 ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)}
          = (proc.condSurvLaw (proc.P (Sum.inl x)) H)
              {ω : Ω | proc.X h1 ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)} +
            (proc.condSurvLaw (proc.P (Sum.inl x)) H)
              ({ω : Ω | proc.X h1 ω ∈ S} ∩ {ω : Ω | proc.X h1 ω = Sum.inr ()}) := by
            rw [measure_mono_null inter_subset_right hnull, add_zero]
        _ = (proc.condSurvLaw (proc.P (Sum.inl x)) H)
              ({ω : Ω | proc.X h1 ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)} ∪
                ({ω : Ω | proc.X h1 ω ∈ S} ∩ {ω : Ω | proc.X h1 ω = Sum.inr ()})) := by
            refine (measure_union ?_
              ((proc.measurable_X h1 hS).inter
                (proc.measurable_X h1 measurableSet_cemetery))).symm
            rw [Set.disjoint_left]
            rintro ω ⟨y, _, hyeq⟩ ⟨_, hnone⟩
            simp only [mem_preimage, mem_singleton_iff] at hnone
            rw [hnone] at hyeq
            cases hyeq
        _ = (proc.condSurvLaw (proc.P (Sum.inl x)) H) {ω : Ω | proc.X h1 ω ∈ S} := by rw [heq]
    have : IsProbabilityMeasure (proc.condSurvLaw (proc.P (Sum.inl x)) H) :=
      proc.isProbabilityMeasure_condSurvLaw (proc.prob_surv_pos x H)
    have : IsFiniteMeasure ((proc.condSurvLaw (proc.P (Sum.inl x)) H).map (proc.X h1)) :=
      Measure.isFiniteMeasure_map _ _
    have hint_sum : Integrable (sumExtend g)
        ((proc.condSurvLaw (proc.P (Sum.inl x)) H).map (proc.X h1)) :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (measurable_sumExtend hg_meas).aestronglyMeasurable
        (.of_forall fun z ↦ by
          cases z with
          | inr u => cases u; simp
          | inl y => simp [hg_bdd y])
    have h1_int :
        (∫ y, g y ∂(proc.condMarginalStateDist (proc.P (Sum.inl x)) h1 H)) =
        ∫ ω, sumExtend g (proc.X h1 ω) ∂(proc.condSurvLaw (proc.P (Sum.inl x)) H) := by
      calc (∫ y, g y ∂(proc.condMarginalStateDist (proc.P (Sum.inl x)) h1 H))
          = ∫ z, sumExtend g z
              ∂(Measure.map Sum.inl (proc.condMarginalStateDist (proc.P (Sum.inl x)) h1 H)) := by
            rw [← hmap_eq] at hint_sum
            rw [integral_map measurable_inl.aemeasurable hint_sum.aestronglyMeasurable]
            rfl
        _ = ∫ z, sumExtend g z
              ∂((proc.condSurvLaw (proc.P (Sum.inl x)) H).map (proc.X h1)) := by
            rw [hmap_eq]
        _ = ∫ ω, sumExtend g (proc.X h1 ω) ∂(proc.condSurvLaw (proc.P (Sum.inl x)) H) :=
            integral_map (proc.measurable_X h1).aemeasurable
              (measurable_sumExtend hg_meas).aestronglyMeasurable
    rw [h1_int, condSurvLaw_def, ProbabilityTheory.cond, integral_smul_measure]
    simp [Measure.real, smul_eq_mul]
  let psi : (ℝ≥0 → E ⊕ Unit) → ℝ := fun ξ ↦
    Set.indicator {ξ' : ℝ≥0 → E ⊕ Unit | ξ' (H - h1) ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ)) ξ
  have hpsi_meas : Measurable psi :=
    measurable_const.indicator (by
      change MeasurableSet ((fun f : ℝ≥0 → E ⊕ Unit ↦ f (H - h1)) ⁻¹' {Sum.inr ()}ᶜ)
      exact (measurable_pi_apply (H - h1)) measurableSet_cemetery.compl)
  have hpsi_bdd : ∀ ξ, |psi ξ| ≤ 1 := by
    intro ξ; dsimp [psi]; by_cases hmem : ξ (H - h1) = Sum.inr () <;> simp [hmem]
  have h_num :
      (∫ ω in survEvent proc.X H, sumExtend g (proc.X h1 ω) ∂(proc.P (Sum.inl x))) =
      ∫ ω in survEvent proc.X h1,
        (proc.P (proc.X h1 ω)).real (survEvent proc.X (H - h1)) * sumExtend g (proc.X h1 ω)
        ∂(proc.P (Sum.inl x)) := by
    let F_prod : (ℝ≥0 → E ⊕ Unit) → ℝ := fun ξ ↦ sumExtend g (ξ 0) * psi ξ
    have hFp_meas : Measurable F_prod :=
      ((measurable_sumExtend hg_meas).comp (measurable_pi_apply 0)).mul hpsi_meas
    have hFp_bdd : ∀ ξ, |F_prod ξ| ≤ 1 := by
      intro ξ
      dsimp [F_prod]
      rw [abs_mul]
      have hsg : |sumExtend g (ξ 0)| ≤ 1 := by
        cases ξ 0 with
        | inr u => cases u; simp
        | inl y => simp [hg_bdd y]
      exact (mul_le_mul hsg (hpsi_bdd ξ) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    have hshift := proc.markov_shift (Sum.inl x) h1
      (proc.measurableSet_filt_survEvent h1) hFp_meas hFp_bdd
    have hinner : ∀ ω : Ω,
        (∫ ω', F_prod (fun u ↦ proc.X u ω') ∂(proc.P (proc.X h1 ω))) =
        (proc.P (proc.X h1 ω)).real (survEvent proc.X (H - h1)) * sumExtend g (proc.X h1 ω) := by
      intro ω
      cases hval : proc.X h1 ω with
      | inr u =>
        cases u
        simp only [sumExtend_inr, mul_zero]
        refine integral_eq_zero_of_ae ?_
        have hnull : (proc.P (Sum.inr ())) {ω' : Ω | proc.X 0 ω' ≠ Sum.inr ()} = 0 := by
          have hc : (proc.P (Sum.inr ())) (proc.X 0 ⁻¹' {Sum.inr ()}) = 1 :=
            proc.prob_cemetery 0
          have hcompl : {ω' : Ω | proc.X 0 ω' ≠ Sum.inr ()} =
              (proc.X 0 ⁻¹' {Sum.inr ()})ᶜ := rfl
          rw [hcompl, prob_compl_eq_one_sub (proc.measurable_X 0 measurableSet_cemetery), hc,
            tsub_self]
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun ω' hne ↦ ?_) hnull
        simp only [mem_ofPred_eq, ne_eq] at hne ⊢
        intro h0
        apply hne
        dsimp [F_prod]
        rw [h0, sumExtend_inr, zero_mul]
      | inl y =>
        simp only [sumExtend_inl]
        have hae_x0 : ∀ᵐ ω' ∂(proc.P (Sum.inl y)), proc.X 0 ω' = Sum.inl y :=
          proc.prob_start y
        have hint_congr :
            (∫ ω', F_prod (fun u ↦ proc.X u ω') ∂(proc.P (Sum.inl y))) =
            ∫ ω', g y * psi (fun u ↦ proc.X u ω') ∂(proc.P (Sum.inl y)) := by
          refine integral_congr_ae ?_
          filter_upwards [hae_x0] with ω' h0
          dsimp [F_prod]
          rw [h0, sumExtend_inl]
        rw [hint_congr, integral_const_mul, mul_comm (g y)]
        congr 1
        have hset : {ω' : Ω | proc.X (H - h1) ω' ≠ Sum.inr ()} = survEvent proc.X (H - h1) :=
          (proc.survEvent_eq_ne_cemetery (H - h1)).symm
        change (∫ ω', Set.indicator {ω' : Ω | proc.X (H - h1) ω' ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ)) ω'
          ∂(proc.P (Sum.inl y))) = _
        rw [hset]
        simp only [integral_indicator_const _ (proc.measurableSet_survEvent (H - h1)),
          smul_eq_mul, mul_one]
    simp_rw [hinner] at hshift
    have hlhs :
        (∫ ω in survEvent proc.X h1, F_prod (fun u ↦ proc.X (h1 + u) ω) ∂(proc.P (Sum.inl x))) =
        ∫ ω in survEvent proc.X H, sumExtend g (proc.X h1 ω) ∂(proc.P (Sum.inl x)) := by
      have hset : {ω : Ω | proc.X (h1 + (H - h1)) ω ≠ Sum.inr ()} = survEvent proc.X H := by
        rw [add_tsub_cancel_of_le hh1H]
        exact (proc.survEvent_eq_ne_cemetery H).symm
      have heq_fn : (fun ω : Ω ↦ F_prod (fun u ↦ proc.X (h1 + u) ω)) =
          Set.indicator (survEvent proc.X H) (fun ω ↦ sumExtend g (proc.X h1 ω)) := by
        ext ω
        change sumExtend g (proc.X (h1 + 0) ω) *
          Set.indicator {ω' : Ω | proc.X (h1 + (H - h1)) ω' ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ)) ω =
          Set.indicator (survEvent proc.X H) (fun ω ↦ sumExtend g (proc.X h1 ω)) ω
        rw [add_zero, ← hset]
        by_cases hmem : ω ∈ {ω' : Ω | proc.X (h1 + (H - h1)) ω' ≠ Sum.inr ()}
        · rw [indicator_of_mem hmem, indicator_of_mem hmem, mul_one]
        · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, mul_zero]
      rw [heq_fn, setIntegral_indicator (proc.measurableSet_survEvent H),
        inter_eq_right.mpr (survEvent_anti proc.X hh1H)]
    exact hlhs.symm.trans hshift
  have h_prod_eval : ∀ ω ∈ survEvent proc.X h1,
      (proc.P (proc.X h1 ω)).real (survEvent proc.X (H - h1)) * sumExtend g (proc.X h1 ω) =
      (proc.P (proc.X h1 ω)).real
        ({ω' : Ω | proc.X h2 ω' ∈ Sum.inl '' A} ∩ survEvent proc.X (H - h1)) := by
    intro ω hω
    rw [proc.mem_survEvent_iff_ne_cemetery h1 ω] at hω
    cases hval : proc.X h1 ω with
    | inr u => cases u; exact absurd hval hω
    | inl y =>
      simp only [sumExtend_inl]
      dsimp [g]
      rw [proc.condTransitionKernel_apply htu huT y,
        proc.condMarginalStateDist_real_apply_eq _ h2 (T - t) hA, hH1]
      have hpos : (proc.P (Sum.inl y)).real (survEvent proc.X (H - h1)) ≠ 0 :=
        (proc.probReal_survEvent_pos y (H - h1)).ne'
      rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  rw [hint_g, h_num, setIntegral_congr_fun (proc.measurableSet_survEvent h1) h_prod_eval,
    ← proc.probReal_hit_inter_surv_add x h1 h2 H hh1H hA, ← hh12,
    proc.condMarginalStateDist_real_apply_eq _ (u - s) H hA]

/-! ### 2. Dobrushin Contraction and Iterated Exponential Decay -/

/-- Under the hypotheses Eq. (2.4) and Eq. (2.5) of Theorem 2.4, there exist $t_1 > 0$ and
$T_1 \ge t_1$ such that for all $s \ge 0$ and $T \ge s + T_1$,
$\mathrm{dobrushinCoeff}(R_{s, s+t_1}^T) \le 1/4$ (Eq. (3.4), lines 381–390). -/
theorem exists_step_dobrushinCoeff_le {Q : E → Measure Ω}
    (hQ_prob : ∀ x : E, IsProbabilityMeasure (Q x))
    (hconv_Q : ∀ t : ℝ≥0, 0 < t →
      Tendsto (fun T : ℝ≥0 ↦
        ⨆ x : E, tvDist (((Q x).map (proc.X t)).comap Sum.inl)
          (proc.condMarginalStateDist (proc.P (Sum.inl x)) t T)) atTop (𝓝 0))
    (herg_Q : Tendsto (fun t : ℝ≥0 ↦
      ⨆ p : E × E, tvDist (((Q p.1).map (proc.X t)).comap Sum.inl)
        (((Q p.2).map (proc.X t)).comap Sum.inl)) atTop (𝓝 0)) :
    ∃ (t1 T1 : ℝ≥0), 0 < t1 ∧ t1 ≤ T1 ∧
      ∀ (s T : ℝ≥0), s + T1 ≤ T →
        dobrushinCoeff (proc.condTransitionKernel s (s + t1) T) ≤ 1 / 4 := by
  have hQ_fin : ∀ (x : E) (t : ℝ≥0), IsFiniteMeasure (((Q x).map (proc.X t)).comap Sum.inl) := by
    intro x t
    have : IsProbabilityMeasure (Q x) := hQ_prob x
    refine ⟨?_⟩
    rw [Measure.comap_apply Sum.inl Sum.inl_injective
      (fun _ hs ↦ measurableSet_inl_image hs) _ MeasurableSet.univ,
      Measure.map_apply (proc.measurable_X t) (measurableSet_inl_image MeasurableSet.univ)]
    exact measure_lt_top _ _
  have h_erg_small : ∀ᶠ t : ℝ≥0 in atTop,
      (⨆ p : E × E, tvDist (((Q p.1).map (proc.X t)).comap Sum.inl)
        (((Q p.2).map (proc.X t)).comap Sum.inl)) < 1 / 6 :=
    (Metric.tendsto_nhds.mp herg_Q (1 / 6) (by norm_num)).mono fun t ht ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ tvDist_nonneg)] at ht
      exact ht
  obtain ⟨t0, ht0⟩ := Filter.eventually_atTop.mp h_erg_small
  let t1 : ℝ≥0 := max t0 1
  have ht1_pos : 0 < t1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht1_erg : (⨆ p : E × E, tvDist (((Q p.1).map (proc.X t1)).comap Sum.inl)
      (((Q p.2).map (proc.X t1)).comap Sum.inl)) ≤ 1 / 6 :=
    (ht0 t1 (le_max_left _ _)).le
  have h_conv_small : ∀ᶠ T : ℝ≥0 in atTop,
      (⨆ x : E, tvDist (((Q x).map (proc.X t1)).comap Sum.inl)
        (proc.condMarginalStateDist (proc.P (Sum.inl x)) t1 T)) < 1 / 6 :=
    (Metric.tendsto_nhds.mp (hconv_Q t1 ht1_pos) (1 / 6) (by norm_num)).mono fun T hT ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ tvDist_nonneg)] at hT
      exact hT
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp h_conv_small
  let T1 : ℝ≥0 := max T0 t1
  have ht1_le_T1 : t1 ≤ T1 := le_max_right _ _
  refine ⟨t1, T1, ht1_pos, ht1_le_T1, fun s T hsT ↦ ?_⟩
  rw [dobrushinCoeff_le_iff (by norm_num)]
  intro x y
  have hst1_le_T : s + t1 ≤ T := (add_le_add_right ht1_le_T1 s).trans hsT
  rw [proc.condTransitionKernel_apply le_self_add hst1_le_T x,
    proc.condTransitionKernel_apply le_self_add hst1_le_T y, add_tsub_cancel_left]
  set H : ℝ≥0 := T - s
  have hT1_le_H : T1 ≤ H := le_tsub_of_add_le_left hsT
  have hT0_le_H : T0 ≤ H := (le_max_left T0 t1).trans hT1_le_H
  have ht1_le_H : t1 ≤ H := ht1_le_T1.trans hT1_le_H
  have : IsFiniteMeasure (((Q x).map (proc.X t1)).comap Sum.inl) := hQ_fin x t1
  have : IsFiniteMeasure (((Q y).map (proc.X t1)).comap Sum.inl) := hQ_fin y t1
  have : IsProbabilityMeasure (proc.condMarginalStateDist (proc.P (Sum.inl x)) t1 H) :=
    proc.isProbabilityMeasure_condMarginalStateDist (proc.prob_surv_pos x H) ht1_le_H
  have : IsProbabilityMeasure (proc.condMarginalStateDist (proc.P (Sum.inl y)) t1 H) :=
    proc.isProbabilityMeasure_condMarginalStateDist (proc.prob_surv_pos y H) ht1_le_H
  have hQ_univ : ∀ (z : E) (t : ℝ≥0), (((Q z).map (proc.X t)).comap Sum.inl) Set.univ ≤ 1 := by
    intro z t
    have : IsProbabilityMeasure (Q z) := hQ_prob z
    rw [Measure.comap_apply Sum.inl Sum.inl_injective
      (fun _ hs ↦ measurableSet_inl_image hs) _ MeasurableSet.univ,
      Measure.map_apply (proc.measurable_X t) (measurableSet_inl_image MeasurableSet.univ)]
    exact prob_le_one
  have hbdd_H : BddAbove (Set.range fun w : E ↦
      tvDist (((Q w).map (proc.X t1)).comap Sum.inl)
        (proc.condMarginalStateDist (proc.P (Sum.inl w)) t1 H)) :=
    ⟨2, by
      rintro _ ⟨u, rfl⟩
      have : IsProbabilityMeasure (proc.condMarginalStateDist (proc.P (Sum.inl u)) t1 H) :=
        proc.isProbabilityMeasure_condMarginalStateDist (proc.prob_surv_pos u H) ht1_le_H
      exact tvDist_le_two_of_univ_le_one _ _ (hQ_univ u t1) (by simp)⟩
  have hbdd_conv : BddAbove (Set.range fun z : E ↦
      tvDist (((Q z).map (proc.X t1)).comap Sum.inl)
        (proc.condMarginalStateDist (proc.P (Sum.inl z)) t1 H)) :=
    ⟨1 / 6, by
      rintro _ ⟨z, rfl⟩
      exact (le_ciSup hbdd_H z).trans (hT0 H hT0_le_H).le⟩
  have hconv_x : tvDist (((Q x).map (proc.X t1)).comap Sum.inl)
      (proc.condMarginalStateDist (proc.P (Sum.inl x)) t1 H) ≤ 1 / 6 :=
    (le_ciSup hbdd_H x).trans (hT0 H hT0_le_H).le
  have hconv_y : tvDist (((Q y).map (proc.X t1)).comap Sum.inl)
      (proc.condMarginalStateDist (proc.P (Sum.inl y)) t1 H) ≤ 1 / 6 :=
    (le_ciSup hbdd_H y).trans (hT0 H hT0_le_H).le
  have herg_xy : tvDist (((Q x).map (proc.X t1)).comap Sum.inl)
      (((Q y).map (proc.X t1)).comap Sum.inl) ≤ 1 / 6 :=
    (le_ciSup (f := fun p : E × E ↦ tvDist (((Q p.1).map (proc.X t1)).comap Sum.inl)
        (((Q p.2).map (proc.X t1)).comap Sum.inl))
      ⟨2, by
        rintro _ ⟨p, rfl⟩
        exact tvDist_le_two_of_univ_le_one _ _ (hQ_univ p.1 t1) (hQ_univ p.2 t1)⟩
      (x, y)).trans ht1_erg
  calc tvDist (proc.condMarginalStateDist (proc.P (Sum.inl x)) t1 H)
          (proc.condMarginalStateDist (proc.P (Sum.inl y)) t1 H)
      ≤ tvDist (proc.condMarginalStateDist (proc.P (Sum.inl x)) t1 H)
          (((Q x).map (proc.X t1)).comap Sum.inl) +
        tvDist (((Q x).map (proc.X t1)).comap Sum.inl)
          (proc.condMarginalStateDist (proc.P (Sum.inl y)) t1 H) := tvDist_triangle _ _ _
    _ ≤ tvDist (proc.condMarginalStateDist (proc.P (Sum.inl x)) t1 H)
          (((Q x).map (proc.X t1)).comap Sum.inl) +
        (tvDist (((Q x).map (proc.X t1)).comap Sum.inl)
          (((Q y).map (proc.X t1)).comap Sum.inl) +
         tvDist (((Q y).map (proc.X t1)).comap Sum.inl)
          (proc.condMarginalStateDist (proc.P (Sum.inl y)) t1 H)) :=
        add_le_add_right (tvDist_triangle _ _ _) _
    _ ≤ 1 / 6 + (1 / 6 + 1 / 6) := by
        rw [tvDist_comm (proc.condMarginalStateDist (proc.P (Sum.inl x)) t1 H)]
        linarith
    _ = 2 * (1 / 4) := by norm_num

/-- **Iterated Dobrushin contraction** (`line 400`): if
$\mathrm{dobrushinCoeff}(R_{s, s+t_1}^T) \le 1/4$ whenever $T \ge s + T_1$, then for all
$T \ge T_1$, $\mathrm{dobrushinCoeff}(R_{0, T}^T) \le (1 / 4)^{\lfloor (T - T_1) / t_1 \rfloor}$. -/
theorem dobrushinCoeff_condTransitionKernel_zero_self_le {t1 T1 : ℝ≥0}
    (ht1_pos : 0 < t1)
    (hstep : ∀ (s T : ℝ≥0), s + T1 ≤ T →
      dobrushinCoeff (proc.condTransitionKernel s (s + t1) T) ≤ 1 / 4)
    {T : ℝ≥0} (hT : T1 ≤ T) :
    dobrushinCoeff (proc.condTransitionKernel 0 T T) ≤
      (1 / 4 : ℝ) ^ Nat.floor (((T : ℝ) - (T1 : ℝ)) / (t1 : ℝ)) := by
  set n : ℕ := Nat.floor (((T : ℝ) - (T1 : ℝ)) / (t1 : ℝ))
  have ht1_real : (0 : ℝ) < (t1 : ℝ) := NNReal.coe_pos.mpr ht1_pos
  have hn_le_real : (n : ℝ) * (t1 : ℝ) ≤ (T : ℝ) - (T1 : ℝ) :=
    (le_div_iff₀ ht1_real).mp
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hT)) ht1_real.le))
  have hn_bound : ∀ k : ℕ, k ≤ n → (k : ℝ≥0) * t1 + T1 ≤ T := by
    intro k hk
    rw [← NNReal.coe_le_coe]
    push_cast
    have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
    nlinarith
  have hind : ∀ k : ℕ, k ≤ n →
      dobrushinCoeff (proc.condTransitionKernel 0 ((k : ℝ≥0) * t1) T) ≤ (1 / 4 : ℝ) ^ k := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero]
      exact dobrushinCoeff_le_one _
    | succ k ih =>
      have hk_le_n : k ≤ n := Nat.le_of_succ_le hk
      have h_step_T1 : (k : ℝ≥0) * t1 + T1 ≤ T := hn_bound k hk_le_n
      have h_succ_T1 : ((k + 1 : ℕ) : ℝ≥0) * t1 + T1 ≤ T := hn_bound (k + 1) hk
      have h_succ_T : ((k + 1 : ℕ) : ℝ≥0) * t1 ≤ T :=
        (le_self_add : ((k + 1 : ℕ) : ℝ≥0) * t1 ≤ ((k + 1 : ℕ) : ℝ≥0) * t1 + T1).trans h_succ_T1
      have h_eq : ((k + 1 : ℕ) : ℝ≥0) * t1 = (k : ℝ≥0) * t1 + t1 := by
        push_cast; ring
      rw [h_eq, proc.condTransitionKernel_comp zero_le le_self_add (h_eq ▸ h_succ_T),
        pow_succ]
      calc dobrushinCoeff ((proc.condTransitionKernel ((k : ℝ≥0) * t1) ((k : ℝ≥0) * t1 + t1) T) ∘ₖ
              (proc.condTransitionKernel 0 ((k : ℝ≥0) * t1) T))
          ≤ dobrushinCoeff (proc.condTransitionKernel ((k : ℝ≥0) * t1) ((k : ℝ≥0) * t1 + t1) T) *
              dobrushinCoeff (proc.condTransitionKernel 0 ((k : ℝ≥0) * t1) T) :=
            (dobrushinCoeff_comp_le _ _).trans_eq (mul_comm _ _)
        _ ≤ (1 / 4) * (1 / 4 : ℝ) ^ k :=
            mul_le_mul (hstep _ _ h_step_T1) (ih hk_le_n) (dobrushinCoeff_nonneg _) (by norm_num)
        _ = (1 / 4 : ℝ) ^ k * (1 / 4) := by ring
  have hn_le_T : (n : ℝ≥0) * t1 ≤ T :=
    (le_self_add : (n : ℝ≥0) * t1 ≤ (n : ℝ≥0) * t1 + T1).trans (hn_bound n le_rfl)
  rw [proc.condTransitionKernel_comp zero_le hn_le_T le_rfl]
  calc dobrushinCoeff ((proc.condTransitionKernel ((n : ℝ≥0) * t1) T T) ∘ₖ
          (proc.condTransitionKernel 0 ((n : ℝ≥0) * t1) T))
      ≤ dobrushinCoeff (proc.condTransitionKernel ((n : ℝ≥0) * t1) T T) *
          dobrushinCoeff (proc.condTransitionKernel 0 ((n : ℝ≥0) * t1) T) :=
        (dobrushinCoeff_comp_le _ _).trans_eq (mul_comm _ _)
    _ ≤ 1 * (1 / 4 : ℝ) ^ n :=
        mul_le_mul (dobrushinCoeff_le_one _) (hind n le_rfl) (dobrushinCoeff_nonneg _) zero_le_one
    _ = (1 / 4 : ℝ) ^ n := one_mul _

/-- Uniform exponential bound $\mathrm{dobrushinCoeff}(R_{0, T}^T) \le C_0 e^{-\gamma T}$ for
all $T \ge 0$ (`line 402`). -/
theorem dobrushinCoeff_condTransitionKernel_zero_self_exp_le {t1 T1 : ℝ≥0}
    (ht1_pos : 0 < t1)
    (hstep : ∀ (s T : ℝ≥0), s + T1 ≤ T →
      dobrushinCoeff (proc.condTransitionKernel s (s + t1) T) ≤ 1 / 4) :
    ∃ (C0 γ : ℝ), 0 < C0 ∧ 0 < γ ∧
      ∀ T : ℝ≥0, dobrushinCoeff (proc.condTransitionKernel 0 T T) ≤
        C0 * Real.exp (-γ * (T : ℝ)) := by
  have ht1_real : (0 : ℝ) < (t1 : ℝ) := NNReal.coe_pos.mpr ht1_pos
  let γ : ℝ := Real.log 2 / (t1 : ℝ)
  have hγ_pos : 0 < γ := div_pos (Real.log_pos (by norm_num)) ht1_real
  let C0 : ℝ := Real.exp (γ * ((T1 : ℝ) + (t1 : ℝ)))
  refine ⟨C0, γ, Real.exp_pos _, hγ_pos, fun T ↦ ?_⟩
  by_cases hT : T1 ≤ T
  · have hiter := proc.dobrushinCoeff_condTransitionKernel_zero_self_le ht1_pos hstep hT
    set n : ℕ := Nat.floor (((T : ℝ) - (T1 : ℝ)) / (t1 : ℝ))
    have hn_gt : ((T : ℝ) - (T1 : ℝ)) / (t1 : ℝ) - 1 < (n : ℝ) := Nat.sub_one_lt_floor _
    have hnt1 : (T : ℝ) - ((T1 : ℝ) + (t1 : ℝ)) < (n : ℝ) * (t1 : ℝ) := by
      have h := (div_lt_iff₀ ht1_real).mp
        (show ((T : ℝ) - ((T1 : ℝ) + (t1 : ℝ))) / (t1 : ℝ) < (n : ℝ) by
          rw [← sub_sub, sub_div, div_self ht1_real.ne']
          linarith)
      linarith
    have hlog_bound : γ * ((T : ℝ) - ((T1 : ℝ) + (t1 : ℝ))) ≤ (n : ℝ) * Real.log 2 := by
      have h := mul_le_mul_of_nonneg_left hnt1.le hγ_pos.le
      dsimp [γ] at h ⊢
      have hcancel : Real.log 2 / (t1 : ℝ) * ((n : ℝ) * (t1 : ℝ)) = (n : ℝ) * Real.log 2 := by
        field_simp [ht1_real.ne']
      linarith
    have hpow_le : (1 / 4 : ℝ) ^ n ≤ C0 * Real.exp (-γ * (T : ℝ)) := by
      calc (1 / 4 : ℝ) ^ n
          ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        _ = Real.exp (-(n : ℝ) * Real.log 2) := by
            rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
              ← Real.exp_neg]
            ring_nf
        _ ≤ Real.exp (-γ * ((T : ℝ) - ((T1 : ℝ) + (t1 : ℝ)))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = C0 * Real.exp (-γ * (T : ℝ)) := by
            dsimp [C0]
            rw [← Real.exp_add]
            ring_nf
    exact hiter.trans hpow_le
  · push Not at hT
    have hT_lt : (T : ℝ) < (T1 : ℝ) + (t1 : ℝ) := by
      linarith [NNReal.coe_lt_coe.mpr hT, t1.coe_nonneg]
    calc dobrushinCoeff (proc.condTransitionKernel 0 T T)
        ≤ 1 := dobrushinCoeff_le_one _
      _ ≤ Real.exp (γ * (((T1 : ℝ) + (t1 : ℝ)) - (T : ℝ))) :=
          Real.one_le_exp (mul_nonneg hγ_pos.le (by linarith))
      _ = C0 * Real.exp (-γ * (T : ℝ)) := by
          dsimp [C0]
          rw [← Real.exp_add]
          ring_nf

/-! ### 3. Disintegration of $\mathbb{P}_\mu(X_T \in \cdot \mid T < \tau_\partial)$ through
$R_{0,T}^T$ and Theorem 2.4 -/

/-- Disintegration identity: for any probability measure $\mu$ on $E$ and $T \ge 0$,
$\mathbb{P}_\mu(X_T \in \cdot \mid T < \tau_\partial) = R_{0, T}^T \circ_m \nu_T$, where
$\nu_T = \mathbb{P}_\mu(X_0 \in \cdot \mid T < \tau_\partial)$ is a probability measure on $E$. -/
theorem condStateDist_initLaw_eq_comp_zero_self (μ : Measure E) [IsProbabilityMeasure μ]
    (T : ℝ≥0) :
    proc.condStateDist (proc.initLaw μ) T =
      (proc.condTransitionKernel 0 T T) ∘ₘ
        (proc.condMarginalStateDist (proc.initLaw μ) 0 T) := by
  have : IsProbabilityMeasure (proc.condStateDist (proc.initLaw μ) T) :=
    proc.isProbabilityMeasure_condStateDist (proc.initLaw_survEvent_pos μ T)
  have : IsProbabilityMeasure (proc.condMarginalStateDist (proc.initLaw μ) 0 T) :=
    proc.isProbabilityMeasure_condMarginalStateDist (proc.initLaw_survEvent_pos μ T) zero_le
  refine Measure.ext fun A hA ↦ ?_
  have hreal : (proc.condStateDist (proc.initLaw μ) T).real A =
      ((proc.condTransitionKernel 0 T T) ∘ₘ
        (proc.condMarginalStateDist (proc.initLaw μ) 0 T)).real A := by
    have h_init := proc.initLaw_real_apply μ ((proc.measurable_X T) (measurableSet_inl_image hA))
    change (proc.initLaw μ).real {ω : Ω | proc.X T ω ∈ Sum.inl '' A} = _ at h_init
    rw [Measure.bind_apply_real (proc.condTransitionKernel 0 T T).measurable.aemeasurable hA
        (.of_forall fun _ ↦ measure_ne_top _ _),
      proc.condStateDist_real_apply_eq _ T hA, h_init]
    let g : E → ℝ := fun x ↦ (proc.condTransitionKernel 0 T T x).real A
    have hg_meas : Measurable g :=
      ((proc.condTransitionKernel 0 T T).measurable_coe hA).ennreal_toReal
    have hg_bdd : ∀ x, |g x| ≤ 1 := fun x ↦ by
      dsimp [g]; rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one_of_prob _ _
    have hmap_eq : Measure.map Sum.inl
        (proc.condMarginalStateDist (proc.initLaw μ) 0 T) =
        (proc.condSurvLaw (proc.initLaw μ) T).map (proc.X 0) := by
      refine Measure.ext fun S hS ↦ ?_
      rw [Measure.map_apply measurable_inl hS,
        proc.condMarginalStateDist_apply _ 0 T (measurable_inl hS),
        Measure.map_apply (proc.measurable_X 0) hS]
      have hnull : (proc.condSurvLaw (proc.initLaw μ) T)
          {ω : Ω | proc.X 0 ω = Sum.inr ()} = 0 := by
        rw [condSurvLaw_def, ProbabilityTheory.cond_apply (proc.measurableSet_survEvent T)]
        have hemp : survEvent proc.X T ∩ {ω : Ω | proc.X 0 ω = Sum.inr ()} = ∅ := by
          ext ω
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro hT h0
          have h0_surv := survEvent_anti proc.X zero_le hT
          rw [proc.mem_survEvent_iff_ne_cemetery 0 ω] at h0_surv
          exact h0_surv h0
        rw [hemp, measure_empty, mul_zero]
      have heq : {ω : Ω | proc.X 0 ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)} ∪
          ({ω : Ω | proc.X 0 ω ∈ S} ∩ {ω : Ω | proc.X 0 ω = Sum.inr ()}) =
          {ω : Ω | proc.X 0 ω ∈ S} := by
        ext ω
        simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_image, mem_preimage]
        constructor
        · rintro (⟨y, hyS, hyeq⟩ | ⟨hSω, _⟩)
          · rwa [← hyeq]
          · exact hSω
        · intro hSω
          cases hval : proc.X 0 ω with
          | inl y => left; refine ⟨y, ?_, rfl⟩; rwa [hval] at hSω
          | inr u => cases u; right; exact ⟨by rwa [hval] at hSω, rfl⟩
      calc (proc.condSurvLaw (proc.initLaw μ) T)
              {ω : Ω | proc.X 0 ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)}
          = (proc.condSurvLaw (proc.initLaw μ) T)
              {ω : Ω | proc.X 0 ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)} +
            (proc.condSurvLaw (proc.initLaw μ) T)
              ({ω : Ω | proc.X 0 ω ∈ S} ∩ {ω : Ω | proc.X 0 ω = Sum.inr ()}) := by
            rw [measure_mono_null inter_subset_right hnull, add_zero]
        _ = (proc.condSurvLaw (proc.initLaw μ) T)
              ({ω : Ω | proc.X 0 ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)} ∪
                ({ω : Ω | proc.X 0 ω ∈ S} ∩ {ω : Ω | proc.X 0 ω = Sum.inr ()})) := by
            refine (measure_union ?_
              ((proc.measurable_X 0 hS).inter
                (proc.measurable_X 0 measurableSet_cemetery))).symm
            rw [Set.disjoint_left]
            rintro ω ⟨y, _, hyeq⟩ ⟨_, hnone⟩
            simp only [mem_preimage, mem_singleton_iff] at hnone
            rw [hnone] at hyeq
            cases hyeq
        _ = (proc.condSurvLaw (proc.initLaw μ) T) {ω : Ω | proc.X 0 ω ∈ S} := by rw [heq]
    have : IsProbabilityMeasure (proc.condSurvLaw (proc.initLaw μ) T) :=
      proc.isProbabilityMeasure_condSurvLaw (proc.initLaw_survEvent_pos μ T)
    have : IsFiniteMeasure ((proc.condSurvLaw (proc.initLaw μ) T).map (proc.X 0)) :=
      Measure.isFiniteMeasure_map _ _
    have hint_sum : Integrable (sumExtend g)
        ((proc.condSurvLaw (proc.initLaw μ) T).map (proc.X 0)) :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (measurable_sumExtend hg_meas).aestronglyMeasurable
        (.of_forall fun z ↦ by
          cases z with
          | inr u => cases u; simp
          | inl y => simp [hg_bdd y])
    have hint_eval :
        (∫ x, g x ∂(proc.condMarginalStateDist (proc.initLaw μ) 0 T)) =
        ((proc.initLaw μ).real (survEvent proc.X T))⁻¹ *
          ∫ ω in survEvent proc.X T, sumExtend g (proc.X 0 ω) ∂(proc.initLaw μ) := by
      have h1_int :
          (∫ x, g x ∂(proc.condMarginalStateDist (proc.initLaw μ) 0 T)) =
          ∫ ω, sumExtend g (proc.X 0 ω) ∂(proc.condSurvLaw (proc.initLaw μ) T) := by
        calc (∫ x, g x ∂(proc.condMarginalStateDist (proc.initLaw μ) 0 T))
            = ∫ z, sumExtend g z
                ∂(Measure.map Sum.inl (proc.condMarginalStateDist (proc.initLaw μ) 0 T)) := by
              rw [← hmap_eq] at hint_sum
              rw [integral_map measurable_inl.aemeasurable hint_sum.aestronglyMeasurable]
              rfl
          _ = ∫ z, sumExtend g z
                ∂((proc.condSurvLaw (proc.initLaw μ) T).map (proc.X 0)) := by rw [hmap_eq]
          _ = ∫ ω, sumExtend g (proc.X 0 ω) ∂(proc.condSurvLaw (proc.initLaw μ) T) :=
              integral_map (proc.measurable_X 0).aemeasurable
                (measurable_sumExtend hg_meas).aestronglyMeasurable
      rw [h1_int, condSurvLaw_def, ProbabilityTheory.cond, integral_smul_measure]
      simp [Measure.real, smul_eq_mul]
    rw [hint_eval]
    congr 1
    let phi : Ω → ℝ := (survEvent proc.X T).indicator (fun ω ↦ sumExtend g (proc.X 0 ω))
    have hphi_meas : Measurable phi :=
      ((measurable_sumExtend hg_meas).comp (proc.measurable_X 0)).indicator
        (proc.measurableSet_survEvent T)
    have hphi_bdd : ∀ ω, |phi ω| ≤ 1 := by
      intro ω
      dsimp [phi]
      by_cases hmem : ω ∈ survEvent proc.X T
      · rw [indicator_of_mem hmem]
        rcases hval : proc.X 0 ω with y | ⟨⟩
        · rw [sumExtend_inl]; exact hg_bdd y
        · rw [sumExtend_inr, abs_zero]; exact zero_le_one
      · simp [hmem]
    have : IsFiniteMeasure (μ.map (Sum.inl : E → E ⊕ Unit)) :=
      Measure.isFiniteMeasure_map μ (Sum.inl : E → E ⊕ Unit)
    have hphi_int : ∀ y : E ⊕ Unit, Integrable phi (proc.P y) := fun y ↦
      Integrable.mono' (integrable_const (1 : ℝ)) hphi_meas.aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hphi_bdd ω)
    have hbind_int :
        (∫ ω in survEvent proc.X T, sumExtend g (proc.X 0 ω) ∂(proc.initLaw μ)) =
        ∫ x, ∫ ω, phi ω ∂(proc.P (Sum.inl x)) ∂μ := by
      rw [← integral_indicator (proc.measurableSet_survEvent T)]
      change (∫ ω, phi ω ∂((μ.map Sum.inl).bind proc.P)) = _
      rw [Measure.integral_bind proc.P.measurable.aemeasurable
          (Integrable.mono' (integrable_const (1 : ℝ))
            hphi_meas.aestronglyMeasurable
            (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hphi_bdd ω)),
        integral_map measurable_inl.aemeasurable
          (hphi_meas.stronglyMeasurable.comp_snd).integral_kernel_prod_right.aestronglyMeasurable]
    rw [hbind_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hae_x0 : ∀ᵐ ω ∂(proc.P (Sum.inl x)), proc.X 0 ω = Sum.inl x := proc.prob_start x
    have hint_x :
        (∫ ω, phi ω ∂(proc.P (Sum.inl x))) =
        (proc.P (Sum.inl x)).real (survEvent proc.X T) * g x := by
      have hcongr : phi =ᵐ[proc.P (Sum.inl x)]
          (survEvent proc.X T).indicator (fun _ ↦ g x) := by
        filter_upwards [hae_x0] with ω h0
        dsimp [phi]
        by_cases hmem : ω ∈ survEvent proc.X T
        · rw [indicator_of_mem hmem, indicator_of_mem hmem, h0, sumExtend_inl]
        · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
      rw [integral_congr_ae hcongr,
        integral_indicator_const (g x) (proc.measurableSet_survEvent T), smul_eq_mul]
    rw [hint_x]
    dsimp [g]
    rw [proc.condTransitionKernel_zero_self T x, proc.condStateDist_real_apply_eq _ T hA]
    have hpos : (proc.P (Sum.inl x)).real (survEvent proc.X T) ≠ 0 :=
      (proc.probReal_survEvent_pos x T).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
    rfl
  rwa [Measure.real, Measure.real,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal

/-- Uniform total-variation contraction across arbitrary initial probability measures $\mu_1, \mu_2$
on $E$ once $\mathrm{dobrushinCoeff}(R_{0, T}^T) \le C_0 e^{-\gamma T}$. -/
theorem tvDist_condStateDist_initLaw_pair_le {C0 γ : ℝ}
    (hdob : ∀ T : ℝ≥0, dobrushinCoeff (proc.condTransitionKernel 0 T T) ≤
      C0 * Real.exp (-γ * (T : ℝ)))
    (μ₁ μ₂ : Measure E) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (T : ℝ≥0) :
    tvDist (proc.condStateDist (proc.initLaw μ₁) T)
        (proc.condStateDist (proc.initLaw μ₂) T) ≤
      2 * C0 * Real.exp (-γ * (T : ℝ)) := by
  have : IsProbabilityMeasure (proc.condMarginalStateDist (proc.initLaw μ₁) 0 T) :=
    proc.isProbabilityMeasure_condMarginalStateDist (proc.initLaw_survEvent_pos μ₁ T) zero_le
  have : IsProbabilityMeasure (proc.condMarginalStateDist (proc.initLaw μ₂) 0 T) :=
    proc.isProbabilityMeasure_condMarginalStateDist (proc.initLaw_survEvent_pos μ₂ T) zero_le
  rw [proc.condStateDist_initLaw_eq_comp_zero_self μ₁ T,
    proc.condStateDist_initLaw_eq_comp_zero_self μ₂ T]
  calc tvDist ((proc.condTransitionKernel 0 T T) ∘ₘ
          (proc.condMarginalStateDist (proc.initLaw μ₁) 0 T))
        ((proc.condTransitionKernel 0 T T) ∘ₘ
          (proc.condMarginalStateDist (proc.initLaw μ₂) 0 T))
      ≤ dobrushinCoeff (proc.condTransitionKernel 0 T T) *
          tvDist (proc.condMarginalStateDist (proc.initLaw μ₁) 0 T)
            (proc.condMarginalStateDist (proc.initLaw μ₂) 0 T) :=
        tvDist_comp_le_mul_dobrushinCoeff (proc.condTransitionKernel 0 T T) (by simp)
    _ ≤ dobrushinCoeff (proc.condTransitionKernel 0 T T) * 2 :=
        mul_le_mul_of_nonneg_left
          (tvDist_le_two_of_univ_le_one _ _ (by simp) (by simp)) (dobrushinCoeff_nonneg _)
    _ = 2 * dobrushinCoeff (proc.condTransitionKernel 0 T T) := by ring
    _ ≤ 2 * (C0 * Real.exp (-γ * (T : ℝ))) :=
        mul_le_mul_of_nonneg_left (hdob T) zero_le_two
    _ = 2 * C0 * Real.exp (-γ * (T : ℝ)) := by ring

/-- **Theorem 2.4** (Eqs. (2.4)–(2.5), lines 273–286 and 379–404): if there exists a family of
probability measures $(\mathbb{Q}_x)_{x \in E}$ whose state marginals satisfy
$\lim_{T \to +\infty} \sup_{x \in E}
\|\mathbb{Q}_x(X_t \in \cdot) - \mathbb{P}_x(X_t \in \cdot \mid T < \tau_\partial)\|_{\mathrm{TV}}
= 0$
for all $t > 0$ and
$\lim_{t \to +\infty} \sup_{x, y \in E}
\|\mathbb{Q}_x(X_t \in \cdot) - \mathbb{Q}_y(X_t \in \cdot)\|_{\mathrm{TV}} = 0$,
then $(\mathbb{P}_x)_{x \in E}$ admits a unique quasi-stationary distribution $\alpha$ and there
exist constants $C, \gamma > 0$ such that uniform exponential convergence (Eq. (1.2),
`UniformExpConvQSD α C γ`) holds. -/
theorem thm_conv_res [Nonempty E] {Q : E → Measure Ω}
    (hQ_prob : ∀ x : E, IsProbabilityMeasure (Q x))
    (hconv_Q : ∀ t : ℝ≥0, 0 < t →
      Tendsto (fun T : ℝ≥0 ↦
        ⨆ x : E, tvDist (((Q x).map (proc.X t)).comap Sum.inl)
          (proc.condMarginalStateDist (proc.P (Sum.inl x)) t T)) atTop (𝓝 0))
    (herg_Q : Tendsto (fun t : ℝ≥0 ↦
      ⨆ p : E × E, tvDist (((Q p.1).map (proc.X t)).comap Sum.inl)
        (((Q p.2).map (proc.X t)).comap Sum.inl)) atTop (𝓝 0)) :
    (∃! α : Measure E, proc.IsQuasiStationaryDist α) ∧
      ∃ (α : Measure E) (C γ : ℝ), 0 < C ∧ 0 < γ ∧ proc.UniformExpConvQSD α C γ := by
  classical
  obtain ⟨t1, T1, ht1_pos, _, hstep⟩ :=
    proc.exists_step_dobrushinCoeff_le hQ_prob hconv_Q herg_Q
  obtain ⟨C0', γ, hC0'_pos, hγ_pos, hdob⟩ :=
    proc.dobrushinCoeff_condTransitionKernel_zero_self_exp_le ht1_pos hstep
  set C0 : ℝ := 2 * C0'
  have hC0_pos : 0 < C0 := by positivity
  obtain ⟨x0⟩ := ‹Nonempty E›
  let ν : ℝ≥0 → Measure E := fun T ↦ proc.condStateDist (proc.initLaw (Measure.dirac x0)) T
  have hν_prob : ∀ T : ℝ≥0, IsProbabilityMeasure (ν T) := fun T ↦
    proc.isProbabilityMeasure_condStateDist (proc.initLaw_survEvent_pos (Measure.dirac x0) T)
  have hν_cauchy : ∀ (Ta Tb : ℝ≥0), Ta ≤ Tb →
      tvDist (ν Tb) (ν Ta) ≤ C0 * Real.exp (-γ * (Ta : ℝ)) := by
    intro Ta Tb hTab
    have hdiff : Tb = (Tb - Ta) + Ta := (tsub_add_cancel_of_le hTab).symm
    have h_add : ν Tb = proc.condStateDist (proc.initLaw (ν (Tb - Ta))) Ta := by
      have h1 := proc.condStateDist_initLaw_add (Measure.dirac x0) (Tb - Ta) Ta
      rwa [← hdiff] at h1
    have : IsProbabilityMeasure (ν (Tb - Ta)) := hν_prob (Tb - Ta)
    rw [h_add]
    exact proc.tvDist_condStateDist_initLaw_pair_le hdob (ν (Tb - Ta)) (Measure.dirac x0) Ta
  have hseq_cauchy : ∀ (A : Set E), MeasurableSet A →
      CauchySeq (fun n : ℕ ↦ (ν (n : ℝ≥0)).real A) := by
    intro A hA
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ C0 * Real.exp (-γ * (n : ℝ))) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ_pos))).comp
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_apply, id_eq, mul_zero] using h1.const_mul C0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hN_bound : C0 * Real.exp (-γ * (N : ℝ)) < ε / 2 := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have hle_N : ∀ k : ℕ, N ≤ k →
        |(ν (k : ℝ≥0)).real A - (ν (N : ℝ≥0)).real A| ≤ C0 * Real.exp (-γ * (N : ℝ)) := by
      intro k hk
      have : IsProbabilityMeasure (ν (k : ℝ≥0)) := hν_prob (k : ℝ≥0)
      have : IsProbabilityMeasure (ν (N : ℝ≥0)) := hν_prob (N : ℝ≥0)
      exact (abs_measureReal_sub_le_tvDist hA).trans
        (hν_cauchy (N : ℝ≥0) (k : ℝ≥0) (Nat.cast_le.mpr hk))
    calc dist ((ν (m : ℝ≥0)).real A) ((ν (n : ℝ≥0)).real A)
        = |(ν (m : ℝ≥0)).real A - (ν (n : ℝ≥0)).real A| := Real.dist_eq _ _
      _ ≤ |(ν (m : ℝ≥0)).real A - (ν (N : ℝ≥0)).real A| +
            |(ν (n : ℝ≥0)).real A - (ν (N : ℝ≥0)).real A| := by
          rw [abs_sub_comm ((ν (n : ℝ≥0)).real A)]
          exact abs_sub_le _ _ _
      _ ≤ C0 * Real.exp (-γ * (N : ℝ)) + C0 * Real.exp (-γ * (N : ℝ)) :=
          add_le_add (hle_N m hm) (hle_N n hn)
      _ < ε / 2 + ε / 2 := add_lt_add hN_bound hN_bound
      _ = ε := add_halves ε
  have hL_exists : ∀ (A : Set E), MeasurableSet A →
      ∃ l : ℝ, Tendsto (fun n : ℕ ↦ (ν (n : ℝ≥0)).real A) atTop (𝓝 l) := fun A hA ↦
    cauchySeq_tendsto_of_complete (hseq_cauchy A hA)
  let L : Set E → ℝ := fun A ↦ if hA : MeasurableSet A then (hL_exists A hA).choose else 0
  have hL_tendsto : ∀ {A : Set E} (hA : MeasurableSet A),
      Tendsto (fun n : ℕ ↦ (ν (n : ℝ≥0)).real A) atTop (𝓝 (L A)) := by
    intro A hA
    simp only [L, hA, ↓reduceDIte]
    exact (hL_exists A hA).choose_spec
  have hL_nonneg : ∀ {A : Set E} (hA : MeasurableSet A), 0 ≤ L A := fun hA ↦
    ge_of_tendsto (hL_tendsto hA) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  have hL_le_one : ∀ {A : Set E} (hA : MeasurableSet A), L A ≤ 1 := fun hA ↦
    le_of_tendsto (hL_tendsto hA) (Eventually.of_forall fun n ↦ by
      have : IsProbabilityMeasure (ν (n : ℝ≥0)) := hν_prob (n : ℝ≥0)
      exact measureReal_le_one_of_prob _ _)
  have hL_rate : ∀ (T : ℝ≥0) {A : Set E} (hA : MeasurableSet A),
      |(ν T).real A - L A| ≤ C0 * Real.exp (-γ * (T : ℝ)) := by
    intro T A hA
    have h_ev : ∀ᶠ n : ℕ in atTop,
        |(ν T).real A - (ν (n : ℝ≥0)).real A| ≤ C0 * Real.exp (-γ * (T : ℝ)) := by
      refine (Filter.eventually_ge_atTop (Nat.ceil (T : ℝ))).mono fun n hn ↦ ?_
      have hTn : T ≤ (n : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        exact (Nat.le_ceil (T : ℝ)).trans (Nat.cast_le.mpr hn)
      have : IsProbabilityMeasure (ν T) := hν_prob T
      have : IsProbabilityMeasure (ν (n : ℝ≥0)) := hν_prob (n : ℝ≥0)
      rw [abs_sub_comm]
      exact (abs_measureReal_sub_le_tvDist hA).trans (hν_cauchy T (n : ℝ≥0) hTn)
    have hlim : Tendsto (fun n : ℕ ↦ |(ν T).real A - (ν (n : ℝ≥0)).real A|)
        atTop (𝓝 |(ν T).real A - L A|) :=
      (tendsto_const_nhds.sub (hL_tendsto hA)).abs
    exact le_of_tendsto hlim h_ev
  have hL_empty : L ∅ = 0 :=
    tendsto_nhds_unique (hL_tendsto MeasurableSet.empty) (by simp)
  have hL_univ : L Set.univ = 1 :=
    tendsto_nhds_unique (hL_tendsto MeasurableSet.univ) (by
      have h1 : (fun n : ℕ ↦ (ν (n : ℝ≥0)).real Set.univ) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by
        have : IsProbabilityMeasure (ν (n : ℝ≥0)) := hν_prob (n : ℝ≥0)
        simp
      rw [h1]
      exact tendsto_const_nhds)
  have hL_add : ∀ {A B : Set E}, MeasurableSet A → MeasurableSet B → Disjoint A B →
      L (A ∪ B) = L A + L B := by
    intro A B hA hB hdisj
    have h_eq : (fun n : ℕ ↦ (ν (n : ℝ≥0)).real (A ∪ B)) =
        fun n : ℕ ↦ (ν (n : ℝ≥0)).real A + (ν (n : ℝ≥0)).real B := funext fun n ↦ by
      have : IsProbabilityMeasure (ν (n : ℝ≥0)) := hν_prob (n : ℝ≥0)
      exact measureReal_union hdisj hB
    have ht1 := hL_tendsto (hA.union hB)
    rw [h_eq] at ht1
    exact tendsto_nhds_unique ht1 ((hL_tendsto hA).add (hL_tendsto hB))
  have hL_finset : ∀ (s : Finset ℕ) (B : ℕ → Set E),
      (∀ i, MeasurableSet (B i)) → Pairwise (Function.onFun Disjoint B) →
      L (⋃ i ∈ s, B i) = ∑ i ∈ s, L (B i) := by
    intro s B hB hdisj
    induction s using Finset.induction_on with
    | empty => simp [hL_empty]
    | @insert a s ha ih =>
      have hunion : (⋃ i ∈ insert a s, B i) = B a ∪ ⋃ i ∈ s, B i := by
        ext x; simp
      have hmeas_s : MeasurableSet (⋃ i ∈ s, B i) :=
        Finset.measurableSet_biUnion s fun i _ ↦ hB i
      have hdisj_as : Disjoint (B a) (⋃ i ∈ s, B i) :=
        Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj (fun h ↦ ha (h ▸ hi))
      rw [hunion, hL_add (hB a) hmeas_s hdisj_as, ih, Finset.sum_insert ha]
  have hL_iUnion : ∀ (B : ℕ → Set E),
      (∀ i, MeasurableSet (B i)) → Pairwise (Function.onFun Disjoint B) →
      HasSum (fun i ↦ L (B i)) (L (⋃ i, B i)) := by
    intro B hB hdisj
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ hL_nonneg (hB i))]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend_N : Tendsto (fun N : ℕ ↦ C0 * Real.exp (-γ * (N : ℝ))) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ_pos))).comp
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_apply, id_eq, mul_zero] using h1.const_mul C0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_N (ε / 3) (by linarith)
    have hN_lt : C0 * Real.exp (-γ * (N : ℝ)) < ε / 3 := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have : IsProbabilityMeasure (ν (N : ℝ≥0)) := hν_prob (N : ℝ≥0)
    have hne_top : (∑' i, (ν (N : ℝ≥0)) (B i)) ≠ ⊤ := by
      rw [← measure_iUnion hdisj hB]
      exact measure_ne_top _ _
    have hsum_N : HasSum (fun i ↦ (ν (N : ℝ≥0)).real (B i))
        ((ν (N : ℝ≥0)).real (⋃ i, B i)) := by
      have hs := (ENNReal.summable_toReal hne_top).hasSum
      have htsum : (∑' i : ℕ, ((ν (N : ℝ≥0)) (B i)).toReal) =
          (ν (N : ℝ≥0)).real (⋃ i, B i) := by
        rw [Measure.real, measure_iUnion hdisj hB,
          ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
      rwa [htsum] at hs
    have htend_K := hsum_N.tendsto_sum_nat
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend_K (ε / 3) (by linarith)
    refine ⟨M, fun K hK ↦ ?_⟩
    have hK_lt : |(∑ i ∈ Finset.range K, (ν (N : ℝ≥0)).real (B i)) -
        (ν (N : ℝ≥0)).real (⋃ i, B i)| < ε / 3 := by
      have h := hM K hK
      rwa [Real.dist_eq] at h
    have h_range_eq : (∑ i ∈ Finset.range K, L (B i)) = L (⋃ i ∈ Finset.range K, B i) :=
      (hL_finset (Finset.range K) B hB hdisj).symm
    have h_sub_union : (⋃ i, B i) = (⋃ i ∈ Finset.range K, B i) ∪
        (⋃ i, B (i + K)) := by
      ext x
      simp only [mem_iUnion, Finset.mem_range, mem_union]
      constructor
      · rintro ⟨i, hxi⟩
        by_cases hi : i < K
        · left; exact ⟨i, hi, hxi⟩
        · right; refine ⟨i - K, ?_⟩; rwa [Nat.sub_add_cancel (Nat.not_lt.mp hi)]
      · rintro (⟨i, _, hxi⟩ | ⟨j, hxj⟩)
        · exact ⟨i, hxi⟩
        · exact ⟨j + K, hxj⟩
    have h_disj_tail : Disjoint (⋃ i ∈ Finset.range K, B i) (⋃ i, B (i + K)) := by
      rw [Set.disjoint_left]
      rintro x hx1 hx2
      simp only [mem_iUnion, Finset.mem_range] at hx1 hx2
      obtain ⟨i, hiK, hxi⟩ := hx1
      obtain ⟨j, hxj⟩ := hx2
      have hne : i ≠ j + K := by omega
      exact Set.disjoint_left.mp (hdisj hne) hxi hxj
    have hmeas_head : MeasurableSet (⋃ i ∈ Finset.range K, B i) :=
      Finset.measurableSet_biUnion (Finset.range K) fun i _ ↦ hB i
    have hmeas_tail : MeasurableSet (⋃ i, B (i + K)) :=
      MeasurableSet.iUnion fun i ↦ hB (i + K)
    have htail_nonneg : 0 ≤ L (⋃ i, B (i + K)) := hL_nonneg hmeas_tail
    have hdiff_tail : L (⋃ i, B i) - ∑ i ∈ Finset.range K, L (B i) = L (⋃ i, B (i + K)) := by
      rw [h_range_eq, h_sub_union, hL_add hmeas_head hmeas_tail h_disj_tail]
      ring
    have h_ν_head : (∑ i ∈ Finset.range K, (ν (N : ℝ≥0)).real (B i)) =
        (ν (N : ℝ≥0)).real (⋃ i ∈ Finset.range K, B i) := by
      suffices hsum : ∀ s : Finset ℕ,
          (∑ i ∈ s, (ν (N : ℝ≥0)).real (B i)) = (ν (N : ℝ≥0)).real (⋃ i ∈ s, B i) from
        hsum (Finset.range K)
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.set_biUnion_insert, ih,
          measureReal_union _ (Finset.measurableSet_biUnion s fun i _ ↦ hB i)
            (measure_ne_top _ _) (measure_ne_top _ _)]
        rw [Set.disjoint_iUnion_right]
        intro i
        rw [Set.disjoint_iUnion_right]
        intro hi
        exact hdisj (fun h_eq ↦ ha (h_eq ▸ hi))
    have h_ν_tail : (ν (N : ℝ≥0)).real (⋃ i, B (i + K)) ≤ ε / 3 := by
      have h_eq_N : (ν (N : ℝ≥0)).real (⋃ i, B i) -
          (ν (N : ℝ≥0)).real (⋃ i ∈ Finset.range K, B i) =
          (ν (N : ℝ≥0)).real (⋃ i, B (i + K)) := by
        rw [h_sub_union,
          measureReal_union h_disj_tail hmeas_tail (measure_ne_top _ _) (measure_ne_top _ _)]
        ring
      have hneg := (neg_le_abs _).trans hK_lt.le
      rw [← h_eq_N, ← h_ν_head]
      linarith
    have h_L_tail_le : L (⋃ i, B (i + K)) ≤ (ν (N : ℝ≥0)).real (⋃ i, B (i + K)) +
        C0 * Real.exp (-γ * (N : ℝ)) := by
      have hneg := (neg_le_abs _).trans (hL_rate (N : ℝ≥0) hmeas_tail)
      rw [NNReal.coe_natCast] at hneg
      linarith
    rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub, hdiff_tail]
    linarith
  let α : Measure E := Measure.ofMeasurable
    (fun A _ ↦ ENNReal.ofReal (L A))
    (by simp [hL_empty])
    (fun B hB hdisj ↦ by
      rw [← (hL_iUnion B hB hdisj).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hL_nonneg (hB i)) (hL_iUnion B hB hdisj).summable])
  have hα_real : ∀ {A : Set E} (hA : MeasurableSet A), α.real A = L A := by
    intro A hA
    rw [Measure.real, Measure.ofMeasurable_apply A hA, ENNReal.toReal_ofReal (hL_nonneg hA)]
  have hα_prob : IsProbabilityMeasure α :=
    ⟨by rw [Measure.ofMeasurable_apply Set.univ MeasurableSet.univ, hL_univ, ENNReal.ofReal_one]⟩
  have hν_to_α : ∀ T : ℝ≥0, tvDist (ν T) α ≤ 2 * C0 * Real.exp (-γ * (T : ℝ)) := by
    intro T
    have : IsProbabilityMeasure (ν T) := hν_prob T
    have hetv : etvDist (ν T) α ≤ 2 * ENNReal.ofReal (C0 * Real.exp (-γ * (T : ℝ))) := by
      refine (etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_
      have hsub : (ν T).real A ≤ α.real A + C0 * Real.exp (-γ * (T : ℝ)) := by
        rw [hα_real hA]
        linarith [(le_abs_self _).trans (hL_rate T hA)]
      have h1 := ENNReal.ofReal_le_ofReal hsub
      rwa [ENNReal.ofReal_add measureReal_nonneg (by positivity),
        ofReal_measureReal, ofReal_measureReal] at h1
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity),
      ← tvDist] at htr
    linarith
  have hconv_unif : proc.UniformExpConvQSD α (3 * C0) γ := by
    refine ⟨hα_prob, by positivity, hγ_pos, fun μ hμ T ↦ ?_⟩
    have : IsProbabilityMeasure (ν T) := hν_prob T
    have : IsProbabilityMeasure (proc.condStateDist (proc.initLaw μ) T) :=
      proc.isProbabilityMeasure_condStateDist (proc.initLaw_survEvent_pos μ T)
    calc tvDist (proc.condStateDist (proc.initLaw μ) T) α
        ≤ tvDist (proc.condStateDist (proc.initLaw μ) T) (ν T) + tvDist (ν T) α :=
          tvDist_triangle _ _ _
      _ ≤ C0 * Real.exp (-γ * (T : ℝ)) + 2 * C0 * Real.exp (-γ * (T : ℝ)) :=
          add_le_add (proc.tvDist_condStateDist_initLaw_pair_le hdob μ (Measure.dirac x0) T)
            (hν_to_α T)
      _ = 3 * C0 * Real.exp (-γ * (T : ℝ)) := by ring
  refine ⟨⟨α, hconv_unif.isQuasiStationaryDist,
      fun α' hα' ↦ AbsorbedMarkovProcess.UniformExpConvQSD.eq_of_isQuasiStationaryDist
        proc hconv_unif hα'⟩,
    α, 3 * C0, γ, by positivity, hγ_pos, hconv_unif⟩

end AbsorbedMarkovProcess

end ConverseErgodicity

end Papers.arxiv_1611_02473
