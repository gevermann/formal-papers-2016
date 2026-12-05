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

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_1611_02473.ConverseErgodicity
public import Papers.arxiv_1611_02473.ForwardConvergence

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Concrete Non-Degenerate Witness for `arXiv:1611.02473v2`

This module constructs an explicit, non-degenerate two-state continuous-time absorbed Markov
process on `E := Bool` (`true` and `false` as non-cemetery states, `Sum.inr ()` as the absorbing
cemetery $\partial \notin E$) and proves that all structures and main theorem hypotheses of the
formalization are jointly inhabited on this genuine continuous-time process:

1. **Dynamics**:
   * Starting from `true`, the process stays at `true` until an independent unit-rate exponential
     killing time $\tau_k \sim \mathrm{Exp}(1)$, when it enters $\partial$.
   * Starting from `false`, the process jumps from `false` to `true` at an independent unit-rate
     exponential time $\tau_j \sim \mathrm{Exp}(1)$ and enters $\partial$ at an independent
     unit-rate exponential killing time $\tau_k \sim \mathrm{Exp}(1)$.
   * Starting from $\partial$, the process stays at $\partial$ for all $t \ge 0$.
2. **Exact quasi-stationary and $Q$-process invariants**:
   * Survival probability is $\mathbb{P}_x(t < \tau_\partial) = e^{-t}$ for every $x \in E$ and
     $t \ge 0$, so the survival eigenvalue is $\lambda_0 = 1 > 0$.
   * The Dirac measure $\alpha = \delta_{\mathrm{true}}$ on `Bool` is the unique quasi-stationary
     distribution (`IsQuasiStationaryDist`), and uniform exponential convergence
     `UniformExpConvQSD (Measure.dirac true) 2 1` holds across all initial probability measures.
   * The unkilled Markov family $(\mathbb{Q}_x)_{x \in \mathrm{Bool}}$ (obtained by setting
     $\tau_k = \infty$ with the same $\tau_j \sim \mathrm{Exp}(1)$ transition law) satisfies
     `IsQProcess twoStateQ` as well as the ergodic hypotheses of Theorem 2.4 (`thm_conv_res`),
     with $\beta = \delta_{\mathrm{true}}$ as the stationary distribution of the $Q$-process.

## Main declarations

* `Papers.arxiv_1611_02473.TwoStateSample`: sample space `(Bool ⊕ Unit) × ℝ≥0∞ × ℝ`.
* `Papers.arxiv_1611_02473.twoStateProcess`: `AbsorbedMarkovProcess Bool TwoStateSample`.
* `Papers.arxiv_1611_02473.twoStateQ`: explicit $Q$-process kernel family on `Bool`.
* `Papers.arxiv_1611_02473.twoState_uniformExpConvQSD`,
  `Papers.arxiv_1611_02473.twoState_isQProcess`,
  `Papers.arxiv_1611_02473.twoState_joint_witness`: joint verification of `UniformExpConvQSD`,
  `IsQuasiStationaryDist`, `IsQProcess`, and Theorem 2.4's hypotheses on a nontrivial state space.
-/

@[expose] public section

namespace Papers.arxiv_1611_02473

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section TwoStateWitness

private lemma probReal_le_one_local {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq (by simp [Measure.real])

private lemma tendsto_coe_nnreal : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨Real.toNNReal b, fun _ hx ↦ Real.toNNReal_le_iff_le_coe.mp hx⟩

private lemma measurableSet_boolSum (s : Set (Bool ⊕ Unit)) : MeasurableSet s :=
  measurableSet_sum_iff.mpr ⟨.of_discrete, .of_discrete⟩

private lemma measurable_integral_unitExp (ν : Measure ℝ) [IsFiniteMeasure ν]
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun x : ℝ ↦ ∫ y : ℝ, g (x, y) ∂ν) :=
  (hg.stronglyMeasurable.integral_kernel_prod_right
    (f := fun x y ↦ g (x, y)) (κ := Kernel.const ℝ ν)).measurable

/-- Sample space $\Omega = (\mathrm{Bool} \oplus \mathrm{Unit}) \times \mathbb{R}_{\ge 0}^\infty
\times \mathbb{R}$ carrying initial state $y_0$, absorption time $\tau_k \in \mathbb{R}_{\ge
0}^\infty$, and jump time $\tau_j \in \mathbb{R}$. -/
abbrev TwoStateSample : Type := (Bool ⊕ Unit) × ℝ≥0∞ × ℝ

/-- State trajectory $(X_t(\omega))_{t \ge 0}$ in $\mathrm{Bool} \oplus \mathrm{Unit}$:
from `true` it remains at `true` until $\tau_k$; from `false` it jumps to `true` at $\tau_j$
before absorption at $\tau_k$; from $\partial$ it stays at $\partial$. -/
noncomputable def twoStateX (t : ℝ≥0) (ω : TwoStateSample) : Bool ⊕ Unit :=
  match ω.1 with
  | Sum.inr () => Sum.inr ()
  | Sum.inl true => if (t : ℝ≥0∞) < ω.2.1 then Sum.inl true else Sum.inr ()
  | Sum.inl false =>
      if (t : ℝ≥0∞) < ω.2.1 then
        if (t : ℝ) < ω.2.2 then Sum.inl false else Sum.inl true
      else
        Sum.inr ()

/-- Unit-rate exponential probability measure $\mathrm{Exp}(1)$ on $\mathbb{R}$. -/
noncomputable def unitExpMeasure : Measure ℝ := expMeasure 1

private instance : IsProbabilityMeasure unitExpMeasure := by
  unfold unitExpMeasure
  exact isProbabilityMeasure_expMeasure zero_lt_one

/-- Product noise measure on $\mathbb{R}_{\ge 0}^\infty \times \mathbb{R}$
for $(\tau_k, \tau_j)$. -/
noncomputable def twoStateNoiseMeasure : Measure (ℝ≥0∞ × ℝ) :=
  (unitExpMeasure.map ENNReal.ofReal).prod unitExpMeasure

private instance : IsProbabilityMeasure twoStateNoiseMeasure := by
  unfold twoStateNoiseMeasure
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Initial-state Markov kernel $(\mathbb{P}_y)_{y \in \mathrm{Bool} \oplus \mathrm{Unit}}$
for the two-state absorbed process, with independent $\tau_k, \tau_j \sim \mathrm{Exp}(1)$. -/
noncomputable def twoStateP : Kernel (Bool ⊕ Unit) TwoStateSample :=
  Kernel.id.prod (Kernel.const (Bool ⊕ Unit) twoStateNoiseMeasure)

private lemma twoStateP_apply (y : Bool ⊕ Unit) :
    twoStateP y = (Measure.dirac y).prod twoStateNoiseMeasure := by
  simp [twoStateP, Kernel.prod_apply, Kernel.id_apply]

private instance : IsMarkovKernel twoStateP := ⟨fun y ↦ by
  rw [twoStateP_apply]
  exact Measure.prod.instIsProbabilityMeasure _ _⟩

lemma measurable_twoStateX_uncurry :
    Measurable (Function.uncurry twoStateX) := by
  have hm_coe_enn : Measurable (fun p : ℝ≥0 × TwoStateSample ↦ (p.1 : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp measurable_fst
  have hm_coe_real : Measurable (fun p : ℝ≥0 × TwoStateSample ↦ (p.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp measurable_fst
  have hm_true : Measurable (fun p : ℝ≥0 × TwoStateSample ↦
      if (p.1 : ℝ≥0∞) < p.2.2.1 then (Sum.inl true : Bool ⊕ Unit) else Sum.inr ()) :=
    Measurable.ite
      (measurableSet_lt hm_coe_enn (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      measurable_const measurable_const
  have hm_false : Measurable (fun p : ℝ≥0 × TwoStateSample ↦
      if (p.1 : ℝ≥0∞) < p.2.2.1 then
        if (p.1 : ℝ) < p.2.2.2 then (Sum.inl false : Bool ⊕ Unit) else Sum.inl true
      else Sum.inr ()) :=
    Measurable.ite
      (measurableSet_lt hm_coe_enn (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      (Measurable.ite
        (measurableSet_lt hm_coe_real (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        measurable_const measurable_const)
      measurable_const
  have heq : Function.uncurry twoStateX = fun p : ℝ≥0 × TwoStateSample ↦
      if p.2.1 = Sum.inr () then Sum.inr ()
      else if p.2.1 = Sum.inl true then
        if (p.1 : ℝ≥0∞) < p.2.2.1 then Sum.inl true else Sum.inr ()
      else
        if (p.1 : ℝ≥0∞) < p.2.2.1 then
          if (p.1 : ℝ) < p.2.2.2 then Sum.inl false else Sum.inl true
        else Sum.inr () := by
    ext ⟨t, y0, τk, τj⟩
    cases y0 with
    | inr u => cases u; simp [twoStateX]
    | inl b => cases b <;> simp [twoStateX]
  rw [heq]
  have hy0 : Measurable (fun p : ℝ≥0 × TwoStateSample ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  exact Measurable.ite (hy0 (measurableSet_boolSum {y : Bool ⊕ Unit | y = Sum.inr ()}))
    measurable_const
    (Measurable.ite (hy0 (measurableSet_boolSum {y : Bool ⊕ Unit | y = Sum.inl true}))
      hm_true hm_false)

private lemma measurable_twoStateX (t : ℝ≥0) : Measurable (twoStateX t) :=
  measurable_twoStateX_uncurry.comp (measurable_const.prodMk measurable_id)

/-- Past-information invariance condition characterizing events $\Gamma \in \mathcal{F}_t$:
membership in $\Gamma$ does not depend on future killing times $\tau_k > t$ or future jump times
$u_j > t$. -/
def IsPastEvent (t : ℝ≥0) (Γ : Set TwoStateSample) : Prop :=
  (∀ (τk1 τk2 : ℝ≥0∞) (uj1 uj2 : ℝ), (t : ℝ≥0∞) < τk1 → (t : ℝ≥0∞) < τk2 →
    ((Sum.inl true, τk1, uj1) ∈ Γ ↔ (Sum.inl true, τk2, uj2) ∈ Γ)) ∧
  (∀ (τk1 τk2 : ℝ≥0∞) (uj : ℝ), (t : ℝ≥0∞) < τk1 → (t : ℝ≥0∞) < τk2 → uj ≤ (t : ℝ) →
    ((Sum.inl false, τk1, uj) ∈ Γ ↔ (Sum.inl false, τk2, uj) ∈ Γ)) ∧
  (∀ (τk1 τk2 : ℝ≥0∞) (uj1 uj2 : ℝ), (t : ℝ≥0∞) < τk1 → (t : ℝ≥0∞) < τk2 →
    (t : ℝ) < uj1 → (t : ℝ) < uj2 →
    ((Sum.inl false, τk1, uj1) ∈ Γ ↔ (Sum.inl false, τk2, uj2) ∈ Γ))

/-- Filtration $(\mathcal{F}_t)_{t \ge 0}$ of ambient-measurable past events for `twoStateX`. -/
def twoStateFilt : Filtration ℝ≥0 (inferInstance : MeasurableSpace TwoStateSample) where
  seq t :=
    { MeasurableSet' := fun Γ ↦ MeasurableSet Γ ∧ IsPastEvent t Γ
      measurableSet_empty := ⟨MeasurableSet.empty, ⟨by simp, by simp, by simp⟩⟩
      measurableSet_compl := fun Γ ⟨hm, hp1, hp2, hp3⟩ ↦
        ⟨hm.compl,
          ⟨fun _ _ _ _ h1 h2 ↦ not_iff_not.mpr (hp1 _ _ _ _ h1 h2),
           fun _ _ _ h1 h2 h3 ↦ not_iff_not.mpr (hp2 _ _ _ h1 h2 h3),
           fun _ _ _ _ h1 h2 h3 h4 ↦ not_iff_not.mpr (hp3 _ _ _ _ h1 h2 h3 h4)⟩⟩
      measurableSet_iUnion := fun f hf ↦
        ⟨MeasurableSet.iUnion fun i ↦ (hf i).1,
          ⟨fun _ _ _ _ h1 h2 ↦ by
            simp only [mem_iUnion]
            exact exists_congr fun i ↦ (hf i).2.1 _ _ _ _ h1 h2,
           fun _ _ _ h1 h2 h3 ↦ by
            simp only [mem_iUnion]
            exact exists_congr fun i ↦ (hf i).2.2.1 _ _ _ h1 h2 h3,
           fun _ _ _ _ h1 h2 h3 h4 ↦ by
            simp only [mem_iUnion]
            exact exists_congr fun i ↦ (hf i).2.2.2 _ _ _ _ h1 h2 h3 h4⟩⟩ }
  mono' s t hst Γ hΓ := by
    have hstE : (s : ℝ≥0∞) ≤ (t : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hst
    have hstR : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
    refine ⟨hΓ.1,
      ⟨fun _ _ _ _ h1 h2 ↦ hΓ.2.1 _ _ _ _ (lt_of_le_of_lt hstE h1) (lt_of_le_of_lt hstE h2),
       fun τk1 τk2 uj h1 h2 _ ↦ by
         by_cases hujs : uj ≤ (s : ℝ)
         · exact hΓ.2.2.1 τk1 τk2 uj (lt_of_le_of_lt hstE h1) (lt_of_le_of_lt hstE h2) hujs
         · have hgt : (s : ℝ) < uj := not_le.mp hujs
           exact hΓ.2.2.2 τk1 τk2 uj uj (lt_of_le_of_lt hstE h1) (lt_of_le_of_lt hstE h2) hgt hgt,
       fun _ _ _ _ h1 h2 h3 h4 ↦
         hΓ.2.2.2 _ _ _ _ (lt_of_le_of_lt hstE h1) (lt_of_le_of_lt hstE h2)
           (lt_of_le_of_lt hstR h3) (lt_of_le_of_lt hstR h4)⟩⟩
  le' _ _ hΓ := hΓ.1

lemma adapted_twoStateX (t : ℝ≥0) : Measurable[twoStateFilt t] (twoStateX t) := by
  intro S hS
  refine ⟨(measurable_twoStateX t) hS, ⟨?_, ?_, ?_⟩⟩
  · intro τk1 uj1 τk2 uj2 h1 h2
    simp [twoStateX, h1, h2]
  · intro τk1 τk2 uj h1 h2 h3
    have hj : ¬(t : ℝ) < uj := not_lt.mpr h3
    simp [twoStateX, h1, h2, hj]
  · intro τk1 τk2 uj1 uj2 h1 h2 h3 h4
    simp [twoStateX, h1, h2, h3, h4]

private lemma twoStateX_ne_cemetery_iff (t : ℝ≥0) (ω : TwoStateSample) :
    twoStateX t ω ≠ Sum.inr () ↔ ω.1 ≠ Sum.inr () ∧ (t : ℝ≥0∞) < ω.2.1 := by
  rcases ω with ⟨y0, τk, τj⟩
  cases y0 with
  | inr u => cases u; simp [twoStateX]
  | inl b =>
    cases b <;> dsimp [twoStateX] <;> split_ifs <;> simp_all

private lemma unitExpMeasure_Iic_zero : unitExpMeasure (Set.Iic 0) = 0 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hcdf := cdf_expMeasure_eq zero_lt_one 0
  simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self] at hcdf
  rw [unitExpMeasure, ← ofReal_cdf, hcdf, ENNReal.ofReal_zero]

private lemma unitExpMeasure_Ioi (t : ℝ≥0) :
    unitExpMeasure (Set.Ioi (t : ℝ)) = ENNReal.ofReal (Real.exp (-(t : ℝ))) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hcdf := cdf_expMeasure_eq zero_lt_one (t : ℝ)
  simp only [NNReal.coe_nonneg, ↓reduceIte, one_mul] at hcdf
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, unitExpMeasure, ← ofReal_cdf, hcdf,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (NNReal.coe_nonneg t))))]
  ring_nf

private lemma unitExpMeasure_mem_Ioi_ae :
    ∀ᵐ u ∂unitExpMeasure, (0 : ℝ) < u := by
  rw [ae_iff]
  have hset : {u : ℝ | ¬(0 : ℝ) < u} = Set.Iic 0 := by ext u; simp
  rw [hset]
  exact unitExpMeasure_Iic_zero

private lemma ofReal_gt_coe_iff (t : ℝ≥0) (u : ℝ) :
    ((t : ℝ≥0∞) < ENNReal.ofReal u) ↔ ((t : ℝ) < u) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg t)

/-- Memorylessness integral identity for `unitExpMeasure`: for any $c \ge 0$ and function
$h : \mathbb{R} \to \mathbb{R}$,
$\int_{u \in (c, \infty)} h(u - c) \, d\mu_{\mathrm{Exp}}(u) =
e^{-c} \int_{v \in \mathbb{R}} h(v) \, d\mu_{\mathrm{Exp}}(v)$. -/
private lemma unitExpMeasure_shift_integral (c : ℝ≥0) (h : ℝ → ℝ) :
    (∫ u in Set.Ioi (c : ℝ), h (u - (c : ℝ)) ∂unitExpMeasure) =
      Real.exp (-(c : ℝ)) * ∫ v, h v ∂unitExpMeasure := by
  have hw : unitExpMeasure =
      volume.withDensity (fun u ↦ ((exponentialPDFReal 1 u).toNNReal : ℝ≥0∞)) := rfl
  have hpdf_meas : Measurable fun u ↦ (exponentialPDFReal 1 u).toNNReal :=
    (measurable_exponentialPDFReal 1).real_toNNReal
  have hpdf_nonneg : ∀ u : ℝ, 0 ≤ exponentialPDFReal 1 u := fun u ↦ by
    unfold exponentialPDFReal gammaPDFReal
    split_ifs <;> positivity
  have h_lhs :
      (∫ u in Set.Ioi (c : ℝ), h (u - (c : ℝ)) ∂unitExpMeasure) =
      ∫ u in Set.Ioi (c : ℝ), exponentialPDFReal 1 u * h (u - (c : ℝ)) := by
    rw [hw, setIntegral_withDensity_eq_setIntegral_smul hpdf_meas
      (fun u : ℝ ↦ h (u - (c : ℝ))) measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hpdf_nonneg x)]
  have h_rhs :
      (∫ v, h v ∂unitExpMeasure) = ∫ v, exponentialPDFReal 1 v * h v := by
    rw [hw, integral_withDensity_eq_integral_smul hpdf_meas h]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hpdf_nonneg x)]
  rw [h_lhs, h_rhs]
  have h_trans :
      (∫ u in Set.Ioi (c : ℝ), exponentialPDFReal 1 u * h (u - (c : ℝ))) =
      ∫ v in Set.Ioi (0 : ℝ), exponentialPDFReal 1 (v + (c : ℝ)) * h v := by
    have h_add := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ (Set.Ioi (c : ℝ)).indicator
        (fun x ↦ exponentialPDFReal 1 x * h (x - (c : ℝ))) u) (c : ℝ)
    rw [← integral_indicator measurableSet_Ioi, ← h_add, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    by_cases hv : 0 < v
    · have hvc : (c : ℝ) < v + (c : ℝ) := by linarith
      simp [hv, hvc]
    · have hvc : ¬(c : ℝ) < v + (c : ℝ) := by linarith
      simp [hv, hvc]
  have h_pos_rhs :
      (∫ v, exponentialPDFReal 1 v * h v) =
      ∫ v in Set.Ioi (0 : ℝ), exponentialPDFReal 1 v * h v := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    have hae_ne0 : ∀ᵐ v : ℝ, v ≠ 0 :=
      ae_iff.mpr (by simp)
    filter_upwards [hae_ne0] with v hv0
    by_cases hv : 0 < v
    · simp [hv]
    · have hlt : v < 0 := lt_of_le_of_ne (not_lt.mp hv) hv0
      have h0 : exponentialPDFReal 1 v = 0 := by
        unfold exponentialPDFReal gammaPDFReal
        simp [hlt]
      simp [hv, h0]
  rw [h_trans, h_pos_rhs, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv0 : 0 ≤ v := hv.le
  have hvc0 : 0 ≤ v + (c : ℝ) := add_nonneg hv0 (NNReal.coe_nonneg c)
  unfold exponentialPDFReal gammaPDFReal
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
    one_mul, hv0, hvc0, ↓reduceIte]
  rw [neg_add, Real.exp_add]
  ring

private lemma twoStateP_integral_eval (y : Bool ⊕ Unit) {f : TwoStateSample → ℝ}
    (hf : Measurable f) {M : ℝ} (hbdd : ∀ ω, |f ω| ≤ M) :
    (∫ ω, f ω ∂(twoStateP y)) =
      ∫ uk, ∫ uj, f (y, ENNReal.ofReal uk, uj) ∂unitExpMeasure ∂unitExpMeasure := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd (y, 0, 0))
  have hf_int : Integrable f (twoStateP y) :=
    Integrable.mono' (integrable_const M) hf.aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbdd ω)
  have : MeasurableSingletonClass (Bool ⊕ Unit) := ⟨fun x ↦ measurableSet_boolSum {x}⟩
  rw [twoStateP_apply] at hf_int ⊢
  rw [integral_prod f hf_int, integral_dirac _ y]
  have hf_pair : Integrable (fun p : ℝ≥0∞ × ℝ ↦ f (y, p))
      ((unitExpMeasure.map ENNReal.ofReal).prod unitExpMeasure) :=
    Integrable.mono' (integrable_const M)
      (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hbdd _)
  change (∫ p, f (y, p) ∂((unitExpMeasure.map ENNReal.ofReal).prod unitExpMeasure)) = _
  rw [integral_prod _ hf_pair]
  have hf_outer : Integrable (fun τk : ℝ≥0∞ ↦ ∫ uj, f (y, τk, uj) ∂unitExpMeasure)
      (unitExpMeasure.map ENNReal.ofReal) := by
    have hsm : StronglyMeasurable
        (Function.uncurry (fun (τk : ℝ≥0∞) (uj : ℝ) ↦ f (y, τk, uj))) :=
      (hf.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    refine Integrable.mono' (integrable_const M)
      (hsm.integral_kernel_prod_right (κ := Kernel.const ℝ≥0∞ unitExpMeasure)).aestronglyMeasurable
      (.of_forall fun τk ↦ ?_)
    rw [Real.norm_eq_abs]
    have hinner_int : Integrable (fun uj : ℝ ↦ f (y, τk, uj)) unitExpMeasure :=
      Integrable.mono' (integrable_const M)
        (hf.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (.of_forall fun uj ↦ by rw [Real.norm_eq_abs]; exact hbdd _)
    calc |∫ uj, f (y, τk, uj) ∂unitExpMeasure|
        ≤ ∫ uj, |f (y, τk, uj)| ∂unitExpMeasure := abs_integral_le_integral_abs
      _ ≤ ∫ _, M ∂unitExpMeasure :=
          integral_mono hinner_int.abs (integrable_const M) (fun uj ↦ hbdd _)
      _ = M := by simp
  rw [integral_map ENNReal.measurable_ofReal.aemeasurable hf_outer.aestronglyMeasurable]

lemma twoState_markov_shift (y : Bool ⊕ Unit) (t : ℝ≥0)
    {Γ : Set TwoStateSample} (hΓ_filt : MeasurableSet[twoStateFilt t] Γ)
    {F : (ℝ≥0 → Bool ⊕ Unit) → ℝ} (hF : Measurable F)
    {M : ℝ} (hF_bdd : ∀ ξ, |F ξ| ≤ M) :
    ∫ ω in Γ, F (fun u ↦ twoStateX (t + u) ω) ∂(twoStateP y) =
      ∫ ω in Γ, (∫ ω', F (fun u ↦ twoStateX u ω') ∂(twoStateP (twoStateX t ω)))
        ∂(twoStateP y) := by
  classical
  have hΓ : MeasurableSet Γ := hΓ_filt.1
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF_bdd (fun _ ↦ Sum.inr ()))
  have hpath_meas : Measurable (fun ω : TwoStateSample ↦ fun u : ℝ≥0 ↦ twoStateX u ω) :=
    Measurable.of_eval fun u ↦ measurable_twoStateX u
  have hshift_meas : Measurable (fun ω : TwoStateSample ↦ fun u : ℝ≥0 ↦ twoStateX (t + u) ω) :=
    Measurable.of_eval fun u ↦ measurable_twoStateX (t + u)
  let G : TwoStateSample → ℝ := fun ω ↦ F (fun u ↦ twoStateX u ω)
  let Φ : TwoStateSample → ℝ := fun ω ↦ ∫ ω', G ω' ∂(twoStateP (twoStateX t ω))
  have hG_meas : Measurable G := hF.comp hpath_meas
  have hG_bdd : ∀ ω, |G ω| ≤ M := fun ω ↦ hF_bdd _
  have hΦ_meas : Measurable Φ :=
    (((hG_meas.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right
      (f := fun (_ : Bool ⊕ Unit) (ω' : TwoStateSample) ↦ G ω')
      (κ := twoStateP)).measurable).comp (measurable_twoStateX t)
  have hΦ_bdd : ∀ ω, |Φ ω| ≤ M := fun ω ↦ by
    calc |∫ ω', G ω' ∂(twoStateP (twoStateX t ω))|
        ≤ ∫ ω', |G ω'| ∂(twoStateP (twoStateX t ω)) := abs_integral_le_integral_abs
      _ ≤ ∫ _, M ∂(twoStateP (twoStateX t ω)) :=
          integral_mono (Integrable.mono' (integrable_const M) hG_meas.aestronglyMeasurable
            (.of_forall fun ω' ↦ by rw [Real.norm_eq_abs]; exact hG_bdd ω')).abs
            (integrable_const M) hG_bdd
      _ = M := by simp
  let Lhs : TwoStateSample → ℝ := Γ.indicator (fun ω ↦ F (fun u ↦ twoStateX (t + u) ω))
  let Rhs : TwoStateSample → ℝ := Γ.indicator Φ
  have hLhs_meas : Measurable Lhs := (hF.comp hshift_meas).indicator hΓ
  have hRhs_meas : Measurable Rhs := hΦ_meas.indicator hΓ
  have hLhs_bdd : ∀ ω, |Lhs ω| ≤ M := fun ω ↦ by
    dsimp [Lhs]; by_cases hω : ω ∈ Γ <;> simp [hω, hF_bdd, hM]
  have hRhs_bdd : ∀ ω, |Rhs ω| ≤ M := fun ω ↦ by
    dsimp [Rhs]; by_cases hω : ω ∈ Γ <;> simp [hω, hΦ_bdd, hM]
  rw [← integral_indicator hΓ, ← integral_indicator hΓ]
  change (∫ ω, Lhs ω ∂(twoStateP y)) = ∫ ω, Rhs ω ∂(twoStateP y)
  rw [twoStateP_integral_eval y hLhs_meas hLhs_bdd,
    twoStateP_integral_eval y hRhs_meas hRhs_bdd]
  have hΦ_cemetery : Φ (Sum.inr (), 0, 0) = F (fun _ ↦ Sum.inr ()) := by
    have hX : twoStateX t (Sum.inr (), 0, 0) = Sum.inr () := rfl
    dsimp [Φ]
    rw [hX, twoStateP_integral_eval (Sum.inr ()) hG_meas hG_bdd]
    simp [G, twoStateX]
  have hΦ_true : Φ (Sum.inl true, ⊤, 0) =
      ∫ uk', F (fun u ↦ twoStateX u (Sum.inl true, ENNReal.ofReal uk', 0)) ∂unitExpMeasure := by
    dsimp [Φ, G]
    have hX : twoStateX t (Sum.inl true, ⊤, 0) = Sum.inl true := by simp [twoStateX]
    rw [hX, twoStateP_integral_eval (Sum.inl true) hG_meas hG_bdd]
    refine integral_congr_ae (.of_forall fun uk' ↦ ?_)
    have hconst : ∀ uj', G (Sum.inl true, ENNReal.ofReal uk', uj') =
        F (fun u ↦ twoStateX u (Sum.inl true, ENNReal.ofReal uk', 0)) := fun uj' ↦ rfl
    simp [hconst]
  have hΦ_false : Φ (Sum.inl false, ⊤, (t : ℝ) + 1) =
      ∫ uk', ∫ uj', F (fun u ↦ twoStateX u (Sum.inl false, ENNReal.ofReal uk', uj'))
        ∂unitExpMeasure ∂unitExpMeasure := by
    dsimp [Φ, G]
    have hX : twoStateX t (Sum.inl false, ⊤, (t : ℝ) + 1) = Sum.inl false := by
      simp [twoStateX]
    rw [hX, twoStateP_integral_eval (Sum.inl false) hG_meas hG_bdd]
  have hsplit : ∀ (f : ℝ → ℝ), Measurable f → (∀ x, |f x| ≤ M) →
      (∫ x, f x ∂unitExpMeasure) =
      (∫ x in Set.Iic (t : ℝ), f x ∂unitExpMeasure) +
      (∫ x in Set.Ioi (t : ℝ), f x ∂unitExpMeasure) := fun f hf hfb ↦ by
    have hint : Integrable f unitExpMeasure :=
      Integrable.mono' (integrable_const M) hf.aestronglyMeasurable
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hfb x)
    rw [← integral_add_compl measurableSet_Iic hint, Set.compl_Iic]
  cases y with
  | inr u =>
    cases u
    refine integral_congr_ae (.of_forall fun uk ↦ integral_congr_ae (.of_forall fun uj ↦ ?_))
    have hX_eq : twoStateX t (Sum.inr (), ENNReal.ofReal uk, uj) = Sum.inr () := rfl
    have hΦ_eq : Φ (Sum.inr (), ENNReal.ofReal uk, uj) = F (fun _ ↦ Sum.inr ()) := by
      dsimp [Φ, G] at hΦ_cemetery ⊢; rw [hX_eq]; exact hΦ_cemetery
    dsimp [Lhs, Rhs]
    by_cases hmem : (Sum.inr (), ENNReal.ofReal uk, uj) ∈ Γ
    · simp [hmem, twoStateX, hΦ_eq]
    · simp [hmem]
  | inl b =>
    cases b with
    | true =>
      have hL_inner_meas : Measurable fun uk : ℝ ↦
          ∫ uj, Lhs (Sum.inl true, ENNReal.ofReal uk, uj) ∂unitExpMeasure :=
        measurable_integral_unitExp unitExpMeasure (hLhs_meas.comp (measurable_const.prodMk
          ((ENNReal.measurable_ofReal.comp measurable_fst).prodMk measurable_snd)))
      have hR_inner_meas : Measurable fun uk : ℝ ↦
          ∫ uj, Rhs (Sum.inl true, ENNReal.ofReal uk, uj) ∂unitExpMeasure :=
        measurable_integral_unitExp unitExpMeasure (hRhs_meas.comp (measurable_const.prodMk
          ((ENNReal.measurable_ofReal.comp measurable_fst).prodMk measurable_snd)))
      have hL_inner_bdd :
          ∀ uk, |∫ uj, Lhs (Sum.inl true, ENNReal.ofReal uk, uj) ∂unitExpMeasure| ≤ M :=
        fun uk ↦ (abs_integral_le_integral_abs).trans
          ((integral_mono (Integrable.mono' (integrable_const M)
            (hLhs_meas.comp (measurable_const.prodMk
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            (.of_forall fun uj ↦ by rw [Real.norm_eq_abs]; exact hLhs_bdd _)).abs
            (integrable_const M) (fun uj ↦ hLhs_bdd _)).trans_eq (by simp))
      have hR_inner_bdd :
          ∀ uk, |∫ uj, Rhs (Sum.inl true, ENNReal.ofReal uk, uj) ∂unitExpMeasure| ≤ M :=
        fun uk ↦ (abs_integral_le_integral_abs).trans
          ((integral_mono (Integrable.mono' (integrable_const M)
            (hRhs_meas.comp (measurable_const.prodMk
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            (.of_forall fun uj ↦ by rw [Real.norm_eq_abs]; exact hRhs_bdd _)).abs
            (integrable_const M) (fun uj ↦ hRhs_bdd _)).trans_eq (by simp))
      rw [hsplit _ hL_inner_meas hL_inner_bdd, hsplit _ hR_inner_meas hR_inner_bdd]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Iic fun uk huk ↦ ?_
        have hle : ¬(t : ℝ≥0∞) < ENNReal.ofReal uk := by
          rw [ofReal_gt_coe_iff]; exact not_lt.mpr huk
        refine integral_congr_ae (.of_forall fun uj ↦ ?_)
        have hXt : twoStateX t (Sum.inl true, ENNReal.ofReal uk, uj) = Sum.inr () := by
          simp [twoStateX, hle]
        have hXtu : (fun u : ℝ≥0 ↦ twoStateX (t + u) (Sum.inl true, ENNReal.ofReal uk, uj)) =
            fun _ ↦ Sum.inr () := by
          ext u
          have hle' : ¬(((t + u : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal uk) :=
            fun hlt ↦ hle (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr le_self_add) hlt)
          rw [ENNReal.coe_add] at hle'
          simp [twoStateX, hle']
        have hΦ_eq : Φ (Sum.inl true, ENNReal.ofReal uk, uj) = F (fun _ ↦ Sum.inr ()) := by
          dsimp [Φ, G] at hΦ_cemetery ⊢; rw [hXt]; exact hΦ_cemetery
        dsimp [Lhs, Rhs]
        by_cases hmem : (Sum.inl true, ENNReal.ofReal uk, uj) ∈ Γ
        · rw [indicator_of_mem hmem, indicator_of_mem hmem, hXtu, hΦ_eq]
        · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
      · let ind0 : ℝ := if (Sum.inl true, (⊤ : ℝ≥0∞), (0 : ℝ)) ∈ Γ then 1 else 0
        have hL_on_Ioi : ∀ uk ∈ Set.Ioi (t : ℝ),
            (∫ uj, Lhs (Sum.inl true, ENNReal.ofReal uk, uj) ∂unitExpMeasure) =
            ind0 * F (fun u ↦ twoStateX u (Sum.inl true, ENNReal.ofReal (uk - (t : ℝ)), 0)) := by
          intro uk huk
          have hkt : (t : ℝ≥0∞) < ENNReal.ofReal uk := (ofReal_gt_coe_iff t uk).mpr huk
          have hmem_iff : ∀ uj : ℝ,
              ((Sum.inl true, ENNReal.ofReal uk, uj) ∈ Γ) ↔
              ((Sum.inl true, (⊤ : ℝ≥0∞), (0 : ℝ)) ∈ Γ) := fun uj ↦
            hΓ_filt.2.1 (ENNReal.ofReal uk) ⊤ uj 0 hkt ENNReal.coe_lt_top
          have hshift_eq : (fun u : ℝ≥0 ↦
              twoStateX (t + u) (Sum.inl true, ENNReal.ofReal uk, 0)) =
              fun u : ℝ≥0 ↦ twoStateX u (Sum.inl true, ENNReal.ofReal (uk - (t : ℝ)), 0) := by
            ext u
            have hk_iff : (((t + u : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal uk) ↔
                ((u : ℝ≥0∞) < ENNReal.ofReal (uk - (t : ℝ))) := by
              rw [ofReal_gt_coe_iff, ofReal_gt_coe_iff, NNReal.coe_add]
              constructor <;> intro h <;> linarith
            dsimp [twoStateX]
            by_cases h1 : ((t + u : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal uk
            · have h2 := hk_iff.mp h1
              rw [ENNReal.coe_add] at h1
              simp [h1, h2]
            · have h2 := mt hk_iff.mpr h1
              rw [ENNReal.coe_add] at h1
              simp [h1, h2]
          have hconst_uj : ∀ uj : ℝ,
              Lhs (Sum.inl true, ENNReal.ofReal uk, uj) =
              ind0 * F (fun u ↦ twoStateX u (Sum.inl true, ENNReal.ofReal (uk - (t : ℝ)), 0)) := by
            intro uj
            dsimp [Lhs, ind0]
            by_cases hbase : (Sum.inl true, (⊤ : ℝ≥0∞), (0 : ℝ)) ∈ Γ
            · rw [indicator_of_mem ((hmem_iff uj).mpr hbase)]
              change F (fun u ↦ twoStateX (t + u) (Sum.inl true, ENNReal.ofReal uk, 0)) = _
              rw [hshift_eq]
              simp [hbase]
            · rw [indicator_of_notMem (mt (hmem_iff uj).mp hbase)]
              simp [hbase]
          simp [hconst_uj]
        have hR_on_Ioi : ∀ uk ∈ Set.Ioi (t : ℝ),
            (∫ uj, Rhs (Sum.inl true, ENNReal.ofReal uk, uj) ∂unitExpMeasure) =
            ind0 * Φ (Sum.inl true, ⊤, 0) := by
          intro uk huk
          have hkt : (t : ℝ≥0∞) < ENNReal.ofReal uk := (ofReal_gt_coe_iff t uk).mpr huk
          have hmem_iff : ∀ uj : ℝ,
              ((Sum.inl true, ENNReal.ofReal uk, uj) ∈ Γ) ↔
              ((Sum.inl true, (⊤ : ℝ≥0∞), (0 : ℝ)) ∈ Γ) := fun uj ↦
            hΓ_filt.2.1 (ENNReal.ofReal uk) ⊤ uj 0 hkt ENNReal.coe_lt_top
          have hconst_uj : ∀ uj : ℝ,
              Rhs (Sum.inl true, ENNReal.ofReal uk, uj) = ind0 * Φ (Sum.inl true, ⊤, 0) := by
            intro uj
            have hΦ_eq : Φ (Sum.inl true, ENNReal.ofReal uk, uj) = Φ (Sum.inl true, ⊤, 0) := by
              dsimp [Φ, G]; simp [twoStateX, hkt]
            dsimp [Rhs, ind0]
            by_cases hbase : (Sum.inl true, (⊤ : ℝ≥0∞), (0 : ℝ)) ∈ Γ
            · rw [indicator_of_mem ((hmem_iff uj).mpr hbase), hΦ_eq]; simp [hbase]
            · rw [indicator_of_notMem (mt (hmem_iff uj).mp hbase)]; simp [hbase]
          simp [hconst_uj]
        rw [setIntegral_congr_fun measurableSet_Ioi hL_on_Ioi,
          setIntegral_congr_fun measurableSet_Ioi hR_on_Ioi,
          setIntegral_const, Measure.real, unitExpMeasure_Ioi t,
          ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul,
          integral_const_mul,
          unitExpMeasure_shift_integral t
            (fun v : ℝ ↦ F (fun u ↦ twoStateX u (Sum.inl true, ENNReal.ofReal v, 0))),
          hΦ_true]
        ring
    | false =>
      have hL_inner_meas : Measurable fun uk : ℝ ↦
          ∫ uj, Lhs (Sum.inl false, ENNReal.ofReal uk, uj) ∂unitExpMeasure :=
        measurable_integral_unitExp unitExpMeasure (hLhs_meas.comp (measurable_const.prodMk
          ((ENNReal.measurable_ofReal.comp measurable_fst).prodMk measurable_snd)))
      have hR_inner_meas : Measurable fun uk : ℝ ↦
          ∫ uj, Rhs (Sum.inl false, ENNReal.ofReal uk, uj) ∂unitExpMeasure :=
        measurable_integral_unitExp unitExpMeasure (hRhs_meas.comp (measurable_const.prodMk
          ((ENNReal.measurable_ofReal.comp measurable_fst).prodMk measurable_snd)))
      have hL_inner_bdd :
          ∀ uk, |∫ uj, Lhs (Sum.inl false, ENNReal.ofReal uk, uj) ∂unitExpMeasure| ≤ M :=
        fun uk ↦ (abs_integral_le_integral_abs).trans
          ((integral_mono (Integrable.mono' (integrable_const M)
            (hLhs_meas.comp (measurable_const.prodMk
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            (.of_forall fun uj ↦ by rw [Real.norm_eq_abs]; exact hLhs_bdd _)).abs
            (integrable_const M) (fun uj ↦ hLhs_bdd _)).trans_eq (by simp))
      have hR_inner_bdd :
          ∀ uk, |∫ uj, Rhs (Sum.inl false, ENNReal.ofReal uk, uj) ∂unitExpMeasure| ≤ M :=
        fun uk ↦ (abs_integral_le_integral_abs).trans
          ((integral_mono (Integrable.mono' (integrable_const M)
            (hRhs_meas.comp (measurable_const.prodMk
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            (.of_forall fun uj ↦ by rw [Real.norm_eq_abs]; exact hRhs_bdd _)).abs
            (integrable_const M) (fun uj ↦ hRhs_bdd _)).trans_eq (by simp))
      rw [hsplit _ hL_inner_meas hL_inner_bdd, hsplit _ hR_inner_meas hR_inner_bdd]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Iic fun uk huk ↦ ?_
        have hle : ¬(t : ℝ≥0∞) < ENNReal.ofReal uk := by
          rw [ofReal_gt_coe_iff]; exact not_lt.mpr huk
        refine integral_congr_ae (.of_forall fun uj ↦ ?_)
        have hXt : twoStateX t (Sum.inl false, ENNReal.ofReal uk, uj) = Sum.inr () := by
          simp [twoStateX, hle]
        have hXtu : (fun u : ℝ≥0 ↦ twoStateX (t + u) (Sum.inl false, ENNReal.ofReal uk, uj)) =
            fun _ ↦ Sum.inr () := by
          ext u
          have hle' : ¬(((t + u : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal uk) :=
            fun hlt ↦ hle (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr le_self_add) hlt)
          rw [ENNReal.coe_add] at hle'
          simp [twoStateX, hle']
        have hΦ_eq : Φ (Sum.inl false, ENNReal.ofReal uk, uj) = F (fun _ ↦ Sum.inr ()) := by
          dsimp [Φ, G] at hΦ_cemetery ⊢; rw [hXt]; exact hΦ_cemetery
        dsimp [Lhs, Rhs]
        by_cases hmem : (Sum.inl false, ENNReal.ofReal uk, uj) ∈ Γ
        · rw [indicator_of_mem hmem, indicator_of_mem hmem, hXtu, hΦ_eq]
        · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
      · let ind_jump : ℝ → ℝ := fun uj ↦ if (Sum.inl false, (⊤ : ℝ≥0∞), uj) ∈ Γ then 1 else 0
        let ind_stay : ℝ := if (Sum.inl false, (⊤ : ℝ≥0∞), (t : ℝ) + 1) ∈ Γ then 1 else 0
        have hL_Ioi : ∀ uk ∈ Set.Ioi (t : ℝ),
            (∫ uj, Lhs (Sum.inl false, ENNReal.ofReal uk, uj) ∂unitExpMeasure) =
            (∫ uj in Set.Iic (t : ℝ), ind_jump uj ∂unitExpMeasure) *
              F (fun u ↦ twoStateX u (Sum.inl true, ENNReal.ofReal (uk - (t : ℝ)), 0)) +
            ind_stay * ∫ uj in Set.Ioi (t : ℝ),
              F (fun u ↦ twoStateX u
                (Sum.inl false, ENNReal.ofReal (uk - (t : ℝ)), uj - (t : ℝ)))
              ∂unitExpMeasure := by
          intro uk huk
          have hkt : (t : ℝ≥0∞) < ENNReal.ofReal uk := (ofReal_gt_coe_iff t uk).mpr huk
          have hm_uj : Measurable fun uj : ℝ ↦ Lhs (Sum.inl false, ENNReal.ofReal uk, uj) :=
            hLhs_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          rw [hsplit _ hm_uj (fun uj ↦ hLhs_bdd _)]
          congr 1
          · refine (setIntegral_congr_fun measurableSet_Iic fun uj huj ↦ ?_).trans
              (integral_mul_const _ _)
            have hmem_iff : ((Sum.inl false, ENNReal.ofReal uk, uj) ∈ Γ) ↔
                ((Sum.inl false, (⊤ : ℝ≥0∞), uj) ∈ Γ) :=
              hΓ_filt.2.2.1 (ENNReal.ofReal uk) ⊤ uj hkt ENNReal.coe_lt_top huj
            have hshift_eq : (fun u : ℝ≥0 ↦
                twoStateX (t + u) (Sum.inl false, ENNReal.ofReal uk, uj)) =
                fun u : ℝ≥0 ↦ twoStateX u (Sum.inl true, ENNReal.ofReal (uk - (t : ℝ)), 0) := by
              ext u
              have hk_iff : (((t + u : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal uk) ↔
                  ((u : ℝ≥0∞) < ENNReal.ofReal (uk - (t : ℝ))) := by
                rw [ofReal_gt_coe_iff, ofReal_gt_coe_iff, NNReal.coe_add]
                constructor <;> intro h <;> linarith
              have huj_le : uj ≤ (t : ℝ) := huj
              have hj_not : ¬(((t + u : ℝ≥0) : ℝ) < uj) := by
                rw [NNReal.coe_add, not_lt]; linarith [NNReal.coe_nonneg u]
              rw [NNReal.coe_add] at hj_not
              dsimp [twoStateX]
              by_cases h1 : ((t + u : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal uk
              · have h2 := hk_iff.mp h1
                rw [ENNReal.coe_add] at h1
                simp [h1, h2, hj_not]
              · have h2 := mt hk_iff.mpr h1
                rw [ENNReal.coe_add] at h1
                simp [h1, h2]
            dsimp [Lhs, ind_jump]
            by_cases hbase : (Sum.inl false, (⊤ : ℝ≥0∞), uj) ∈ Γ
            · rw [indicator_of_mem (hmem_iff.mpr hbase), hshift_eq]; simp [hbase]
            · rw [indicator_of_notMem (mt hmem_iff.mp hbase)]; simp [hbase]
          · rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun uj huj ↦ ?_
            have hmem_iff : ((Sum.inl false, ENNReal.ofReal uk, uj) ∈ Γ) ↔
                ((Sum.inl false, (⊤ : ℝ≥0∞), (t : ℝ) + 1) ∈ Γ) :=
              hΓ_filt.2.2.2 (ENNReal.ofReal uk) ⊤ uj ((t : ℝ) + 1)
                hkt ENNReal.coe_lt_top huj (lt_add_one _)
            have hshift_eq : (fun u : ℝ≥0 ↦
                twoStateX (t + u) (Sum.inl false, ENNReal.ofReal uk, uj)) =
                fun u : ℝ≥0 ↦
                  twoStateX u (Sum.inl false, ENNReal.ofReal (uk - (t : ℝ)), uj - (t : ℝ)) := by
              ext u
              have hk_iff : (((t + u : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal uk) ↔
                  ((u : ℝ≥0∞) < ENNReal.ofReal (uk - (t : ℝ))) := by
                rw [ofReal_gt_coe_iff, ofReal_gt_coe_iff, NNReal.coe_add]
                constructor <;> intro h <;> linarith
              have hj_iff : (((t + u : ℝ≥0) : ℝ) < uj) ↔ ((u : ℝ) < uj - (t : ℝ)) := by
                rw [NNReal.coe_add]; constructor <;> intro h <;> linarith
              dsimp [twoStateX]
              by_cases h1 : ((t + u : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal uk
              · have h2 := hk_iff.mp h1
                rw [ENNReal.coe_add] at h1
                by_cases hj1 : ((t + u : ℝ≥0) : ℝ) < uj
                · have hj2 := hj_iff.mp hj1
                  rw [NNReal.coe_add] at hj1
                  simp [h1, h2, hj1, hj2]
                · have hj2 := mt hj_iff.mpr hj1
                  rw [NNReal.coe_add] at hj1
                  simp [h1, h2, hj1, hj2]
              · have h2 := mt hk_iff.mpr h1
                rw [ENNReal.coe_add] at h1
                simp [h1, h2]
            dsimp [Lhs, ind_stay]
            by_cases hbase : (Sum.inl false, (⊤ : ℝ≥0∞), (t : ℝ) + 1) ∈ Γ
            · rw [indicator_of_mem (hmem_iff.mpr hbase), hshift_eq]; simp [hbase]
            · rw [indicator_of_notMem (mt hmem_iff.mp hbase)]; simp [hbase]
        have hR_Ioi : ∀ uk ∈ Set.Ioi (t : ℝ),
            (∫ uj, Rhs (Sum.inl false, ENNReal.ofReal uk, uj) ∂unitExpMeasure) =
            (∫ uj in Set.Iic (t : ℝ), ind_jump uj ∂unitExpMeasure) * Φ (Sum.inl true, ⊤, 0) +
            ind_stay * Real.exp (-(t : ℝ)) * Φ (Sum.inl false, ⊤, (t : ℝ) + 1) := by
          intro uk huk
          have hkt : (t : ℝ≥0∞) < ENNReal.ofReal uk := (ofReal_gt_coe_iff t uk).mpr huk
          have hm_uj : Measurable fun uj : ℝ ↦ Rhs (Sum.inl false, ENNReal.ofReal uk, uj) :=
            hRhs_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          rw [hsplit _ hm_uj (fun uj ↦ hRhs_bdd _)]
          congr 1
          · refine (setIntegral_congr_fun measurableSet_Iic fun uj huj ↦ ?_).trans
              (integral_mul_const _ _)
            have hmem_iff : ((Sum.inl false, ENNReal.ofReal uk, uj) ∈ Γ) ↔
                ((Sum.inl false, (⊤ : ℝ≥0∞), uj) ∈ Γ) :=
              hΓ_filt.2.2.1 (ENNReal.ofReal uk) ⊤ uj hkt ENNReal.coe_lt_top huj
            have hXt : twoStateX t (Sum.inl false, ENNReal.ofReal uk, uj) = Sum.inl true := by
              simp [twoStateX, hkt, not_lt.mpr huj]
            have hΦ_eq : Φ (Sum.inl false, ENNReal.ofReal uk, uj) = Φ (Sum.inl true, ⊤, 0) := by
              dsimp [Φ, G]; rw [hXt]; simp [twoStateX]
            dsimp [Rhs, ind_jump]
            by_cases hbase : (Sum.inl false, (⊤ : ℝ≥0∞), uj) ∈ Γ
            · rw [indicator_of_mem (hmem_iff.mpr hbase), hΦ_eq]; simp [hbase]
            · rw [indicator_of_notMem (mt hmem_iff.mp hbase)]; simp [hbase]
          · have h_on_Ioi : ∀ uj ∈ Set.Ioi (t : ℝ),
                Rhs (Sum.inl false, ENNReal.ofReal uk, uj) =
                ind_stay * Φ (Sum.inl false, ⊤, (t : ℝ) + 1) := by
              intro uj huj
              have hmem_iff : ((Sum.inl false, ENNReal.ofReal uk, uj) ∈ Γ) ↔
                  ((Sum.inl false, (⊤ : ℝ≥0∞), (t : ℝ) + 1) ∈ Γ) :=
                hΓ_filt.2.2.2 (ENNReal.ofReal uk) ⊤ uj ((t : ℝ) + 1)
                  hkt ENNReal.coe_lt_top huj (lt_add_one _)
              have hXt : twoStateX t (Sum.inl false, ENNReal.ofReal uk, uj) = Sum.inl false := by
                simp [twoStateX, hkt, show (t : ℝ) < uj from huj]
              have hΦ_eq : Φ (Sum.inl false, ENNReal.ofReal uk, uj) =
                  Φ (Sum.inl false, ⊤, (t : ℝ) + 1) := by
                dsimp [Φ, G]; rw [hXt]; simp [twoStateX]
              dsimp [Rhs, ind_stay]
              by_cases hbase : (Sum.inl false, (⊤ : ℝ≥0∞), (t : ℝ) + 1) ∈ Γ
              · rw [indicator_of_mem (hmem_iff.mpr hbase), hΦ_eq]; simp [hbase]
              · rw [indicator_of_notMem (mt hmem_iff.mp hbase)]; simp [hbase]
            rw [setIntegral_congr_fun measurableSet_Ioi h_on_Ioi,
              setIntegral_const, Measure.real, unitExpMeasure_Ioi t,
              ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
            ring
        rw [setIntegral_congr_fun measurableSet_Ioi hL_Ioi,
          setIntegral_congr_fun measurableSet_Ioi hR_Ioi]
        have h_add_L :
            (∫ uk in Set.Ioi (t : ℝ),
              ((∫ uj in Set.Iic (t : ℝ), ind_jump uj ∂unitExpMeasure) *
                F (fun u ↦ twoStateX u (Sum.inl true, ENNReal.ofReal (uk - (t : ℝ)), 0)) +
               ind_stay * ∫ uj in Set.Ioi (t : ℝ),
                 F (fun u ↦ twoStateX u
                   (Sum.inl false, ENNReal.ofReal (uk - (t : ℝ)), uj - (t : ℝ)))
                 ∂unitExpMeasure) ∂unitExpMeasure) =
            (∫ uj in Set.Iic (t : ℝ), ind_jump uj ∂unitExpMeasure) *
              ∫ uk in Set.Ioi (t : ℝ),
                F (fun u ↦ twoStateX u (Sum.inl true, ENNReal.ofReal (uk - (t : ℝ)), 0))
                ∂unitExpMeasure +
            ind_stay * ∫ uk in Set.Ioi (t : ℝ), ∫ uj in Set.Ioi (t : ℝ),
              F (fun u ↦ twoStateX u (Sum.inl false, ENNReal.ofReal (uk - (t : ℝ)), uj - (t : ℝ)))
              ∂unitExpMeasure ∂unitExpMeasure := by
          have hm1 : Measurable fun uk : ℝ ↦
              (∫ uj in Set.Iic (t : ℝ), ind_jump uj ∂unitExpMeasure) *
                F (fun u ↦ twoStateX u (Sum.inl true, ENNReal.ofReal (uk - (t : ℝ)), 0)) :=
            measurable_const.mul (hF.comp (Measurable.of_eval fun u ↦
              (measurable_twoStateX u).comp
                (measurable_const.prodMk ((ENNReal.measurable_ofReal.comp
                  (measurable_id.sub measurable_const)).prodMk measurable_const))))
          have hm2 : Measurable fun uk : ℝ ↦
              ind_stay * ∫ uj in Set.Ioi (t : ℝ),
                F (fun u ↦ twoStateX u
                  (Sum.inl false, ENNReal.ofReal (uk - (t : ℝ)), uj - (t : ℝ)))
                ∂unitExpMeasure :=
            measurable_const.mul
              (measurable_integral_unitExp (unitExpMeasure.restrict (Set.Ioi (t : ℝ)))
                (hF.comp (Measurable.of_eval fun u ↦
                  (measurable_twoStateX u).comp
                    (measurable_const.prodMk ((ENNReal.measurable_ofReal.comp
                      (measurable_fst.sub measurable_const)).prodMk
                      (measurable_snd.sub measurable_const))))))
          have hC1 : |∫ uj in Set.Iic (t : ℝ), ind_jump uj ∂unitExpMeasure| ≤ 1 := by
            have hind_m : Measurable ind_jump :=
              measurable_const.indicator
                (hΓ.preimage (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
            calc |∫ uj in Set.Iic (t : ℝ), ind_jump uj ∂unitExpMeasure|
                ≤ ∫ uj in Set.Iic (t : ℝ), |ind_jump uj| ∂unitExpMeasure :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _ in Set.Iic (t : ℝ), (1 : ℝ) ∂unitExpMeasure :=
                  setIntegral_mono_on (Integrable.mono' (integrable_const (1 : ℝ))
                    hind_m.aestronglyMeasurable
                    (.of_forall fun uj ↦ by dsimp [ind_jump]; split_ifs <;> simp)).abs.integrableOn
                    (integrable_const (1 : ℝ)).integrableOn measurableSet_Iic
                    (fun uj _ ↦ by dsimp [ind_jump]; split_ifs <;> simp)
              _ ≤ 1 := by
                  simp only [setIntegral_const, Measure.real, smul_eq_mul, mul_one]
                  exact probReal_le_one_local unitExpMeasure _
          have hC2 : |ind_stay| ≤ 1 := by dsimp [ind_stay]; split_ifs <;> simp
          have hi1 : IntegrableOn (fun uk : ℝ ↦
              (∫ uj in Set.Iic (t : ℝ), ind_jump uj ∂unitExpMeasure) *
                F (fun u ↦ twoStateX u (Sum.inl true, ENNReal.ofReal (uk - (t : ℝ)), 0)))
              (Set.Ioi (t : ℝ)) unitExpMeasure :=
            (Integrable.mono' (integrable_const (1 * M)) hm1.aestronglyMeasurable
              (.of_forall fun uk ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul hC1 (hF_bdd _) (abs_nonneg _) zero_le_one)).integrableOn
          have hi2 : IntegrableOn (fun uk : ℝ ↦
              ind_stay * ∫ uj in Set.Ioi (t : ℝ),
                F (fun u ↦ twoStateX u
                  (Sum.inl false, ENNReal.ofReal (uk - (t : ℝ)), uj - (t : ℝ)))
                ∂unitExpMeasure)
              (Set.Ioi (t : ℝ)) unitExpMeasure := by
            refine (Integrable.mono' (integrable_const (1 * M)) hm2.aestronglyMeasurable
              (.of_forall fun uk ↦ ?_)).integrableOn
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul hC2 ?_ (abs_nonneg _) zero_le_one
            calc |∫ uj in Set.Ioi (t : ℝ),
                    F (fun u ↦ twoStateX u
                      (Sum.inl false, ENNReal.ofReal (uk - (t : ℝ)), uj - (t : ℝ)))
                    ∂unitExpMeasure|
                ≤ ∫ uj in Set.Ioi (t : ℝ),
                    |F (fun u ↦ twoStateX u
                      (Sum.inl false, ENNReal.ofReal (uk - (t : ℝ)), uj - (t : ℝ)))|
                    ∂unitExpMeasure := abs_integral_le_integral_abs
              _ ≤ ∫ _ in Set.Ioi (t : ℝ), M ∂unitExpMeasure :=
                  setIntegral_mono_on (Integrable.mono' (integrable_const M)
                    (hF.comp (Measurable.of_eval fun u ↦
                      (measurable_twoStateX u).comp
                        ((measurable_const : Measurable fun _ : ℝ ↦
                            (Sum.inl false : Bool ⊕ Unit)).prodMk
                          ((measurable_const : Measurable fun _ : ℝ ↦
                              ENNReal.ofReal (uk - (t : ℝ))).prodMk
                            (measurable_id.sub measurable_const))))).aestronglyMeasurable
                    (.of_forall fun uj ↦ by rw [Real.norm_eq_abs]; exact hF_bdd _)).abs.integrableOn
                    (integrable_const M).integrableOn measurableSet_Ioi
                    (fun uj _ ↦ hF_bdd _)
              _ ≤ M := by
                  have hle1 : (unitExpMeasure (Set.Ioi (t : ℝ))).toReal ≤ 1 :=
                    probReal_le_one_local unitExpMeasure _
                  simp only [setIntegral_const, Measure.real, smul_eq_mul]
                  nlinarith [hle1, hM]
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
        have h_add_R :
            (∫ uk in Set.Ioi (t : ℝ),
              ((∫ uj in Set.Iic (t : ℝ), ind_jump uj ∂unitExpMeasure) * Φ (Sum.inl true, ⊤, 0) +
               ind_stay * Real.exp (-(t : ℝ)) * Φ (Sum.inl false, ⊤, (t : ℝ) + 1))
              ∂unitExpMeasure) =
            (∫ uj in Set.Iic (t : ℝ), ind_jump uj ∂unitExpMeasure) *
              (Real.exp (-(t : ℝ)) * Φ (Sum.inl true, ⊤, 0)) +
            ind_stay * (Real.exp (-(t : ℝ)) * (Real.exp (-(t : ℝ)) *
              Φ (Sum.inl false, ⊤, (t : ℝ) + 1))) := by
          rw [setIntegral_const, Measure.real, unitExpMeasure_Ioi t,
            ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
          ring
        rw [h_add_L, h_add_R]
        congr 1
        · congr 1
          rw [unitExpMeasure_shift_integral t
            (fun v : ℝ ↦ F (fun u ↦ twoStateX u (Sum.inl true, ENNReal.ofReal v, 0))),
            hΦ_true]
        · have h_inner_shift : ∀ uk : ℝ,
              (∫ uj in Set.Ioi (t : ℝ),
                F (fun u ↦ twoStateX u (Sum.inl false, ENNReal.ofReal (uk - (t : ℝ)), uj - (t : ℝ)))
                ∂unitExpMeasure) =
              Real.exp (-(t : ℝ)) * ∫ vj,
                F (fun u ↦ twoStateX u (Sum.inl false, ENNReal.ofReal (uk - (t : ℝ)), vj))
                ∂unitExpMeasure := fun uk ↦
            unitExpMeasure_shift_integral t
              (fun vj : ℝ ↦
                F (fun u ↦ twoStateX u (Sum.inl false, ENNReal.ofReal (uk - (t : ℝ)), vj)))
          simp_rw [h_inner_shift, integral_const_mul]
          rw [unitExpMeasure_shift_integral t
            (fun v : ℝ ↦
              ∫ vj, F (fun u ↦ twoStateX u (Sum.inl false, ENNReal.ofReal v, vj)) ∂unitExpMeasure),
            hΦ_false]

private lemma twoState_survEvent_eq (t : ℝ≥0) :
    survEvent twoStateX t = {ω : TwoStateSample | ω.1 ≠ Sum.inr () ∧ (t : ℝ≥0∞) < ω.2.1} := by
  ext ω
  simp only [survEvent_def, mem_ofPred_eq, absorptionTime_def]
  constructor
  · intro hlt
    have hne : twoStateX t ω ≠ Sum.inr () := by
      intro h_eq
      have hle : sInf {s : ℝ≥0∞ | ∃ r : ℝ≥0, (r : ℝ≥0∞) = s ∧ twoStateX r ω = Sum.inr ()} ≤
          (t : ℝ≥0∞) := sInf_le ⟨t, rfl, h_eq⟩
      exact not_lt_of_ge hle hlt
    exact (twoStateX_ne_cemetery_iff t ω).mp hne
  · rintro ⟨hy0, htk⟩
    refine lt_of_lt_of_le htk (le_sInf ?_)
    rintro s ⟨r, rfl, hr⟩
    by_contra hlt_k
    have hne : twoStateX r ω ≠ Sum.inr () :=
      (twoStateX_ne_cemetery_iff r ω).mpr ⟨hy0, not_le.mp hlt_k⟩
    exact hne hr

private lemma twoState_prob_surv (x : Bool) (t : ℝ≥0) :
    twoStateP (Sum.inl x) (survEvent twoStateX t) = ENNReal.ofReal (Real.exp (-(t : ℝ))) := by
  rw [twoState_survEvent_eq t, twoStateP_apply]
  let S : Set TwoStateSample := {ω : TwoStateSample | ω.1 ≠ Sum.inr () ∧ (t : ℝ≥0∞) < ω.2.1}
  have hmS : MeasurableSet S := by
    dsimp only [S]
    exact (measurable_fst (measurableSet_boolSum {y : Bool ⊕ Unit | y ≠ Sum.inr ()})).inter
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
  change ((Measure.dirac (Sum.inl x)).prod twoStateNoiseMeasure) S = _
  rw [Measure.prod_apply hmS, lintegral_dirac' _ (measurable_measure_prodMk_left hmS)]
  have hpre : Prod.mk (Sum.inl x : Bool ⊕ Unit) ⁻¹' S = Set.Ioi (t : ℝ≥0∞) ×ˢ Set.univ := by
    ext ⟨τk, τj⟩; simp [S]
  rw [hpre]
  unfold twoStateNoiseMeasure
  rw [Measure.prod_prod, measure_univ, mul_one,
    Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi]
  have hpre2 : ENNReal.ofReal ⁻¹' Set.Ioi (t : ℝ≥0∞) = Set.Ioi (t : ℝ) := by
    ext u; simp only [mem_preimage, mem_Ioi]; exact ofReal_gt_coe_iff t u
  rw [hpre2, unitExpMeasure_Ioi t]

/-- The explicit two-state absorbed continuous-time Markov process on `E := Bool`. -/
noncomputable def twoStateProcess : AbsorbedMarkovProcess Bool TwoStateSample where
  filt := twoStateFilt
  X := twoStateX
  P := twoStateP
  isMarkovKernel_P := ⟨fun y ↦ by
    rw [twoStateP_apply]
    exact Measure.prod.instIsProbabilityMeasure _ _⟩
  adapted_X := adapted_twoStateX
  measurable_uncurry_X := measurable_twoStateX_uncurry
  absorbing_of_le ω {s t} hst hs := by
    by_contra hne
    have h1 := (twoStateX_ne_cemetery_iff t ω).mp hne
    have h2 : twoStateX s ω ≠ Sum.inr () :=
      (twoStateX_ne_cemetery_iff s ω).mpr
        ⟨h1.1, lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) h1.2⟩
    exact h2 hs
  absorbing_of_forall_gt ω t hgt := by
    by_contra hne
    obtain ⟨hy0, hlt⟩ := (twoStateX_ne_cemetery_iff t ω).mp hne
    rcases ω with ⟨y0, τk, τj⟩
    dsimp at hy0 hlt
    rcases eq_top_or_lt_top τk with rfl | htop
    · have h1 := hgt (t + 1) (lt_add_one t)
      have h2 := (twoStateX_ne_cemetery_iff (t + 1) (y0, ⊤, τj)).mpr ⟨hy0, ENNReal.coe_lt_top⟩
      exact h2 h1
    · lift τk to ℝ≥0 using htop.ne
      rw [ENNReal.coe_lt_coe] at hlt
      obtain ⟨s, hts, hsk⟩ := exists_between hlt
      have h1 := hgt s hts
      have h2 := (twoStateX_ne_cemetery_iff s (y0, (τk : ℝ≥0∞), τj)).mpr
        ⟨hy0, ENNReal.coe_lt_coe.mpr hsk⟩
      exact h2 h1
  prob_start x := by
    have hae_k : ∀ᵐ uk ∂unitExpMeasure, (0 : ℝ≥0∞) < ENNReal.ofReal uk := by
      filter_upwards [unitExpMeasure_mem_Ioi_ae] with uk huk
      exact ENNReal.ofReal_pos.mpr huk
    have hae_k' : ∀ᵐ τk : ℝ≥0∞ ∂(unitExpMeasure.map ENNReal.ofReal), (0 : ℝ≥0∞) < τk :=
      (ae_map_iff ENNReal.measurable_ofReal.aemeasurable measurableSet_Ioi).mpr hae_k
    have hae_pair : ∀ᵐ p : ℝ≥0∞ × ℝ ∂twoStateNoiseMeasure,
        (0 : ℝ≥0∞) < p.1 ∧ (0 : ℝ) < p.2 := by
      unfold twoStateNoiseMeasure
      rw [Measure.ae_prod_iff_ae_ae
        (p := fun q : ℝ≥0∞ × ℝ ↦ (0 : ℝ≥0∞) < q.1 ∧ (0 : ℝ) < q.2)
        ((measurableSet_Ioi.preimage measurable_fst).inter
          (measurableSet_Ioi.preimage measurable_snd))]
      filter_upwards [hae_k'] with τk hτk
      filter_upwards [unitExpMeasure_mem_Ioi_ae] with uj huj
      exact ⟨hτk, huj⟩
    rw [twoStateP_apply,
      Measure.ae_prod_iff_ae_ae (p := fun ω : TwoStateSample ↦ twoStateX 0 ω = Sum.inl x)
        ((measurable_twoStateX 0) (measurableSet_boolSum {Sum.inl x})),
      ae_dirac_iff]
    · filter_upwards [hae_pair] with p ⟨hk, hj⟩
      cases x <;> simp [twoStateX, hk, hj]
    · exact measurableSet_boolSum _
  prob_cemetery t := by
    rw [twoStateP_apply]
    let S : Set TwoStateSample := {ω : TwoStateSample | twoStateX t ω = Sum.inr ()}
    have hmS : MeasurableSet S := (measurable_twoStateX t) (measurableSet_boolSum {Sum.inr ()})
    change ((Measure.dirac (Sum.inr ())).prod twoStateNoiseMeasure) S = 1
    rw [Measure.prod_apply hmS, lintegral_dirac' _ (measurable_measure_prodMk_left hmS)]
    have huniv : Prod.mk (Sum.inr () : Bool ⊕ Unit) ⁻¹' S = Set.univ := by
      ext p; simp [S, twoStateX]
    rw [huniv, measure_univ]
  prob_surv_pos x t := by
    rw [twoState_prob_surv x t]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  tendsto_prob_surv_zero x := by
    have hval : ∀ t : ℝ≥0,
        (twoStateP (Sum.inl x)).real (survEvent twoStateX t) = Real.exp (-(t : ℝ)) := fun t ↦ by
      rw [Measure.real, twoState_prob_surv x t, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    simp_rw [hval]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_coe_nnreal)
  markov_shift := twoState_markov_shift

/-- Survival probability from every state $x \in \mathrm{Bool}$ is $e^{-t}$ ($\lambda_0 = 1$). -/
theorem twoState_probReal_survEvent (x : Bool) (t : ℝ≥0) :
    (twoStateProcess.P (Sum.inl x)).real (survEvent twoStateProcess.X t) = Real.exp (-(t : ℝ)) := by
  change (twoStateP (Sum.inl x)).real (survEvent twoStateX t) = _
  rw [Measure.real, twoState_prob_surv x t, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Survival eigenvalue identity for $\alpha = \delta_{\mathrm{true}}$ with $\lambda_0 = 1$. -/
theorem twoState_decayRate :
    ∀ t : ℝ≥0,
      (twoStateProcess.initLaw (Measure.dirac true)).real (survEvent twoStateProcess.X t) =
        Real.exp (-1 * (t : ℝ)) := by
  intro t
  rw [twoStateProcess.initLaw_dirac true, twoState_probReal_survEvent true t]
  ring_nf

/-- Explicit $Q$-process kernel family $(\mathbb{Q}_x)_{x \in \mathrm{Bool}}$ obtained by
setting $\tau_k = \infty$ (zero killing) while preserving the $\tau_j \sim \mathrm{Exp}(1)$
jump dynamics. -/
noncomputable def twoStateQ (x : Bool) : Measure TwoStateSample :=
  (Measure.dirac (Sum.inl x)).prod ((Measure.dirac (⊤ : ℝ≥0∞)).prod unitExpMeasure)

private instance twoStateQ_isProbabilityMeasure (x : Bool) :
    IsProbabilityMeasure (twoStateQ x) := by
  have : IsProbabilityMeasure ((Measure.dirac (⊤ : ℝ≥0∞)).prod unitExpMeasure) :=
    Measure.prod.instIsProbabilityMeasure _ _
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Exact identity between $\mathbb{P}_x(\cdot \mid T < \tau_\partial)$ and $\mathbb{Q}_x$ on
$\mathcal{F}_t$ whenever $t \le T$: conditioning on survival up to $T$ sets $\tau_k > T \ge t$
without distorting the independent jump time $\tau_j$. -/
theorem twoState_condSurvLaw_eq_Q {x : Bool} {t T : ℝ≥0} (htT : t ≤ T)
    {Γ : Set TwoStateSample} (hΓ_filt : MeasurableSet[twoStateFilt t] Γ) :
    twoStateProcess.condSurvLaw (twoStateProcess.P (Sum.inl x)) T Γ = twoStateQ x Γ := by
  have hΓ_past : IsPastEvent t Γ := hΓ_filt.2
  have hΓ : MeasurableSet Γ := hΓ_filt.1
  have : IsProbabilityMeasure ((Measure.dirac (⊤ : ℝ≥0∞)).prod unitExpMeasure) :=
    Measure.prod.instIsProbabilityMeasure _ _
  change (twoStateP (Sum.inl x))[|survEvent twoStateX T] Γ = twoStateQ x Γ
  rw [ProbabilityTheory.cond_apply (s := survEvent twoStateX T)
    (twoStateProcess.measurableSet_survEvent T) _ Γ,
    twoState_prob_surv x T, twoState_survEvent_eq T]
  let S_surv : Set TwoStateSample := {ω : TwoStateSample | ω.1 ≠ Sum.inr () ∧ (T : ℝ≥0∞) < ω.2.1}
  have hm_surv : MeasurableSet S_surv := by
    dsimp only [S_surv]
    exact (measurable_fst (measurableSet_boolSum {y : Bool ⊕ Unit | y ≠ Sum.inr ()})).inter
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
  change (ENNReal.ofReal (Real.exp (-(T : ℝ))))⁻¹ * (twoStateP (Sum.inl x)) (S_surv ∩ Γ) =
    twoStateQ x Γ
  have hnum : (twoStateP (Sum.inl x)) (S_surv ∩ Γ) =
      ENNReal.ofReal (Real.exp (-(T : ℝ))) * twoStateQ x Γ := by
    rw [twoStateP_apply]
    unfold twoStateQ
    rw [Measure.prod_apply (hm_surv.inter hΓ), Measure.prod_apply hΓ,
      lintegral_dirac' _ (measurable_measure_prodMk_left (hm_surv.inter hΓ)),
      lintegral_dirac' _ (measurable_measure_prodMk_left hΓ)]
    let F_num : Set (ℝ≥0∞ × ℝ) := {p : ℝ≥0∞ × ℝ | (T : ℝ≥0∞) < p.1 ∧ (Sum.inl x, p.1, p.2) ∈ Γ}
    let F_Q : Set (ℝ≥0∞ × ℝ) := {p : ℝ≥0∞ × ℝ | (Sum.inl x, p.1, p.2) ∈ Γ}
    have hpre_num : Prod.mk (Sum.inl x : Bool ⊕ Unit) ⁻¹' (S_surv ∩ Γ) = F_num := by
      ext ⟨τk, τj⟩; simp [S_surv, F_num]
    have hpre_Q : Prod.mk (Sum.inl x : Bool ⊕ Unit) ⁻¹' Γ = F_Q := by
      ext ⟨τk, τj⟩; simp [F_Q]
    have hm_F_num : MeasurableSet F_num :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (hΓ.preimage (measurable_const.prodMk measurable_id))
    have hm_F_Q : MeasurableSet F_Q := hΓ.preimage (measurable_const.prodMk measurable_id)
    rw [hpre_num, hpre_Q]
    unfold twoStateNoiseMeasure
    rw [Measure.prod_apply hm_F_num, Measure.prod_apply hm_F_Q, lintegral_dirac,
      lintegral_map (measurable_measure_prodMk_left hm_F_num) ENNReal.measurable_ofReal]
    have hfiber : ∀ uk : ℝ,
        unitExpMeasure (Prod.mk (ENNReal.ofReal uk) ⁻¹' F_num) =
        (Set.Ioi (T : ℝ)).indicator (fun _ ↦ unitExpMeasure (Prod.mk (⊤ : ℝ≥0∞) ⁻¹' F_Q)) uk := by
      intro uk
      by_cases huk : (T : ℝ) < uk
      · have hTk : (T : ℝ≥0∞) < ENNReal.ofReal uk := (ofReal_gt_coe_iff T uk).mpr huk
        have htk : (t : ℝ≥0∞) < ENNReal.ofReal uk :=
          lt_of_le_of_lt (ENNReal.coe_le_coe.mpr htT) hTk
        have hset_eq : Prod.mk (ENNReal.ofReal uk) ⁻¹' F_num = Prod.mk (⊤ : ℝ≥0∞) ⁻¹' F_Q := by
          ext uj
          simp only [mem_preimage, mem_ofPred_eq, F_num, F_Q, hTk, true_and]
          cases x with
          | true => exact hΓ_past.1 (ENNReal.ofReal uk) ⊤ uj uj htk ENNReal.coe_lt_top
          | false =>
            by_cases huj : uj ≤ (t : ℝ)
            · exact hΓ_past.2.1 (ENNReal.ofReal uk) ⊤ uj htk ENNReal.coe_lt_top huj
            · exact hΓ_past.2.2 (ENNReal.ofReal uk) ⊤ uj uj
                htk ENNReal.coe_lt_top (not_le.mp huj) (not_le.mp huj)
        rw [hset_eq, Set.indicator_of_mem huk]
      · have hTk : ¬(T : ℝ≥0∞) < ENNReal.ofReal uk := fun h ↦ huk ((ofReal_gt_coe_iff T uk).mp h)
        have hemp : Prod.mk (ENNReal.ofReal uk) ⁻¹' F_num = ∅ := by
          ext uj; simp [F_num, hTk]
        rw [hemp, measure_empty, Set.indicator_of_notMem huk]
    simp_rw [hfiber]
    rw [lintegral_indicator_const measurableSet_Ioi _, unitExpMeasure_Ioi T, mul_comm]
  rw [hnum, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top,
    one_mul]

/-- `twoStateQ` is a $Q$-process for `twoStateProcess` (`IsQProcess`). -/
theorem twoState_isQProcess : twoStateProcess.IsQProcess twoStateQ := by
  refine ⟨fun x ↦ twoStateQ_isProbabilityMeasure x, fun x t {Γ} hΓ ↦ ?_⟩
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Filter.eventually_ge_atTop t] with T htT
  rw [Measure.real, Measure.real, twoState_condSurvLaw_eq_Q htT hΓ]

/-- State marginal distribution of `twoStateQ x` at time $t \ge 0$:
from `true` it is $\delta_{\mathrm{true}}$; from `false` it is
$e^{-t} \delta_{\mathrm{false}} + (1 - e^{-t}) \delta_{\mathrm{true}}$. -/
theorem twoStateQ_stateMarginal (x : Bool) (t : ℝ≥0) :
    ((twoStateQ x).map (twoStateProcess.X t)).comap Sum.inl =
      match x with
      | true => Measure.dirac true
      | false =>
          ENNReal.ofReal (Real.exp (-(t : ℝ))) • Measure.dirac false +
            ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) • Measure.dirac true := by
  classical
  refine Measure.ext fun A _ ↦ ?_
  have hA : MeasurableSet A := .of_discrete
  rw [Measure.comap_apply Sum.inl Sum.inl_injective
      (fun s _ ↦ measurableSet_boolSum (Sum.inl '' s)) _ hA,
    Measure.map_apply (twoStateProcess.measurable_X t) (measurableSet_boolSum (Sum.inl '' A))]
  have : IsProbabilityMeasure ((Measure.dirac (⊤ : ℝ≥0∞)).prod unitExpMeasure) :=
    Measure.prod.instIsProbabilityMeasure _ _
  let S : Set TwoStateSample := {ω : TwoStateSample | twoStateProcess.X t ω ∈ Sum.inl '' A}
  have hmS : MeasurableSet S :=
    (twoStateProcess.measurable_X t) (measurableSet_boolSum (Sum.inl '' A))
  change ((Measure.dirac (Sum.inl x)).prod ((Measure.dirac (⊤ : ℝ≥0∞)).prod unitExpMeasure)) S = _
  rw [Measure.prod_apply hmS, lintegral_dirac' _ (measurable_measure_prodMk_left hmS)]
  let F1 : Set (ℝ≥0∞ × ℝ) :=
    {p : ℝ≥0∞ × ℝ | twoStateProcess.X t (Sum.inl x, p.1, p.2) ∈ Sum.inl '' A}
  have hpre1 : Prod.mk (Sum.inl x : Bool ⊕ Unit) ⁻¹' S = F1 := by
    ext ⟨τk, τj⟩; simp [S, F1]
  have hmF1 : MeasurableSet F1 :=
    ((twoStateProcess.measurable_X t).comp (measurable_const.prodMk measurable_id))
      (measurableSet_boolSum (Sum.inl '' A))
  rw [hpre1, Measure.prod_apply hmF1, lintegral_dirac]
  have hX_val : ∀ p : ℝ≥0∞ × ℝ,
      twoStateProcess.X t (Sum.inl x, p.1, p.2) = twoStateX t (Sum.inl x, p.1, p.2) :=
    fun _ ↦ rfl
  cases x with
  | true =>
    have hpre2 : Prod.mk (⊤ : ℝ≥0∞) ⁻¹' F1 = if true ∈ A then Set.univ else ∅ := by
      ext uj
      simp only [mem_preimage, mem_ofPred_eq, F1, hX_val, twoStateX, ENNReal.coe_lt_top, ↓reduceIte]
      by_cases htrue : true ∈ A <;> simp [htrue]
    rw [hpre2]
    by_cases htrue : true ∈ A <;> simp [htrue]
  | false =>
    have hpre2 : Prod.mk (⊤ : ℝ≥0∞) ⁻¹' F1 =
        (if false ∈ A then Set.Ioi (t : ℝ) else ∅) ∪
          (if true ∈ A then Set.Iic (t : ℝ) else ∅) := by
      ext uj
      simp only [mem_preimage, mem_ofPred_eq, F1, hX_val, twoStateX, ENNReal.coe_lt_top,
        ↓reduceIte, mem_union]
      by_cases hlt : (t : ℝ) < uj
      · by_cases hf : false ∈ A <;> by_cases ht : true ∈ A <;> simp [hlt, hf, ht]
      · by_cases hf : false ∈ A <;> by_cases ht : true ∈ A <;> simp [hlt, hf, ht, not_lt.mp hlt]
    rw [hpre2]
    have hdisj : Disjoint (if false ∈ A then Set.Ioi (t : ℝ) else ∅)
        (if true ∈ A then Set.Iic (t : ℝ) else ∅) := by
      rw [Set.disjoint_left]
      intro uj h1 h2
      split_ifs at h1 h2 <;> simp_all [not_lt.mpr]
    rw [measure_union hdisj (by split_ifs <;> simp [measurableSet_Iic])]
    have hIic : unitExpMeasure (Set.Iic (t : ℝ)) =
        ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) := by
      rw [← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, unitExpMeasure_Ioi t,
        ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
    by_cases hf : false ∈ A <;> by_cases ht : true ∈ A <;>
      simp [hf, ht, unitExpMeasure_Ioi t, hIic]

/-- Conditioned state distribution at time $T$ equals `twoStateQ x` state marginal at time $T$. -/
theorem twoState_condStateDist_eq_Q (x : Bool) (T : ℝ≥0) :
    twoStateProcess.condStateDist (twoStateProcess.P (Sum.inl x)) T =
      ((twoStateQ x).map (twoStateProcess.X T)).comap Sum.inl := by
  refine Measure.ext fun A _ ↦ ?_
  have hA : MeasurableSet A := .of_discrete
  have hΓ_ev : MeasurableSet[twoStateFilt T] {ω | twoStateProcess.X T ω ∈ Sum.inl '' A} :=
    twoStateProcess.adapted_X T (measurableSet_boolSum (Sum.inl '' A))
  rw [twoStateProcess.condStateDist_apply _ T hA,
    twoState_condSurvLaw_eq_Q le_rfl hΓ_ev,
    Measure.comap_apply Sum.inl Sum.inl_injective
      (fun s _ ↦ measurableSet_boolSum (Sum.inl '' s)) _ hA,
    Measure.map_apply (twoStateProcess.measurable_X T) (measurableSet_boolSum (Sum.inl '' A))]
  rfl

/-- Uniform exponential convergence (`UniformExpConvQSD (Measure.dirac true) 2 1`) for the
two-state absorbed Markov process across all initial probability measures on `Bool`. -/
theorem twoState_uniformExpConvQSD :
    twoStateProcess.UniformExpConvQSD (Measure.dirac true) 2 1 := by
  refine ⟨Measure.dirac.isProbabilityMeasure, zero_lt_two, zero_lt_one, fun μ hμ T ↦ ?_⟩
  have hprob_lhs :
      IsProbabilityMeasure (twoStateProcess.condStateDist (twoStateProcess.initLaw μ) T) :=
    twoStateProcess.isProbabilityMeasure_condStateDist (twoStateProcess.initLaw_survEvent_pos μ T)
  have hetv : etvDist (twoStateProcess.condStateDist (twoStateProcess.initLaw μ) T)
      (Measure.dirac true) ≤ 2 * ENNReal.ofReal (Real.exp (-1 * (T : ℝ))) := by
    rw [etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])]
    intro A _
    have hA : MeasurableSet A := .of_discrete
    have hreal_bound :
        (twoStateProcess.condStateDist (twoStateProcess.initLaw μ) T).real A ≤
        (Measure.dirac true).real A + Real.exp (-1 * (T : ℝ)) := by
      have hcomp := congrArg (fun m : Measure Bool ↦ m.real A)
        (twoStateProcess.condStateDist_initLaw_eq_comp_zero_self μ T)
      have : IsProbabilityMeasure
          (twoStateProcess.condMarginalStateDist (twoStateProcess.initLaw μ) 0 T) :=
        twoStateProcess.isProbabilityMeasure_condMarginalStateDist
          (twoStateProcess.initLaw_survEvent_pos μ T) zero_le
      rw [hcomp, Measure.bind_apply_real
        (twoStateProcess.condTransitionKernel 0 T T).measurable.aemeasurable hA
        (.of_forall fun _ ↦ measure_ne_top _ _)]
      have hpt : ∀ x : Bool,
          (twoStateProcess.condTransitionKernel 0 T T x).real A ≤
          (Measure.dirac true).real A + Real.exp (-1 * (T : ℝ)) := by
        intro x
        rw [twoStateProcess.condTransitionKernel_zero_self T x, twoState_condStateDist_eq_Q x T,
          twoStateQ_stateMarginal x T]
        cases x with
        | true =>
          have : 0 ≤ Real.exp (-1 * (T : ℝ)) := Real.exp_nonneg _
          linarith
        | false =>
          rw [Measure.real, add_apply, smul_apply, smul_apply,
            smul_eq_mul, smul_eq_mul,
            ENNReal.toReal_add
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
            ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (Real.exp_nonneg _),
            ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (NNReal.coe_nonneg T))))]
          by_cases hf : false ∈ A <;> by_cases ht : true ∈ A <;>
            simp [Measure.real, hf, ht] <;> ring_nf <;> linarith [Real.exp_pos (-(T : ℝ))]
      calc ∫ x, (twoStateProcess.condTransitionKernel 0 T T x).real A
              ∂(twoStateProcess.condMarginalStateDist (twoStateProcess.initLaw μ) 0 T)
          ≤ ∫ _, ((Measure.dirac true).real A + Real.exp (-1 * (T : ℝ)))
              ∂(twoStateProcess.condMarginalStateDist (twoStateProcess.initLaw μ) 0 T) :=
            integral_mono (Integrable.mono' (integrable_const (1 : ℝ))
              ((twoStateProcess.condTransitionKernel 0 T T).measurable_coe
                hA).ennreal_toReal.aestronglyMeasurable
              (.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
                exact (measureReal_mono (subset_univ A)).trans_eq
                  (by rw [Measure.real, measure_univ]; norm_num)))
              (integrable_const _) hpt
        _ = (Measure.dirac true).real A + Real.exp (-1 * (T : ℝ)) := by
            rw [integral_const, smul_eq_mul, Measure.real, measure_univ]; simp
    have h1 := ENNReal.ofReal_le_ofReal hreal_bound
    rwa [ENNReal.ofReal_add measureReal_nonneg (Real.exp_nonneg _),
      ofReal_measureReal, ofReal_measureReal] at h1
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ← tvDist] at htr
  exact htr

/-- **Joint intended-domain witness**: `twoStateProcess` on the nontrivial state space `Bool`
(`true ≠ false`) jointly satisfies `UniformExpConvQSD (Measure.dirac true) 2 1`,
`IsQuasiStationaryDist (Measure.dirac true)`, `IsQProcess twoStateQ`, and both ergodic hypotheses
of Theorem 2.4 (`thm_conv_res`). -/
theorem twoState_joint_witness :
    (true ≠ false) ∧
    twoStateProcess.UniformExpConvQSD (Measure.dirac true) 2 1 ∧
    twoStateProcess.IsQuasiStationaryDist (Measure.dirac true) ∧
    twoStateProcess.IsQProcess twoStateQ ∧
    (∀ t : ℝ≥0, 0 < t →
      Tendsto (fun T : ℝ≥0 ↦
        ⨆ x : Bool, tvDist (((twoStateQ x).map (twoStateProcess.X t)).comap Sum.inl)
          (twoStateProcess.condMarginalStateDist (twoStateProcess.P (Sum.inl x)) t T))
        atTop (𝓝 0)) ∧
    Tendsto (fun t : ℝ≥0 ↦
      ⨆ p : Bool × Bool, tvDist (((twoStateQ p.1).map (twoStateProcess.X t)).comap Sum.inl)
        (((twoStateQ p.2).map (twoStateProcess.X t)).comap Sum.inl))
      atTop (𝓝 0) := by
  refine ⟨by decide, twoState_uniformExpConvQSD,
    twoState_uniformExpConvQSD.isQuasiStationaryDist, twoState_isQProcess, ?_, ?_⟩
  · intro t _
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Filter.eventually_ge_atTop t] with T htT
    have hzero : ∀ x : Bool,
        tvDist (((twoStateQ x).map (twoStateProcess.X t)).comap Sum.inl)
          (twoStateProcess.condMarginalStateDist (twoStateProcess.P (Sum.inl x)) t T) = 0 := by
      intro x
      have heq : twoStateProcess.condMarginalStateDist (twoStateProcess.P (Sum.inl x)) t T =
          ((twoStateQ x).map (twoStateProcess.X t)).comap Sum.inl := by
        refine Measure.ext fun A _ ↦ ?_
        have hA : MeasurableSet A := .of_discrete
        have hΓ_ev : MeasurableSet[twoStateFilt t] {ω | twoStateProcess.X t ω ∈ Sum.inl '' A} :=
          twoStateProcess.adapted_X t (measurableSet_boolSum (Sum.inl '' A))
        rw [twoStateProcess.condMarginalStateDist_apply _ t T hA,
          twoState_condSurvLaw_eq_Q htT hΓ_ev,
          Measure.comap_apply Sum.inl Sum.inl_injective
            (fun s _ ↦ measurableSet_boolSum (Sum.inl '' s)) _ hA,
          Measure.map_apply (twoStateProcess.measurable_X t) (measurableSet_boolSum (Sum.inl '' A))]
        rfl
      rw [heq, tvDist_self]
    simp [hzero]
  · have hbound : ∀ t : ℝ≥0,
        (⨆ p : Bool × Bool, tvDist (((twoStateQ p.1).map (twoStateProcess.X t)).comap Sum.inl)
          (((twoStateQ p.2).map (twoStateProcess.X t)).comap Sum.inl)) ≤
        2 * Real.exp (-(t : ℝ)) := by
      intro t
      refine ciSup_le fun ⟨x1, x2⟩ ↦ ?_
      have h_each : ∀ x : Bool,
          tvDist (((twoStateQ x).map (twoStateProcess.X t)).comap Sum.inl)
            (Measure.dirac true) ≤ 2 * Real.exp (-(t : ℝ)) := by
        intro x
        rw [← twoState_condStateDist_eq_Q x t]
        have h1 := twoState_uniformExpConvQSD.2.2.2 (Measure.dirac x) inferInstance t
        rw [twoStateProcess.initLaw_dirac x] at h1
        convert h1 using 2
        ring_nf
      cases x1 <;> cases x2
      · simp [tvDist_self, Real.exp_nonneg]
      · simpa [twoStateQ_stateMarginal true t] using h_each false
      · rw [tvDist_comm]
        simpa [twoStateQ_stateMarginal true t] using h_each false
      · simp [tvDist_self, Real.exp_nonneg]
    have hnonneg : ∀ t : ℝ≥0,
        0 ≤ ⨆ p : Bool × Bool, tvDist (((twoStateQ p.1).map (twoStateProcess.X t)).comap Sum.inl)
          (((twoStateQ p.2).map (twoStateProcess.X t)).comap Sum.inl) := fun t ↦
      le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) (true, true) tvDist_nonneg
    have htend_rhs : Tendsto (fun t : ℝ≥0 ↦ 2 * Real.exp (-(t : ℝ))) atTop (𝓝 0) := by
      have h1 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_coe_nnreal)
      simpa using h1.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs hnonneg hbound

end TwoStateWitness

end Papers.arxiv_1611_02473
