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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ConditionalProbability

/-!
# Absorbed Time-Homogeneous Markov Processes and Quasi-Stationary Distributions

This module formalizes the foundational setup of Section 1 of Nicolas Champagnat and Denis
Villemonais, *Uniform convergence to the $Q$-process* (`arXiv:1611.02473v2`,
`Q-proc-complement-v2.tex`):

1. **Time-homogeneous Markov process with absorbing cemetery** (`AbsorbedMarkovProcess`):
   a filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0})$ carrying a
   process $(X_t)_{t \ge 0}$ in $E \cup \{\partial\}$ (modeled canonically as `E ⊕ Unit` with
   `Sum.inl x` representing $x \in E$ and `Sum.inr ()` representing $\partial \notin E$) and a
   Markov kernel $(\mathbb{P}_y)_{y \in E \cup \{\partial\}}$ satisfying cemetery absorption,
   finite almost-sure extinction, positive survival probabilities at all finite horizons, and the
   time-homogeneous Markov shift identity.
2. **Absorption time and conditioned survival distributions**:
   `absorptionTime` ($\tau_\partial = \inf\{t \ge 0 : X_t = \partial\}$), `survEvent`
   ($\{t < \tau_\partial\}$), `condSurvLaw` ($\mathbb{P}_\mu(\cdot \mid t < \tau_\partial)$),
   `condStateDist` ($\mathbb{P}_\mu(X_t \in \cdot \mid t < \tau_\partial)$), and
   `IsQuasiStationaryDist`.
3. **Uniform exponential convergence and survival eigenvalue**:
   `UniformExpConvQSD` (Eq. (1.2)), invariance and uniqueness of the limiting
   quasi-stationary distribution $\alpha$, and existence of the unique exponential survival rate
   $\lambda_0 > 0$ satisfying $\mathbb{P}_\alpha(t < \tau_\partial) = e^{-\lambda_0 t}$.

## Main declarations

* `Papers.arxiv_1611_02473.AbsorbedMarkovProcess`: time-homogeneous Markov process on
  `E ⊕ Unit` with absorbing cemetery `Sum.inr ()`.
* `Papers.arxiv_1611_02473.absorptionTime`, `Papers.arxiv_1611_02473.survEvent`: absorption
  stopping time $\tau_\partial$ and survival event $\{t < \tau_\partial\}$.
* `Papers.arxiv_1611_02473.initLaw`, `Papers.arxiv_1611_02473.condSurvLaw`,
  `Papers.arxiv_1611_02473.condStateDist`: initial-distribution law $\mathbb{P}_\mu$,
  conditioned path law $\mathbb{P}_\mu(\cdot \mid t < \tau_\partial)$, and conditioned state law
  $\mathbb{P}_\mu(X_t \in \cdot \mid t < \tau_\partial)$.
* `Papers.arxiv_1611_02473.IsQuasiStationaryDist`,
  `Papers.arxiv_1611_02473.UniformExpConvQSD`: quasi-stationary distribution and uniform
  exponential convergence in total variation.
* `Papers.arxiv_1611_02473.UniformExpConvQSD.isQuasiStationaryDist`,
  `Papers.arxiv_1611_02473.UniformExpConvQSD.eq_of_isQuasiStationaryDist`,
  `Papers.arxiv_1611_02473.IsQuasiStationaryDist.existsUnique_decayRate`: stationarity,
  uniqueness of $\alpha$, and existence of the unique exponential decay rate $\lambda_0 > 0$.

## Source correspondence

* `Q-proc-complement-v2.tex` (`arXiv:1611.02473v2`, Section 1):
  * lines 116–124: `AbsorbedMarkovProcess`, `absorptionTime`, `survEvent`.
  * lines 126–135 (Eq. (1.1)): `IsQuasiStationaryDist`.
  * lines 137–145 (Eq. (1.2)): `UniformExpConvQSD`,
    `UniformExpConvQSD.isQuasiStationaryDist`, `UniformExpConvQSD.eq_of_isQuasiStationaryDist`.
  * lines 162–165: `IsQuasiStationaryDist.existsUnique_decayRate`.
-/

@[expose] public section

namespace Papers.arxiv_1611_02473

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section ElementaryDefinitions

variable {E Ω : Type*}

/-- **Absorption time** $\tau_\partial := \inf\{t \ge 0 : X_t = \partial\}$ in $\mathbb{R}_{\ge
0}^\infty$, where `Sum.inr () : E ⊕ Unit` represents the absorbing cemetery $\partial \notin E$. -/
noncomputable def absorptionTime (X : ℝ≥0 → Ω → E ⊕ Unit) (ω : Ω) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ r : ℝ≥0, (r : ℝ≥0∞) = t ∧ X r ω = Sum.inr ()}

/-- Definitional unfolding of `absorptionTime`. -/
theorem absorptionTime_def (X : ℝ≥0 → Ω → E ⊕ Unit) (ω : Ω) :
    absorptionTime X ω = sInf {t : ℝ≥0∞ | ∃ r : ℝ≥0, (r : ℝ≥0∞) = t ∧ X r ω = Sum.inr ()} :=
  rfl

/-- **Survival event** $\{t < \tau_\partial\} = \{\omega \in \Omega : (t : \mathbb{R}_{\ge
0}^\infty) < \tau_\partial(\omega)\}$ at time $t \in \mathbb{R}_{\ge 0}$. -/
def survEvent (X : ℝ≥0 → Ω → E ⊕ Unit) (t : ℝ≥0) : Set Ω :=
  {ω : Ω | (t : ℝ≥0∞) < absorptionTime X ω}

/-- Definitional unfolding of `survEvent`. -/
theorem survEvent_def (X : ℝ≥0 → Ω → E ⊕ Unit) (t : ℝ≥0) :
    survEvent X t = {ω : Ω | (t : ℝ≥0∞) < absorptionTime X ω} :=
  rfl

/-- Membership in `survEvent X t`. -/
@[simp, grind =]
theorem mem_survEvent_iff {X : ℝ≥0 → Ω → E ⊕ Unit} {t : ℝ≥0} {ω : Ω} :
    ω ∈ survEvent X t ↔ (t : ℝ≥0∞) < absorptionTime X ω :=
  Iff.rfl

/-- `survEvent X t` is antitone in the time horizon $t \in \mathbb{R}_{\ge 0}$. -/
theorem survEvent_anti (X : ℝ≥0 → Ω → E ⊕ Unit) {s t : ℝ≥0} (hst : s ≤ t) :
    survEvent X t ⊆ survEvent X s :=
  fun _ hω ↦ lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) hω

/-- Extend a real-valued observable $f : E \to \mathbb{R}$ to $E \cup \{\partial\}$ by
setting $f(\partial) = 0$. -/
def sumExtend (f : E → ℝ) : E ⊕ Unit → ℝ
  | Sum.inl x => f x
  | Sum.inr () => 0

@[simp, grind =]
theorem sumExtend_inl (f : E → ℝ) (x : E) : sumExtend f (Sum.inl x) = f x := rfl

@[simp, grind =]
theorem sumExtend_inr (f : E → ℝ) : sumExtend f (Sum.inr ()) = 0 := rfl

end ElementaryDefinitions

section MeasurableDefinitions

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

private lemma measurableSet_cemetery : MeasurableSet ({Sum.inr ()} : Set (E ⊕ Unit)) :=
  measurableSet_sum_iff.mpr
    ⟨by convert MeasurableSet.empty; ext x; simp,
     by convert MeasurableSet.univ; ext u; cases u; simp⟩

private lemma measurableSet_inl_image {B : Set E} (hB : MeasurableSet B) :
    MeasurableSet (Sum.inl '' B : Set (E ⊕ Unit)) :=
  measurableSet_sum_iff.mpr
    ⟨by convert hB; ext x; simp,
     by convert MeasurableSet.empty; ext u; simp⟩

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq (by simp [Measure.real])

/-- Total variation control on differences of expectations of `[0, 1]`-valued measurable
functions. -/
theorem abs_integral_sub_le_tvDist_of_unit {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)| ≤ tvDist ν μ := by
  have hint : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ], Integrable f ρ := fun ρ _ ↦
    Integrable.mono' (integrable_const (1 : ℝ)) hf.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
  have hstep : ∀ n : ℕ, 0 < n →
      |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)| ≤ tvDist ν μ + 2 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let ind : ℕ → α → ℝ := fun k x ↦ if (k : ℝ) / (n : ℝ) ≤ f x then 1 else 0
    have hind_meas : ∀ k : ℕ, Measurable (ind k) := fun k ↦
      Measurable.ite (hf measurableSet_Ici) measurable_const measurable_const
    have hind_int : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ] (k : ℕ),
        Integrable (ind k) ρ := fun ρ _ k ↦
      Integrable.mono' (integrable_const (1 : ℝ)) (hind_meas k).aestronglyMeasurable
        (.of_forall fun x ↦ by
          dsimp only [ind]; split_ifs <;> simp)
    have hind_val : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ] (k : ℕ),
        ∫ x, ind k x ∂ρ = ρ.real {x | (k : ℝ) / (n : ℝ) ≤ f x} := by
      intro ρ _ k
      change ∫ x, ind k x ∂ρ = ρ.real (f ⁻¹' Set.Ici ((k : ℝ) / (n : ℝ)))
      have h_eq : ind k = (f ⁻¹' Set.Ici ((k : ℝ) / (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; simp [ind, Set.indicator]
      rw [h_eq, integral_indicator (hf measurableSet_Ici), integral_const]
      simp
    let approx : α → ℝ := fun x ↦ (∑ k ∈ Finset.Icc 1 n, ind k x) / (n : ℝ)
    have happrox_bound : ∀ x : α, |f x - approx x| ≤ 1 / (n : ℝ) := by
      intro x
      set m : ℕ := Nat.floor (f x * (n : ℝ))
      have hm_le_n : m ≤ n := Nat.floor_le_of_le (by nlinarith [hf1 x])
      have hsum_eq : (∑ k ∈ Finset.Icc 1 n, ind k x) = (m : ℝ) := by
        have hiff : ∀ k ∈ Finset.Icc 1 n,
            ((k : ℝ) / (n : ℝ) ≤ f x) ↔ k ∈ Finset.Icc 1 m := by
          intro k hk
          rw [Finset.mem_Icc] at hk ⊢
          rw [div_le_iff₀ hn_pos, ← Nat.le_floor_iff (mul_nonneg (hf0 x) hn_pos.le)]
          exact ⟨fun h ↦ ⟨hk.1, h⟩, fun h ↦ h.2⟩
        calc (∑ k ∈ Finset.Icc 1 n, ind k x)
            = ∑ k ∈ Finset.Icc 1 n, if k ∈ Finset.Icc 1 m then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                dsimp only [ind]
                by_cases h : (k : ℝ) / (n : ℝ) ≤ f x
                · simp [h, (hiff k hk).mp h]
                · simp [h, mt (hiff k hk).mpr h]
          _ = ((Finset.Icc 1 n).filter (fun k ↦ k ∈ Finset.Icc 1 m)).card := by
                rw [Finset.sum_boole]
          _ = (Finset.Icc 1 m).card := by
                have hcard : ({k ∈ Finset.Icc 1 n | k ∈ Finset.Icc 1 m}).card =
                    (Finset.Icc 1 m).card :=
                  congrArg Finset.card (Finset.ext fun k ↦ by
                    simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
                exact_mod_cast hcard
          _ = (m : ℝ) := by simp [Nat.card_Icc]
      have hm1 : (m : ℝ) ≤ f x * (n : ℝ) := Nat.floor_le (mul_nonneg (hf0 x) hn_pos.le)
      have hm2 : f x * (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have happrox_eq : approx x = (m : ℝ) / (n : ℝ) := by simp [approx, hsum_eq]
      rw [happrox_eq, abs_le]
      constructor
      · rw [le_sub_iff_add_le, neg_add_eq_sub, ← sub_div, div_le_iff₀ hn_pos]
        linarith
      · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
        linarith
    have hsum_int_eval : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ] (s : Finset ℕ),
        Integrable (fun x ↦ ∑ k ∈ s, ind k x) ρ ∧
          ∫ x, (∑ k ∈ s, ind k x) ∂ρ = ∑ k ∈ s, ρ.real {x | (k : ℝ) / (n : ℝ) ≤ f x} := by
      intro ρ _ s
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨by simp, by simp⟩
      | @insert a s ha ih =>
        have h_eq : (fun x ↦ ∑ k ∈ insert a s, ind k x) =
            fun x ↦ ind a x + ∑ k ∈ s, ind k x := by
          ext x; exact Finset.sum_insert ha
        refine ⟨?_, ?_⟩
        · rw [h_eq]; exact (hind_int ρ a).add ih.1
        · rw [h_eq, integral_add (hind_int ρ a) ih.1, hind_val ρ a, ih.2,
            Finset.sum_insert ha]
    have happrox_int : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ],
        |(∫ x, f x ∂ρ) - (∫ x, approx x ∂ρ)| ≤ 1 / (n : ℝ) := by
      intro ρ _
      have ha_int : Integrable approx ρ := (hsum_int_eval ρ (Finset.Icc 1 n)).1.div_const _
      rw [← integral_sub (hint ρ) ha_int]
      calc |∫ x, (f x - approx x) ∂ρ|
          ≤ ∫ x, |f x - approx x| ∂ρ := abs_integral_le_integral_abs
        _ ≤ ∫ _, (1 / (n : ℝ)) ∂ρ :=
            integral_mono (hint ρ |>.sub ha_int).abs (integrable_const _) happrox_bound
        _ = 1 / (n : ℝ) := by simp
    have happrox_diff : |(∫ x, approx x ∂ν) - (∫ x, approx x ∂μ)| ≤ tvDist ν μ := by
      have ha_eval : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ],
          ∫ x, approx x ∂ρ =
            (∑ k ∈ Finset.Icc 1 n, ρ.real {x | (k : ℝ) / (n : ℝ) ≤ f x}) / (n : ℝ) := by
        intro ρ _
        simp only [approx, integral_div, (hsum_int_eval ρ (Finset.Icc 1 n)).2]
      rw [ha_eval ν, ha_eval μ, ← sub_div, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos,
        ← Finset.sum_sub_distrib]
      calc |∑ k ∈ Finset.Icc 1 n,
              (ν.real {x | (k : ℝ) / (n : ℝ) ≤ f x} - μ.real {x | (k : ℝ) / (n : ℝ) ≤ f x})|
          ≤ ∑ k ∈ Finset.Icc 1 n,
              |ν.real {x | (k : ℝ) / (n : ℝ) ≤ f x} - μ.real {x | (k : ℝ) / (n : ℝ) ≤ f x}| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Icc 1 n, tvDist ν μ :=
            Finset.sum_le_sum fun k _ ↦ abs_measureReal_sub_le_tvDist (hf measurableSet_Ici)
        _ = tvDist ν μ * (n : ℝ) := by simp [Nat.card_Icc, mul_comm]
    have h1 := happrox_int ν
    have h2 := happrox_int μ
    have htri : |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)| ≤
        |(∫ x, f x ∂ν) - (∫ x, approx x ∂ν)| +
        |(∫ x, approx x ∂ν) - (∫ x, approx x ∂μ)| +
        |(∫ x, f x ∂μ) - (∫ x, approx x ∂μ)| := by
      calc |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)|
          ≤ |(∫ x, f x ∂ν) - (∫ x, approx x ∂ν)| +
              |(∫ x, approx x ∂ν) - (∫ x, f x ∂μ)| := abs_sub_le _ _ _
        _ ≤ |(∫ x, f x ∂ν) - (∫ x, approx x ∂ν)| +
              (|(∫ x, approx x ∂ν) - (∫ x, approx x ∂μ)| +
               |(∫ x, approx x ∂μ) - (∫ x, f x ∂μ)|) :=
              add_le_add_right (abs_sub_le _ _ _) _
        _ = |(∫ x, f x ∂ν) - (∫ x, approx x ∂ν)| +
              |(∫ x, approx x ∂ν) - (∫ x, approx x ∂μ)| +
              |(∫ x, f x ∂μ) - (∫ x, approx x ∂μ)| := by
              rw [abs_sub_comm (∫ x, approx x ∂μ)]
              ring
    have h2n_eq : 1 / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) := by ring
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0; interval_cases n
    have : 2 / ε < 0 := by simpa using hn
    linarith [div_pos zero_lt_two hε]
  have h2n : 2 / (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have hlt : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    linarith
  linarith [hstep n hn_pos]

/-- Total variation control on differences of expectations of bounded measurable functions. -/
theorem abs_integral_sub_le_tvDist {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x, |f x| ≤ M) :
    |(∫ x, f x ∂ν) - (∫ x, f x ∂μ)| ≤ 2 * M * tvDist ν μ := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hf0 : f = 0 := funext fun x ↦ abs_nonpos_iff.mp (hbdd x)
    simp [hf0]
  · let g : α → ℝ := fun x ↦ (f x + M) / (2 * M)
    have hg_meas : Measurable g := (hf.add measurable_const).div_const _
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦
      div_nonneg (by linarith [(abs_le.mp (hbdd x)).1]) (by positivity)
    have hg1 : ∀ x, g x ≤ 1 := fun x ↦ by
      rw [div_le_one (by positivity)]
      linarith [(abs_le.mp (hbdd x)).2]
    have h_unit := abs_integral_sub_le_tvDist_of_unit ν μ hg_meas hg0 hg1
    have h_eval : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ],
        ∫ x, g x ∂ρ = ((∫ x, f x ∂ρ) + M) / (2 * M) := by
      intro ρ _
      have hint_f : Integrable f ρ :=
        Integrable.mono' (integrable_const M) hf.aestronglyMeasurable
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbdd x)
      simp only [g, integral_div, integral_add hint_f (integrable_const M), integral_const,
        probReal_univ, one_smul]
    rw [h_eval ν, h_eval μ, ← sub_div, add_sub_add_right_eq_sub, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * M), div_le_iff₀ (by positivity)] at h_unit
    linarith

/-- `sumExtend f` is measurable whenever $f : E \to \mathbb{R}$ is measurable. -/
theorem measurable_sumExtend {f : E → ℝ} (hf : Measurable f) :
    Measurable (sumExtend f) :=
  Measurable.sumElim hf measurable_const

end MeasurableDefinitions

/-- **Time-homogeneous Markov process with absorbing cemetery**: $(\Omega, \mathcal{F},
(\mathcal{F}_t)_{t \ge 0}, (X_t)_{t \ge 0}, (\mathbb{P}_y)_{y \in E \cup \{\partial\}})$ on
state space `E ⊕ Unit` (`Sum.inl x` for $x \in E$, `Sum.inr ()` for $\partial \notin E$). -/
structure AbsorbedMarkovProcess (E Ω : Type*) [MeasurableSpace E] [MeasurableSpace Ω] where
  /-- Filtration $(\mathcal{F}_t)_{t \ge 0}$ on $(\Omega, \mathcal{F})$. -/
  filt : Filtration ℝ≥0 ‹MeasurableSpace Ω›
  /-- State process $(X_t)_{t \ge 0}$ valued in $E \cup \{\partial\} \simeq E \oplus
  \mathrm{Unit}$. -/
  X : ℝ≥0 → Ω → E ⊕ Unit
  /-- Family of initial-state path probability laws $(\mathbb{P}_y)_{y \in E \cup \{\partial\}}$. -/
  P : Kernel (E ⊕ Unit) Ω
  /-- Each $\mathbb{P}_y$ is a probability measure. -/
  isMarkovKernel_P : IsMarkovKernel P
  /-- Adaptedness: $X_t$ is $\mathcal{F}_t$-measurable for every $t \ge 0$. -/
  adapted_X : ∀ t : ℝ≥0, Measurable[filt t] (X t)
  /-- Joint measurability of $(t, \omega) \mapsto X_t(\omega)$ on $\mathbb{R}_{\ge 0} \times
  \Omega$. -/
  measurable_uncurry_X : Measurable (Function.uncurry X)
  /-- Absorption of $\partial$: once $X_s(\omega) = \partial$, $X_t(\omega) = \partial$ for all
  $t \ge s$. -/
  absorbing_of_le : ∀ (ω : Ω) {s t : ℝ≥0}, s ≤ t → X s ω = Sum.inr () → X t ω = Sum.inr ()
  /-- Right-continuity of cemetery entry: if $X_s(\omega) = \partial$ for all $s > t$, then
  $X_t(\omega) = \partial$. -/
  absorbing_of_forall_gt : ∀ (ω : Ω) (t : ℝ≥0),
    (∀ s : ℝ≥0, t < s → X s ω = Sum.inr ()) → X t ω = Sum.inr ()
  /-- Initial state: under $\mathbb{P}_x$, $X_0 = x$ almost surely for every $x \in E$. -/
  prob_start : ∀ x : E, ∀ᵐ ω ∂(P (Sum.inl x)), X 0 ω = Sum.inl x
  /-- Cemetery invariance: under $\mathbb{P}_\partial$, $X_t = \partial$ with probability $1$ for
  all $t \ge 0$. -/
  prob_cemetery : ∀ t : ℝ≥0, P (Sum.inr ()) {ω : Ω | X t ω = Sum.inr ()} = 1
  /-- Positive survival probability at all finite times $t \ge 0$ from every $x \in E$. -/
  prob_surv_pos : ∀ (x : E) (t : ℝ≥0), 0 < P (Sum.inl x) (survEvent X t)
  /-- Almost-sure finite extinction: $\mathbb{P}_x(t < \tau_\partial) \to 0$ as $t \to \infty$ for
  every $x \in E$. -/
  tendsto_prob_surv_zero : ∀ x : E,
    Tendsto (fun t : ℝ≥0 ↦ (P (Sum.inl x)).real (survEvent X t)) atTop (𝓝 0)
  /-- Time-homogeneous Markov shift identity: for every $y \in E \cup \{\partial\}$, $t \ge 0$,
  event $\Gamma \in \mathcal{F}_t$, and bounded measurable path functional
  $F : (\mathbb{R}_{\ge 0} \to E \oplus \mathrm{Unit}) \to \mathbb{R}$,
  $\int_\Gamma F(X_{t + \cdot})\,d\mathbb{P}_y = \int_\Gamma \mathbb{E}_{X_t}[F(X_\cdot)]\,
  d\mathbb{P}_y$. -/
  markov_shift : ∀ (y : E ⊕ Unit) (t : ℝ≥0) {Γ : Set Ω} (_ : MeasurableSet[filt t] Γ)
    {F : (ℝ≥0 → E ⊕ Unit) → ℝ} (_ : Measurable F) {M : ℝ} (_ : ∀ ξ, |F ξ| ≤ M),
    ∫ ω in Γ, F (fun u ↦ X (t + u) ω) ∂(P y) =
      ∫ ω in Γ, (∫ ω', F (fun u ↦ X u ω') ∂(P (X t ω))) ∂(P y)

attribute [instance] AbsorbedMarkovProcess.isMarkovKernel_P

section MeasurableDefinitions

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

namespace AbsorbedMarkovProcess

variable (proc : AbsorbedMarkovProcess E Ω)

/-- Ambient measurability of $X_t$ for every $t \ge 0$. -/
theorem measurable_X (t : ℝ≥0) : Measurable (proc.X t) :=
  (proc.adapted_X t).mono (proc.filt.le t) le_rfl

/-- Under cemetery absorption and right-continuity, $t < \tau_\partial(\omega)$ holds if and only
if $X_t(\omega) \neq \partial$. -/
theorem mem_survEvent_iff_ne_cemetery (t : ℝ≥0) (ω : Ω) :
    ω ∈ survEvent proc.X t ↔ proc.X t ω ≠ Sum.inr () := by
  rw [mem_survEvent_iff, absorptionTime_def]
  constructor
  · intro hlt hnone
    have hmem : (t : ℝ≥0∞) ∈ {s : ℝ≥0∞ | ∃ r : ℝ≥0, (r : ℝ≥0∞) = s ∧ proc.X r ω = Sum.inr ()} :=
      ⟨t, rfl, hnone⟩
    exact not_le_of_gt hlt (sInf_le hmem)
  · intro hne
    by_contra hle
    push Not at hle
    have hgt : ∀ r : ℝ≥0, t < r → proc.X r ω = Sum.inr () := by
      intro r htr
      by_contra hrne
      have hlb : (r : ℝ≥0∞) ≤
          sInf {s : ℝ≥0∞ | ∃ u : ℝ≥0, (u : ℝ≥0∞) = s ∧ proc.X u ω = Sum.inr ()} := by
        refine le_sInf ?_
        rintro s ⟨u, rfl, hu⟩
        by_contra hlt'
        push Not at hlt'
        exact hrne (proc.absorbing_of_le ω (ENNReal.coe_lt_coe.mp hlt').le hu)
      have hlt_r : (t : ℝ≥0∞) < (r : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr htr
      exact not_lt_of_ge (le_trans hlb hle) hlt_r
    exact hne (proc.absorbing_of_forall_gt ω t hgt)

/-- The survival event $\{t < \tau_\partial\}$ equals $\{X_t \neq \partial\}$. -/
theorem survEvent_eq_ne_cemetery (t : ℝ≥0) :
    survEvent proc.X t = {ω : Ω | proc.X t ω ≠ Sum.inr ()} :=
  Set.ext (proc.mem_survEvent_iff_ne_cemetery t)

/-- `survEvent proc.X t` is measurable in $\mathcal{F}_t$. -/
theorem measurableSet_filt_survEvent (t : ℝ≥0) :
    MeasurableSet[proc.filt t] (survEvent proc.X t) := by
  rw [proc.survEvent_eq_ne_cemetery t]
  exact (proc.adapted_X t) measurableSet_cemetery.compl

/-- `survEvent proc.X t` is measurable in the ambient $\sigma$-algebra. -/
theorem measurableSet_survEvent (t : ℝ≥0) :
    MeasurableSet (survEvent proc.X t) :=
  proc.filt.le t _ (proc.measurableSet_filt_survEvent t)

/-- Under $\mathbb{P}_\partial$, the survival probability at every time $t \ge 0$ is zero. -/
@[simp]
theorem prob_cemetery_survEvent (t : ℝ≥0) :
    proc.P (Sum.inr ()) (survEvent proc.X t) = 0 := by
  have hmeas_eq : MeasurableSet {ω : Ω | proc.X t ω = Sum.inr ()} :=
    (proc.measurable_X t) measurableSet_cemetery
  rw [proc.survEvent_eq_ne_cemetery t,
    show {ω : Ω | proc.X t ω ≠ Sum.inr ()} = {ω : Ω | proc.X t ω = Sum.inr ()}ᶜ from rfl,
    prob_compl_eq_one_sub hmeas_eq, proc.prob_cemetery t, tsub_self]

/-- Real-valued survival probability under $\mathbb{P}_\partial$ is zero. -/
@[simp]
theorem probReal_cemetery_survEvent (t : ℝ≥0) :
    (proc.P (Sum.inr ())).real (survEvent proc.X t) = 0 := by
  simp [Measure.real]

/-- Real-valued survival probability from $x \in E$ is strictly positive for every $t \ge 0$. -/
theorem probReal_survEvent_pos (x : E) (t : ℝ≥0) :
    0 < (proc.P (Sum.inl x)).real (survEvent proc.X t) :=
  ENNReal.toReal_pos (proc.prob_surv_pos x t).ne' (measure_ne_top _ _)

/-- Real-valued survival probability from $x \in E$ is at most $1$. -/
theorem probReal_survEvent_le_one (x : E) (t : ℝ≥0) :
    (proc.P (Sum.inl x)).real (survEvent proc.X t) ≤ 1 :=
  measureReal_le_one_of_prob _ _

/-- Real-valued survival probability from $x \in E$ is antitone in time $t \in \mathbb{R}_{\ge
0}$. -/
theorem probReal_survEvent_anti (x : E) {s t : ℝ≥0} (hst : s ≤ t) :
    (proc.P (Sum.inl x)).real (survEvent proc.X t) ≤
      (proc.P (Sum.inl x)).real (survEvent proc.X s) :=
  measureReal_mono (survEvent_anti proc.X hst)

/-- **Law $\mathbb{P}_\mu$ under an initial measure $\mu$ on $E$**:
$\mathbb{P}_\mu = \int_E \mathbb{P}_{\mathrm{inl}\,x}\,\mu(dx)$. -/
noncomputable def initLaw (μ : Measure E) : Measure Ω :=
  proc.P ∘ₘ (μ.map Sum.inl)

/-- Definitional unfolding of `initLaw`. -/
theorem initLaw_def (μ : Measure E) :
    proc.initLaw μ = proc.P ∘ₘ (μ.map Sum.inl) :=
  rfl

/-- For a Dirac initial distribution $\delta_x$, $\mathbb{P}_{\delta_x} = \mathbb{P}_x$. -/
@[simp]
theorem initLaw_dirac (x : E) :
    proc.initLaw (Measure.dirac x) = proc.P (Sum.inl x) := by
  refine Measure.ext fun S hS ↦ ?_
  change ((Measure.dirac x).map Sum.inl).bind proc.P S = proc.P (Sum.inl x) S
  rw [Measure.bind_apply hS proc.P.aemeasurable,
    lintegral_map (proc.P.measurable_coe hS) measurable_inl]
  exact lintegral_dirac' x ((proc.P.measurable_coe hS).comp measurable_inl)

/-- If $\mu$ is a probability measure on $E$, then $\mathbb{P}_\mu$ is a probability measure on
$\Omega$. -/
instance isProbabilityMeasure_initLaw (μ : Measure E) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (proc.initLaw μ) := by
  rw [initLaw_def]
  have : IsProbabilityMeasure (μ.map Sum.inl) :=
    ⟨by rw [Measure.map_apply measurable_inl (MeasurableSet.univ : MeasurableSet (Set.univ :
      Set (E ⊕ Unit))), Set.preimage_univ, measure_univ]⟩
  infer_instance

/-- **Conditioned path law** $\mathbb{P}_{\mathrm{init}}(\cdot \mid t < \tau_\partial)$ on
$\Omega$. -/
noncomputable def condSurvLaw (P_init : Measure Ω) (t : ℝ≥0) : Measure Ω :=
  P_init[|survEvent proc.X t]

/-- Definitional unfolding of `condSurvLaw`. -/
theorem condSurvLaw_def (P_init : Measure Ω) (t : ℝ≥0) :
    proc.condSurvLaw P_init t = P_init[|survEvent proc.X t] :=
  rfl

/-- **Conditioned state distribution** $\mathbb{P}_{\mathrm{init}}(X_t \in \cdot \mid t <
\tau_\partial)$ on $E$. -/
noncomputable def condStateDist (P_init : Measure Ω) (t : ℝ≥0) : Measure E :=
  ((proc.condSurvLaw P_init t).map (proc.X t)).comap Sum.inl

/-- Definitional unfolding of `condStateDist`. -/
theorem condStateDist_def (P_init : Measure Ω) (t : ℝ≥0) :
    proc.condStateDist P_init t = ((proc.condSurvLaw P_init t).map (proc.X t)).comap Sum.inl :=
  rfl

/-- Evaluation of `condStateDist` on a measurable subset $A \subseteq E$. -/
theorem condStateDist_apply (P_init : Measure Ω) (t : ℝ≥0) {A : Set E} (hA : MeasurableSet A) :
    proc.condStateDist P_init t A =
      (proc.condSurvLaw P_init t) {ω : Ω | proc.X t ω ∈ Sum.inl '' A} := by
  rw [condStateDist_def, Measure.comap_apply Sum.inl Sum.inl_injective
    (fun _ hs ↦ measurableSet_inl_image hs) _ hA,
    Measure.map_apply (proc.measurable_X t) (measurableSet_inl_image hA)]
  rfl

/-- On $\{t < \tau_\partial\}$, $X_t \in \mathrm{inl}'' A$ is contained in $\{t < \tau_\partial\}$,
so `condStateDist` simplifies to the ratio of joint survival-and-hit probability to survival
probability. -/
theorem condStateDist_apply_eq (P_init : Measure Ω) (t : ℝ≥0) {A : Set E} (hA : MeasurableSet A) :
    proc.condStateDist P_init t A =
      (P_init (survEvent proc.X t))⁻¹ * P_init {ω : Ω | proc.X t ω ∈ Sum.inl '' A} := by
  rw [proc.condStateDist_apply P_init t hA, condSurvLaw_def,
    ProbabilityTheory.cond_apply (proc.measurableSet_survEvent t)]
  congr 2
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq, proc.mem_survEvent_iff_ne_cemetery t ω,
    and_iff_right_iff_imp]
  rintro ⟨y, _, hy⟩
  simp [← hy]

/-- Real-valued version of `condStateDist_apply_eq`. -/
theorem condStateDist_real_apply_eq (P_init : Measure Ω) (t : ℝ≥0)
    {A : Set E} (hA : MeasurableSet A) :
    (proc.condStateDist P_init t).real A =
      (P_init.real (survEvent proc.X t))⁻¹ * P_init.real {ω : Ω | proc.X t ω ∈ Sum.inl '' A} := by
  simp only [Measure.real, proc.condStateDist_apply_eq P_init t hA, ENNReal.toReal_mul,
    ENNReal.toReal_inv]

/-- When $P_{\mathrm{init}}(t < \tau_\partial) > 0$ and $P_{\mathrm{init}}$ is a probability
measure, `condSurvLaw` is a probability measure on $\Omega$. -/
theorem isProbabilityMeasure_condSurvLaw {P_init : Measure Ω} [IsProbabilityMeasure P_init]
    {t : ℝ≥0} (hpos : 0 < P_init (survEvent proc.X t)) :
    IsProbabilityMeasure (proc.condSurvLaw P_init t) :=
  cond_isProbabilityMeasure hpos.ne'

/-- When $P_{\mathrm{init}}(t < \tau_\partial) > 0$ and $P_{\mathrm{init}}$ is a probability
measure, `condStateDist` is a probability measure on $E$. -/
theorem isProbabilityMeasure_condStateDist {P_init : Measure Ω} [IsProbabilityMeasure P_init]
    {t : ℝ≥0} (hpos : 0 < P_init (survEvent proc.X t)) :
    IsProbabilityMeasure (proc.condStateDist P_init t) := by
  refine ⟨?_⟩
  rw [proc.condStateDist_apply_eq P_init t MeasurableSet.univ]
  have huniv : {ω : Ω | proc.X t ω ∈ Sum.inl '' Set.univ} = survEvent proc.X t := by
    ext ω
    rw [mem_ofPred_eq, proc.mem_survEvent_iff_ne_cemetery t ω, Set.image_univ, Set.mem_range]
    cases proc.X t ω with
    | inl x => simp
    | inr u => cases u; simp
  rw [huniv]
  exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)

/-- For any probability measure $\mu$ on $E$, $\mathbb{P}_\mu(t < \tau_\partial) > 0$ at every
time $t \ge 0$. -/
theorem initLaw_survEvent_pos (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ≥0) :
    0 < proc.initLaw μ (survEvent proc.X t) := by
  change 0 < ((μ.map Sum.inl).bind proc.P) (survEvent proc.X t)
  rw [Measure.bind_apply (proc.measurableSet_survEvent t) proc.P.aemeasurable]
  by_contra hle
  push Not at hle
  have hzero : ∫⁻ y, proc.P y (survEvent proc.X t) ∂(μ.map Sum.inl) = 0 := le_antisymm hle zero_le
  have hae : ∀ᵐ y ∂(μ.map Sum.inl), proc.P y (survEvent proc.X t) = 0 :=
    (lintegral_eq_zero_iff (proc.P.measurable_coe (proc.measurableSet_survEvent t))).mp hzero
  have hmeas0 : MeasurableSet {y : E ⊕ Unit | proc.P y (survEvent proc.X t) ≠ 0} :=
    ((proc.P.measurable_coe (proc.measurableSet_survEvent t)) (measurableSet_singleton 0)).compl
  rw [ae_iff, Measure.map_apply measurable_inl hmeas0] at hae
  have hemp : Sum.inl ⁻¹' {y : E ⊕ Unit | proc.P y (survEvent proc.X t) ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ (proc.prob_surv_pos z t).ne'
  rw [hemp, measure_univ] at hae
  exact one_ne_zero hae

/-- Real-valued survival probability under $\mathbb{P}_\mu$ is strictly positive. -/
theorem initLaw_real_survEvent_pos (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ≥0) :
    0 < (proc.initLaw μ).real (survEvent proc.X t) :=
  ENNReal.toReal_pos (proc.initLaw_survEvent_pos μ t).ne' (measure_ne_top _ _)

/-- **Quasi-stationary distribution** (Eq. (1.1), line 126): a probability measure
$\alpha$ on $E$ such that $\mathbb{P}_\alpha(X_t \in \cdot \mid t < \tau_\partial) = \alpha$ for
all $t \ge 0$. -/
def IsQuasiStationaryDist (α : Measure E) : Prop :=
  IsProbabilityMeasure α ∧ ∀ t : ℝ≥0, proc.condStateDist (proc.initLaw α) t = α

/-- **Uniform exponential convergence to a quasi-stationary distribution** (Eq. (1.2),
line 140): there exist a probability measure $\alpha$ on $E$ and constants $C, \gamma > 0$ such
that $\mathrm{tvDist}(\mathbb{P}_\mu(X_t \in \cdot \mid t < \tau_\partial), \alpha) \le
C e^{-\gamma t}$ for all probability measures $\mu$ on $E$ and all $t \ge 0$. -/
def UniformExpConvQSD (α : Measure E) (C γ : ℝ) : Prop :=
  IsProbabilityMeasure α ∧ 0 < C ∧ 0 < γ ∧
    ∀ (μ : Measure E), IsProbabilityMeasure μ → ∀ t : ℝ≥0,
      tvDist (proc.condStateDist (proc.initLaw μ) t) α ≤ C * Real.exp (-γ * (t : ℝ))

/-- Markov survival-conditioning identity: for any $x \in E$ and $s, t \ge 0$,
$\mathbb{P}_x(t + s < \tau_\partial) = \mathbb{E}_x[\mathbf{1}_{\{t < \tau_\partial\}}
\mathbb{P}_{X_t}(s < \tau_\partial)]$. -/
theorem probReal_survEvent_add (x : E) (t s : ℝ≥0) :
    (proc.P (Sum.inl x)).real (survEvent proc.X (t + s)) =
      ∫ ω in survEvent proc.X t,
        (proc.P (proc.X t ω)).real (survEvent proc.X s) ∂(proc.P (Sum.inl x)) := by
  have hF_meas : Measurable fun ξ : ℝ≥0 → E ⊕ Unit ↦
      Set.indicator {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ)) ξ :=
    measurable_const.indicator (show MeasurableSet
      ((fun ξ' : ℝ≥0 → E ⊕ Unit ↦ ξ' s) ⁻¹' {Sum.inr ()}ᶜ) from
      (measurable_pi_apply s) measurableSet_cemetery.compl)
  have hF_bdd : ∀ ξ : ℝ≥0 → E ⊕ Unit,
      |Set.indicator {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ)) ξ| ≤ 1 := by
    intro ξ
    by_cases hξ : ξ s ≠ Sum.inr ()
    · have hm : ξ ∈ {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ≠ Sum.inr ()} := hξ
      rw [indicator_of_mem hm]; norm_num
    · have hnm : ξ ∉ {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ≠ Sum.inr ()} := hξ
      rw [indicator_of_notMem hnm]; norm_num
  have hshift := proc.markov_shift (Sum.inl x) t
    (proc.measurableSet_filt_survEvent t) hF_meas hF_bdd
  have hinner : ∀ ω : Ω,
      (∫ ω', Set.indicator {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ))
        (fun u ↦ proc.X u ω') ∂(proc.P (proc.X t ω))) =
      (proc.P (proc.X t ω)).real (survEvent proc.X s) := by
    intro ω
    have hset : {ω' : Ω | proc.X s ω' ≠ Sum.inr ()} = survEvent proc.X s :=
      (proc.survEvent_eq_ne_cemetery s).symm
    change (∫ ω', Set.indicator {ω' : Ω | proc.X s ω' ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ)) ω'
      ∂(proc.P (proc.X t ω))) = _
    rw [hset]
    simp only [integral_indicator_const _ (proc.measurableSet_survEvent s), smul_eq_mul, mul_one]
  simp_rw [hinner] at hshift
  have hlhs : (∫ ω in survEvent proc.X t,
      Set.indicator {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ))
        (fun u ↦ proc.X (t + u) ω) ∂(proc.P (Sum.inl x))) =
      (proc.P (Sum.inl x)).real (survEvent proc.X (t + s)) := by
    have hset : {ω : Ω | proc.X (t + s) ω ≠ Sum.inr ()} = survEvent proc.X (t + s) :=
      (proc.survEvent_eq_ne_cemetery (t + s)).symm
    change (∫ ω in survEvent proc.X t,
      Set.indicator {ω : Ω | proc.X (t + s) ω ≠ Sum.inr ()} (fun _ ↦ (1 : ℝ)) ω
      ∂(proc.P (Sum.inl x))) = _
    rw [hset, integral_indicator (proc.measurableSet_survEvent (t + s)),
      Measure.restrict_restrict (proc.measurableSet_survEvent (t + s)),
      inter_eq_left.mpr (survEvent_anti proc.X le_self_add)]
    simp
  exact hlhs.symm.trans hshift

/-- Integral against `condStateDist` equals conditioned expectation of `sumExtend g (X t)`. -/
theorem integral_condStateDist {P_init : Measure Ω} [IsProbabilityMeasure P_init]
    {t : ℝ≥0} (hpos : 0 < P_init (survEvent proc.X t)) {g : E → ℝ} (hg : Measurable g)
    {M : ℝ} (hbdd : ∀ y, |g y| ≤ M) :
    ∫ y, g y ∂(proc.condStateDist P_init t) =
      ∫ ω, sumExtend g (proc.X t ω) ∂(proc.condSurvLaw P_init t) := by
  have : IsProbabilityMeasure (proc.condSurvLaw P_init t) :=
    proc.isProbabilityMeasure_condSurvLaw hpos
  have hmeas_Xt : Measurable (proc.X t) := proc.measurable_X t
  have hmap_eq : Measure.map Sum.inl (proc.condStateDist P_init t) =
      (proc.condSurvLaw P_init t).map (proc.X t) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply measurable_inl hS,
      proc.condStateDist_apply P_init t (measurable_inl hS),
      Measure.map_apply hmeas_Xt hS]
    have hnull : (proc.condSurvLaw P_init t) {ω : Ω | proc.X t ω = Sum.inr ()} = 0 := by
      rw [condSurvLaw_def, ProbabilityTheory.cond_apply (proc.measurableSet_survEvent t)]
      have hemp : survEvent proc.X t ∩ {ω : Ω | proc.X t ω = Sum.inr ()} = ∅ := by
        ext ω
        simp [proc.mem_survEvent_iff_ne_cemetery t ω]
      rw [hemp, measure_empty, mul_zero]
    have heq : {ω : Ω | proc.X t ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)} ∪
        ({ω : Ω | proc.X t ω ∈ S} ∩ {ω : Ω | proc.X t ω = Sum.inr ()}) =
        {ω : Ω | proc.X t ω ∈ S} := by
      ext ω
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_image, mem_preimage]
      constructor
      · rintro (⟨x, hxS, hxeq⟩ | ⟨hSω, _⟩)
        · rwa [← hxeq]
        · exact hSω
      · intro hSω
        cases hval : proc.X t ω with
        | inl x =>
          left
          refine ⟨x, ?_, rfl⟩
          rwa [hval] at hSω
        | inr u =>
          cases u
          right
          exact ⟨by rwa [hval] at hSω, rfl⟩
    calc (proc.condSurvLaw P_init t) {ω : Ω | proc.X t ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)}
        = (proc.condSurvLaw P_init t) {ω : Ω | proc.X t ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)} +
            (proc.condSurvLaw P_init t)
              ({ω : Ω | proc.X t ω ∈ S} ∩ {ω : Ω | proc.X t ω = Sum.inr ()}) := by
            have h0 : (proc.condSurvLaw P_init t)
                ({ω : Ω | proc.X t ω ∈ S} ∩ {ω : Ω | proc.X t ω = Sum.inr ()}) = 0 :=
              measure_mono_null inter_subset_right hnull
            rw [h0, add_zero]
      _ = (proc.condSurvLaw P_init t) ({ω : Ω | proc.X t ω ∈ Sum.inl '' (Sum.inl ⁻¹' S)} ∪
            ({ω : Ω | proc.X t ω ∈ S} ∩ {ω : Ω | proc.X t ω = Sum.inr ()})) := by
            refine (measure_union ?_ (hmeas_Xt hS |>.inter (hmeas_Xt measurableSet_cemetery))).symm
            rw [Set.disjoint_left]
            rintro ω ⟨x, _, hxeq⟩ ⟨_, hnone⟩
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at hnone
            rw [hnone] at hxeq
            cases hxeq
      _ = (proc.condSurvLaw P_init t) {ω : Ω | proc.X t ω ∈ S} := by rw [heq]
  have hint_inl : Integrable (sumExtend g) ((proc.condSurvLaw P_init t).map (proc.X t)) := by
    refine Integrable.mono' (integrable_const (max M 0))
      (measurable_sumExtend hg).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    cases y with
    | inr u => cases u; simp
    | inl x => simpa using (hbdd x).trans (le_max_left M 0)
  rw [← hmap_eq] at hint_inl
  calc ∫ y, g y ∂(proc.condStateDist P_init t)
      = ∫ z, sumExtend g z ∂(Measure.map Sum.inl (proc.condStateDist P_init t)) := by
          rw [integral_map measurable_inl.aemeasurable hint_inl.aestronglyMeasurable]
          rfl
    _ = ∫ z, sumExtend g z ∂((proc.condSurvLaw P_init t).map (proc.X t)) := by
          rw [hmap_eq]
    _ = ∫ ω, sumExtend g (proc.X t ω) ∂(proc.condSurvLaw P_init t) := by
          rw [integral_map hmeas_Xt.aemeasurable (measurable_sumExtend hg).aestronglyMeasurable]

/-- Real mass of any measurable event $S \subseteq \Omega$ under `initLaw μ` is the $\mu$-integral
of $x \mapsto (\mathbb{P}_x).\mathrm{real}(S)$. -/
theorem initLaw_real_apply (μ : Measure E) [IsProbabilityMeasure μ] {S : Set Ω}
    (hS : MeasurableSet S) :
    (proc.initLaw μ).real S = ∫ x, (proc.P (Sum.inl x)).real S ∂μ := by
  have hmeas_fn : Measurable fun y : E ⊕ Unit ↦ (proc.P y).real S :=
    (proc.P.measurable_coe hS).ennreal_toReal
  have hint : Integrable (fun y : E ⊕ Unit ↦ (proc.P y).real S) (μ.map Sum.inl) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hmeas_fn.aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one_of_prob (proc.P y) _)
  change ((μ.map Sum.inl).bind proc.P).real S = _
  rw [Measure.bind_apply_real proc.P.aemeasurable hS (.of_forall fun _ ↦ measure_ne_top _ _),
    integral_map measurable_inl.aemeasurable hint.aestronglyMeasurable]

/-- Survival probability under `initLaw μ` is the $\mu$-integral of $x \mapsto \mathbb{P}_x(t <
\tau_\partial)$. -/
theorem initLaw_real_survEvent (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ≥0) :
    (proc.initLaw μ).real (survEvent proc.X t) =
      ∫ x, (proc.P (Sum.inl x)).real (survEvent proc.X t) ∂μ :=
  proc.initLaw_real_apply μ (proc.measurableSet_survEvent t)

/-- Factorization of joint survival-and-hit probability under `initLaw ν` at times $t$ and
$t + s$. -/
theorem initLaw_real_hit_add (ν : Measure E) [IsProbabilityMeasure ν] (t s : ℝ≥0)
    {B : Set E} (hB : MeasurableSet B) :
    (proc.initLaw ν).real {ω : Ω | proc.X (t + s) ω ∈ Sum.inl '' B} =
      (proc.initLaw ν).real (survEvent proc.X t) *
        (proc.initLaw (proc.condStateDist (proc.initLaw ν) t)).real
          {ω : Ω | proc.X s ω ∈ Sum.inl '' B} := by
  have hpos_ν : 0 < proc.initLaw ν (survEvent proc.X t) := proc.initLaw_survEvent_pos ν t
  have : IsProbabilityMeasure (proc.condStateDist (proc.initLaw ν) t) :=
    proc.isProbabilityMeasure_condStateDist hpos_ν
  have hmeas_inlB : MeasurableSet (Sum.inl '' B : Set (E ⊕ Unit)) :=
    measurableSet_inl_image hB
  have hmeas_ev_s : MeasurableSet {ω : Ω | proc.X s ω ∈ Sum.inl '' B} :=
    (proc.measurable_X s) hmeas_inlB
  have hmeas_ev_ts : MeasurableSet {ω : Ω | proc.X (t + s) ω ∈ Sum.inl '' B} :=
    (proc.measurable_X (t + s)) hmeas_inlB
  let indS : (ℝ≥0 → E ⊕ Unit) → ℝ :=
    fun ξ ↦ Set.indicator {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ∈ Sum.inl '' B} (fun _ ↦ (1 : ℝ)) ξ
  have hF_meas : Measurable indS :=
    measurable_const.indicator ((measurable_pi_apply s) hmeas_inlB)
  have hF_bdd : ∀ ξ : ℝ≥0 → E ⊕ Unit, |indS ξ| ≤ 1 := by
    intro ξ
    change |{ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ∈ Sum.inl '' B}.indicator (fun _ ↦ (1 : ℝ)) ξ| ≤ 1
    by_cases hξ : ξ s ∈ Sum.inl '' B
    · have hmem : ξ ∈ {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ∈ Sum.inl '' B} := hξ
      rw [indicator_of_mem hmem]; norm_num
    · have hnmem : ξ ∉ {ξ' : ℝ≥0 → E ⊕ Unit | ξ' s ∈ Sum.inl '' B} := hξ
      rw [indicator_of_notMem hnmem]; norm_num
  have hpt : ∀ x : E,
      (proc.P (Sum.inl x)).real {ω : Ω | proc.X (t + s) ω ∈ Sum.inl '' B} =
        ∫ ω in survEvent proc.X t,
          (proc.P (proc.X t ω)).real {ω' : Ω | proc.X s ω' ∈ Sum.inl '' B}
            ∂(proc.P (Sum.inl x)) := by
    intro x
    have hsh :=
      proc.markov_shift (Sum.inl x) t (proc.measurableSet_filt_survEvent t) hF_meas hF_bdd
    have hin : ∀ ω : Ω,
        (∫ ω', indS (fun u ↦ proc.X u ω') ∂(proc.P (proc.X t ω))) =
        (proc.P (proc.X t ω)).real {ω' : Ω | proc.X s ω' ∈ Sum.inl '' B} := by
      intro ω
      change (∫ ω', Set.indicator {ω' : Ω | proc.X s ω' ∈ Sum.inl '' B} (fun _ ↦ (1 : ℝ)) ω'
        ∂(proc.P (proc.X t ω))) = _
      simp only [integral_indicator_const _ hmeas_ev_s, smul_eq_mul, mul_one]
    simp_rw [hin] at hsh
    have hsub : {ω : Ω | proc.X (t + s) ω ∈ Sum.inl '' B} ⊆ survEvent proc.X t := by
      intro ω hω
      rw [proc.mem_survEvent_iff_ne_cemetery t ω]
      intro hnone
      have hnone' := proc.absorbing_of_le ω (le_self_add : t ≤ t + s) hnone
      rcases hω with ⟨b, _, hb⟩
      simp [hnone'] at hb
    have hLHS : (∫ ω in survEvent proc.X t,
        indS (fun u ↦ proc.X (t + u) ω) ∂(proc.P (Sum.inl x))) =
        (proc.P (Sum.inl x)).real {ω : Ω | proc.X (t + s) ω ∈ Sum.inl '' B} := by
      change (∫ ω in survEvent proc.X t,
        Set.indicator {ω : Ω | proc.X (t + s) ω ∈ Sum.inl '' B} (fun _ ↦ (1 : ℝ)) ω
        ∂(proc.P (Sum.inl x))) = _
      rw [integral_indicator hmeas_ev_ts, Measure.restrict_restrict hmeas_ev_ts,
        inter_eq_left.mpr hsub]
      simp
    exact hLHS.symm.trans hsh
  let g : E → ℝ := fun z ↦ (proc.P (Sum.inl z)).real {ω' : Ω | proc.X s ω' ∈ Sum.inl '' B}
  have hg_meas : Measurable g :=
    ((proc.P.measurable_coe hmeas_ev_s).comp measurable_inl).ennreal_toReal
  have hg_bdd : ∀ z, |g z| ≤ 1 := fun z ↦ by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one_of_prob (proc.P (Sum.inl z)) _
  have hg_opt : ∀ y : E ⊕ Unit,
      (proc.P y).real {ω' : Ω | proc.X s ω' ∈ Sum.inl '' B} = sumExtend g y := by
    intro y
    cases y with
    | inl z => rfl
    | inr u =>
      cases u
      have hnull : proc.P (Sum.inr ()) {ω' : Ω | proc.X s ω' ∈ Sum.inl '' B} = 0 := by
        refine measure_mono_null (fun ω' hω' ↦ ?_) (proc.prob_cemetery_survEvent s)
        rw [proc.mem_survEvent_iff_ne_cemetery s ω']
        rcases hω' with ⟨b, _, hb⟩
        simp [← hb]
      change ((proc.P (Sum.inr ())) {ω' : Ω | proc.X s ω' ∈ Sum.inl '' B}).toReal = 0
      rw [hnull, ENNReal.toReal_zero]
  let H : Ω → ℝ := (survEvent proc.X t).indicator (fun ω ↦ sumExtend g (proc.X t ω))
  have hH_meas : Measurable H :=
    ((measurable_sumExtend hg_meas).comp (proc.measurable_X t)).indicator
      (proc.measurableSet_survEvent t)
  have hH_bdd : ∀ ω, |H ω| ≤ 1 := by
    intro ω
    by_cases hω : ω ∈ survEvent proc.X t
    · simp only [H, indicator_of_mem hω]
      cases proc.X t ω with
      | inr u => cases u; simp
      | inl z => exact hg_bdd z
    · simp [H, indicator_of_notMem hω]
  have hH_int_init : Integrable H (proc.initLaw ν) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hH_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hH_bdd ω))
  have hbind : ∫ ω, H ω ∂(proc.initLaw ν) =
      ∫ y, (∫ ω, H ω ∂(proc.P y)) ∂(ν.map Sum.inl) := by
    change ∫ ω, H ω ∂((ν.map Sum.inl).bind proc.P) = _
    exact Measure.integral_bind proc.P.aemeasurable hH_int_init
  have hmap_int : ∫ y, (∫ ω, H ω ∂(proc.P y)) ∂(ν.map Sum.inl) =
      ∫ x, (∫ ω, H ω ∂(proc.P (Sum.inl x))) ∂ν := by
    have hm : Measurable fun y : E ⊕ Unit ↦ ∫ ω, H ω ∂(proc.P y) :=
      hH_meas.stronglyMeasurable.integral_kernel.measurable
    have hint_y : Integrable (fun y : E ⊕ Unit ↦ ∫ ω, H ω ∂(proc.P y)) (ν.map Sum.inl) :=
      Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]
          exact (norm_integral_le_of_norm_le_const (.of_forall fun ω ↦
            (Real.norm_eq_abs _).trans_le (hH_bdd ω))).trans (by simp))
    rw [integral_map measurable_inl.aemeasurable hint_y.aestronglyMeasurable]
  calc (proc.initLaw ν).real {ω : Ω | proc.X (t + s) ω ∈ Sum.inl '' B}
      = ∫ x, (proc.P (Sum.inl x)).real {ω : Ω | proc.X (t + s) ω ∈ Sum.inl '' B} ∂ν :=
          proc.initLaw_real_apply ν hmeas_ev_ts
    _ = ∫ x, (∫ ω, H ω ∂(proc.P (Sum.inl x))) ∂ν := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          change (proc.P (Sum.inl x)).real {ω : Ω | proc.X (t + s) ω ∈ Sum.inl '' B} =
            ∫ ω, H ω ∂(proc.P (Sum.inl x))
          rw [hpt x, ← integral_indicator (proc.measurableSet_survEvent t)]
          simp only [H, hg_opt]
    _ = ∫ ω, H ω ∂(proc.initLaw ν) := by rw [← hmap_int, ← hbind]
    _ = ∫ ω in survEvent proc.X t, sumExtend g (proc.X t ω) ∂(proc.initLaw ν) :=
          integral_indicator (proc.measurableSet_survEvent t)
    _ = (proc.initLaw ν).real (survEvent proc.X t) *
          ∫ ω, sumExtend g (proc.X t ω) ∂(proc.condSurvLaw (proc.initLaw ν) t) := by
          have hcond_int : ∫ ω, sumExtend g (proc.X t ω) ∂(proc.condSurvLaw (proc.initLaw ν) t) =
              ((proc.initLaw ν).real (survEvent proc.X t))⁻¹ *
                ∫ ω in survEvent proc.X t, sumExtend g (proc.X t ω) ∂(proc.initLaw ν) := by
            rw [condSurvLaw_def, ProbabilityTheory.cond, integral_smul_measure]
            simp [Measure.real, smul_eq_mul]
          have hpos_r : (proc.initLaw ν).real (survEvent proc.X t) ≠ 0 :=
            (proc.initLaw_real_survEvent_pos ν t).ne'
          rw [hcond_int, ← mul_assoc, mul_inv_cancel₀ hpos_r, one_mul]
    _ = (proc.initLaw ν).real (survEvent proc.X t) *
          ∫ z, g z ∂(proc.condStateDist (proc.initLaw ν) t) := by
          rw [proc.integral_condStateDist hpos_ν hg_meas hg_bdd]
    _ = (proc.initLaw ν).real (survEvent proc.X t) *
          (proc.initLaw (proc.condStateDist (proc.initLaw ν) t)).real
            {ω : Ω | proc.X s ω ∈ Sum.inl '' B} := by
          rw [proc.initLaw_real_apply (proc.condStateDist (proc.initLaw ν) t) hmeas_ev_s]

/-- Conditional Markov semigroup composition on state distributions: for any probability measure
$\mu$ on $E$ and $t, s \ge 0$,
$\mathbb{P}_\mu(X_{t + s} \in \cdot \mid t + s < \tau_\partial) =
\mathbb{P}_{\mathbb{P}_\mu(X_t \in \cdot \mid t < \tau_\partial)}(X_s \in \cdot \mid s <
\tau_\partial)$. -/
theorem condStateDist_initLaw_add (μ : Measure E) [IsProbabilityMeasure μ] (t s : ℝ≥0) :
    proc.condStateDist (proc.initLaw μ) (t + s) =
      proc.condStateDist (proc.initLaw (proc.condStateDist (proc.initLaw μ) t)) s := by
  have hpos_t : 0 < proc.initLaw μ (survEvent proc.X t) := proc.initLaw_survEvent_pos μ t
  have : IsProbabilityMeasure (proc.condStateDist (proc.initLaw μ) t) :=
    proc.isProbabilityMeasure_condStateDist hpos_t
  have hpos_ts : 0 < proc.initLaw μ (survEvent proc.X (t + s)) :=
    proc.initLaw_survEvent_pos μ (t + s)
  have hpos_s : 0 < proc.initLaw (proc.condStateDist (proc.initLaw μ) t) (survEvent proc.X s) :=
    proc.initLaw_survEvent_pos _ s
  have : IsProbabilityMeasure (proc.condStateDist (proc.initLaw μ) (t + s)) :=
    proc.isProbabilityMeasure_condStateDist hpos_ts
  have : IsProbabilityMeasure
      (proc.condStateDist (proc.initLaw (proc.condStateDist (proc.initLaw μ) t)) s) :=
    proc.isProbabilityMeasure_condStateDist hpos_s
  have huniv_eq : (proc.initLaw μ).real (survEvent proc.X (t + s)) =
      (proc.initLaw μ).real (survEvent proc.X t) *
        (proc.initLaw (proc.condStateDist (proc.initLaw μ) t)).real (survEvent proc.X s) := by
    have huniv : ∀ r : ℝ≥0,
        {ω : Ω | proc.X r ω ∈ Sum.inl '' Set.univ} = survEvent proc.X r := by
      intro r; ext ω
      rw [mem_ofPred_eq, proc.mem_survEvent_iff_ne_cemetery r ω, Set.image_univ, Set.mem_range]
      cases proc.X r ω with
      | inl x => simp
      | inr u => cases u; simp
    have h := proc.initLaw_real_hit_add μ t s MeasurableSet.univ
    rwa [huniv (t + s), huniv s] at h
  refine Measure.ext fun A hA ↦ ?_
  have hreal : (proc.condStateDist (proc.initLaw μ) (t + s)).real A =
      (proc.condStateDist (proc.initLaw (proc.condStateDist (proc.initLaw μ) t)) s).real A := by
    rw [proc.condStateDist_real_apply_eq _ (t + s) hA, proc.condStateDist_real_apply_eq _ s hA,
      proc.initLaw_real_hit_add μ t s hA, huniv_eq, mul_inv, mul_mul_mul_comm,
      inv_mul_cancel₀ (proc.initLaw_real_survEvent_pos μ t).ne', one_mul]
  rwa [Measure.real, Measure.real,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal

/-- Quantitative TV continuity of the conditioned evolution map $\nu \mapsto
\mathbb{P}_\nu(X_s \in \cdot \mid s < \tau_\partial)$ around $\alpha$. -/
theorem tvDist_condStateDist_initLaw_le (ν α : Measure E) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure α] (s : ℝ≥0) :
    tvDist (proc.condStateDist (proc.initLaw ν) s) (proc.condStateDist (proc.initLaw α) s) ≤
      4 * ((proc.initLaw α).real (survEvent proc.X s))⁻¹ * tvDist ν α := by
  have hpos_ν : 0 < proc.initLaw ν (survEvent proc.X s) := proc.initLaw_survEvent_pos ν s
  have hpos_α : 0 < proc.initLaw α (survEvent proc.X s) := proc.initLaw_survEvent_pos α s
  have : IsProbabilityMeasure (proc.condStateDist (proc.initLaw ν) s) :=
    proc.isProbabilityMeasure_condStateDist hpos_ν
  have : IsProbabilityMeasure (proc.condStateDist (proc.initLaw α) s) :=
    proc.isProbabilityMeasure_condStateDist hpos_α
  set pα : ℝ := (proc.initLaw α).real (survEvent proc.X s)
  set pν : ℝ := (proc.initLaw ν).real (survEvent proc.X s)
  have hpα_pos : 0 < pα := proc.initLaw_real_survEvent_pos α s
  have hpν_pos : 0 < pν := proc.initLaw_real_survEvent_pos ν s
  have hp_diff : |pν - pα| ≤ tvDist ν α := by
    rw [show pν = ∫ x, (proc.P (Sum.inl x)).real (survEvent proc.X s) ∂ν from
        proc.initLaw_real_survEvent ν s,
      show pα = ∫ x, (proc.P (Sum.inl x)).real (survEvent proc.X s) ∂α from
        proc.initLaw_real_survEvent α s]
    exact abs_integral_sub_le_tvDist_of_unit ν α
      (((proc.P.measurable_coe (proc.measurableSet_survEvent s)).comp
        measurable_inl).ennreal_toReal)
      (fun _ ↦ measureReal_nonneg) (fun x ↦ proc.probReal_survEvent_le_one x s)
  have hetv : etvDist (proc.condStateDist (proc.initLaw ν) s)
      (proc.condStateDist (proc.initLaw α) s) ≤
      2 * ENNReal.ofReal (2 * pα⁻¹ * tvDist ν α) := by
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_
    have hmeas_ev : MeasurableSet {ω : Ω | proc.X s ω ∈ Sum.inl '' A} :=
      (proc.measurable_X s) (measurableSet_inl_image hA)
    set qν : ℝ := (proc.initLaw ν).real {ω : Ω | proc.X s ω ∈ Sum.inl '' A}
    set qα : ℝ := (proc.initLaw α).real {ω : Ω | proc.X s ω ∈ Sum.inl '' A}
    have hq_diff : |qν - qα| ≤ tvDist ν α := by
      rw [show qν = ∫ x, (proc.P (Sum.inl x)).real {ω : Ω | proc.X s ω ∈ Sum.inl '' A} ∂ν from
          proc.initLaw_real_apply ν hmeas_ev,
        show qα = ∫ x, (proc.P (Sum.inl x)).real {ω : Ω | proc.X s ω ∈ Sum.inl '' A} ∂α from
          proc.initLaw_real_apply α hmeas_ev]
      exact abs_integral_sub_le_tvDist_of_unit ν α
        (((proc.P.measurable_coe hmeas_ev).comp measurable_inl).ennreal_toReal)
        (fun _ ↦ measureReal_nonneg)
        (fun x ↦ measureReal_le_one_of_prob (proc.P (Sum.inl x)) _)
    have hratio_le1 : pν⁻¹ * qν ≤ 1 := by
      rw [← proc.condStateDist_real_apply_eq (proc.initLaw ν) s hA]
      exact measureReal_le_one_of_prob _ _
    have hratio_nonneg : 0 ≤ pν⁻¹ * qν :=
      mul_nonneg (inv_nonneg.mpr hpν_pos.le) measureReal_nonneg
    have hident : pν⁻¹ * qν - pα⁻¹ * qα =
        ((qν - qα) + (pν⁻¹ * qν) * (pα - pν)) * pα⁻¹ := by
      field_simp [hpν_pos.ne', hpα_pos.ne']
      ring
    have habs_diff : |pν⁻¹ * qν - pα⁻¹ * qα| ≤ 2 * pα⁻¹ * tvDist ν α := by
      rw [hident, abs_mul, abs_of_pos (inv_pos.mpr hpα_pos)]
      have hterm2 : |(pν⁻¹ * qν) * (pα - pν)| ≤ tvDist ν α := by
        rw [abs_mul, abs_of_nonneg hratio_nonneg, abs_sub_comm]
        exact (mul_le_of_le_one_left (abs_nonneg (pν - pα)) hratio_le1).trans hp_diff
      have hsum : |(qν - qα) + (pν⁻¹ * qν) * (pα - pν)| ≤ 2 * tvDist ν α :=
        (abs_add_le _ _).trans (by linarith)
      calc |(qν - qα) + (pν⁻¹ * qν) * (pα - pν)| * pα⁻¹
          ≤ (2 * tvDist ν α) * pα⁻¹ :=
            mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr hpα_pos.le)
        _ = 2 * pα⁻¹ * tvDist ν α := by ring
    have hsub : (proc.condStateDist (proc.initLaw ν) s).real A ≤
        (proc.condStateDist (proc.initLaw α) s).real A + 2 * pα⁻¹ * tvDist ν α := by
      rw [proc.condStateDist_real_apply_eq _ s hA, proc.condStateDist_real_apply_eq _ s hA]
      linarith [(le_abs_self _).trans habs_diff]
    have h1 := ENNReal.ofReal_le_ofReal hsub
    have hnonneg2 : 0 ≤ 2 * pα⁻¹ * tvDist ν α :=
      mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hpα_pos.le)) tvDist_nonneg
    rwa [ENNReal.ofReal_add measureReal_nonneg hnonneg2, ofReal_measureReal,
      ofReal_measureReal] at h1
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  have hnonneg2 : 0 ≤ 2 * pα⁻¹ * tvDist ν α :=
    mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hpα_pos.le)) tvDist_nonneg
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hnonneg2, ← tvDist] at htr
  linarith

/-- If uniform exponential convergence (`UniformExpConvQSD`) holds toward $\alpha$, then $\alpha$ is
a quasi-stationary distribution (`IsQuasiStationaryDist`). -/
theorem UniformExpConvQSD.isQuasiStationaryDist {α : Measure E} {C γ : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ) :
    proc.IsQuasiStationaryDist α := by
  rcases hconv with ⟨hα_prob, hC, hγ, hbound⟩
  refine ⟨hα_prob, fun s ↦ ?_⟩
  let μs := proc.condStateDist (proc.initLaw α) s
  have : IsProbabilityMeasure μs :=
    proc.isProbabilityMeasure_condStateDist (proc.initLaw_survEvent_pos α s)
  let K : ℝ := 4 * ((proc.initLaw α).real (survEvent proc.X s))⁻¹
  have hK_nonneg : 0 ≤ K :=
    mul_nonneg (by norm_num) (inv_nonneg.mpr (proc.initLaw_real_survEvent_pos α s).le)
  have hcoe_atTop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨max b 0, le_max_right _ _⟩, fun t ht ↦ (le_max_left b 0).trans (NNReal.coe_le_coe.mpr ht)⟩
  have htv0 : tvDist μs α = 0 := by
    have ht1 : Tendsto (fun t : ℝ≥0 ↦ K * (C * Real.exp (-γ * (t : ℝ)))) atTop (𝓝 0) := by
      have h1 :=
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).comp
          hcoe_atTop
      simpa only [Function.comp_apply, id_eq, mul_zero] using (h1.const_mul C).const_mul K
    have ht2 : Tendsto (fun t : ℝ≥0 ↦ C * Real.exp (-γ * ((t + s : ℝ≥0) : ℝ))) atTop (𝓝 0) := by
      have hshift : Tendsto (fun t : ℝ≥0 ↦ ((t + s : ℝ≥0) : ℝ)) atTop atTop := by
        push_cast
        exact tendsto_atTop_add_const_right atTop (s : ℝ) hcoe_atTop
      have h2 :=
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).comp
          hshift
      simpa only [Function.comp_apply, id_eq, mul_zero] using h2.const_mul C
    have ht := ht1.add ht2
    rw [add_zero] at ht
    have hle : ∀ t : ℝ≥0, tvDist μs α ≤ K * (C * Real.exp (-γ * (t : ℝ))) +
        C * Real.exp (-γ * ((t + s : ℝ≥0) : ℝ)) := by
      intro t
      let νt := proc.condStateDist (proc.initLaw α) t
      have : IsProbabilityMeasure νt :=
        proc.isProbabilityMeasure_condStateDist (proc.initLaw_survEvent_pos α t)
      have : IsProbabilityMeasure (proc.condStateDist (proc.initLaw α) (t + s)) :=
        proc.isProbabilityMeasure_condStateDist (proc.initLaw_survEvent_pos α (t + s))
      have hstep1 : tvDist μs (proc.condStateDist (proc.initLaw α) (t + s)) ≤
          K * (C * Real.exp (-γ * (t : ℝ))) := by
        rw [proc.condStateDist_initLaw_add α t s, tvDist_comm]
        exact (proc.tvDist_condStateDist_initLaw_le νt α s).trans
          (mul_le_mul_of_nonneg_left (hbound α hα_prob t) hK_nonneg)
      calc tvDist μs α
          ≤ tvDist μs (proc.condStateDist (proc.initLaw α) (t + s)) +
              tvDist (proc.condStateDist (proc.initLaw α) (t + s)) α := tvDist_triangle _ _ _
        _ ≤ K * (C * Real.exp (-γ * (t : ℝ))) + C * Real.exp (-γ * ((t + s : ℝ≥0) : ℝ)) :=
              add_le_add hstep1 (hbound α hα_prob (t + s))
    exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall hle)) tvDist_nonneg
  exact tvDist_eq_zero_iff.mp htv0

/-- Under `UniformExpConvQSD`, $\alpha$ is the unique quasi-stationary distribution. -/
theorem UniformExpConvQSD.eq_of_isQuasiStationaryDist {α α' : Measure E} {C γ : ℝ}
    (hconv : proc.UniformExpConvQSD α C γ) (hα' : proc.IsQuasiStationaryDist α') :
    α' = α := by
  rcases hconv with ⟨_, hC, hγ, hbound⟩
  rcases hα' with ⟨hα'_prob, hinv'⟩
  have hcoe_atTop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨max b 0, le_max_right _ _⟩, fun t ht ↦ (le_max_left b 0).trans (NNReal.coe_le_coe.mpr ht)⟩
  have ht : Tendsto (fun t : ℝ≥0 ↦ C * Real.exp (-γ * (t : ℝ))) atTop (𝓝 0) := by
    have h1 :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).comp
        hcoe_atTop
    simpa only [Function.comp_apply, id_eq, mul_zero] using h1.const_mul C
  have hle : ∀ t : ℝ≥0, tvDist α' α ≤ C * Real.exp (-γ * (t : ℝ)) := by
    intro t
    have h := hbound α' hα'_prob t
    rwa [hinv' t] at h
  exact tvDist_eq_zero_iff.mp
    (le_antisymm (ge_of_tendsto ht (Eventually.of_forall hle)) tvDist_nonneg)

/-- **Existence and uniqueness of the exponential decay rate $\lambda_0 > 0$** (`lines 162–165`):
for any quasi-stationary distribution $\alpha$, there exists a unique $\lambda_0 > 0$ such that
$\mathbb{P}_\alpha(t < \tau_\partial) = e^{-\lambda_0 t}$ for all $t \ge 0$. -/
theorem IsQuasiStationaryDist.existsUnique_decayRate {α : Measure E}
    (hα : proc.IsQuasiStationaryDist α) :
    ∃! lam : ℝ, 0 < lam ∧ ∀ t : ℝ≥0,
      (proc.initLaw α).real (survEvent proc.X t) = Real.exp (-lam * (t : ℝ)) := by
  rcases hα with ⟨hα_prob, hqsd⟩
  let f : ℝ≥0 → ℝ := fun t ↦ (proc.initLaw α).real (survEvent proc.X t)
  have hf_pos : ∀ t : ℝ≥0, 0 < f t := proc.initLaw_real_survEvent_pos α
  have hf_anti : Antitone f := fun s t hst ↦ measureReal_mono (survEvent_anti proc.X hst)
  have hf_add : ∀ t s : ℝ≥0, f (t + s) = f t * f s := by
    intro t s
    have huniv : ∀ r : ℝ≥0,
        {ω : Ω | proc.X r ω ∈ Sum.inl '' Set.univ} = survEvent proc.X r := by
      intro r; ext ω
      rw [mem_ofPred_eq, proc.mem_survEvent_iff_ne_cemetery r ω, Set.image_univ, Set.mem_range]
      cases proc.X r ω with
      | inl x => simp
      | inr u => cases u; simp
    have h := proc.initLaw_real_hit_add α t s MeasurableSet.univ
    rwa [huniv (t + s), huniv s, hqsd t] at h
  have hf_zero : f 0 = 1 := by
    have h0 := hf_add 0 0
    rw [zero_add] at h0
    exact mul_left_cancel₀ (hf_pos 0).ne' (h0.symm.trans (mul_one (f 0)).symm)
  have hf_nat : ∀ n : ℕ, f (n : ℝ≥0) = (f 1) ^ n := by
    intro n
    induction n with
    | zero => simp [hf_zero]
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, hf_add, ih, pow_succ]
  let lam : ℝ := -Real.log (f 1)
  have hf_rat : ∀ (p q : ℕ), q ≠ 0 →
      f ((p : ℝ≥0) / (q : ℝ≥0)) = Real.exp (-lam * ((p : ℝ) / (q : ℝ))) := by
    intro p q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    have hq_nn : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hpow : (f ((p : ℝ≥0) / (q : ℝ≥0))) ^ q = (f 1) ^ p := by
      have hmul : ∀ k : ℕ,
          f ((k : ℝ≥0) * ((p : ℝ≥0) / (q : ℝ≥0))) = (f ((p : ℝ≥0) / (q : ℝ≥0))) ^ k := by
        intro k
        induction k with
        | zero => simp [hf_zero]
        | succ k ih =>
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hf_add, ih, pow_succ]
      have hqmul : (q : ℝ≥0) * ((p : ℝ≥0) / (q : ℝ≥0)) = (p : ℝ≥0) := mul_div_cancel₀ _ hq_nn
      rw [← hmul q, hqmul, hf_nat p]
    have hlog := congrArg Real.log hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog_eq : Real.log (f ((p : ℝ≥0) / (q : ℝ≥0))) = -lam * ((p : ℝ) / (q : ℝ)) := by
      simp only [lam, neg_neg]
      have hmul_q : (q : ℝ) * Real.log (f ((p : ℝ≥0) / (q : ℝ≥0))) =
          (q : ℝ) * (Real.log (f 1) * ((p : ℝ) / (q : ℝ))) := by
        calc (q : ℝ) * Real.log (f ((p : ℝ≥0) / (q : ℝ≥0)))
            = (p : ℝ) * Real.log (f 1) := hlog
          _ = Real.log (f 1) * ((q : ℝ) * ((p : ℝ) / (q : ℝ))) := by
              rw [mul_div_cancel₀ _ hq_pos.ne', mul_comm]
          _ = (q : ℝ) * (Real.log (f 1) * ((p : ℝ) / (q : ℝ))) := by ring
      exact mul_left_cancel₀ hq_pos.ne' hmul_q
    rw [← Real.exp_log (hf_pos _), hlog_eq]
  have hf_all : ∀ t : ℝ≥0, f t = Real.exp (-lam * (t : ℝ)) := by
    intro t
    have h1 : f t ≤ Real.exp (-lam * (t : ℝ)) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hcont : ContinuousAt (fun x : ℝ ↦ Real.exp (-lam * x)) (t : ℝ) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
      let δ' := min δ (t : ℝ)
      by_cases ht0 : t = 0
      · subst ht0; simp [hf_zero, hε.le]
      · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
        have hδ' : 0 < δ' := lt_min hδ ht_pos
        obtain ⟨q, hqt, hq_close⟩ := exists_rat_btwn (sub_lt_self (t : ℝ) (half_pos hδ'))
        have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by
          have : δ' ≤ (t : ℝ) := min_le_right _ _
          linarith
        let r : ℝ≥0 := ⟨(q : ℝ), hq_nn⟩
        have hr_coe : (r : ℝ) = (q : ℝ) := rfl
        have hr_le_t : r ≤ t := NNReal.coe_le_coe.mp hq_close.le
        have hr_repr : r = ((q.num.toNat : ℝ≥0) / (q.den : ℝ≥0)) := by
          ext
          rw [hr_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, ← Int.cast_natCast,
            Int.toNat_of_nonneg (Rat.num_nonneg.mpr (Rat.cast_nonneg.mp hq_nn))]
          exact_mod_cast (Rat.num_div_den q).symm
        have hr_val : f r = Real.exp (-lam * (r : ℝ)) := by
          rw [hr_repr, hf_rat q.num.toNat q.den q.den_nz]
          push_cast
          rfl
        have hdist : dist (r : ℝ) (t : ℝ) < δ := by
          rw [Real.dist_eq, hr_coe, abs_of_neg (sub_neg.mpr hq_close), neg_sub]
          have : δ' ≤ δ := min_le_left _ _
          linarith
        have hexp_close := hball hdist
        rw [Real.dist_eq] at hexp_close
        calc f t ≤ f r := hf_anti hr_le_t
          _ = Real.exp (-lam * (r : ℝ)) := hr_val
          _ ≤ Real.exp (-lam * (t : ℝ)) + ε := by linarith [(le_abs_self _).trans hexp_close.le]
    have h2 : Real.exp (-lam * (t : ℝ)) ≤ f t := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hcont : ContinuousAt (fun x : ℝ ↦ Real.exp (-lam * x)) (t : ℝ) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
      obtain ⟨q, htq, hq_close⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) (half_pos hδ))
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := le_trans t.coe_nonneg htq.le
      let r : ℝ≥0 := ⟨(q : ℝ), hq_nn⟩
      have hr_coe : (r : ℝ) = (q : ℝ) := rfl
      have ht_le_r : t ≤ r := NNReal.coe_le_coe.mp htq.le
      have hr_repr : r = ((q.num.toNat : ℝ≥0) / (q.den : ℝ≥0)) := by
        ext
        rw [hr_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, ← Int.cast_natCast,
          Int.toNat_of_nonneg (Rat.num_nonneg.mpr (Rat.cast_nonneg.mp hq_nn))]
        exact_mod_cast (Rat.num_div_den q).symm
      have hr_val : f r = Real.exp (-lam * (r : ℝ)) := by
        rw [hr_repr, hf_rat q.num.toNat q.den q.den_nz]
        push_cast
        rfl
      have hdist : dist (r : ℝ) (t : ℝ) < δ := by
        rw [Real.dist_eq, hr_coe, abs_of_pos (sub_pos.mpr htq)]
        linarith
      have hexp_close := hball hdist
      rw [Real.dist_eq] at hexp_close
      calc Real.exp (-lam * (t : ℝ))
          ≤ Real.exp (-lam * (r : ℝ)) + ε := by
            linarith [(neg_le_abs _).trans hexp_close.le]
        _ = f r + ε := by rw [hr_val]
        _ ≤ f t + ε := by linarith [hf_anti ht_le_r]
    exact le_antisymm h1 h2
  have hf_nat_tendsto : Tendsto (fun n : ℕ ↦ f (n : ℝ≥0)) atTop (𝓝 0) := by
    have h_eq : (fun n : ℕ ↦ f (n : ℝ≥0)) =
        fun n : ℕ ↦ ∫ x, (proc.P (Sum.inl x)).real (survEvent proc.X (n : ℝ≥0)) ∂α :=
      funext fun n ↦ proc.initLaw_real_survEvent α (n : ℝ≥0)
    rw [h_eq]
    convert tendsto_integral_of_dominated_convergence (μ := α) (fun _ ↦ (1 : ℝ))
      (fun n : ℕ ↦ Measurable.aestronglyMeasurable
        (((proc.P.measurable_coe (proc.measurableSet_survEvent (n : ℝ≥0))).comp
          measurable_inl).ennreal_toReal))
      (integrable_const (1 : ℝ))
      (fun n : ℕ ↦ .of_forall fun x ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact measureReal_le_one_of_prob (proc.P (Sum.inl x)) _)
      (.of_forall fun x ↦ (proc.tendsto_prob_surv_zero x).comp tendsto_natCast_atTop_atTop) using 2
    · rfl
    · simp
  have hlam_pos : 0 < lam := by
    by_contra hle
    push Not at hle
    have hge1 : ∀ n : ℕ, 1 ≤ f (n : ℝ≥0) := by
      intro n
      rw [hf_all (n : ℝ≥0)]
      exact Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hle) (n : ℝ≥0).coe_nonneg)
    have hlim1 : (1 : ℝ) ≤ 0 := ge_of_tendsto hf_nat_tendsto (Eventually.of_forall hge1)
    linarith
  refine ⟨lam, ⟨hlam_pos, hf_all⟩, fun lam' ⟨_, hf'⟩ ↦ ?_⟩
  have h1 := (hf' 1).symm.trans (hf_all 1)
  simp only [NNReal.coe_one, mul_one, Real.exp_eq_exp, neg_inj] at h1
  exact h1

end AbsorbedMarkovProcess

end MeasurableDefinitions

end Papers.arxiv_1611_02473
