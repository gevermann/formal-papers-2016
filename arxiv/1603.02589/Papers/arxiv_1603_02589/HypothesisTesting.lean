module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khizar Qureshi, "Applications of
   Information Theory: Statistics and Statistical Mechanics", arXiv:1603.02589v1,
   https://arxiv.org/abs/1603.02589. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.Sanov
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Binary Hypothesis Testing: Stein's Lemma and the Chernoff Information Bound

Formalization of Section "Hypothesis Testing" ("Stein's Lemma" and "Chernoff Bound") and the
corresponding Appendix proofs of Khizar Qureshi, *Applications of Information Theory: Statistics
and Statistical Mechanics* (`arXiv:1603.02589v1`).

## Main declarations

* `Papers.arxiv_1603_02589.typeIError`, `Papers.arxiv_1603_02589.typeIIError`,
  `Papers.arxiv_1603_02589.minTypeIIError`: Type I error $\alpha_n = P_1^n(A_n^c)$, Type II
  error $\beta_n = P_2^n(A_n)$, and level-$\epsilon$ minimax Type II error
  $\beta_n^\epsilon = \inf \{ \beta_n(A_n) \mid \alpha_n(A_n) \le \epsilon \}$.
* `Papers.arxiv_1603_02589.steins_lemma_tendsto` and
  `Papers.arxiv_1603_02589.steins_lemma_double_limit`: Chernoff–Stein lemma proving
  $\lim_{n \to \infty} \frac{1}{n} \log \beta_n^\epsilon = -D(P_1 \Vert P_2)$ for every
  $\epsilon \in (0, 1)$ (in particular $0 < \epsilon < 1/2$) and hence
  $\lim_{\epsilon \to 0^+} \lim_{n \to \infty} \frac{1}{n} \log \beta_n^\epsilon =
  -D(P_1 \Vert P_2)$.
* `Papers.arxiv_1603_02589.bayesianError`, `Papers.arxiv_1603_02589.minBayesianError`,
  `Papers.arxiv_1603_02589.chernoffIntegral`, `Papers.arxiv_1603_02589.tiltedMix`,
  `Papers.arxiv_1603_02589.chernoffInfo`: Bayesian error probability
  $P_e^n = \pi_1 \alpha_n + \pi_2 \beta_n$, geometric-mixture distribution
  $P_\lambda(x) = P_1(x)^\lambda P_2(x)^{1-\lambda} / \sum_a P_1(a)^\lambda P_2(a)^{1-\lambda}$,
  and Chernoff information $D^*(P_1, P_2)$.
* `Papers.arxiv_1603_02589.exists_chernoff_saddle`: existence and characterization of the
  Chernoff saddle-point parameter $\lambda^* \in (0, 1)$ satisfying
  $D(P_{\lambda^*} \Vert P_1) = D(P_{\lambda^*} \Vert P_2) = D^*(P_1, P_2)$.
* `Papers.arxiv_1603_02589.chernoff_bound_tendsto`: asymptotic Bayesian error exponent theorem
  $\lim_{n \to \infty} \left(-\frac{1}{n} \log \min_{A_n} P_e^n(A_n)\right) = D^*(P_1, P_2) =
  D(P_{\lambda^*} \Vert P_1) = D(P_{\lambda^*} \Vert P_2)$.

## Source correspondence

- "Hypothesis Testing" / "Stein's Lemma" & "Chernoff Bound" and Appendix "Proofs"
  (`Information_Theory_20151115-copy.tex`, lines 68–132 and lines 392–471):
  - Eqs. (1)–(3) (lines 77–98): `typeIError`, `typeIIError`, `minTypeIIError`.
  - Theorem 1 (Stein's Lemma, Eq. (4), lines 87–106; proof Eqs. (42)–(44), lines 393–415):
    `steins_lemma_tendsto`, `steins_lemma_double_limit`.
  - Eqs. (5)–(8) (lines 113–128): `bayesianError` (Eq. (5)), `minBayesianError`,
    `chernoffIntegral`, `tiltedMix` (Eq. (7)), `chernoffInfo` (Eqs. (6), (8)).
  - Theorem 2 (Chernoff Bound, Eqs. (6)–(8), lines 116–132; proof Eqs. (45)–(51), lines 416–471):
    `exists_chernoff_saddle`, `chernoff_bound_tendsto`.

## Formalization notes

- In Eq. (1) (line 80), the source writes $\beta = P(g(x) = 1 \mid H_2 \text{ true}) = P_1^n(A)$
  as a typographical slip for $P_2^n(A)$ (corrected in Eq. (2), line 92); `typeIIError` uses $P_2$.
- In Eq. (3) (line 97), $\beta_n^\epsilon = \min_{A_n \subseteq X^n} \beta_n$ omits the Type I
  error constraint $\alpha_n \le \epsilon$ in the subscript (stated at line 110 and informally as
  `$A_n < \epsilon$` at line 394); `minTypeIIError` includes `typeIError n P₁ A ≤ ε`.
- In Theorem 2 (Eqs. (6)–(8), lines 116–128), `chernoff_bound_tendsto` places the minimization over
  acceptance regions inside $-\frac{1}{n}\log(\cdot)$, requires positive priors $\pi_1, \pi_2 > 0$,
  and assumes distinct strictly positive distributions ($P_1 \ne P_2$, $P_i(\{a\}) > 0$) so that
  an interior saddle point $\lambda^* \in (0, 1)$ satisfying Eq. (8) exists.
- Natural logarithm `Real.log` and `Real.exp` are used uniformly to match `InformationTheory.klDiv`
  and `TauCeti.Probability.sanovRate`.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_1603_02589

/-! ### 1. Type I / Type II Errors and Stein's Lemma -/

section SteinsLemma

/-- Type I error probability $\alpha_{n+1}(A) = P_1^{\otimes(n+1)}(A^c)$ of an acceptance region
$A \subseteq \alpha^{n+1}$ under null hypothesis $H_1 : Q = P_1$. -/
noncomputable def typeIError {α : Type*} [MeasurableSpace α] (n : ℕ)
    (P₁ : ProbabilityMeasure α) (A : Set (Fin (n + 1) → α)) : ℝ :=
  (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real Aᶜ

/-- Type II error probability $\beta_{n+1}(A) = P_2^{\otimes(n+1)}(A)$ of an acceptance region
$A \subseteq \alpha^{n+1}$ under alternative hypothesis $H_2 : Q = P_2$. -/
noncomputable def typeIIError {α : Type*} [MeasurableSpace α] (n : ℕ)
    (P₂ : ProbabilityMeasure α) (A : Set (Fin (n + 1) → α)) : ℝ :=
  (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real A

/-- Minimum Type II error probability $\beta_{n+1}^\epsilon = \inf \{ \beta_{n+1}(A) \mid
A \subseteq \alpha^{n+1},\ \alpha_{n+1}(A) \le \epsilon \}$ at Type I level $\epsilon$. -/
noncomputable def minTypeIIError {α : Type*} [MeasurableSpace α] (n : ℕ)
    (P₁ P₂ : ProbabilityMeasure α) (ε : ℝ) : ℝ :=
  sInf { b : ℝ | ∃ A : Set (Fin (n + 1) → α), typeIError n P₁ A ≤ ε ∧ typeIIError n P₂ A = b }

private lemma typeIError_nonneg {α : Type*} [MeasurableSpace α] (n : ℕ)
    (P₁ : ProbabilityMeasure α) (A : Set (Fin (n + 1) → α)) :
    0 ≤ typeIError n P₁ A := measureReal_nonneg

private lemma typeIIError_nonneg {α : Type*} [MeasurableSpace α] (n : ℕ)
    (P₂ : ProbabilityMeasure α) (A : Set (Fin (n + 1) → α)) :
    0 ≤ typeIIError n P₂ A := measureReal_nonneg

private lemma minTypeIIError_nonneg {α : Type*} [MeasurableSpace α] (n : ℕ)
    (P₁ P₂ : ProbabilityMeasure α) (ε : ℝ) :
    0 ≤ minTypeIIError n P₁ P₂ ε := by
  refine Real.sInf_nonneg ?_
  rintro b ⟨A, -, rfl⟩
  exact typeIIError_nonneg n P₂ A

private lemma minTypeIIError_le_of_typeIError_le {α : Type*} [MeasurableSpace α] (n : ℕ)
    (P₁ P₂ : ProbabilityMeasure α) {ε : ℝ} {A : Set (Fin (n + 1) → α)}
    (hA : typeIError n P₁ A ≤ ε) :
    minTypeIIError n P₁ P₂ ε ≤ typeIIError n P₂ A :=
  csInf_le ⟨0, by rintro b ⟨B, -, rfl⟩; exact typeIIError_nonneg n P₂ B⟩ ⟨A, hA, rfl⟩

private noncomputable def llrStep {α : Type*} [MeasurableSpace α]
    (P₁ P₂ : ProbabilityMeasure α) (a : α) : ℝ :=
  if (P₁ : Measure α) {a} = 0 then 0
  else Real.log ((P₁ : Measure α).real {a} / (P₂ : Measure α).real {a})

private lemma ac_of_sanovRate_lt_top {α : Type*} [MeasurableSpace α]
    {P₁ P₂ : ProbabilityMeasure α} (hD : TauCeti.Probability.sanovRate P₂ P₁ < ∞) :
    (P₁ : Measure α) ≪ (P₂ : Measure α) := by
  by_contra hnot
  rw [TauCeti.Probability.sanovRate_of_not_ac hnot] at hD
  exact lt_irrefl ∞ hD

private lemma sum_real_mul_llrStep_eq_sanovRate {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P₁ P₂ : ProbabilityMeasure α)
    (hD : TauCeti.Probability.sanovRate P₂ P₁ < ∞) :
    ∑ a : α, (P₁ : Measure α).real {a} * llrStep P₁ P₂ a =
      (TauCeti.Probability.sanovRate P₂ P₁).toReal := by
  have hac := ac_of_sanovRate_lt_top hD
  rw [TauCeti.Probability.sanovRate_def, klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr (P₁ : Measure α) (P₂ : Measure α)) (μ := (P₁ : Measure α))
      Integrable.of_finite]
  simp only [probReal_univ, add_sub_cancel_right, smul_eq_mul]
  have hnn : 0 ≤ ∫ x, llr (P₁ : Measure α) (P₂ : Measure α) x ∂(P₁ : Measure α) := by
    have h1 := integral_llr_add_sub_measure_univ_nonneg hac Integrable.of_finite
    simpa only [probReal_univ, add_sub_cancel_right] using h1
  rw [integral_fintype Integrable.of_finite] at hnn
  simp only [smul_eq_mul] at hnn
  rw [ENNReal.toReal_ofReal hnn]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h1 : (P₁ : Measure α) {a} = 0
  · simp [llrStep, measureReal_def, h1]
  · simp only [llrStep, h1, ↓reduceIte, llr, Measure.rnDeriv_eq_measure_singleton_div
      (fun h0 ↦ h1 (hac h0)) (measure_ne_top _ _), ENNReal.toReal_div, measureReal_def]

private def llrTypicalSet {α : Type*} [MeasurableSpace α]
    (P₁ P₂ : ProbabilityMeasure α) (n : ℕ) (δ : ℝ) : Set (Fin (n + 1) → α) :=
  {x | (∀ i : Fin (n + 1), (P₁ : Measure α) {x i} ≠ 0) ∧
    |(((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), llrStep P₁ P₂ (x i)) -
      (TauCeti.Probability.sanovRate P₂ P₁).toReal| ≤ δ}

private lemma pi_singleton_bounds_of_mem_llrTypicalSet {α : Type*} [Finite α]
    [MeasurableSpace α] {P₁ P₂ : ProbabilityMeasure α}
    (hD : TauCeti.Probability.sanovRate P₂ P₁ < ∞) (n : ℕ) (δ : ℝ)
    {x : Fin (n + 1) → α} (hx : x ∈ llrTypicalSet P₁ P₂ n δ) :
    Real.exp (-((n + 1 : ℝ)) * ((TauCeti.Probability.sanovRate P₂ P₁).toReal + δ)) *
        (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real {x} ≤
      (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x} ∧
    (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x} ≤
      Real.exp (-((n + 1 : ℝ)) * ((TauCeti.Probability.sanovRate P₂ P₁).toReal - δ)) *
        (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real {x} := by
  cases nonempty_fintype α
  have hac := ac_of_sanovRate_lt_top hD
  obtain ⟨hpos1, hband⟩ := hx
  have hpos2 : ∀ i : Fin (n + 1), (P₂ : Measure α) {x i} ≠ 0 :=
    fun i h0 ↦ hpos1 i (hac h0)
  have h1_real : ∀ i : Fin (n + 1), 0 < (P₁ : Measure α).real {x i} :=
    fun i ↦ ENNReal.toReal_pos (hpos1 i) (measure_ne_top _ _)
  have h2_real : ∀ i : Fin (n + 1), 0 < (P₂ : Measure α).real {x i} :=
    fun i ↦ ENNReal.toReal_pos (hpos2 i) (measure_ne_top _ _)
  have hm1 : (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real {x} =
      ∏ i : Fin (n + 1), (P₁ : Measure α).real {x i} := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl
  have hm2 : (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x} =
      ∏ i : Fin (n + 1), (P₂ : Measure α).real {x i} := by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl
  have hm1_pos : 0 < (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real {x} := by
    rw [hm1]; exact Finset.prod_pos fun i _ ↦ h1_real i
  have hm2_pos : 0 < (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x} := by
    rw [hm2]; exact Finset.prod_pos fun i _ ↦ h2_real i
  have hlog_ratio : Real.log ((Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real {x} /
      (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x}) =
      ∑ i : Fin (n + 1), llrStep P₁ P₂ (x i) := by
    rw [hm1, hm2, ← Finset.prod_div_distrib,
      Real.log_prod fun i _ ↦ (div_pos (h1_real i) (h2_real i)).ne']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [llrStep, hpos1 i]
  set D := (TauCeti.Probability.sanovRate P₂ P₁).toReal
  have hn1_pos : (0 : ℝ) < n + 1 := by positivity
  have hsum_bounds : (n + 1 : ℝ) * (D - δ) ≤ ∑ i : Fin (n + 1), llrStep P₁ P₂ (x i) ∧
      ∑ i : Fin (n + 1), llrStep P₁ P₂ (x i) ≤ (n + 1 : ℝ) * (D + δ) := by
    rw [abs_le] at hband
    have h1 := mul_le_mul_of_nonneg_left hband.1 hn1_pos.le
    have h2 := mul_le_mul_of_nonneg_left hband.2 hn1_pos.le
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := hn1_pos.ne'
    rw [mul_sub, mul_inv_cancel_left₀ hn1_ne] at h1
    rw [mul_sub, mul_inv_cancel_left₀ hn1_ne] at h2
    exact ⟨by linarith, by linarith⟩
  rw [← hlog_ratio] at hsum_bounds
  have hratio_ge : Real.exp ((n + 1 : ℝ) * (D - δ)) ≤
      (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real {x} /
        (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x} := by
    rw [← Real.le_log_iff_exp_le (div_pos hm1_pos hm2_pos)]
    exact hsum_bounds.1
  have hratio_le : (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real {x} /
      (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x} ≤
      Real.exp ((n + 1 : ℝ) * (D + δ)) := by
    rw [← Real.log_le_iff_le_exp (div_pos hm1_pos hm2_pos)]
    exact hsum_bounds.2
  rw [le_div_iff₀ hm2_pos] at hratio_ge
  rw [div_le_iff₀ hm2_pos] at hratio_le
  refine ⟨?_, ?_⟩
  · calc Real.exp (-((n + 1 : ℝ)) * (D + δ)) *
          (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real {x}
        ≤ Real.exp (-((n + 1 : ℝ)) * (D + δ)) *
            (Real.exp ((n + 1 : ℝ) * (D + δ)) *
              (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x}) :=
          mul_le_mul_of_nonneg_left hratio_le (Real.exp_nonneg _)
      _ = (Real.exp (-((n + 1 : ℝ)) * (D + δ)) * Real.exp ((n + 1 : ℝ) * (D + δ))) *
            (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x} := by ring
      _ = (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x} := by
          rw [← Real.exp_add]; ring_nf; simp
  · calc (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x}
        = (Real.exp (-((n + 1 : ℝ)) * (D - δ)) * Real.exp ((n + 1 : ℝ) * (D - δ))) *
            (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x} := by
          rw [← Real.exp_add]; ring_nf; simp
      _ = Real.exp (-((n + 1 : ℝ)) * (D - δ)) *
            (Real.exp ((n + 1 : ℝ) * (D - δ)) *
              (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x}) := by ring
      _ ≤ Real.exp (-((n + 1 : ℝ)) * (D - δ)) *
            (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real {x} :=
          mul_le_mul_of_nonneg_left hratio_ge (Real.exp_nonneg _)

private lemma tendsto_typeIError_llrTypicalSet {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P₁ P₂ : ProbabilityMeasure α)
    (hD : TauCeti.Probability.sanovRate P₂ P₁ < ∞) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ typeIError n P₁ (llrTypicalSet P₁ P₂ n δ)) atTop (𝓝 0) := by
  classical
  cases nonempty_fintype α
  set D := (TauCeti.Probability.sanovRate P₂ P₁).toReal
  let f : α → ℝ := fun a ↦ llrStep P₁ P₂ a - D
  have hsum_P1 : ∑ a : α, (P₁ : Measure α).real {a} = 1 := by
    have h1 : ∑ a : α, (P₁ : Measure α) {a} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  have hf_mean : ∑ a : α, (P₁ : Measure α).real {a} * f a = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, sum_real_mul_llrStep_eq_sanovRate P₁ P₂ hD,
      ← Finset.sum_mul, hsum_P1, one_mul, sub_self, D]
  let V : ℝ := ∑ a : α, (P₁ : Measure α).real {a} * (f a) ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hbound : ∀ n : ℕ, typeIError n P₁ (llrTypicalSet P₁ P₂ n δ) ≤
      V / ((n + 1 : ℝ) * δ ^ 2) := by
    intro n
    let m1 := Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)
    have hnull : m1 {x | ¬ ∀ i : Fin (n + 1), (P₁ : Measure α) {x i} ≠ 0} = 0 := by
      have hsub : {x : Fin (n + 1) → α | ¬ ∀ i : Fin (n + 1), (P₁ : Measure α) {x i} ≠ 0} =
          ⋃ i : Fin (n + 1), (fun x : Fin (n + 1) → α ↦ x i) ⁻¹'
            {a : α | (P₁ : Measure α) {a} = 0} := by
        ext x; simp
      rw [hsub]
      refine measure_iUnion_null fun i ↦ ?_
      have hmp := (measurePreserving_eval (fun _ : Fin (n + 1) ↦ (P₁ : Measure α)) i)
      dsimp only [m1]
      change (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α))
        (Function.eval i ⁻¹' {a : α | (P₁ : Measure α) {a} = 0}) = 0
      rw [hmp.measure_preimage (MeasurableSet.of_discrete.nullMeasurableSet)]
      have hfin : ({a : α | (P₁ : Measure α) {a} = 0} : Set α).Finite := Set.toFinite _
      rw [← hfin.coe_toFinset, ← sum_measure_singleton]
      exact Finset.sum_eq_zero fun a ha ↦ hfin.mem_toFinset.mp ha
    let S_bad : Finset (Fin (n + 1) → α) :=
      Finset.univ.filter fun x ↦
        δ < |(((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), llrStep P₁ P₂ (x i)) - D|
    have hcompl_sub : (llrTypicalSet P₁ P₂ n δ)ᶜ ⊆
        {x | ¬ ∀ i : Fin (n + 1), (P₁ : Measure α) {x i} ≠ 0} ∪ (S_bad : Set _) := by
      intro x hx
      simp only [llrTypicalSet, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hx
      simpa [S_bad] using hx
    have hmeas_le : m1 (llrTypicalSet P₁ P₂ n δ)ᶜ ≤ m1 (S_bad : Set _) := by
      calc m1 (llrTypicalSet P₁ P₂ n δ)ᶜ
          ≤ m1 ({x | ¬ ∀ i : Fin (n + 1), (P₁ : Measure α) {x i} ≠ 0} ∪ (S_bad : Set _)) :=
            measure_mono hcompl_sub
        _ ≤ m1 {x | ¬ ∀ i : Fin (n + 1), (P₁ : Measure α) {x i} ≠ 0} + m1 (S_bad : Set _) :=
            measure_union_le _ _
        _ = m1 (S_bad : Set _) := by rw [hnull, zero_add]
    have hreal_le : typeIError n P₁ (llrTypicalSet P₁ P₂ n δ) ≤ m1.real (S_bad : Set _) :=
      ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le
    have hcheb : m1.real (S_bad : Set _) ≤ V / ((n + 1 : ℝ) * δ ^ 2) := by
      have hn1_pos : (0 : ℝ) < n + 1 := by positivity
      have hn1_ne : (n + 1 : ℝ) ≠ 0 := hn1_pos.ne'
      have hsq_bound : ∀ x ∈ S_bad,
          δ ^ 2 ≤ (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (x i)) ^ 2 := by
        intro x hx
        have hlt : δ < |(((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), llrStep P₁ P₂ (x i)) - D| :=
          (Finset.mem_filter.mp hx).2
        have hrew : (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), llrStep P₁ P₂ (x i)) - D =
            ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (x i) := by
          simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_sub]
          field_simp; push_cast; ring
        rw [← hrew]
        exact (pow_le_pow_left₀ hδ.le hlt.le 2).trans_eq (sq_abs _)
      have hsum_bad : δ ^ 2 * m1.real (S_bad : Set _) ≤
          ∑ x : Fin (n + 1) → α,
            m1.real {x} * (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (x i)) ^ 2 := by
        rw [measureReal_def, ← sum_measure_singleton (μ := m1) (s := S_bad),
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.mul_sum]
        calc ∑ x ∈ S_bad, δ ^ 2 * m1.real {x}
            ≤ ∑ x ∈ S_bad,
                m1.real {x} * (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (x i)) ^ 2 :=
              Finset.sum_le_sum fun x hx ↦ by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left (hsq_bound x hx) measureReal_nonneg
          _ ≤ ∑ x : Fin (n + 1) → α,
                m1.real {x} * (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (x i)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                mul_nonneg measureReal_nonneg (sq_nonneg _)
      have hvar_eq : (∑ x : Fin (n + 1) → α,
            m1.real {x} * (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (x i)) ^ 2) =
          V / (n + 1 : ℝ) := by
        have hm1_prod : ∀ x : Fin (n + 1) → α,
            m1.real {x} = ∏ i : Fin (n + 1), (P₁ : Measure α).real {x i} := by
          intro x; rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl
        have hcross : ∀ (i j : Fin (n + 1)), i ≠ j →
            (∑ x : Fin (n + 1) → α, m1.real {x} * (f (x i) * f (x j))) = 0 := by
          intro i j hij
          let g : Fin (n + 1) → α → ℝ := fun k a ↦
            (P₁ : Measure α).real {a} * (if k = i then f a else if k = j then f a else 1)
          have hprod_g : ∀ x : Fin (n + 1) → α,
              m1.real {x} * (f (x i) * f (x j)) = ∏ k : Fin (n + 1), g k (x k) := by
            intro x
            rw [hm1_prod, Finset.prod_mul_distrib]
            congr 1
            have h1 :
                (∏ k : Fin (n + 1), (if k = i then f (x k) else if k = j then f (x k) else 1)) =
                  f (x i) * f (x j) := by
              rw [Finset.prod_eq_mul i j hij (fun k _ hk ↦ by simp [hk.1, hk.2])
                (by simp) (by simp)]
              simp [hij.symm]
            exact h1.symm
          simp_rw [hprod_g]
          rw [← Fintype.prod_sum]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp only [g, ↓reduceIte]
          exact hf_mean
        have hdiag : ∀ i : Fin (n + 1),
            (∑ x : Fin (n + 1) → α, m1.real {x} * (f (x i)) ^ 2) = V := by
          intro i
          let g : Fin (n + 1) → α → ℝ := fun k a ↦
            (P₁ : Measure α).real {a} * (if k = i then (f a) ^ 2 else 1)
          have hprod_g : ∀ x : Fin (n + 1) → α,
              m1.real {x} * (f (x i)) ^ 2 = ∏ k : Fin (n + 1), g k (x k) := by
            intro x
            rw [hm1_prod, Finset.prod_mul_distrib]
            congr 1
            have h1 : (∏ k : Fin (n + 1), (if k = i then (f (x k)) ^ 2 else 1)) =
                (f (x i)) ^ 2 := by
              rw [Finset.prod_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp)]
              simp
            exact h1.symm
          simp_rw [hprod_g]
          rw [← Fintype.prod_sum, Finset.prod_eq_single i
            (fun k _ hki ↦ by simp only [g, hki, ↓reduceIte, mul_one]; exact hsum_P1) (by simp)]
          simp [g, V]
        have hexpand : ∀ x : Fin (n + 1) → α,
            m1.real {x} * (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (x i)) ^ 2 =
              ((n + 1 : ℝ) ^ 2)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                m1.real {x} * (f (x i) * f (x j)) := by
          intro x
          rw [mul_pow, ← mul_assoc, mul_comm (m1.real {x}), mul_assoc, inv_pow, sq (∑ i, f (x i)),
            Finset.sum_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [hexpand]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hinner : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ∑ x : Fin (n + 1) → α,
              m1.real {x} * (f (x i) * f (x j))) = (n + 1 : ℝ) * V := by
          have h1 : ∀ i : Fin (n + 1),
              (∑ j : Fin (n + 1), ∑ x : Fin (n + 1) → α,
                m1.real {x} * (f (x i) * f (x j))) = V := by
            intro i
            rw [Finset.sum_eq_single i (fun j _ hji ↦ hcross i j hji.symm) (by simp)]
            simp_rw [← sq]
            exact hdiag i
          simp [Finset.sum_congr rfl fun i _ ↦ h1 i]
        have hswap : (∑ i : Fin (n + 1), ∑ x : Fin (n + 1) → α, ∑ j : Fin (n + 1),
              m1.real {x} * (f (x i) * f (x j))) = (n + 1 : ℝ) * V := by
          rw [← hinner]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        rw [hswap]
        field_simp
      rw [hvar_eq] at hsum_bad
      have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
      calc m1.real (S_bad : Set _)
          = (δ ^ 2 * m1.real (S_bad : Set _)) / δ ^ 2 := by field_simp
        _ ≤ (V / (n + 1 : ℝ)) / δ ^ 2 := div_le_div_of_nonneg_right hsum_bad hδ2.le
        _ = V / ((n + 1 : ℝ) * δ ^ 2) := div_div _ _ _
    exact hreal_le.trans hcheb
  have hrhs : Tendsto (fun n : ℕ ↦ V / ((n + 1 : ℝ) * δ ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ one_div (n + 1 : ℝ)
    have h2 : Tendsto (fun n : ℕ ↦ (V / δ ^ 2) * ((n + 1 : ℝ))⁻¹) atTop (𝓝 ((V / δ ^ 2) * 0)) :=
      tendsto_const_nhds.mul h1
    rw [mul_zero] at h2
    refine h2.congr fun n ↦ ?_
    field_simp
  exact squeeze_zero (fun n ↦ typeIError_nonneg n P₁ _) hbound hrhs

private lemma typeIIError_llrTypicalSet_le {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P₁ P₂ : ProbabilityMeasure α}
    (hD : TauCeti.Probability.sanovRate P₂ P₁ < ∞) (n : ℕ) (δ : ℝ) :
    typeIIError n P₂ (llrTypicalSet P₁ P₂ n δ) ≤
      Real.exp (-((n + 1 : ℝ)) * ((TauCeti.Probability.sanovRate P₂ P₁).toReal - δ)) := by
  classical
  cases nonempty_fintype α
  let S : Finset (Fin (n + 1) → α) := Finset.univ.filter (· ∈ llrTypicalSet P₁ P₂ n δ)
  have hS_coe : (S : Set (Fin (n + 1) → α)) = llrTypicalSet P₁ P₂ n δ := by ext; simp [S]
  have hle1 : (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real (S : Set _) ≤ 1 := by
    simpa [measureReal_def] using
      ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)) (s := S))
  rw [typeIIError, ← hS_coe, measureReal_def, ← sum_measure_singleton (s := S),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  calc ∑ x ∈ S, (Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)).real {x}
      ≤ ∑ x ∈ S, Real.exp (-((n + 1 : ℝ)) * ((TauCeti.Probability.sanovRate P₂ P₁).toReal - δ)) *
          (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real {x} :=
        Finset.sum_le_sum fun x hx ↦
          (pi_singleton_bounds_of_mem_llrTypicalSet hD n δ (Finset.mem_filter.mp hx).2).2
    _ = Real.exp (-((n + 1 : ℝ)) * ((TauCeti.Probability.sanovRate P₂ P₁).toReal - δ)) *
          (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real (S : Set _) := by
        simp_rw [measureReal_def]
        rw [← Finset.mul_sum, ← sum_measure_singleton (s := S),
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    _ ≤ Real.exp (-((n + 1 : ℝ)) * ((TauCeti.Probability.sanovRate P₂ P₁).toReal - δ)) * 1 :=
        mul_le_mul_of_nonneg_left hle1 (Real.exp_nonneg _)
    _ = Real.exp (-((n + 1 : ℝ)) * ((TauCeti.Probability.sanovRate P₂ P₁).toReal - δ)) := mul_one _

private lemma le_typeIIError_of_typeIError_le {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P₁ P₂ : ProbabilityMeasure α}
    (hD : TauCeti.Probability.sanovRate P₂ P₁ < ∞) {ε δ : ℝ}
    {n : ℕ} (hn_typ : typeIError n P₁ (llrTypicalSet P₁ P₂ n δ) ≤ (1 - ε) / 2)
    {B : Set (Fin (n + 1) → α)} (hB : typeIError n P₁ B ≤ ε) :
    ((1 - ε) / 2) *
        Real.exp (-((n + 1 : ℝ)) * ((TauCeti.Probability.sanovRate P₂ P₁).toReal + δ)) ≤
      typeIIError n P₂ B := by
  classical
  cases nonempty_fintype α
  let m1 := Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)
  let m2 := Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)
  let T := llrTypicalSet P₁ P₂ n δ
  have h1_sub : m1.real (B ∩ T) ≥ (1 - ε) / 2 := by
    have huniv : m1.real univ = 1 := probReal_univ
    have hcompl_eq : (B ∩ T)ᶜ = Bᶜ ∪ Tᶜ := Set.compl_inter B T
    have hunion : m1.real (Bᶜ ∪ Tᶜ) ≤ m1.real Bᶜ + m1.real Tᶜ :=
      measureReal_union_le Bᶜ Tᶜ
    have hBT : m1.real (B ∩ T) + m1.real (B ∩ T)ᶜ = 1 := by
      rw [← huniv, ← measureReal_add_measureReal_compl (MeasurableSet.of_discrete (s := B ∩ T))]
    have hB' : m1.real Bᶜ ≤ ε := hB
    have hT' : m1.real Tᶜ ≤ (1 - ε) / 2 := hn_typ
    linarith [show m1.real (B ∩ T)ᶜ ≤ m1.real Bᶜ + m1.real Tᶜ by rwa [hcompl_eq]]
  let S : Finset (Fin (n + 1) → α) := Finset.univ.filter (· ∈ B ∩ T)
  have hS_coe : (S : Set (Fin (n + 1) → α)) = B ∩ T := by ext; simp [S]
  have hBT_le_B : m2.real (B ∩ T) ≤ typeIIError n P₂ B :=
    measureReal_mono inter_subset_left
  have hsum_low : Real.exp (-((n + 1 : ℝ)) * ((TauCeti.Probability.sanovRate P₂ P₁).toReal + δ)) *
      m1.real (B ∩ T) ≤ m2.real (B ∩ T) := by
    rw [← hS_coe, measureReal_def, measureReal_def,
      ← sum_measure_singleton (μ := m1) (s := S),
      ← sum_measure_singleton (μ := m2) (s := S),
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx ↦
      (pi_singleton_bounds_of_mem_llrTypicalSet hD n δ (Finset.mem_filter.mp hx).2.2).1
  calc ((1 - ε) / 2) *
        Real.exp (-((n + 1 : ℝ)) * ((TauCeti.Probability.sanovRate P₂ P₁).toReal + δ))
      = Real.exp (-((n + 1 : ℝ)) * ((TauCeti.Probability.sanovRate P₂ P₁).toReal + δ)) *
          ((1 - ε) / 2) := mul_comm _ _
    _ ≤ Real.exp (-((n + 1 : ℝ)) * ((TauCeti.Probability.sanovRate P₂ P₁).toReal + δ)) *
          m1.real (B ∩ T) := mul_le_mul_of_nonneg_left h1_sub (Real.exp_nonneg _)
    _ ≤ m2.real (B ∩ T) := hsum_low
    _ ≤ typeIIError n P₂ B := hBT_le_B

/-- **Theorem 1 (Stein's Lemma — fixed-level error exponent)**: for any two probability
distributions $P_1, P_2$ on a finite alphabet $\alpha$ with finite Kullback–Leibler
divergence $D(P_1 \Vert P_2) < \infty$ and every Type I error level $\epsilon \in (0, 1)$,
$\lim_{n \to \infty} \frac{1}{n + 1} \log \beta_{n+1}^\epsilon = -D(P_1 \Vert P_2)$. -/
theorem steins_lemma_tendsto {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P₁ P₂ : ProbabilityMeasure α)
    (hD : TauCeti.Probability.sanovRate P₂ P₁ < ∞) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (minTypeIIError n P₁ P₂ ε))
      atTop (𝓝 (-(TauCeti.Probability.sanovRate P₂ P₁).toReal)) := by
  set D := (TauCeti.Probability.sanovRate P₂ P₁).toReal
  rw [Metric.tendsto_atTop]
  intro η hη
  set δ : ℝ := η / 2
  have hδ : 0 < δ := half_pos hη
  have hev1 : ∀ᶠ n : ℕ in atTop, typeIError n P₁ (llrTypicalSet P₁ P₂ n δ) ≤ ε :=
    (tendsto_order.mp (tendsto_typeIError_llrTypicalSet P₁ P₂ hD hδ)).2 ε hε0 |>.mono
      fun _ h ↦ h.le
  have hev2 : ∀ᶠ n : ℕ in atTop, typeIError n P₁ (llrTypicalSet P₁ P₂ n δ) ≤ (1 - ε) / 2 :=
    (tendsto_order.mp (tendsto_typeIError_llrTypicalSet P₁ P₂ hD hδ)).2 ((1 - ε) / 2)
      (by linarith) |>.mono fun _ h ↦ h.le
  have hev3 : ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℝ))⁻¹ * |Real.log ((1 - ε) / 2)| < δ := by
    have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * |Real.log ((1 - ε) / 2)|) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        |Real.log ((1 - ε) / 2)|
    exact (tendsto_order.mp hlim).2 δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1n, h2n, h3n⟩ := hN n hn
  have hn1_pos : (0 : ℝ) < n + 1 := by positivity
  have hlow_beta : ((1 - ε) / 2) * Real.exp (-((n + 1 : ℝ)) * (D + δ)) ≤
      minTypeIIError n P₁ P₂ ε := by
    refine le_csInf ⟨typeIIError n P₂ (llrTypicalSet P₁ P₂ n δ),
      ⟨llrTypicalSet P₁ P₂ n δ, h1n, rfl⟩⟩ ?_
    rintro b ⟨B, hB, rfl⟩
    exact le_typeIIError_of_typeIError_le hD h2n hB
  have hupp_beta : minTypeIIError n P₁ P₂ ε ≤ Real.exp (-((n + 1 : ℝ)) * (D - δ)) :=
    (minTypeIIError_le_of_typeIError_le n P₁ P₂ h1n).trans
      (typeIIError_llrTypicalSet_le hD n δ)
  have hbeta_pos : 0 < minTypeIIError n P₁ P₂ ε :=
    lt_of_lt_of_le (mul_pos (by linarith) (Real.exp_pos _)) hlow_beta
  have hlog_low := Real.log_le_log (mul_pos (by linarith) (Real.exp_pos _)) hlow_beta
  have hlog_upp := Real.log_le_log hbeta_pos hupp_beta
  rw [Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp] at hlog_low
  rw [Real.log_exp] at hlog_upp
  have hdiv_low := mul_le_mul_of_nonneg_left hlog_low (inv_nonneg.mpr hn1_pos.le)
  have hdiv_upp := mul_le_mul_of_nonneg_left hlog_upp (inv_nonneg.mpr hn1_pos.le)
  have hn1_ne : (n + 1 : ℝ) ≠ 0 := hn1_pos.ne'
  rw [mul_add, neg_mul, mul_neg, inv_mul_cancel_left₀ hn1_ne] at hdiv_low
  rw [neg_mul, mul_neg, inv_mul_cancel_left₀ hn1_ne] at hdiv_upp
  rw [Real.dist_eq, abs_lt]
  have habs_low : -|Real.log ((1 - ε) / 2)| ≤ Real.log ((1 - ε) / 2) := neg_abs_le _
  have hmul_abs : -(((n + 1 : ℝ))⁻¹ * |Real.log ((1 - ε) / 2)|) ≤
      ((n + 1 : ℝ))⁻¹ * Real.log ((1 - ε) / 2) := by
    have := mul_le_mul_of_nonneg_left habs_low (inv_nonneg.mpr hn1_pos.le)
    linarith
  have hδ_eq : δ = η / 2 := rfl
  refine ⟨by linarith, by linarith⟩

/-- **Theorem 1 (Stein's Lemma — double limit $\epsilon \to 0^+$)**: for any two probability
distributions $P_1, P_2$ on a finite alphabet $\alpha$ with $D(P_1 \Vert P_2) < \infty$,
$\lim_{\epsilon \to 0^+} \lim_{n \to \infty} \frac{1}{n + 1} \log \beta_{n+1}^\epsilon =
-D(P_1 \Vert P_2)$. -/
theorem steins_lemma_double_limit {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P₁ P₂ : ProbabilityMeasure α)
    (hD : TauCeti.Probability.sanovRate P₂ P₁ < ∞) :
    Tendsto (fun ε : ℝ ↦ limUnder atTop
        (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (minTypeIIError n P₁ P₂ ε)))
      (𝓝[>] 0) (𝓝 (-(TauCeti.Probability.sanovRate P₂ P₁).toReal)) := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      limUnder atTop (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (minTypeIIError n P₁ P₂ ε)) =
        -(TauCeti.Probability.sanovRate P₂ P₁).toReal := by
    have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hIoo] with ε hε
    exact (steins_lemma_tendsto P₁ P₂ hD hε.1 (by linarith [hε.2])).limUnder_eq
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

end SteinsLemma

/-! ### 2. Chernoff Information and Asymptotic Bayesian Error Exponent -/

section ChernoffBound

/-- Overall Bayesian error probability $P_e^{n+1}(A) = \pi_1 \alpha_{n+1}(A) + \pi_2 \beta_{n+1}(A)$
for priors $\pi_1, \pi_2$ and acceptance region $A \subseteq \alpha^{n+1}$ (Eq. 5). -/
noncomputable def bayesianError {α : Type*} [MeasurableSpace α] (n : ℕ) (π₁ π₂ : ℝ)
    (P₁ P₂ : ProbabilityMeasure α) (A : Set (Fin (n + 1) → α)) : ℝ :=
  π₁ * typeIError n P₁ A + π₂ * typeIIError n P₂ A

/-- Minimum Bayesian error probability $\min_{A \subseteq \alpha^{n+1}} P_e^{n+1}(A)$. -/
noncomputable def minBayesianError {α : Type*} [MeasurableSpace α] (n : ℕ) (π₁ π₂ : ℝ)
    (P₁ P₂ : ProbabilityMeasure α) : ℝ :=
  sInf { e : ℝ | ∃ A : Set (Fin (n + 1) → α), bayesianError n π₁ π₂ P₁ P₂ A = e }

/-- Hellinger / Chernoff partition sum
$Z_\lambda(P_1, P_2) = \sum_{a \in \alpha} P_1(\{a\})^\lambda P_2(\{a\})^{1 - \lambda}$. -/
noncomputable def chernoffIntegral {α : Type*} [Fintype α] [MeasurableSpace α]
    (P₁ P₂ : ProbabilityMeasure α) (t : ℝ) : ℝ :=
  ∑ a : α, ((P₁ : Measure α).real {a}) ^ t * ((P₂ : Measure α).real {a}) ^ (1 - t)

/-- Positivity of `chernoffIntegral` whenever $P_1$ and $P_2$ charge every atom. -/
theorem chernoffIntegral_pos_of_pos {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    (P₁ P₂ : ProbabilityMeasure α)
    (hP₁ : ∀ a : α, (P₁ : Measure α) {a} ≠ 0) (hP₂ : ∀ a : α, (P₂ : Measure α) {a} ≠ 0)
    (t : ℝ) : 0 < chernoffIntegral P₁ P₂ t := by
  refine Finset.sum_pos (fun a _ ↦ ?_) Finset.univ_nonempty
  have h1 : 0 < (P₁ : Measure α).real {a} := ENNReal.toReal_pos (hP₁ a) (measure_ne_top _ _)
  have h2 : 0 < (P₂ : Measure α).real {a} := ENNReal.toReal_pos (hP₂ a) (measure_ne_top _ _)
  exact mul_pos (Real.rpow_pos_of_pos h1 t) (Real.rpow_pos_of_pos h2 (1 - t))

/-- Geometric-mixture (Chernoff-tilted) distribution $P_\lambda$ with weights proportional to
$P_1(x)^\lambda P_2(x)^{1 - \lambda}$ (Eq. 7). -/
noncomputable def tiltedMix {α : Type*} [Fintype α] [MeasurableSpace α]
    (P₁ P₂ : ProbabilityMeasure α) (t : ℝ)
    (ht : 0 < chernoffIntegral P₁ P₂ t) : ProbabilityMeasure α :=
  (PMF.ofFintype (fun a : α ↦ ENNReal.ofReal
    (((P₁ : Measure α).real {a}) ^ t * ((P₂ : Measure α).real {a}) ^ (1 - t) /
      chernoffIntegral P₁ P₂ t)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦
        div_nonneg (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
          (Real.rpow_nonneg measureReal_nonneg _)) ht.le),
      ← Finset.sum_div, ← chernoffIntegral, div_self ht.ne',
      ENNReal.ofReal_one])).toMeasure.toProbabilityMeasure

/-- Chernoff information $D^*(P_1, P_2) = \sup_{\lambda \in [0, 1]} (-\log Z_\lambda(P_1, P_2))$. -/
noncomputable def chernoffInfo {α : Type*} [Fintype α] [MeasurableSpace α]
    (P₁ P₂ : ProbabilityMeasure α) : ℝ :=
  sSup { r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, r = -Real.log (chernoffIntegral P₁ P₂ t) }

private lemma tiltedMix_real_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P₁ P₂ : ProbabilityMeasure α) (t : ℝ)
    (ht : 0 < chernoffIntegral P₁ P₂ t) (a : α) :
    (tiltedMix P₁ P₂ t ht : Measure α).real {a} =
      ((P₁ : Measure α).real {a}) ^ t * ((P₂ : Measure α).real {a}) ^ (1 - t) /
        chernoffIntegral P₁ P₂ t := by
  rw [tiltedMix, measureReal_def, Measure.coe_toProbabilityMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_nonneg measureReal_nonneg _)) ht.le)]

private lemma tiltedMix_zero {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P₁ P₂ : ProbabilityMeasure α)
    (hP₂ : ∀ a : α, (P₂ : Measure α) {a} ≠ 0) :
    tiltedMix P₁ P₂ 0 (by
      refine Finset.sum_pos (fun a _ ↦ ?_) Finset.univ_nonempty
      have h2 : 0 < (P₂ : Measure α).real {a} := ENNReal.toReal_pos (hP₂ a) (measure_ne_top _ _)
      simpa using h2) = P₂ := by
  have hsum_P2 : ∑ a : α, (P₂ : Measure α).real {a} = 1 := by
    have h1 : ∑ a : α, (P₂ : Measure α) {a} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton fun a ↦ ?_)
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  have hZ0 : chernoffIntegral P₁ P₂ 0 = 1 := by simpa [chernoffIntegral] using hsum_P2
  have h0_pos : 0 < chernoffIntegral P₁ P₂ 0 := by linarith
  have h1 := tiltedMix_real_singleton P₁ P₂ 0 h0_pos a
  rw [measureReal_def, measureReal_def, hZ0, div_one] at h1
  simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one] at h1
  exact h1

private lemma tiltedMix_one {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P₁ P₂ : ProbabilityMeasure α)
    (hP₁ : ∀ a : α, (P₁ : Measure α) {a} ≠ 0) :
    tiltedMix P₁ P₂ 1 (by
      refine Finset.sum_pos (fun a _ ↦ ?_) Finset.univ_nonempty
      have h1 : 0 < (P₁ : Measure α).real {a} := ENNReal.toReal_pos (hP₁ a) (measure_ne_top _ _)
      simpa using h1) = P₁ := by
  have hsum_P1 : ∑ a : α, (P₁ : Measure α).real {a} = 1 := by
    have h1 : ∑ a : α, (P₁ : Measure α) {a} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton fun a ↦ ?_)
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  have hZ1 : chernoffIntegral P₁ P₂ 1 = 1 := by simpa [chernoffIntegral] using hsum_P1
  have h1_pos : 0 < chernoffIntegral P₁ P₂ 1 := by linarith
  have h1 := tiltedMix_real_singleton P₁ P₂ 1 h1_pos a
  rw [measureReal_def, measureReal_def, hZ1, div_one] at h1
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at h1
  exact h1

private lemma finite_kl_nonneg_of_pos {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 < q a) (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) :
    0 ≤ ∑ a : α, p a * Real.log (p a / q a) := by
  calc (0 : ℝ) = ∑ a : α, (p a - q a) := by rw [Finset.sum_sub_distrib, hp1, hq1, sub_self]
    _ ≤ ∑ a : α, p a * Real.log (p a / q a) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rcases eq_or_lt_of_le (hp a) with hp0 | hp_pos
        · rw [← hp0]; simp [(hq a).le]
        · have hlog := Real.log_le_sub_one_of_pos (div_pos (hq a) hp_pos)
          have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
          have hlog_inv : Real.log (q a / p a) = -Real.log (p a / q a) := by
            rw [← Real.log_inv, inv_div]
          rw [hlog_inv] at hmul
          have hp_ne : p a ≠ 0 := hp_pos.ne'
          have hsimp : p a * (q a / p a - 1) = q a - p a := by field_simp
          linarith

private lemma sanovRate_tiltedMix_identities {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P₁ P₂ : ProbabilityMeasure α)
    (hP₁ : ∀ a : α, (P₁ : Measure α) {a} ≠ 0) (hP₂ : ∀ a : α, (P₂ : Measure α) {a} ≠ 0)
    (t : ℝ) :
    let ht := chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t
    let Pt := tiltedMix P₁ P₂ t ht
    let E_llr := ∑ a : α, (Pt : Measure α).real {a} *
      Real.log ((P₁ : Measure α).real {a} / (P₂ : Measure α).real {a})
    (TauCeti.Probability.sanovRate P₁ Pt).toReal =
      (t - 1) * E_llr - Real.log (chernoffIntegral P₁ P₂ t) ∧
    (TauCeti.Probability.sanovRate P₂ Pt).toReal =
      t * E_llr - Real.log (chernoffIntegral P₁ P₂ t) := by
  intro ht Pt E_llr
  have hsum_Pt : ∑ a : α, (Pt : Measure α).real {a} = 1 := by
    have h1 : ∑ a : α, (Pt : Measure α) {a} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
  have hrate_eq : ∀ (Q : ProbabilityMeasure α), (∀ a, (Q : Measure α) {a} ≠ 0) →
      (TauCeti.Probability.sanovRate Q Pt).toReal =
        ∑ a : α, (Pt : Measure α).real {a} *
          Real.log ((Pt : Measure α).real {a} / (Q : Measure α).real {a}) := by
    intro Q hQ
    rw [TauCeti.Probability.sanovRate_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ]
    simp only [probReal_univ, add_sub_cancel_right]
    have hsum_Q : ∑ a : α, (Q : Measure α).real {a} = 1 := by
      have h1 : ∑ a : α, (Q : Measure α) {a} = 1 := by
        rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
      rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
    exact ENNReal.toReal_ofReal (finite_kl_nonneg_of_pos (fun _ ↦ measureReal_nonneg)
      (fun a ↦ ENNReal.toReal_pos (hQ a) (measure_ne_top _ _)) hsum_Pt hsum_Q)
  rw [hrate_eq P₁ hP₁, hrate_eq P₂ hP₂]
  refine ⟨?_, ?_⟩
  · have hterm : ∀ a ∈ (Finset.univ : Finset α),
        (Pt : Measure α).real {a} *
          Real.log ((Pt : Measure α).real {a} / (P₁ : Measure α).real {a}) =
        (t - 1) * ((Pt : Measure α).real {a} *
          Real.log ((P₁ : Measure α).real {a} / (P₂ : Measure α).real {a})) -
        (Pt : Measure α).real {a} * Real.log (chernoffIntegral P₁ P₂ t) := by
      intro a _
      have h1a : 0 < (P₁ : Measure α).real {a} := ENNReal.toReal_pos (hP₁ a) (measure_ne_top _ _)
      have h2a : 0 < (P₂ : Measure α).real {a} := ENNReal.toReal_pos (hP₂ a) (measure_ne_top _ _)
      have hPta_val : (Pt : Measure α).real {a} =
          ((P₁ : Measure α).real {a}) ^ t * ((P₂ : Measure α).real {a}) ^ (1 - t) /
            chernoffIntegral P₁ P₂ t := tiltedMix_real_singleton P₁ P₂ t ht a
      have hratio : ((Pt : Measure α).real {a}) / ((P₁ : Measure α).real {a}) =
          (((P₁ : Measure α).real {a} / (P₂ : Measure α).real {a}) ^ (t - 1)) /
            chernoffIntegral P₁ P₂ t := by
        rw [hPta_val, Real.div_rpow h1a.le h2a.le, Real.rpow_sub h1a, Real.rpow_one]
        have h1ne : (P₁ : Measure α).real {a} ≠ 0 := h1a.ne'
        have hr2 : ((P₂ : Measure α).real {a}) ^ (1 - t) =
            (((P₂ : Measure α).real {a}) ^ (t - 1))⁻¹ := by
          rw [show (1 - t : ℝ) = -(t - 1) by ring, Real.rpow_neg h2a.le]
        rw [hr2]
        field_simp
      rw [hratio, Real.log_div (by positivity) ht.ne', Real.log_rpow (div_pos h1a h2a)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hsum_Pt, one_mul]
  · have hterm : ∀ a ∈ (Finset.univ : Finset α),
        (Pt : Measure α).real {a} *
          Real.log ((Pt : Measure α).real {a} / (P₂ : Measure α).real {a}) =
        t * ((Pt : Measure α).real {a} *
          Real.log ((P₁ : Measure α).real {a} / (P₂ : Measure α).real {a})) -
        (Pt : Measure α).real {a} * Real.log (chernoffIntegral P₁ P₂ t) := by
      intro a _
      have h1a : 0 < (P₁ : Measure α).real {a} := ENNReal.toReal_pos (hP₁ a) (measure_ne_top _ _)
      have h2a : 0 < (P₂ : Measure α).real {a} := ENNReal.toReal_pos (hP₂ a) (measure_ne_top _ _)
      have hPta_val : (Pt : Measure α).real {a} =
          ((P₁ : Measure α).real {a}) ^ t * ((P₂ : Measure α).real {a}) ^ (1 - t) /
            chernoffIntegral P₁ P₂ t := tiltedMix_real_singleton P₁ P₂ t ht a
      have hratio : ((Pt : Measure α).real {a}) / ((P₂ : Measure α).real {a}) =
          (((P₁ : Measure α).real {a} / (P₂ : Measure α).real {a}) ^ t) /
            chernoffIntegral P₁ P₂ t := by
        rw [hPta_val, Real.div_rpow h1a.le h2a.le, Real.rpow_sub h2a, Real.rpow_one]
        have h2ne : (P₂ : Measure α).real {a} ≠ 0 := h2a.ne'
        have hZne : chernoffIntegral P₁ P₂ t ≠ 0 := ht.ne'
        field_simp
      rw [hratio, Real.log_div (by positivity) ht.ne', Real.log_rpow (div_pos h1a h2a)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hsum_Pt, one_mul]

/-- **Chernoff Saddle-Point Theorem**: for two distinct strictly positive distributions
$P_1 \ne P_2$ on a nonempty finite alphabet $\alpha$, there exists a saddle-point exponent
$\lambda^* \in (0, 1)$ such that
$D(P_{\lambda^*} \Vert P_1) = D(P_{\lambda^*} \Vert P_2) = D^*(P_1, P_2)$. -/
theorem exists_chernoff_saddle {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P₁ P₂ : ProbabilityMeasure α) (hne : P₁ ≠ P₂)
    (hP₁ : ∀ a : α, (P₁ : Measure α) {a} ≠ 0) (hP₂ : ∀ a : α, (P₂ : Measure α) {a} ≠ 0) :
    ∃ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧
      let ht := chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t
      (TauCeti.Probability.sanovRate P₁ (tiltedMix P₁ P₂ t ht)).toReal = chernoffInfo P₁ P₂ ∧
      (TauCeti.Probability.sanovRate P₂ (tiltedMix P₁ P₂ t ht)).toReal = chernoffInfo P₁ P₂ := by
  let g : ℝ → ℝ := fun t ↦
    let ht := chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t
    (TauCeti.Probability.sanovRate P₂ (tiltedMix P₁ P₂ t ht)).toReal -
      (TauCeti.Probability.sanovRate P₁ (tiltedMix P₁ P₂ t ht)).toReal
  have hg_eq : ∀ t : ℝ, g t = ∑ a : α,
      (tiltedMix P₁ P₂ t (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t) : Measure α).real {a} *
        Real.log ((P₁ : Measure α).real {a} / (P₂ : Measure α).real {a}) := by
    intro t
    have hid := sanovRate_tiltedMix_identities P₁ P₂ hP₁ hP₂ t
    dsimp only [g]
    linarith [hid.1, hid.2]
  have hg_cont : Continuous g := by
    have hZ_cont : Continuous (chernoffIntegral P₁ P₂) := by
      refine continuous_finsetSum Finset.univ fun a _ ↦ ?_
      have h1 : 0 < (P₁ : Measure α).real {a} := ENNReal.toReal_pos (hP₁ a) (measure_ne_top _ _)
      have h2 : 0 < (P₂ : Measure α).real {a} := ENNReal.toReal_pos (hP₂ a) (measure_ne_top _ _)
      exact (Real.continuous_const_rpow h1.ne').mul
        ((Real.continuous_const_rpow h2.ne').comp (continuous_const.sub continuous_id))
    rw [funext hg_eq]
    refine continuous_finsetSum Finset.univ fun a _ ↦ ?_
    have h1 : 0 < (P₁ : Measure α).real {a} := ENNReal.toReal_pos (hP₁ a) (measure_ne_top _ _)
    have h2 : 0 < (P₂ : Measure α).real {a} := ENNReal.toReal_pos (hP₂ a) (measure_ne_top _ _)
    have hnum_cont : Continuous (fun t : ℝ ↦
        ((P₁ : Measure α).real {a}) ^ t * ((P₂ : Measure α).real {a}) ^ (1 - t)) :=
      (Real.continuous_const_rpow h1.ne').mul
        ((Real.continuous_const_rpow h2.ne').comp (continuous_const.sub continuous_id))
    simp only [tiltedMix_real_singleton]
    exact (hnum_cont.div hZ_cont fun t ↦ (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t).ne').mul
      continuous_const
  have hg0 : g 0 < 0 := by
    dsimp only [g]
    have hP0 : tiltedMix P₁ P₂ 0 (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ 0) = P₂ :=
      tiltedMix_zero P₁ P₂ hP₂
    rw [hP0, TauCeti.Probability.sanovRate_self, ENNReal.toReal_zero, zero_sub, neg_lt_zero]
    have hpos : 0 < TauCeti.Probability.sanovRate P₁ P₂ :=
      pos_iff_ne_zero.mpr (mt TauCeti.Probability.sanovRate_eq_zero_iff.mp hne.symm)
    have hlt : TauCeti.Probability.sanovRate P₁ P₂ < ∞ := by
      rw [TauCeti.Probability.sanovRate_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hP₁]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  have hg1 : 0 < g 1 := by
    dsimp only [g]
    have hP1 : tiltedMix P₁ P₂ 1 (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ 1) = P₁ :=
      tiltedMix_one P₁ P₂ hP₁
    rw [hP1, TauCeti.Probability.sanovRate_self, ENNReal.toReal_zero, sub_zero]
    have hpos : 0 < TauCeti.Probability.sanovRate P₂ P₁ :=
      pos_iff_ne_zero.mpr (mt TauCeti.Probability.sanovRate_eq_zero_iff.mp hne)
    have hlt : TauCeti.Probability.sanovRate P₂ P₁ < ∞ := by
      rw [TauCeti.Probability.sanovRate_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hP₂]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  obtain ⟨t_star, ht_mem, ht_zero⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn
    ⟨hg0.le, hg1.le⟩
  have ht_Ioo : t_star ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · by_contra h0
      have h0' : t_star = 0 := le_antisymm (not_lt.mp h0) ht_mem.1
      rw [h0'] at ht_zero; linarith
    · by_contra h1
      have h1' : t_star = 1 := le_antisymm ht_mem.2 (not_lt.mp h1)
      rw [h1'] at ht_zero; linarith
  have hid_star := sanovRate_tiltedMix_identities P₁ P₂ hP₁ hP₂ t_star
  have hE_zero : ∑ a : α,
      (tiltedMix P₁ P₂ t_star (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t_star) : Measure α).real
        {a} * Real.log ((P₁ : Measure α).real {a} / (P₂ : Measure α).real {a}) = 0 := by
    rw [← hg_eq t_star]; exact ht_zero
  have hD1_eq : (TauCeti.Probability.sanovRate P₁
      (tiltedMix P₁ P₂ t_star (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t_star))).toReal =
      -Real.log (chernoffIntegral P₁ P₂ t_star) := by
    have h1 := hid_star.1; rw [hE_zero] at h1; linarith
  have hD2_eq : (TauCeti.Probability.sanovRate P₂
      (tiltedMix P₁ P₂ t_star (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t_star))).toReal =
      -Real.log (chernoffIntegral P₁ P₂ t_star) := by
    have h2 := hid_star.2; rw [hE_zero] at h2; linarith
  have hinfo_eq : chernoffInfo P₁ P₂ = -Real.log (chernoffIntegral P₁ P₂ t_star) := by
    refine le_antisymm ?_ (le_csSup ?_ ⟨t_star, ht_mem, rfl⟩)
    · refine csSup_le ⟨-Real.log (chernoffIntegral P₁ P₂ t_star), ⟨t_star, ht_mem, rfl⟩⟩ ?_
      rintro r ⟨t, -, rfl⟩
      set Pt_star := tiltedMix P₁ P₂ t_star (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t_star)
      set Pt := tiltedMix P₁ P₂ t (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t)
      have hsum_star : ∑ a : α, (Pt_star : Measure α).real {a} = 1 := by
        have h1 : ∑ a : α, (Pt_star : Measure α) {a} = 1 := by
          rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
        rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
      have hsum_t : ∑ a : α, (Pt : Measure α).real {a} = 1 := by
        have h1 : ∑ a : α, (Pt : Measure α) {a} = 1 := by
          rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
        rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
      have hPt_pos : ∀ a : α, 0 < (Pt : Measure α).real {a} := by
        intro a
        rw [tiltedMix_real_singleton]
        have h1a : 0 < (P₁ : Measure α).real {a} := ENNReal.toReal_pos (hP₁ a) (measure_ne_top _ _)
        have h2a : 0 < (P₂ : Measure α).real {a} := ENNReal.toReal_pos (hP₂ a) (measure_ne_top _ _)
        exact div_pos (mul_pos (Real.rpow_pos_of_pos h1a t) (Real.rpow_pos_of_pos h2a (1 - t)))
          (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t)
      have hkl_nn := finite_kl_nonneg_of_pos (fun _ ↦ measureReal_nonneg) hPt_pos hsum_star hsum_t
      have hkl_id : (∑ a : α, (Pt_star : Measure α).real {a} *
            Real.log ((Pt_star : Measure α).real {a} / (Pt : Measure α).real {a})) =
          Real.log (chernoffIntegral P₁ P₂ t) - Real.log (chernoffIntegral P₁ P₂ t_star) := by
        have hterm : ∀ a ∈ (Finset.univ : Finset α),
            (Pt_star : Measure α).real {a} *
              Real.log ((Pt_star : Measure α).real {a} / (Pt : Measure α).real {a}) =
            (t_star - t) * ((Pt_star : Measure α).real {a} *
              Real.log ((P₁ : Measure α).real {a} / (P₂ : Measure α).real {a})) +
            (Pt_star : Measure α).real {a} *
              (Real.log (chernoffIntegral P₁ P₂ t) - Real.log (chernoffIntegral P₁ P₂ t_star)) := by
          intro a _
          have h1a : 0 < (P₁ : Measure α).real {a} :=
            ENNReal.toReal_pos (hP₁ a) (measure_ne_top _ _)
          have h2a : 0 < (P₂ : Measure α).real {a} :=
            ENNReal.toReal_pos (hP₂ a) (measure_ne_top _ _)
          have hZt := chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t
          have hZs := chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t_star
          have hr2_div : ((P₂ : Measure α).real {a}) ^ (1 - t_star) /
              ((P₂ : Measure α).real {a}) ^ (1 - t) =
              (((P₂ : Measure α).real {a}) ^ (t_star - t))⁻¹ := by
            rw [← Real.rpow_sub h2a, show (1 - t_star) - (1 - t) = -(t_star - t) by ring,
              Real.rpow_neg h2a.le]
          have hratio : (Pt_star : Measure α).real {a} / (Pt : Measure α).real {a} =
              (((P₁ : Measure α).real {a} / (P₂ : Measure α).real {a}) ^ (t_star - t)) *
                (chernoffIntegral P₁ P₂ t / chernoffIntegral P₁ P₂ t_star) := by
            simp only [Pt_star, Pt, tiltedMix_real_singleton]
            rw [Real.div_rpow h1a.le h2a.le, Real.rpow_sub h1a]
            have hZt_ne : chernoffIntegral P₁ P₂ t ≠ 0 := hZt.ne'
            have hZs_ne : chernoffIntegral P₁ P₂ t_star ≠ 0 := hZs.ne'
            have hrpow1_ne : ((P₁ : Measure α).real {a}) ^ t ≠ 0 :=
              (Real.rpow_pos_of_pos h1a t).ne'
            have hrpow2_ne : ((P₂ : Measure α).real {a}) ^ (1 - t) ≠ 0 :=
              (Real.rpow_pos_of_pos h2a (1 - t)).ne'
            calc ((P₁ : Measure α).real {a}) ^ t_star * ((P₂ : Measure α).real {a}) ^ (1 - t_star) /
                  chernoffIntegral P₁ P₂ t_star /
                  (((P₁ : Measure α).real {a}) ^ t * ((P₂ : Measure α).real {a}) ^ (1 - t) /
                    chernoffIntegral P₁ P₂ t)
                = (((P₁ : Measure α).real {a}) ^ t_star / ((P₁ : Measure α).real {a}) ^ t) *
                  (((P₂ : Measure α).real {a}) ^ (1 - t_star) /
                    ((P₂ : Measure α).real {a}) ^ (1 - t)) *
                  (chernoffIntegral P₁ P₂ t / chernoffIntegral P₁ P₂ t_star) := by field_simp
              _ = (((P₁ : Measure α).real {a}) ^ t_star / ((P₁ : Measure α).real {a}) ^ t) /
                  ((P₂ : Measure α).real {a}) ^ (t_star - t) *
                  (chernoffIntegral P₁ P₂ t / chernoffIntegral P₁ P₂ t_star) := by
                  rw [hr2_div, div_eq_mul_inv, ← div_eq_mul_inv]
          rw [hratio, Real.log_mul (by positivity) (div_pos hZt hZs).ne',
            Real.log_rpow (div_pos h1a h2a), Real.log_div hZt.ne' hZs.ne']
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hsum_star, one_mul]
        have hE0 : (∑ a : α, (Pt_star : Measure α).real {a} *
            Real.log ((P₁ : Measure α).real {a} / (P₂ : Measure α).real {a})) = 0 := hE_zero
        rw [hE0]; ring
      linarith
    · let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun a : α ↦
        min ((P₁ : Measure α).real {a}) ((P₂ : Measure α).real {a})
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro a _
        exact lt_min (ENNReal.toReal_pos (hP₁ a) (measure_ne_top _ _))
          (ENNReal.toReal_pos (hP₂ a) (measure_ne_top _ _))
      refine ⟨-Real.log m, ?_⟩
      rintro r ⟨t, ht_icc, rfl⟩
      obtain ⟨a₀, _⟩ := Finset.univ_nonempty (α := α)
      have hm_le_a₀ : m ≤ min ((P₁ : Measure α).real {a₀}) ((P₂ : Measure α).real {a₀}) :=
        Finset.inf'_le _ (Finset.mem_univ a₀)
      have h1a₀ : 0 < (P₁ : Measure α).real {a₀} :=
        ENNReal.toReal_pos (hP₁ a₀) (measure_ne_top _ _)
      have h2a₀ : 0 < (P₂ : Measure α).real {a₀} :=
        ENNReal.toReal_pos (hP₂ a₀) (measure_ne_top _ _)
      have hmin_le_rpow :
          min ((P₁ : Measure α).real {a₀}) ((P₂ : Measure α).real {a₀}) ≤
            ((P₁ : Measure α).real {a₀}) ^ t * ((P₂ : Measure α).real {a₀}) ^ (1 - t) := by
        by_cases h12 : (P₁ : Measure α).real {a₀} ≤ (P₂ : Measure α).real {a₀}
        · rw [min_eq_left h12]
          calc (P₁ : Measure α).real {a₀}
              = ((P₁ : Measure α).real {a₀}) ^ t * ((P₁ : Measure α).real {a₀}) ^ (1 - t) := by
                  rw [← Real.rpow_add h1a₀, add_sub_cancel, Real.rpow_one]
            _ ≤ ((P₁ : Measure α).real {a₀}) ^ t * ((P₂ : Measure α).real {a₀}) ^ (1 - t) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow h1a₀.le h12 (sub_nonneg.mpr ht_icc.2))
                    (Real.rpow_nonneg h1a₀.le t)
        · rw [min_eq_right (not_le.mp h12).le]
          calc (P₂ : Measure α).real {a₀}
              = ((P₂ : Measure α).real {a₀}) ^ t * ((P₂ : Measure α).real {a₀}) ^ (1 - t) := by
                  rw [← Real.rpow_add h2a₀, add_sub_cancel, Real.rpow_one]
            _ ≤ ((P₁ : Measure α).real {a₀}) ^ t * ((P₂ : Measure α).real {a₀}) ^ (1 - t) :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow h2a₀.le (not_le.mp h12).le ht_icc.1)
                    (Real.rpow_nonneg h2a₀.le (1 - t))
      have hm_le_Z : m ≤ chernoffIntegral P₁ P₂ t :=
        (hm_le_a₀.trans hmin_le_rpow).trans
          (Finset.single_le_sum (fun a _ ↦
            mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
              (Real.rpow_nonneg measureReal_nonneg _)) (Finset.mem_univ a₀))
      exact neg_le_neg (Real.log_le_log hm_pos hm_le_Z)
  exact ⟨t_star, ht_Ioo, hD1_eq.trans hinfo_eq.symm, hD2_eq.trans hinfo_eq.symm⟩

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (t : ℝ) :
    (∏ i ∈ s, f i) ^ t = ∏ i ∈ s, (f i) ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma minBayesianError_le_exp_chernoff {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) {π₁ π₂ : ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    (P₁ P₂ : ProbabilityMeasure α) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht_pos : 0 < chernoffIntegral P₁ P₂ t) :
    minBayesianError n π₁ π₂ P₁ P₂ ≤
      π₁ ^ t * π₂ ^ (1 - t) *
        Real.exp (-((n + 1 : ℝ)) * (-Real.log (chernoffIntegral P₁ P₂ t))) := by
  classical
  let m1 := Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)
  let m2 := Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)
  let A_opt : Set (Fin (n + 1) → α) := {x | π₂ * m2.real {x} ≤ π₁ * m1.real {x}}
  have hle_inf : minBayesianError n π₁ π₂ P₁ P₂ ≤ bayesianError n π₁ π₂ P₁ P₂ A_opt :=
    csInf_le ⟨0, by
      rintro e ⟨A, rfl⟩
      exact add_nonneg (mul_nonneg hπ₁.le (typeIError_nonneg n P₁ A))
        (mul_nonneg hπ₂.le (typeIIError_nonneg n P₂ A))⟩ ⟨A_opt, rfl⟩
  let S1 : Finset (Fin (n + 1) → α) := Finset.univ.filter (· ∈ A_optᶜ)
  let S2 : Finset (Fin (n + 1) → α) := Finset.univ.filter (· ∈ A_opt)
  have hS1_coe : (S1 : Set (Fin (n + 1) → α)) = A_optᶜ := by ext; simp [S1]
  have hS2_coe : (S2 : Set (Fin (n + 1) → α)) = A_opt := by ext; simp [S2]
  have herr_sum : bayesianError n π₁ π₂ P₁ P₂ A_opt =
      ∑ x : Fin (n + 1) → α, min (π₁ * m1.real {x}) (π₂ * m2.real {x}) := by
    rw [bayesianError, typeIError, typeIIError, ← hS1_coe, ← hS2_coe,
      measureReal_def, measureReal_def,
      ← sum_measure_singleton (μ := m1) (s := S1),
      ← sum_measure_singleton (μ := m2) (s := S2),
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A_opt)
        (fun x ↦ min (π₁ * m1.real {x}) (π₂ * m2.real {x})), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxA : π₂ * m2.real {x} ≤ π₁ * m1.real {x} := (Finset.mem_filter.mp hx).2
      exact (min_eq_right hxA).symm
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxAc : ¬ (π₂ * m2.real {x} ≤ π₁ * m1.real {x}) := (Finset.mem_filter.mp hx).2
      exact (min_eq_left (not_le.mp hxAc).le).symm
  have hmin_le : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → min u v ≤ u ^ t * v ^ (1 - t) := by
    intro u v hu hv
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [min_eq_left hv]
      exact mul_nonneg (Real.rpow_nonneg le_rfl t) (Real.rpow_nonneg hv (1 - t))
    · rcases eq_or_lt_of_le hv with rfl | hv_pos
      · rw [min_eq_right hu_pos.le]
        exact mul_nonneg (Real.rpow_nonneg hu_pos.le t) (Real.rpow_nonneg le_rfl (1 - t))
      · by_cases huv : u ≤ v
        · rw [min_eq_left huv]
          calc u = u ^ t * u ^ (1 - t) := by
                rw [← Real.rpow_add hu_pos, add_sub_cancel, Real.rpow_one]
            _ ≤ u ^ t * v ^ (1 - t) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_pos.le huv (sub_nonneg.mpr ht1))
                  (Real.rpow_nonneg hu_pos.le t)
        · rw [min_eq_right (not_le.mp huv).le]
          calc v = v ^ t * v ^ (1 - t) := by
                rw [← Real.rpow_add hv_pos, add_sub_cancel, Real.rpow_one]
            _ ≤ u ^ t * v ^ (1 - t) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hv_pos.le (not_le.mp huv).le ht0)
                  (Real.rpow_nonneg hv_pos.le (1 - t))
  have hprod_sum : (∑ x : Fin (n + 1) → α,
        (m1.real {x}) ^ t * (m2.real {x}) ^ (1 - t)) =
      (chernoffIntegral P₁ P₂ t) ^ (n + 1) := by
    have hm1_prod : ∀ x : Fin (n + 1) → α,
        m1.real {x} = ∏ i : Fin (n + 1), (P₁ : Measure α).real {x i} := by
      intro x; rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl
    have hm2_prod : ∀ x : Fin (n + 1) → α,
        m2.real {x} = ∏ i : Fin (n + 1), (P₂ : Measure α).real {x i} := by
      intro x; rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl
    have hterm : ∀ x : Fin (n + 1) → α,
        (m1.real {x}) ^ t * (m2.real {x}) ^ (1 - t) =
          ∏ i : Fin (n + 1),
            ((P₁ : Measure α).real {x i}) ^ t * ((P₂ : Measure α).real {x i}) ^ (1 - t) := by
      intro x
      rw [hm1_prod, hm2_prod,
        prod_rpow_nonneg Finset.univ _ (fun _ _ ↦ measureReal_nonneg),
        prod_rpow_nonneg Finset.univ _ (fun _ _ ↦ measureReal_nonneg),
        Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum fun (_ : Fin (n + 1)) (a : α) ↦
        ((P₁ : Measure α).real {a}) ^ t * ((P₂ : Measure α).real {a}) ^ (1 - t),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  calc minBayesianError n π₁ π₂ P₁ P₂
      ≤ bayesianError n π₁ π₂ P₁ P₂ A_opt := hle_inf
    _ = ∑ x : Fin (n + 1) → α, min (π₁ * m1.real {x}) (π₂ * m2.real {x}) := herr_sum
    _ ≤ ∑ x : Fin (n + 1) → α, (π₁ * m1.real {x}) ^ t * (π₂ * m2.real {x}) ^ (1 - t) :=
        Finset.sum_le_sum fun x _ ↦ hmin_le _ _
          (mul_nonneg hπ₁.le measureReal_nonneg) (mul_nonneg hπ₂.le measureReal_nonneg)
    _ = π₁ ^ t * π₂ ^ (1 - t) *
          ∑ x : Fin (n + 1) → α, (m1.real {x}) ^ t * (m2.real {x}) ^ (1 - t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Real.mul_rpow hπ₁.le measureReal_nonneg, Real.mul_rpow hπ₂.le measureReal_nonneg]
        ring
    _ = π₁ ^ t * π₂ ^ (1 - t) * (chernoffIntegral P₁ P₂ t) ^ (n + 1) := by rw [hprod_sum]
    _ = π₁ ^ t * π₂ ^ (1 - t) *
          Real.exp (-((n + 1 : ℝ)) * (-Real.log (chernoffIntegral P₁ P₂ t))) := by
        rw [neg_mul_neg, mul_comm ((n + 1 : ℝ)), Real.exp_mul, Real.exp_log ht_pos]
        norm_cast

private lemma le_minBayesianError_of_type {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) {π₁ π₂ : ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    (P₁ P₂ : ProbabilityMeasure α) {ν : ProbabilityMeasure α}
    (hν : ν ∈ TauCeti.Probability.empiricalTypes α n)
    (hD1 : TauCeti.Probability.sanovRate P₁ ν < ∞)
    (hD2 : TauCeti.Probability.sanovRate P₂ ν < ∞) :
    (1 / 2 : ℝ) * min π₁ π₂ *
        (((n + 2 : ℝ) ^ Fintype.card α)⁻¹ *
          Real.exp (-((n + 1 : ℝ)) *
            max (TauCeti.Probability.sanovRate P₁ ν).toReal
              (TauCeti.Probability.sanovRate P₂ ν).toReal)) ≤
      minBayesianError n π₁ π₂ P₁ P₂ := by
  classical
  refine le_csInf ⟨bayesianError n π₁ π₂ P₁ P₂ Set.univ, ⟨Set.univ, rfl⟩⟩ ?_
  rintro e ⟨A, rfl⟩
  let T : Finset (Fin (n + 1) → α) :=
    Finset.univ.filter (· ∈ TauCeti.Probability.typeClass n ν)
  have hT_coe : (T : Set (Fin (n + 1) → α)) = TauCeti.Probability.typeClass n ν := by
    ext; simp [T]
  let T1 : Finset (Fin (n + 1) → α) := T.filter (· ∈ Aᶜ)
  let T2 : Finset (Fin (n + 1) → α) := T.filter (· ∈ A)
  have hpart : T1.card + T2.card = T.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (· ∈ A) (s := T)
  let m1 := Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)
  let m2 := Measure.pi fun _ : Fin (n + 1) ↦ (P₂ : Measure α)
  have hconst_mass : ∀ (P : ProbabilityMeasure α), TauCeti.Probability.sanovRate P ν < ∞ →
      ∀ x ∈ T, (Measure.pi fun _ : Fin (n + 1) ↦ (P : Measure α)).real {x} =
        Real.exp (-((n + 1 : ℝ)) *
          (TauCeti.Probability.finiteShannonEntropy ν +
            (TauCeti.Probability.sanovRate P ν).toReal)) := by
    intro P hDP x hx
    have hx_eq : TauCeti.Probability.empiricalMeasureOfFintype x = ν :=
      (Finset.mem_filter.mp hx).2
    have hlog := TauCeti.Probability.pi_singleton_eq_exp_neg_mul_entropy_add_sanovRate P
      (x := x) (hx_eq ▸ ac_of_sanovRate_lt_top hDP)
    rw [hx_eq] at hlog
    have h2 := hlog.2
    rw [← EReal.coe_ennreal_toReal hDP.ne,
      show -((n + 1 : ℝ) : EReal) * ((TauCeti.Probability.finiteShannonEntropy ν : EReal) +
        ((TauCeti.Probability.sanovRate P ν).toReal : EReal)) =
        ((-(n + 1 : ℝ) * (TauCeti.Probability.finiteShannonEntropy ν +
          (TauCeti.Probability.sanovRate P ν).toReal) : ℝ) : EReal) by
        rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_mul],
      EReal.exp_coe] at h2
    rw [measureReal_def, h2, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have htc_low_fn : ∀ (P : ProbabilityMeasure α), TauCeti.Probability.sanovRate P ν < ∞ →
      (((n + 2 : ℝ) ^ Fintype.card α)⁻¹) *
        Real.exp (-((n + 1 : ℝ)) * (TauCeti.Probability.sanovRate P ν).toReal) ≤
      (T.card : ℝ) * Real.exp (-((n + 1 : ℝ)) *
        (TauCeti.Probability.finiteShannonEntropy ν +
          (TauCeti.Probability.sanovRate P ν).toReal)) := by
    intro P hDP
    have hlow := TauCeti.Probability.inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass P hν
    have htc_eq : (Measure.pi fun _ : Fin (n + 1) ↦ (P : Measure α)).real
        (TauCeti.Probability.typeClass n ν) =
        (T.card : ℝ) * Real.exp (-((n + 1 : ℝ)) *
          (TauCeti.Probability.finiteShannonEntropy ν +
            (TauCeti.Probability.sanovRate P ν).toReal)) := by
      rw [← hT_coe, measureReal_def, ← sum_measure_singleton (s := T),
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
      simp_rw [← measureReal_def]
      rw [Finset.sum_congr rfl fun x hx ↦ hconst_mass P hDP x hx,
        Finset.sum_const, nsmul_eq_mul]
    rw [← htc_eq]
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hlow
    rw [← EReal.coe_ennreal_toReal hDP.ne,
      show -((n + 1 : ℝ) : EReal) * ((TauCeti.Probability.sanovRate P ν).toReal : EReal) =
        ((-(n + 1 : ℝ) * (TauCeti.Probability.sanovRate P ν).toReal : ℝ) : EReal) by
        rw [← EReal.coe_neg, ← EReal.coe_mul],
      EReal.exp_coe, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
    have h2_eq : (((n + 2 : ℝ≥0∞)).toReal) = (n + 2 : ℝ) := by
      have : (n + 2 : ℝ≥0∞) = ((n + 2 : ℕ) : ℝ≥0∞) := by push_cast; rfl
      rw [this, ENNReal.toReal_natCast]; push_cast; rfl
    rw [h2_eq] at h1
    exact h1
  have hT1_le : (T1.card : ℝ) * Real.exp (-((n + 1 : ℝ)) *
      (TauCeti.Probability.finiteShannonEntropy ν +
        (TauCeti.Probability.sanovRate P₁ ν).toReal)) ≤ typeIError n P₁ A := by
    have hsub : (T1 : Set (Fin (n + 1) → α)) ⊆ Aᶜ := fun x hx ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    calc (T1.card : ℝ) * Real.exp (-((n + 1 : ℝ)) *
          (TauCeti.Probability.finiteShannonEntropy ν +
            (TauCeti.Probability.sanovRate P₁ ν).toReal))
        = ∑ x ∈ T1, m1.real {x} := by
          rw [Finset.sum_congr rfl fun x hx ↦ hconst_mass P₁ hD1 x (Finset.filter_subset _ T hx),
            Finset.sum_const, nsmul_eq_mul]
      _ = m1.real (T1 : Set _) := by
          simp_rw [measureReal_def]
          rw [← sum_measure_singleton (μ := m1) (s := T1),
            ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
      _ ≤ typeIError n P₁ A := measureReal_mono hsub
  have hT2_le : (T2.card : ℝ) * Real.exp (-((n + 1 : ℝ)) *
      (TauCeti.Probability.finiteShannonEntropy ν +
        (TauCeti.Probability.sanovRate P₂ ν).toReal)) ≤ typeIIError n P₂ A := by
    have hsub : (T2 : Set (Fin (n + 1) → α)) ⊆ A := fun x hx ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    calc (T2.card : ℝ) * Real.exp (-((n + 1 : ℝ)) *
          (TauCeti.Probability.finiteShannonEntropy ν +
            (TauCeti.Probability.sanovRate P₂ ν).toReal))
        = ∑ x ∈ T2, m2.real {x} := by
          rw [Finset.sum_congr rfl fun x hx ↦ hconst_mass P₂ hD2 x (Finset.filter_subset _ T hx),
            Finset.sum_const, nsmul_eq_mul]
      _ = m2.real (T2 : Set _) := by
          simp_rw [measureReal_def]
          rw [← sum_measure_singleton (μ := m2) (s := T2),
            ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
      _ ≤ typeIIError n P₂ A := measureReal_mono hsub
  set M := max (TauCeti.Probability.sanovRate P₁ ν).toReal
    (TauCeti.Probability.sanovRate P₂ ν).toReal
  have hpow_pos : (0 : ℝ) < (n + 2 : ℝ) ^ Fintype.card α := by positivity
  have hmin_pos : 0 < (1 / 2 : ℝ) * min π₁ π₂ :=
    mul_pos (by norm_num) (lt_min hπ₁ hπ₂)
  have hbranch : (1 / 2 : ℝ) * (T.card : ℝ) ≤ (T1.card : ℝ) ∨
      (1 / 2 : ℝ) * (T.card : ℝ) ≤ (T2.card : ℝ) := by
    have hp : (T1.card : ℝ) + (T2.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hpart
    rcases le_total (T1.card : ℝ) (T2.card : ℝ) with h12 | h21
    · right; linarith
    · left; linarith
  rcases hbranch with h1_half | h2_half
  · have hstep1 : (((n + 2 : ℝ) ^ Fintype.card α)⁻¹) * Real.exp (-((n + 1 : ℝ)) * M) ≤
        (((n + 2 : ℝ) ^ Fintype.card α)⁻¹) *
          Real.exp (-((n + 1 : ℝ)) * (TauCeti.Probability.sanovRate P₁ ν).toReal) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hpow_pos.le)
      exact mul_le_mul_of_nonpos_left (le_max_left _ _) (neg_nonpos.mpr (by positivity))
    calc (1 / 2 : ℝ) * min π₁ π₂ *
          (((n + 2 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-((n + 1 : ℝ)) * M))
        ≤ min π₁ π₂ * ((1 / 2 : ℝ) *
            ((T.card : ℝ) * Real.exp (-((n + 1 : ℝ)) *
              (TauCeti.Probability.finiteShannonEntropy ν +
                (TauCeti.Probability.sanovRate P₁ ν).toReal)))) := by
          have h1 := hstep1.trans (htc_low_fn P₁ hD1)
          have hmin_nn : 0 ≤ min π₁ π₂ := le_min hπ₁.le hπ₂.le
          have := mul_le_mul_of_nonneg_left h1 hmin_nn
          linarith
      _ ≤ π₁ * ((T1.card : ℝ) * Real.exp (-((n + 1 : ℝ)) *
            (TauCeti.Probability.finiteShannonEntropy ν +
              (TauCeti.Probability.sanovRate P₁ ν).toReal))) :=
          mul_le_mul (min_le_left _ _)
            (by nlinarith [Real.exp_pos (-((n + 1 : ℝ)) *
              (TauCeti.Probability.finiteShannonEntropy ν +
                (TauCeti.Probability.sanovRate P₁ ν).toReal))])
            (by positivity) hπ₁.le
      _ ≤ π₁ * typeIError n P₁ A := mul_le_mul_of_nonneg_left hT1_le hπ₁.le
      _ ≤ bayesianError n π₁ π₂ P₁ P₂ A :=
          le_add_of_nonneg_right (mul_nonneg hπ₂.le (typeIIError_nonneg n P₂ A))
  · have hstep2 : (((n + 2 : ℝ) ^ Fintype.card α)⁻¹) * Real.exp (-((n + 1 : ℝ)) * M) ≤
        (((n + 2 : ℝ) ^ Fintype.card α)⁻¹) *
          Real.exp (-((n + 1 : ℝ)) * (TauCeti.Probability.sanovRate P₂ ν).toReal) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hpow_pos.le)
      exact mul_le_mul_of_nonpos_left (le_max_right _ _) (neg_nonpos.mpr (by positivity))
    calc (1 / 2 : ℝ) * min π₁ π₂ *
          (((n + 2 : ℝ) ^ Fintype.card α)⁻¹ * Real.exp (-((n + 1 : ℝ)) * M))
        ≤ min π₁ π₂ * ((1 / 2 : ℝ) *
            ((T.card : ℝ) * Real.exp (-((n + 1 : ℝ)) *
              (TauCeti.Probability.finiteShannonEntropy ν +
                (TauCeti.Probability.sanovRate P₂ ν).toReal)))) := by
          have h2 := hstep2.trans (htc_low_fn P₂ hD2)
          have hmin_nn : 0 ≤ min π₁ π₂ := le_min hπ₁.le hπ₂.le
          have := mul_le_mul_of_nonneg_left h2 hmin_nn
          linarith
      _ ≤ π₂ * ((T2.card : ℝ) * Real.exp (-((n + 1 : ℝ)) *
            (TauCeti.Probability.finiteShannonEntropy ν +
              (TauCeti.Probability.sanovRate P₂ ν).toReal))) :=
          mul_le_mul (min_le_right _ _)
            (by nlinarith [Real.exp_pos (-((n + 1 : ℝ)) *
              (TauCeti.Probability.finiteShannonEntropy ν +
                (TauCeti.Probability.sanovRate P₂ ν).toReal))])
            (by positivity) hπ₂.le
      _ ≤ π₂ * typeIIError n P₂ A := mul_le_mul_of_nonneg_left hT2_le hπ₂.le
      _ ≤ bayesianError n π₁ π₂ P₁ P₂ A :=
          le_add_of_nonneg_left (mul_nonneg hπ₁.le (typeIError_nonneg n P₁ A))

/-- **Theorem 2 (Chernoff Bound — asymptotic Bayesian error exponent)**: for any two distinct
strictly positive distributions $P_1 \ne P_2$ on a nonempty finite alphabet $\alpha$ and any
positive priors $\pi_1, \pi_2 > 0$, the best achievable Bayesian error exponent equals the
Chernoff information $D^*(P_1, P_2) = D(P_{\lambda^*} \Vert P_1) = D(P_{\lambda^*} \Vert P_2)$:
$\lim_{n \to \infty} \left(-\frac{1}{n + 1} \log \min_{A \subseteq \alpha^{n+1}} P_e^{n+1}(A)\right)
= D^*(P_1, P_2)$. -/
theorem chernoff_bound_tendsto {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {π₁ π₂ : ℝ} (hπ₁ : 0 < π₁) (hπ₂ : 0 < π₂)
    (P₁ P₂ : ProbabilityMeasure α) (hne : P₁ ≠ P₂)
    (hP₁ : ∀ a : α, (P₁ : Measure α) {a} ≠ 0) (hP₂ : ∀ a : α, (P₂ : Measure α) {a} ≠ 0) :
    Tendsto (fun n : ℕ ↦ -(((n + 1 : ℝ))⁻¹) * Real.log (minBayesianError n π₁ π₂ P₁ P₂))
      atTop (𝓝 (chernoffInfo P₁ P₂)) := by
  let _ : TopologicalSpace α := ⊥
  have _ : DiscreteTopology α := ⟨rfl⟩
  have _ : BorelSpace α :=
    ⟨by ext s; exact ⟨fun _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s),
      fun _ ↦ (Set.toFinite s).measurableSet⟩⟩
  obtain ⟨t_star, ht_Ioo, hD1_star, hD2_star⟩ := exists_chernoff_saddle P₁ P₂ hne hP₁ hP₂
  set ht := chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t_star
  set P_star := tiltedMix P₁ P₂ t_star ht
  set D_star := chernoffInfo P₁ P₂
  have hZ_star : -Real.log (chernoffIntegral P₁ P₂ t_star) = D_star := by
    have h1 := sanovRate_tiltedMix_identities P₁ P₂ hP₁ hP₂ t_star
    dsimp only at h1
    dsimp only [D_star] at hD1_star hD2_star ⊢
    set E := ∑ a : α,
      (tiltedMix P₁ P₂ t_star
        (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t_star) : Measure α).real {a} *
        Real.log ((P₁ : Measure α).real {a} / (P₂ : Measure α).real {a})
    have h1' : (TauCeti.Probability.sanovRate P₁
        (tiltedMix P₁ P₂ t_star (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t_star))).toReal =
        (t_star - 1) * E - Real.log (chernoffIntegral P₁ P₂ t_star) := h1.1
    have h2' : (TauCeti.Probability.sanovRate P₂
        (tiltedMix P₁ P₂ t_star (chernoffIntegral_pos_of_pos P₁ P₂ hP₁ hP₂ t_star))).toReal =
        t_star * E - Real.log (chernoffIntegral P₁ P₂ t_star) := h1.2
    have hE0 : E = 0 := by linarith [h1', h2', hD1_star, hD2_star]
    rw [hE0, mul_zero, zero_sub] at h2'
    exact h2'.symm.trans hD2_star
  obtain ⟨ν_seq, hν_mem, _, _, hν_rate⟩ :=
    TauCeti.Probability.exists_empiricalTypes_tendsto_and_sanovRate P_star
  have hD1_lt_top : ∀ n : ℕ, TauCeti.Probability.sanovRate P₁ (ν_seq n) < ∞ := fun n ↦ by
    rw [TauCeti.Probability.sanovRate_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hP₁]
    exact ENNReal.ofReal_lt_top
  have hD2_lt_top : ∀ n : ℕ, TauCeti.Probability.sanovRate P₂ (ν_seq n) < ∞ := fun n ↦ by
    rw [TauCeti.Probability.sanovRate_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hP₂]
    exact ENNReal.ofReal_lt_top
  have hD1_Pstar_lt_top : TauCeti.Probability.sanovRate P₁ P_star < ∞ := by
    rw [TauCeti.Probability.sanovRate_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hP₁]
    exact ENNReal.ofReal_lt_top
  have hD2_Pstar_lt_top : TauCeti.Probability.sanovRate P₂ P_star < ∞ := by
    rw [TauCeti.Probability.sanovRate_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hP₂]
    exact ENNReal.ofReal_lt_top
  have hM_lim : Tendsto (fun n : ℕ ↦
      max (TauCeti.Probability.sanovRate P₁ (ν_seq n)).toReal
        (TauCeti.Probability.sanovRate P₂ (ν_seq n)).toReal) atTop (𝓝 D_star) := by
    have h1 := (ENNReal.continuousAt_toReal hD1_Pstar_lt_top.ne).tendsto.comp (hν_rate P₁)
    have h2 := (ENNReal.continuousAt_toReal hD2_Pstar_lt_top.ne).tendsto.comp (hν_rate P₂)
    rw [hD1_star] at h1
    rw [hD2_star] at h2
    simpa [max_self] using h1.max h2
  have hpow_pos : ∀ n : ℕ, (0 : ℝ) < (n + 2 : ℝ) ^ Fintype.card α := fun n ↦ by positivity
  have hmin_pi_pos : 0 < (1 / 2 : ℝ) * min π₁ π₂ := mul_pos (by norm_num) (lt_min hπ₁ hπ₂)
  have hlow_seq : ∀ n : ℕ,
      D_star - ((n + 1 : ℝ))⁻¹ * Real.log (π₁ ^ t_star * π₂ ^ (1 - t_star)) ≤
        -(((n + 1 : ℝ))⁻¹) * Real.log (minBayesianError n π₁ π₂ P₁ P₂) := by
    intro n
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := hn1_pos.ne'
    have hmin_pos : 0 < minBayesianError n π₁ π₂ P₁ P₂ :=
      lt_of_lt_of_le (mul_pos hmin_pi_pos (mul_pos (inv_pos.mpr (hpow_pos n)) (Real.exp_pos _)))
        (le_minBayesianError_of_type n hπ₁ hπ₂ P₁ P₂ (hν_mem n) (hD1_lt_top n) (hD2_lt_top n))
    have hub := minBayesianError_le_exp_chernoff n hπ₁ hπ₂ P₁ P₂ ht_Ioo.1.le ht_Ioo.2.le ht
    rw [hZ_star] at hub
    have hlog := Real.log_le_log hmin_pos hub
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) (inv_nonneg.mpr hn1_pos.le)
    rw [mul_neg, ← neg_mul, mul_neg, ← neg_mul] at hmul
    refine Eq.trans_le ?_ hmul
    field_simp; ring
  have hupp_seq : ∀ n : ℕ,
      -(((n + 1 : ℝ))⁻¹) * Real.log (minBayesianError n π₁ π₂ P₁ P₂) ≤
        max (TauCeti.Probability.sanovRate P₁ (ν_seq n)).toReal
          (TauCeti.Probability.sanovRate P₂ (ν_seq n)).toReal +
          ((n + 1 : ℝ))⁻¹ * ((Fintype.card α : ℝ) * Real.log (n + 2 : ℝ) -
            Real.log ((1 / 2 : ℝ) * min π₁ π₂)) := by
    intro n
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := hn1_pos.ne'
    have hlow :=
      le_minBayesianError_of_type n hπ₁ hπ₂ P₁ P₂ (hν_mem n) (hD1_lt_top n) (hD2_lt_top n)
    have hlhs_pos : 0 < (1 / 2 : ℝ) * min π₁ π₂ *
        (((n + 2 : ℝ) ^ Fintype.card α)⁻¹ *
          Real.exp (-((n + 1 : ℝ)) *
            max (TauCeti.Probability.sanovRate P₁ (ν_seq n)).toReal
              (TauCeti.Probability.sanovRate P₂ (ν_seq n)).toReal)) :=
      mul_pos hmin_pi_pos (mul_pos (inv_pos.mpr (hpow_pos n)) (Real.exp_pos _))
    have hlog := Real.log_le_log hlhs_pos hlow
    rw [Real.log_mul hmin_pi_pos.ne' (mul_pos (inv_pos.mpr (hpow_pos n)) (Real.exp_pos _)).ne',
      Real.log_mul (inv_pos.mpr (hpow_pos n)).ne' (Real.exp_ne_zero _),
      Real.log_inv, Real.log_pow, Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) (inv_nonneg.mpr hn1_pos.le)
    rw [mul_neg, ← neg_mul, mul_neg, ← neg_mul] at hmul
    refine hmul.trans_eq ?_
    field_simp; ring
  have hlim_low : Tendsto (fun n : ℕ ↦
      D_star - ((n + 1 : ℝ))⁻¹ * Real.log (π₁ ^ t_star * π₂ ^ (1 - t_star)))
      atTop (𝓝 D_star) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div ((n : ℝ) + 1)
    simpa using tendsto_const_nhds.sub
      (h1.mul_const (Real.log (π₁ ^ t_star * π₂ ^ (1 - t_star))))
  have hlim_upp : Tendsto (fun n : ℕ ↦
      max (TauCeti.Probability.sanovRate P₁ (ν_seq n)).toReal
        (TauCeti.Probability.sanovRate P₂ (ν_seq n)).toReal +
        ((n + 1 : ℝ))⁻¹ * ((Fintype.card α : ℝ) * Real.log (n + 2 : ℝ) -
          Real.log ((1 / 2 : ℝ) * min π₁ π₂))) atTop (𝓝 D_star) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) 1
          one_ne_zero
      have h2 : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
        (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n ↦ by
          have : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp; ring
      refine (zero_mul (1 + 0 : ℝ) ▸
        ((h1.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 2)).mul h2).congr
        fun n ↦ ?_
      have : (n + 1 : ℝ) ≠ 0 := by positivity
      have : (n + 2 : ℝ) ≠ 0 := by positivity
      dsimp only [Function.comp_def]
      push_cast
      field_simp
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div ((n : ℝ) + 1)
    have herr : Tendsto (fun n : ℕ ↦
        ((n + 1 : ℝ))⁻¹ * ((Fintype.card α : ℝ) * Real.log (n + 2 : ℝ) -
          Real.log ((1 / 2 : ℝ) * min π₁ π₂))) atTop (𝓝 0) := by
      have hrew : (fun n : ℕ ↦
          ((n + 1 : ℝ))⁻¹ * ((Fintype.card α : ℝ) * Real.log (n + 2 : ℝ) -
            Real.log ((1 / 2 : ℝ) * min π₁ π₂))) =
          fun n : ℕ ↦ (Fintype.card α : ℝ) * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) -
            ((n + 1 : ℝ))⁻¹ * Real.log ((1 / 2 : ℝ) * min π₁ π₂) := by
        ext n; ring
      rw [hrew]
      simpa using (tendsto_const_nhds.mul hlog_div).sub
        (hinv.mul_const (Real.log ((1 / 2 : ℝ) * min π₁ π₂)))
    simpa using hM_lim.add herr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low hlim_upp hlow_seq hupp_seq

end ChernoffBound

/-! ### 3. Formalization Notes Counterexamples (Eqs. 1 and 3) -/

section ErrataCounterexamples

/-- Counterexample to the literal $P_1^n(A)$ subscript in Eq. (1): when $P_1 \ne P_2$, there
exists an acceptance region $A$ with $P_1^{n+1}(A) \ne P_2^{n+1}(A) = \beta_{n+1}(A)$. -/
theorem errata_eq1_typeII_ne_P1 {α : Type*} [MeasurableSpace α] (n : ℕ)
    {P₁ P₂ : ProbabilityMeasure α} (hne : P₁ ≠ P₂) :
    ∃ A : Set (Fin (n + 1) → α),
      (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real A ≠ typeIIError n P₂ A := by
  have hmeas_ne : (P₁ : Measure α) ≠ (P₂ : Measure α) :=
    fun h ↦ hne (ProbabilityMeasure.toMeasure_injective h)
  have hex : ∃ s : Set α, (P₁ : Measure α) s ≠ (P₂ : Measure α) s := by
    by_contra hall
    push Not at hall
    exact hmeas_ne (Measure.ext fun s _ ↦ hall s)
  obtain ⟨s, hs⟩ := hex
  refine ⟨Set.pi Set.univ fun _ : Fin (n + 1) ↦ s, fun heq ↦ hs ?_⟩
  have hpi1 : (Measure.pi fun _ : Fin (n + 1) ↦ (P₁ : Measure α)).real
      (Set.pi Set.univ fun _ : Fin (n + 1) ↦ s) = ((P₁ : Measure α).real s) ^ (n + 1) := by
    rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow]
    rfl
  have hpi2 : typeIIError n P₂ (Set.pi Set.univ fun _ : Fin (n + 1) ↦ s) =
      ((P₂ : Measure α).real s) ^ (n + 1) := by
    rw [typeIIError, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow]
    rfl
  rw [hpi1, hpi2] at heq
  have hreal_eq : (P₁ : Measure α).real s = (P₂ : Measure α).real s :=
    (pow_left_inj₀ measureReal_nonneg measureReal_nonneg (Nat.succ_ne_zero n)).mp heq
  rw [measureReal_def, measureReal_def] at hreal_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq

/-- Counterexample to Eq. (3) when the Type I constraint $\alpha_n \le \epsilon$ is omitted:
taking $A = \emptyset$ gives $\inf_{A \subseteq \alpha^{n+1}} \beta_{n+1}(A) = 0$ for every $n$,
so mathematically $\frac{1}{n+1} \log \inf_A \beta_{n+1}(A) = -\infty \ne -D(P_1 \Vert P_2)$
whenever $D(P_1 \Vert P_2) < \infty$ (and under Lean's totalized `Real.log 0 = 0`,
`((n + 1 : ℝ))⁻¹ * Real.log 0 = 0 ≠ -(TauCeti.Probability.sanovRate P₂ P₁).toReal` whenever
$P_1 \ne P_2$ and $D(P_1 \Vert P_2) < \infty$). -/
theorem errata_eq3_unconstrained_minTypeII_eq_zero {α : Type*} [MeasurableSpace α]
    (n : ℕ) (P₁ P₂ : ProbabilityMeasure α) (hne : P₁ ≠ P₂)
    (hD : TauCeti.Probability.sanovRate P₂ P₁ < ∞) :
    sInf { b : ℝ | ∃ A : Set (Fin (n + 1) → α), typeIIError n P₂ A = b } = 0 ∧
      ((n + 1 : ℝ))⁻¹ *
          Real.log (sInf { b : ℝ | ∃ A : Set (Fin (n + 1) → α), typeIIError n P₂ A = b }) ≠
        -(TauCeti.Probability.sanovRate P₂ P₁).toReal := by
  have hinf0 : sInf { b : ℝ | ∃ A : Set (Fin (n + 1) → α), typeIIError n P₂ A = b } = 0 := by
    refine le_antisymm ?_ (Real.sInf_nonneg fun b ⟨A, hA⟩ ↦ hA ▸ typeIIError_nonneg n P₂ A)
    exact csInf_le ⟨0, fun b ⟨A, hA⟩ ↦ hA ▸ typeIIError_nonneg n P₂ A⟩
      ⟨∅, by simp [typeIIError]⟩
  refine ⟨hinf0, ?_⟩
  rw [hinf0, Real.log_zero, mul_zero]
  have hpos : 0 < TauCeti.Probability.sanovRate P₂ P₁ :=
    pos_iff_ne_zero.mpr (mt TauCeti.Probability.sanovRate_eq_zero_iff.mp hne)
  have hreal_pos : 0 < (TauCeti.Probability.sanovRate P₂ P₁).toReal :=
    ENNReal.toReal_pos hpos.ne' hD.ne
  linarith

end ErrataCounterexamples

end Papers.arxiv_1603_02589
