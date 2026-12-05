module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty,
   "Further investigations on a question of Zhang and Lü", arXiv:1608.02228v2,
   https://arxiv.org/abs/1608.02228, DOI: https://doi.org/10.1515/aupcsm-2015-0008. Original
   paper copyright (c) 2016 Abhijit Banerjee, Bikash Chakraborty, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02228.Defs
public import Papers.arxiv_1608_02228.RationalDichotomy
public import Mathlib.Analysis.Calculus.LogDeriv

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Asymptotic
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Finite-Measure Small Error Calculus and Logarithmic Derivative Lemma

Establishes closure properties of `IsFiniteMeasureSmallError`, the unified logarithmic derivative
lemma (for both rational and transcendental non-constant meromorphic functions), the First Main
Theorem, shift/Möbius/small-function invariance, Mokhon'ko's rational composition formula, and
non-constancy and small-error invariance for `f ^ n / a`.

## Main declarations

* `Papers.arxiv_1608_02228.isFiniteMeasureSmallError_of_isBigO_one`,
  `Papers.arxiv_1608_02228.isFiniteMeasureSmallError_of_isBigO_log_of_isTranscendental`,
  `Papers.arxiv_1608_02228.isFiniteMeasureSmallError_growth_of_isTranscendental`,
  `Papers.arxiv_1608_02228.IsFiniteMeasureSmallError.of_characteristic_le`,
  `Papers.arxiv_1608_02228.IsFiniteMeasureSmallError.of_isSmallError_le`,
  `Papers.arxiv_1608_02228.natDegree_poly_derivative_mul_le`.
* `Papers.arxiv_1608_02228.proximity_iteratedDeriv_div_evalRatFunc_eventually_zero`,
  `Papers.arxiv_1608_02228.isFiniteMeasureSmallError_proximity_iteratedDeriv_div`,
  `Papers.arxiv_1608_02228.isFiniteMeasureSmallError_proximity_logDeriv`.
* `Papers.arxiv_1608_02228.firstMainTheorem_isFiniteMeasureSmallError`,
  `Papers.arxiv_1608_02228.characteristic_shift_sub_isFiniteMeasureSmallError`,
  `Papers.arxiv_1608_02228.characteristic_moebius_sub_isFiniteMeasureSmallError`,
  `Papers.arxiv_1608_02228.characteristic_smallFun_sub_isFiniteMeasureSmallError`,
  `Papers.arxiv_1608_02228.characteristic_smallFun_div_isFiniteMeasureSmallError`,
  `Papers.arxiv_1608_02228.characteristic_rational_comp_sub_isFiniteMeasureSmallError`,
  `Papers.arxiv_1608_02228.isFiniteMeasureSmallError_characteristic_smallFun_nonconstant`.

## Source correspondence

* `main.tex` (`arXiv:1608.02228v2`):
  - Section 1 (`S(r, f)`, small functions, Nevanlinna FMT and logarithmic derivative lemma):
    `isFiniteMeasureSmallError_proximity_iteratedDeriv_div`,
    `isFiniteMeasureSmallError_proximity_logDeriv`,
    `firstMainTheorem_isFiniteMeasureSmallError`.
  - Section 2, Lemma 2.5 (Mokhon'ko, `main.tex:218`):
    `characteristic_rational_comp_sub_isFiniteMeasureSmallError`.

## Formalization notes

None in this module; see `README.md`.
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
open ValueDistribution

namespace Papers.arxiv_1608_02228

/-! ### Section 1: Finite-Measure Small Error Closure -/

/-- Any `O(1)` quantity is `IsFiniteMeasureSmallError f` when `f` is non-constant meromorphic. -/
theorem isFiniteMeasureSmallError_of_isBigO_one {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f)
    {S : ℝ → ℝ} (hS : S =O[atTop] (1 : ℝ → ℝ)) : IsFiniteMeasureSmallError f S := by
  obtain ⟨C, hC⟩ := hS.bound
  refine (isFiniteMeasureSmallError_def _ _).mpr
    ⟨∅, MeasurableSet.empty, empty_subset _, by simp, fun ε hε ↦ ?_⟩
  filter_upwards [hC, hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (|C| / ε)]
    with r hr hT _
  rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hr
  exact hr.trans ((le_abs_self C).trans ((div_le_iff₀' hε).mp hT))

/-- For transcendental `f`, any `O(Real.log r)` quantity is `IsFiniteMeasureSmallError f`. -/
theorem isFiniteMeasureSmallError_of_isBigO_log_of_isTranscendental {f : ℂ → ℂ}
    (hf : IsTranscendental f) {S : ℝ → ℝ} (hS : S =O[atTop] Real.log) :
    IsFiniteMeasureSmallError f S := by
  obtain ⟨C, hC_pos, hC⟩ := hS.exists_pos
  refine (isFiniteMeasureSmallError_def _ _).mpr
    ⟨∅, MeasurableSet.empty, empty_subset _, by simp, fun ε hε ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp ((isTranscendental_def f).mp hf).2.2)
    (ε / C) (div_pos hε hC_pos)
  filter_upwards [hC.bound, eventually_ge_atTop (max R₀ 1),
    ((isTranscendental_def f).mp hf).2.1] with r hr_bd hr hT_pos _
  have hr1 : 1 ≤ r := (le_max_right R₀ 1).trans hr
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog_nn] at hr_bd
  have hdist := hR₀ r ((le_max_left R₀ 1).trans hr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hT_pos.le),
    div_lt_iff₀ hT_pos] at hdist
  have h1 : C * Real.log r ≤ ε * characteristic f ⊤ r := by
    calc C * Real.log r ≤ C * ((ε / C) * characteristic f ⊤ r) :=
          mul_le_mul_of_nonneg_left hdist.le hC_pos.le
      _ = ε * characteristic f ⊤ r := by field_simp [hC_pos.ne']
  exact hr_bd.trans h1

/-- For transcendental `f`, `log⁺ (characteristic f ⊤ r) + Real.log r + 1` is
`IsFiniteMeasureSmallError f`. -/
theorem isFiniteMeasureSmallError_growth_of_isTranscendental {f : ℂ → ℂ}
    (hf : IsTranscendental f) :
    IsFiniteMeasureSmallError f (fun r ↦ log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
  have h1 : IsFiniteMeasureSmallError f (fun _ ↦ (1 : ℝ)) :=
    IsFiniteMeasureSmallError.of_const (IsTranscendental.isNonconstantMeromorphic hf) 1
  have hlog : IsFiniteMeasureSmallError f Real.log :=
    isFiniteMeasureSmallError_of_isBigO_log_of_isTranscendental hf (isBigO_refl _ _)
  have hpl : IsFiniteMeasureSmallError f (fun r ↦ log⁺ (characteristic f ⊤ r)) := by
    refine (isFiniteMeasureSmallError_def _ _).mpr
      ⟨∅, MeasurableSet.empty, empty_subset _, by simp, fun ε hε ↦ ?_⟩
    have hlog_id : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hcomp := hlog_id.comp hf.tendsto_characteristic_top_atTop
    filter_upwards [hcomp.eventually (Iio_mem_nhds hε),
      hf.tendsto_characteristic_top_atTop.eventually_ge_atTop 1] with r hr hT1 _
    have hT_pos : 0 < characteristic f ⊤ r := zero_lt_one.trans_le hT1
    have hpl_eq : log⁺ (characteristic f ⊤ r) = Real.log (characteristic f ⊤ r) :=
      posLog_eq_log (by rw [abs_of_nonneg hT_pos.le]; exact hT1)
    rw [abs_of_nonneg posLog_nonneg, hpl_eq]
    exact (div_lt_iff₀ hT_pos).mp hr |>.le
  exact (hpl.add hlog).add h1

/-- Transfer `IsFiniteMeasureSmallError` across a finite-measure characteristic comparison bound
`characteristic g ⊤ r ≤ C * characteristic f ⊤ r`. -/
theorem IsFiniteMeasureSmallError.of_characteristic_le {f g : ℂ → ℂ} {S : ℝ → ℝ}
    (hg : IsFiniteMeasureSmallError g S) {C : ℝ} (hC : 0 < C)
    (hle : ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioi 0 ∧ volume E < ⊤ ∧
      ∀ᶠ r in atTop, r ∉ E → characteristic g ⊤ r ≤ C * characteristic f ⊤ r) :
    IsFiniteMeasureSmallError f S := by
  obtain ⟨E₁, hEm₁, hEs₁, hEt₁, hbd₁⟩ := (isFiniteMeasureSmallError_def g S).mp hg
  obtain ⟨E₂, hEm₂, hEs₂, hEt₂, hbd₂⟩ := hle
  refine (isFiniteMeasureSmallError_def f S).mpr
    ⟨E₁ ∪ E₂, hEm₁.union hEm₂, union_subset hEs₁ hEs₂, measure_union_lt_top hEt₁ hEt₂,
      fun ε hε ↦ ?_⟩
  filter_upwards [hbd₁ (ε / C) (div_pos hε hC), hbd₂] with r hr₁ hr₂ hrE
  have hrE₁ : r ∉ E₁ := fun h ↦ hrE (Or.inl h)
  have hrE₂ : r ∉ E₂ := fun h ↦ hrE (Or.inr h)
  calc |S r| ≤ (ε / C) * characteristic g ⊤ r := hr₁ hrE₁
    _ ≤ (ε / C) * (C * characteristic f ⊤ r) :=
        mul_le_mul_of_nonneg_left (hr₂ hrE₂) (div_pos hε hC).le
    _ = ε * characteristic f ⊤ r := by field_simp [hC.ne']

/-- Transfer `IsFiniteMeasureSmallError` across an absolute-value bound holding outside a
measurable set of finite Lebesgue measure. -/
theorem IsFiniteMeasureSmallError.of_isSmallError_le {f : ℂ → ℂ} {S₁ S₂ : ℝ → ℝ}
    (h₂ : IsFiniteMeasureSmallError f S₂)
    (h₁ : ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧
      ∀ᶠ r in atTop, r ∉ E → |S₁ r| ≤ |S₂ r|) :
    IsFiniteMeasureSmallError f S₁ := by
  obtain ⟨E₁, hEm₁, hEt₁, hbd₁⟩ := h₁
  let E₁' : Set ℝ := E₁ ∩ Ioi 0
  have hEm₁' : MeasurableSet E₁' := hEm₁.inter measurableSet_Ioi
  have hEs₁' : E₁' ⊆ Ioi 0 := inter_subset_right
  have hEt₁' : volume E₁' < ⊤ := (measure_mono inter_subset_left).trans_lt hEt₁
  obtain ⟨E₂, hEm₂, hEs₂, hEt₂, hbd₂⟩ := (isFiniteMeasureSmallError_def f S₂).mp h₂
  refine (isFiniteMeasureSmallError_def f S₁).mpr
    ⟨E₁' ∪ E₂, hEm₁'.union hEm₂, union_subset hEs₁' hEs₂, measure_union_lt_top hEt₁' hEt₂,
      fun ε hε ↦ ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbd₁, hbd₂ ε hε] with r hr0 hr₁ hr₂ hrE
  have hrE₁ : r ∉ E₁ := fun h ↦ hrE (Or.inl ⟨h, hr0⟩)
  have hrE₂ : r ∉ E₂ := fun h ↦ hrE (Or.inr h)
  exact (hr₁ hrE₁).trans (hr₂ hrE₂)

/-! ### Section 2: Unified Logarithmic Derivative Lemma -/

/-- Degree bound for `P.derivative * Q`: either `P.derivative = 0` or
`(P.derivative * Q).natDegree + 1 ≤ P.natDegree + Q.natDegree`. -/
theorem natDegree_poly_derivative_mul_le (P Q : ℂ[X]) :
    P.derivative = 0 ∨ (P.derivative * Q).natDegree + 1 ≤ P.natDegree + Q.natDegree := by
  by_cases hPd : P.derivative = 0
  · exact Or.inl hPd
  · right
    have hP_pos : 1 ≤ P.natDegree := by
      by_contra! hlt
      have hP0' : P.natDegree = 0 := by omega
      exact hPd (by rw [Polynomial.eq_C_of_natDegree_eq_zero hP0', Polynomial.derivative_C])
    have h1 := Polynomial.natDegree_mul_le (p := P.derivative) (q := Q)
    have h2 : P.derivative.natDegree + 1 ≤ P.natDegree :=
      Polynomial.natDegree_derivative_lt (by omega : P.natDegree ≠ 0)
    omega

private lemma iteratedDeriv_div_evalRatFunc_poly_rep {r : RatFunc ℂ} (hr : r ≠ 0) :
    ∀ k : ℕ, ∃ A B : ℂ[X], B ≠ 0 ∧ (A = 0 ∨ A.natDegree + k ≤ B.natDegree) ∧
      ∀ z : ℂ, r.denom.eval z ≠ 0 → r.num.eval z ≠ 0 → B.eval z ≠ 0 →
        iteratedDeriv k (evalRatFunc r) z / evalRatFunc r z = A.eval z / B.eval z
  | 0 => by
    refine ⟨1, 1, one_ne_zero, Or.inr (by simp), fun z hdz hnz _ ↦ ?_⟩
    simp only [iteratedDeriv_zero, Polynomial.eval_one, div_one]
    have hfz : evalRatFunc r z ≠ 0 := by
      rw [evalRatFunc_def]
      exact div_ne_zero hnz hdz
    exact div_self hfz
  | k + 1 => by
    obtain ⟨A, B, hB0, hdeg, hrep⟩ := iteratedDeriv_div_evalRatFunc_poly_rep hr k
    set p := r.num
    set q := r.denom
    have hp0 : p ≠ 0 := RatFunc.num_ne_zero hr
    have hq0 : q ≠ 0 := RatFunc.denom_ne_zero r
    let A' : ℂ[X] := (A.derivative * B - A * B.derivative) * (p * q) +
      A * B * (p.derivative * q - p * q.derivative)
    let B' : ℂ[X] := B ^ 2 * (p * q)
    have hB'0 : B' ≠ 0 := mul_ne_zero (pow_ne_zero 2 hB0) (mul_ne_zero hp0 hq0)
    have hdeg_B' : B'.natDegree = 2 * B.natDegree + p.natDegree + q.natDegree := by
      dsimp only [B']
      rw [Polynomial.natDegree_mul (pow_ne_zero 2 hB0) (mul_ne_zero hp0 hq0),
        Polynomial.natDegree_pow, Polynomial.natDegree_mul hp0 hq0]
      ring
    have hdeg' : A' = 0 ∨ A'.natDegree + (k + 1) ≤ B'.natDegree := by
      rcases hdeg with rfl | hdegA
      · left; simp [A']
      · by_cases hA'0 : A' = 0
        · exact Or.inl hA'0
        · right
          have ht1 : (A.derivative * B * (p * q)).natDegree + (k + 1) ≤ B'.natDegree ∨
              A.derivative * B * (p * q) = 0 := by
            rcases natDegree_poly_derivative_mul_le A B with hAd | hAd
            · right; simp [hAd]
            · left
              have hm1 := Polynomial.natDegree_mul_le (p := A.derivative * B) (q := p * q)
              have hm2 := Polynomial.natDegree_mul_le (p := p) (q := q)
              omega
          have ht2 : (A * B.derivative * (p * q)).natDegree + (k + 1) ≤ B'.natDegree ∨
              A * B.derivative * (p * q) = 0 := by
            rcases natDegree_poly_derivative_mul_le B A with hBd | hBd
            · right; simp [hBd]
            · left
              have hm0 : (A * B.derivative).natDegree = (B.derivative * A).natDegree := by
                rw [mul_comm]
              have hm1 := Polynomial.natDegree_mul_le (p := A * B.derivative) (q := p * q)
              have hm2 := Polynomial.natDegree_mul_le (p := p) (q := q)
              omega
          have hsub1_deg :
              ((A.derivative * B - A * B.derivative) * (p * q)).natDegree + (k + 1) ≤
                  B'.natDegree ∨
                (A.derivative * B - A * B.derivative) * (p * q) = 0 := by
            by_cases hz : (A.derivative * B - A * B.derivative) * (p * q) = 0
            · exact Or.inr hz
            · left
              rw [sub_mul] at hz ⊢
              have hsub_le := Polynomial.natDegree_sub_le (A.derivative * B * (p * q))
                (A * B.derivative * (p * q))
              rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2
              · omega
              · simp [h2] at hsub_le ⊢; omega
              · simp [h1] at hsub_le ⊢; omega
              · simp [h1, h2] at hz
          have hW_deg :
              (p.derivative * q - p * q.derivative).natDegree + 1 ≤ p.natDegree + q.natDegree ∨
                p.derivative * q - p * q.derivative = 0 := by
            by_cases hW0 : p.derivative * q - p * q.derivative = 0
            · exact Or.inr hW0
            · left
              have hsub_le := Polynomial.natDegree_sub_le (p.derivative * q) (p * q.derivative)
              rcases natDegree_poly_derivative_mul_le p q with hp1 | hp1 <;>
                rcases natDegree_poly_derivative_mul_le q p with hq1 | hq1
              · simp [hp1, hq1] at hW0
              · rw [hp1, zero_mul, zero_sub] at hW0 ⊢
                rw [Polynomial.natDegree_neg, mul_comm p q.derivative]
                omega
              · rw [hq1, mul_zero, sub_zero] at hW0 ⊢; omega
              · rw [mul_comm q.derivative p] at hq1; omega
          have ht3 :
              (A * B * (p.derivative * q - p * q.derivative)).natDegree + (k + 1) ≤ B'.natDegree ∨
                A * B * (p.derivative * q - p * q.derivative) = 0 := by
            rcases hW_deg with hW | hW
            · left
              have hm1 := Polynomial.natDegree_mul_le (p := A * B)
                (q := p.derivative * q - p * q.derivative)
              have hm2 := Polynomial.natDegree_mul_le (p := A) (q := B)
              omega
            · right; simp [hW]
          have hadd_le := Polynomial.natDegree_add_le
            ((A.derivative * B - A * B.derivative) * (p * q))
            (A * B * (p.derivative * q - p * q.derivative))
          change A'.natDegree ≤ _ at hadd_le
          rcases hsub1_deg with h1 | h1 <;> rcases ht3 with h3 | h3
          · omega
          · rw [h3, Polynomial.natDegree_zero] at hadd_le; omega
          · rw [h1, Polynomial.natDegree_zero] at hadd_le; omega
          · exfalso; apply hA'0; dsimp only [A']; rw [h1, h3, add_zero]
    refine ⟨A', B', hB'0, hdeg', fun z hqz hpz hB'z ↦ ?_⟩
    have hBz : B.eval z ≠ 0 := by
      intro h0; apply hB'z; simp [B', h0]
    let U : Set ℂ := {w : ℂ | B'.eval w ≠ 0}
    have hU_open : IsOpen U := (isClosed_singleton.preimage B'.continuous).isOpen_compl
    have hzU : z ∈ U := hB'z
    have hU_nhds : U ∈ 𝓝 z := hU_open.mem_nhds hzU
    let g_aux : ℂ → ℂ := fun w ↦ (A.eval w / B.eval w) * (p.eval w / q.eval w)
    have hev_eq : iteratedDeriv k (evalRatFunc r) =ᶠ[𝓝 z] g_aux := by
      refine Filter.eventually_of_mem hU_nhds fun w hw ↦ ?_
      have hwB' : B'.eval w ≠ 0 := hw
      have hwB : B.eval w ≠ 0 := fun h0 ↦ hwB' (by simp [B', h0])
      have hwp : p.eval w ≠ 0 := fun h0 ↦ hwB' (by simp [B', h0])
      have hwq : q.eval w ≠ 0 := fun h0 ↦ hwB' (by simp [B', h0])
      have hfw : evalRatFunc r w ≠ 0 := by
        rw [evalRatFunc_def]
        exact div_ne_zero hwp hwq
      have hrw := hrep w hwq hwp hwB
      dsimp only [g_aux]
      rw [← evalRatFunc_def, ← hrw, div_mul_cancel₀ _ hfw]
    have hd_AB : HasDerivAt (fun w ↦ A.eval w / B.eval w)
        ((A.derivative.eval z * B.eval z - A.eval z * B.derivative.eval z) / B.eval z ^ 2) z :=
      (A.hasDerivAt z).div (B.hasDerivAt z) hBz
    have hd_pq : HasDerivAt (fun w ↦ p.eval w / q.eval w)
        ((p.derivative.eval z * q.eval z - p.eval z * q.derivative.eval z) / q.eval z ^ 2) z :=
      (p.hasDerivAt z).div (q.hasDerivAt z) hqz
    have hd_mul : HasDerivAt g_aux
        (((A.derivative.eval z * B.eval z - A.eval z * B.derivative.eval z) / B.eval z ^ 2) *
          (p.eval z / q.eval z) +
          (A.eval z / B.eval z) *
          ((p.derivative.eval z * q.eval z - p.eval z * q.derivative.eval z) / q.eval z ^ 2)) z :=
      hd_AB.mul hd_pq
    have hfz : evalRatFunc r z = p.eval z / q.eval z := evalRatFunc_def r z
    rw [iteratedDeriv_succ, hev_eq.deriv_eq, hd_mul.deriv, hfz]
    dsimp only [A', B']
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
    field_simp [hpz, hqz, hBz]

/-- For a nonzero rational function `r : RatFunc ℂ` and `k ≥ 1`, the proximity function of
`iteratedDeriv k (evalRatFunc r) / evalRatFunc r` at `⊤` vanishes for all sufficiently large radii.
-/
theorem proximity_iteratedDeriv_div_evalRatFunc_eventually_zero {r : RatFunc ℂ} (hr : r ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ R in atTop,
      proximity (fun z ↦ iteratedDeriv k (evalRatFunc r) z / evalRatFunc r z) ⊤ R = 0 := by
  obtain ⟨A, B, hB0, hdeg, hrep⟩ := iteratedDeriv_div_evalRatFunc_poly_rep hr k
  have hp0 : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hq0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  obtain ⟨Rp, hRp⟩ := (finite_poly_roots_set hp0).isBounded.exists_norm_le
  obtain ⟨Rq, hRq⟩ := (finite_poly_roots_set hq0).isBounded.exists_norm_le
  obtain ⟨RB, hRB⟩ := (finite_poly_roots_set hB0).isBounded.exists_norm_le
  have hnorm_le : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
      B.eval z ≠ 0 ∧ ‖A.eval z / B.eval z‖ ≤ 1 := by
    rcases hdeg with rfl | hdeg_lt
    · refine ⟨max 1 (RB + 1), le_max_left _ _, fun z hz ↦ ?_⟩
      have hBz : B.eval z ≠ 0 := fun h0 ↦ by
        have := hRB z h0
        linarith [le_max_right (1 : ℝ) (RB + 1)]
      simp [hBz]
    · have hlt : A.natDegree + 1 ≤ B.natDegree := by omega
      have hB_pos : 1 ≤ B.natDegree := by omega
      set CA : ℝ := ∑ i ∈ Finset.range (A.natDegree + 1), ‖A.coeff i‖
      set CB : ℝ := ∑ i ∈ Finset.range B.natDegree, ‖B.coeff i‖
      have hCA_nn : 0 ≤ CA := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hCB_nn : 0 ≤ CB := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hlc_pos : 0 < ‖B.leadingCoeff‖ :=
        norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hB0)
      set R₀ : ℝ := max 1 (max (RB + 1) (2 * (CA + CB) / ‖B.leadingCoeff‖))
      refine ⟨R₀, le_max_left _ _, fun z hz ↦ ?_⟩
      have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
      have hBz : B.eval z ≠ 0 := fun h0 ↦ by
        have := hRB z h0
        linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hz)]
      have hA_bd : ‖A.eval z‖ ≤ CA * ‖z‖ ^ A.natDegree := by
        rw [Polynomial.eval_eq_sum_range]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∈ Finset.range (A.natDegree + 1), ‖A.coeff i * z ^ i‖
            = ∑ i ∈ Finset.range (A.natDegree + 1), ‖A.coeff i‖ * ‖z‖ ^ i := by
                refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_pow]
          _ ≤ ∑ i ∈ Finset.range (A.natDegree + 1), ‖A.coeff i‖ * ‖z‖ ^ A.natDegree := by
                refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                exact pow_le_pow_right₀ hz1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          _ = CA * ‖z‖ ^ A.natDegree := (Finset.sum_mul _ _ _).symm
      have hB_split : B.eval z =
          B.leadingCoeff * z ^ B.natDegree + ∑ i ∈ Finset.range B.natDegree, B.coeff i * z ^ i := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff, add_comm]
      have hB_tail :
          ‖∑ i ∈ Finset.range B.natDegree, B.coeff i * z ^ i‖ ≤ CB * ‖z‖ ^ (B.natDegree - 1) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∈ Finset.range B.natDegree, ‖B.coeff i * z ^ i‖
            = ∑ i ∈ Finset.range B.natDegree, ‖B.coeff i‖ * ‖z‖ ^ i := by
                refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_pow]
          _ ≤ ∑ i ∈ Finset.range B.natDegree, ‖B.coeff i‖ * ‖z‖ ^ (B.natDegree - 1) := by
                refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                exact pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
          _ = CB * ‖z‖ ^ (B.natDegree - 1) := (Finset.sum_mul _ _ _).symm
      have hB_lo : ‖B.leadingCoeff‖ * ‖z‖ ^ B.natDegree - CB * ‖z‖ ^ (B.natDegree - 1) ≤
          ‖B.eval z‖ := by
        rw [hB_split]
        have htri := norm_sub_norm_le (B.leadingCoeff * z ^ B.natDegree)
          (-(∑ i ∈ Finset.range B.natDegree, B.coeff i * z ^ i))
        rw [sub_neg_eq_add, norm_neg, norm_mul, norm_pow] at htri
        linarith
      have hpow_A : ‖z‖ ^ A.natDegree ≤ ‖z‖ ^ (B.natDegree - 1) :=
        pow_le_pow_right₀ hz1 (by omega)
      have hpow_B : ‖z‖ ^ B.natDegree = ‖z‖ * ‖z‖ ^ (B.natDegree - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hB_pos]
      have hR_bound : 2 * (CA + CB) ≤ ‖B.leadingCoeff‖ * ‖z‖ := by
        have hz_bd : 2 * (CA + CB) / ‖B.leadingCoeff‖ ≤ ‖z‖ :=
          (le_max_right _ _).trans ((le_max_right _ _).trans hz)
        calc 2 * (CA + CB) = ‖B.leadingCoeff‖ * (2 * (CA + CB) / ‖B.leadingCoeff‖) := by
              field_simp [hlc_pos.ne']
          _ ≤ ‖B.leadingCoeff‖ * ‖z‖ := mul_le_mul_of_nonneg_left hz_bd hlc_pos.le
      have hpow_nn : 0 ≤ ‖z‖ ^ (B.natDegree - 1) := pow_nonneg (norm_nonneg z) _
      have hsum_le : (CA + CB) * ‖z‖ ^ (B.natDegree - 1) ≤
          (1 / 2 : ℝ) * (‖B.leadingCoeff‖ * ‖z‖ ^ B.natDegree) := by
        rw [hpow_B]
        nlinarith
      rw [add_mul] at hsum_le
      have hA_le_B : ‖A.eval z‖ ≤ ‖B.eval z‖ := by
        have hCA_le : CA * ‖z‖ ^ A.natDegree ≤ CA * ‖z‖ ^ (B.natDegree - 1) :=
          mul_le_mul_of_nonneg_left hpow_A hCA_nn
        have hB_half : (1 / 2 : ℝ) * (‖B.leadingCoeff‖ * ‖z‖ ^ B.natDegree) ≤
            ‖B.leadingCoeff‖ * ‖z‖ ^ B.natDegree := by
          have : 0 ≤ ‖B.leadingCoeff‖ * ‖z‖ ^ B.natDegree :=
            mul_nonneg hlc_pos.le (pow_nonneg (norm_nonneg z) _)
          linarith
        linarith
      refine ⟨hBz, ?_⟩
      rw [norm_div]
      exact div_le_one_of_le₀ hA_le_B (norm_nonneg _)
  obtain ⟨R₀, hR₀_ge1, hR₀⟩ := hnorm_le
  filter_upwards [eventually_ge_atTop (max R₀ (max (Rp + 1) (Rq + 1)))] with R hR
  have hRR₀ : R₀ ≤ R := (le_max_left _ _).trans hR
  have hRRp : Rp + 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRRq : Rq + 1 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR_pos : 0 < R := zero_lt_one.trans_le (hR₀_ge1.trans hRR₀)
  rw [proximity_top]
  refine (circleAverage_congr_sphere (f₂ := fun _ ↦ (0 : ℝ)) fun z hz ↦ ?_).trans
    (circleAverage_const 0 0 R)
  have hzn : ‖z‖ = R := by
    simpa [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] using hz
  have hpz : r.num.eval z ≠ 0 := fun h0 ↦ by have := hRp z h0; linarith
  have hqz : r.denom.eval z ≠ 0 := fun h0 ↦ by have := hRq z h0; linarith
  obtain ⟨hBz, hnorm1⟩ := hR₀ z (by rw [hzn]; exact hRR₀)
  rw [hrep z hqz hpz hBz, posLog_eq_zero_iff, abs_of_nonneg (norm_nonneg _)]
  exact hnorm1

/-- **Logarithmic derivative lemma (iterated derivatives)** in `IsFiniteMeasureSmallError` form for
every non-constant meromorphic function `f : ℂ → ℂ` (rational or transcendental). -/
theorem isFiniteMeasureSmallError_proximity_iteratedDeriv_div {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (k : ℕ) :
    IsFiniteMeasureSmallError f (fun r ↦ proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hdiv1 : (fun z ↦ iteratedDeriv 0 f z / f z) =ᶠ[codiscrete ℂ] fun _ : ℂ ↦ (1 : ℂ) := by
      filter_upwards [codiscrete_ne_zero_of_meromorphic hf.meromorphic hf.not_codiscrete_zero]
        with z hz
      simp [iteratedDeriv_zero, div_self hz]
    refine (IsFiniteMeasureSmallError.zero f).congr_eventually ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [proximity_congr_codiscrete hdiv1 (by linarith), proximity_const]
    simp
  · rcases isRationalFunction_or_isTranscendental hf with hrat | htrans
    · obtain ⟨r, _, hr0, _, heq⟩ :=
        exists_ratFunc_not_const_of_isNonconstantMeromorphic hf hrat
      have hdiv_eq : (fun z ↦ iteratedDeriv k f z / f z) =ᶠ[codiscrete ℂ]
          (fun z ↦ iteratedDeriv k (evalRatFunc r) z / evalRatFunc r z) := by
        filter_upwards [eventuallyEq_codiscrete_iteratedDeriv heq k, heq] with z h1 h2
        rw [h1, h2]
      refine (IsFiniteMeasureSmallError.zero f).congr_eventually ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        proximity_iteratedDeriv_div_evalRatFunc_eventually_zero hr0 hk] with R hR1 hRz
      rw [proximity_congr_codiscrete hdiv_eq (by linarith)]
      exact hRz.symm
    · obtain ⟨E, hEm, _, hEt, C, _, hbd⟩ :=
        exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le hf.meromorphic k
      have hgrowth := (isFiniteMeasureSmallError_growth_of_isTranscendental htrans).const_mul C
      refine hgrowth.of_isSmallError_le ⟨E, hEm, hEt, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1 hrE
      have hle := (hbd hr1 hrE).1
      have hS2_nn : 0 ≤ C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
        have hC0 : 0 ≤ C := by linarith
        have h_nn : 0 ≤ log⁺ (characteristic f ⊤ r) + Real.log r + 1 :=
          by linarith [posLog_nonneg (x := characteristic f ⊤ r), Real.log_nonneg hr1]
        exact mul_nonneg hC0 h_nn
      rw [abs_of_nonneg (proximity_nonneg r), abs_of_nonneg hS2_nn]
      exact hle

/-- **Logarithmic derivative lemma (`logDeriv`)** in `IsFiniteMeasureSmallError` form for every
non-constant meromorphic function `f : ℂ → ℂ`. -/
theorem isFiniteMeasureSmallError_proximity_logDeriv {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f) :
    IsFiniteMeasureSmallError f (fun r ↦ proximity (logDeriv f) ⊤ r) := by
  have h := isFiniteMeasureSmallError_proximity_iteratedDeriv_div hf 1
  rwa [show (fun z ↦ iteratedDeriv 1 f z / f z) = logDeriv f from funext fun z ↦ by
    rw [iteratedDeriv_one, logDeriv_apply]] at h

/-! ### Section 3: First Main Theorem, Shift/Möbius/Small-Function Invariance, and Mokhon'ko -/

/-- **First Main Theorem** in `IsFiniteMeasureSmallError` form for every non-constant meromorphic
`f : ℂ → ℂ` and `a : WithTop ℂ`. -/
theorem firstMainTheorem_isFiniteMeasureSmallError {f : ℂ → ℂ} (hf : IsNonconstantMeromorphic f)
    (a : WithTop ℂ) :
    ∃ R : ℝ → ℝ, IsFiniteMeasureSmallError f R ∧
      ∀ᶠ r in atTop, proximity f a r + logCounting f a r = characteristic f ⊤ r + R r := by
  cases a with
  | top =>
    exact ⟨fun _ ↦ 0, IsFiniteMeasureSmallError.zero f,
      Eventually.of_forall fun r ↦ by simp [characteristic]⟩
  | coe a₀ =>
    have hO : (fun r ↦ characteristic f (a₀ : WithTop ℂ) r - characteristic f ⊤ r) =O[atTop]
        (1 : ℝ → ℝ) := by
      let h : ℂ → ℂ := fun z ↦ f z - a₀
      have hh : Meromorphic h := hf.meromorphic.fun_sub (Meromorphic.const a₀)
      have hchar : characteristic f (a₀ : WithTop ℂ) = characteristic h⁻¹ ⊤ := by
        simp only [characteristic,
          (by ext r; simp [h, proximity_coe, proximity_top] :
            proximity f (a₀ : WithTop ℂ) = proximity h⁻¹ ⊤),
          (by rw [logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv]; rfl :
            logCounting f (a₀ : WithTop ℂ) = logCounting h⁻¹ ⊤)]
      have hO1 := ((isBigO_characteristic_sub_characteristic_shift (a₀ := a₀) hf.meromorphic).add
        (isBigO_characteristic_sub_characteristic_inv hh)).neg_left
      exact hO1.congr_left fun r ↦ by simp [hchar, h]
    refine ⟨_, isFiniteMeasureSmallError_of_isBigO_one hf hO, Eventually.of_forall fun r ↦ ?_⟩
    change characteristic f (a₀ : WithTop ℂ) r = _
    ring

/-- Shifting `f` by a constant changes `characteristic f ⊤` by `IsFiniteMeasureSmallError f`. -/
theorem characteristic_shift_sub_isFiniteMeasureSmallError {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (a : ℂ) :
    IsFiniteMeasureSmallError f
      (fun r ↦ characteristic (fun z ↦ f z - a) ⊤ r - characteristic f ⊤ r) :=
  isFiniteMeasureSmallError_of_isBigO_one hf
    ((isBigO_characteristic_sub_characteristic_shift (a₀ := a) hf.meromorphic).neg_left.congr_left
      fun _ ↦ by simp)

/-- Postcomposing `f` with a non-degenerate Möbius map changes `characteristic f ⊤` by
`IsFiniteMeasureSmallError f`. -/
theorem characteristic_moebius_sub_isFiniteMeasureSmallError {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) {a b c d : ℂ} (hΔ : a * d - b * c ≠ 0) :
    IsFiniteMeasureSmallError f
      (fun r ↦ characteristic (fun z ↦ (a * f z + b) / (c * f z + d)) ⊤ r -
        characteristic f ⊤ r) :=
  isFiniteMeasureSmallError_of_isBigO_one hf
    ((isBigO_characteristic_sub_characteristic_moebius hf.meromorphic hΔ).neg_left.congr_left
      fun _ ↦ by simp; rfl)

private lemma characteristic_neg_top {a : ℂ → ℂ} (r : ℝ) :
    characteristic (fun z ↦ -a z) ⊤ r = characteristic a ⊤ r := by
  have hprox : proximity (fun z ↦ -a z) ⊤ r = proximity a ⊤ r := by
    simp [proximity_top]
  have hdiv : divisor (fun z ↦ -a z) univ = divisor a univ := by
    have hsmul : (fun z ↦ -a z) = (-1 : ℂ) • a := funext fun z ↦ by simp
    rw [hsmul]
    exact divisor_const_smul (by norm_num)
  simp [characteristic, hprox, logCounting_top, hdiv]

/-- Subtracting a small function `a` changes `characteristic f ⊤` by
`IsFiniteMeasureSmallError f`. -/
theorem characteristic_smallFun_sub_isFiniteMeasureSmallError {f a : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (ha : IsSmallFunction f a) :
    IsFiniteMeasureSmallError f
      (fun r ↦ characteristic (fun z ↦ f z - a z) ⊤ r - characteristic f ⊤ r) := by
  have hS : IsFiniteMeasureSmallError f (fun r ↦ characteristic a ⊤ r + Real.log 2) :=
    ha.isFiniteMeasureSmallError.add (IsFiniteMeasureSmallError.of_const hf (Real.log 2))
  refine hS.of_abs_le ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hup : characteristic (fun z ↦ f z - a z) ⊤ r ≤
      characteristic f ⊤ r + characteristic a ⊤ r + Real.log 2 := by
    have h1 := characteristic_add_top_le hf.meromorphic ha.meromorphic.neg hr1
    rw [show f + (-a) = fun z ↦ f z - a z from funext fun z ↦ sub_eq_add_neg _ _] at h1
    change _ ≤ characteristic f ⊤ r + characteristic (fun z ↦ -a z) ⊤ r + Real.log 2 at h1
    rwa [characteristic_neg_top] at h1
  have hlo : characteristic f ⊤ r ≤
      characteristic (fun z ↦ f z - a z) ⊤ r + characteristic a ⊤ r + Real.log 2 := by
    have h2 := characteristic_add_top_le (hf.meromorphic.fun_sub ha.meromorphic) ha.meromorphic hr1
    rwa [show (fun z ↦ f z - a z) + a = f from funext fun z ↦ sub_add_cancel _ _] at h2
  have hnn : 0 ≤ characteristic a ⊤ r + Real.log 2 :=
    add_nonneg (characteristic_nonneg hr1) (Real.log_nonneg one_le_two)
  rw [abs_of_nonneg hnn, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Dividing by a non-codiscretely-zero small function `a` changes `characteristic f ⊤` by
`IsFiniteMeasureSmallError f`. -/
theorem characteristic_smallFun_div_isFiniteMeasureSmallError {f a : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (ha : IsSmallFunction f a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) :
    IsFiniteMeasureSmallError f
      (fun r ↦ characteristic (fun z ↦ f z / a z) ⊤ r - characteristic f ⊤ r) := by
  set Ca : ℝ := max |Real.log ‖a 0‖| |Real.log ‖meromorphicTrailingCoeffAt a 0‖|
  have hCa_nn : 0 ≤ Ca := (abs_nonneg _).trans (le_max_left _ _)
  have hS : IsFiniteMeasureSmallError f (fun r ↦ characteristic a ⊤ r + Ca) :=
    ha.isFiniteMeasureSmallError.add (IsFiniteMeasureSmallError.of_const hf Ca)
  refine hS.of_abs_le ?_
  have hmul_eq : f =ᶠ[codiscrete ℂ] (fun z ↦ f z / a z) * a := by
    filter_upwards [codiscrete_ne_zero_of_meromorphic ha.meromorphic ha0] with z hz
    simp [div_mul_cancel₀ _ hz]
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hdiv_m : Meromorphic (fun z ↦ f z / a z) := hf.meromorphic.div ha.meromorphic
  have hup : characteristic (fun z ↦ f z / a z) ⊤ r ≤
      characteristic f ⊤ r + characteristic a⁻¹ ⊤ r := by
    rw [show (fun z ↦ f z / a z) = f * a⁻¹ from funext fun z ↦ div_eq_mul_inv _ _]
    exact characteristic_mul_top_le_add hf.meromorphic ha.meromorphic.inv hr1
  have hinv : characteristic a⁻¹ ⊤ r ≤ characteristic a ⊤ r + Ca := by
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le ha.meromorphic (R := r))).1]
  have hlo : characteristic f ⊤ r ≤
      characteristic (fun z ↦ f z / a z) ⊤ r + characteristic a ⊤ r := by
    rw [characteristic_congr_codiscrete hmul_eq hr0]
    exact characteristic_mul_top_le_add hdiv_m ha.meromorphic hr1
  have hnn : 0 ≤ characteristic a ⊤ r + Ca := add_nonneg (characteristic_nonneg hr1) hCa_nn
  rw [abs_of_nonneg hnn, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Mokhon'ko's theorem**: for any non-constant meromorphic `f` and nonzero coprime polynomials
`P Q : ℂ[X]`, `T(r, P(f)/Q(f)) - max(deg P, deg Q) * T(r, f)` is `IsFiniteMeasureSmallError f`. -/
theorem characteristic_rational_comp_sub_isFiniteMeasureSmallError {f : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) :
    IsFiniteMeasureSmallError f
      (fun r ↦ characteristic (fun z ↦ P.eval (f z) / Q.eval (f z)) ⊤ r -
        (max P.natDegree Q.natDegree : ℝ) * characteristic f ⊤ r) :=
  isFiniteMeasureSmallError_of_isBigO_one hf
    (isBigO_characteristic_polynomial_div_comp_sub_of_coprime hP hQ hcop hf.meromorphic
      hf.not_const)

/-- For non-constant meromorphic `f`, non-codiscretely-zero small function `a`, and `1 ≤ n`,
`f ^ n / a` is non-constant meromorphic and shares the exact same `IsFiniteMeasureSmallError`
class as `f`. -/
theorem isFiniteMeasureSmallError_characteristic_smallFun_nonconstant {f a : ℂ → ℂ}
    (hf : IsNonconstantMeromorphic f) (ha : IsSmallFunction f a)
    (ha0 : ¬ a =ᶠ[codiscrete ℂ] 0) {n : ℕ} (hn : 1 ≤ n) (S : ℝ → ℝ) :
    IsNonconstantMeromorphic (fun z ↦ f z ^ n / a z) ∧
      (IsFiniteMeasureSmallError f S ↔ IsFiniteMeasureSmallError (fun z ↦ f z ^ n / a z) S) := by
  let F : ℂ → ℂ := fun z ↦ f z ^ n / a z
  have hF_m : Meromorphic F := (hf.meromorphic.fun_pow (n := n)).fun_div ha.meromorphic
  set Ca : ℝ := max |Real.log ‖a 0‖| |Real.log ‖meromorphicTrailingCoeffAt a 0‖|
  have hCa_nn : 0 ≤ Ca := (abs_nonneg _).trans (le_max_left _ _)
  have hdiff_small :
      IsFiniteMeasureSmallError f
        (fun r ↦ characteristic F ⊤ r - (n : ℝ) * characteristic f ⊤ r) := by
    have hS : IsFiniteMeasureSmallError f (fun r ↦ characteristic a ⊤ r + Ca) :=
      ha.isFiniteMeasureSmallError.add (IsFiniteMeasureSmallError.of_const hf Ca)
    refine hS.of_abs_le ?_
    have hmul_eq : (fun z ↦ f z ^ n) =ᶠ[codiscrete ℂ] F * a := by
      filter_upwards [codiscrete_ne_zero_of_meromorphic ha.meromorphic ha0] with z hz
      simp [F, div_mul_cancel₀ _ hz]
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hpow_char : characteristic (fun z ↦ f z ^ n) ⊤ r = (n : ℝ) * characteristic f ⊤ r := by
      change characteristic (f ^ n) ⊤ r = _
      rw [characteristic_pow_top hf.meromorphic, Pi.smul_apply, nsmul_eq_mul]
    have hup : characteristic F ⊤ r ≤
        (n : ℝ) * characteristic f ⊤ r + characteristic a⁻¹ ⊤ r := by
      rw [← hpow_char, show F = (f ^ n) * a⁻¹ from funext fun z ↦ by simp [F, div_eq_mul_inv]]
      exact characteristic_mul_top_le_add (hf.meromorphic.pow (n := n)) ha.meromorphic.inv hr1
    have hinv : characteristic a⁻¹ ⊤ r ≤ characteristic a ⊤ r + Ca := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le ha.meromorphic (R := r))).1]
    have hlo : (n : ℝ) * characteristic f ⊤ r ≤
        characteristic F ⊤ r + characteristic a ⊤ r := by
      rw [← hpow_char, characteristic_congr_codiscrete hmul_eq hr0]
      exact characteristic_mul_top_le_add hF_m ha.meromorphic hr1
    have hnn : 0 ≤ characteristic a ⊤ r + Ca := add_nonneg (characteristic_nonneg hr1) hCa_nn
    rw [abs_of_nonneg hnn, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hF_nc : IsNonconstantMeromorphic F := by
    refine (isNonconstantMeromorphic_def F).mpr ⟨hF_m, ?_⟩
    rintro ⟨c, hc⟩
    have hconst_char : ∀ᶠ r in atTop, characteristic F ⊤ r = log⁺ ‖c‖ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      rw [characteristic_congr_codiscrete hc (by linarith), characteristic_const]
    have hnT : IsFiniteMeasureSmallError f (fun r ↦ (n : ℝ) * characteristic f ⊤ r) := by
      have h1 : IsFiniteMeasureSmallError f
          (fun r ↦ (n : ℝ) * characteristic f ⊤ r - log⁺ ‖c‖) := by
        refine (hdiff_small.neg).congr_eventually ?_
        filter_upwards [hconst_char] with r hr
        rw [hr]; ring
      simpa using h1.add (IsFiniteMeasureSmallError.of_const hf (log⁺ ‖c‖))
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hT : IsFiniteMeasureSmallError f (characteristic f ⊤) := by
      simpa [hn_ne] using hnT.const_mul (n : ℝ)⁻¹
    exact hf.not_isFiniteMeasureSmallError_characteristic hT
  refine ⟨hF_nc, ?_⟩
  obtain ⟨E, hEm, hEs, hEt, hbd⟩ := (isFiniteMeasureSmallError_def _ _).mp hdiff_small
  have hbd_half := hbd (1 / 2) (by norm_num)
  have hFn_le : ∃ E' : Set ℝ, MeasurableSet E' ∧ E' ⊆ Ioi 0 ∧ volume E' < ⊤ ∧
      ∀ᶠ r in atTop, r ∉ E' → characteristic F ⊤ r ≤ ((n : ℝ) + 1 / 2) * characteristic f ⊤ r := by
    refine ⟨E, hEm, hEs, hEt, ?_⟩
    filter_upwards [hbd_half] with r hr hrE
    have h1 := (abs_le.mp (hr hrE)).2
    linarith
  have hfF_le : ∃ E' : Set ℝ, MeasurableSet E' ∧ E' ⊆ Ioi 0 ∧ volume E' < ⊤ ∧
      ∀ᶠ r in atTop, r ∉ E' → characteristic f ⊤ r ≤ 2 * characteristic F ⊤ r := by
    refine ⟨E, hEm, hEs, hEt, ?_⟩
    filter_upwards [hbd_half, hf.eventually_characteristic_top_pos] with r hr hT_pos hrE
    have h1 := (abs_le.mp (hr hrE)).1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle_n : characteristic f ⊤ r ≤ (n : ℝ) * characteristic f ⊤ r :=
      le_mul_of_one_le_left hT_pos.le hn1
    linarith
  exact ⟨fun hfS ↦ hfS.of_characteristic_le two_pos hfF_le,
    fun hFS ↦ hFS.of_characteristic_le (by positivity) hFn_le⟩

end Papers.arxiv_1608_02228
