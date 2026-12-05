/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Quang Huy, Do Sang Kim, Nguyen Van
   Tuyen, "Strong Second-Order Karush--Kuhn--Tucker Optimality Conditions for Vector
   Optimization", arXiv:1612.00142, https://arxiv.org/abs/1612.00142. Original paper copyright
   (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1612_00142.Defs

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Worked Examples and Theorem 4.3 Counterexample for `arXiv:1612.00142`

This module formalizes all worked examples from Huy, Kim, and Tuyen (`arXiv:1612.00142`,
Sections 3--4) together with the counterexample documenting the missing nonemptiness hypothesis
in the unamended Theorem 4.3 and Remark 4.1(ii):

1. **Example 3.1**:
   `ex31Obj` and `ex31Con` on `EuclideanSpace ℝ (Fin 2)` at `x⁰ = 0`, showing strict inclusions
   `⋂ i, posTangentConeAt (maedaSet ex31Obj ex31Con 0 i) 0 ⊂ ⋂ i, posTangentConeAt (rnSet ... i) 0`
   and
   `⋂ i, secondOrderTangentSet (maedaSet ... i) 0 0 ⊂ ⋂ i, secondOrderTangentSet (rnSet ...) 0 0`.
2. **Example 4.1 (oscillating `x₁² sin(ln |x₁|)` problem)**:
   `ex41Obj` and `ex41Con` on `EuclideanSpace ℝ (Fin 2)` at `x⁰ = 0` and critical direction
   `u = EuclideanSpace.single 0 1`, proving `IsC11`, non-differentiability of
   `gradient (ex41Obj 0)` at `0`, Geoffrion proper efficiency of `0`, exact evaluation
   `secondOrderSymmetricSubdiff (ex41Obj 0) 0 u` as `[4 - √10, 4 + √10] × {0}`,
   directional support maxima `4 ± √10`, `secondOrderLinearizingSet = ∅`, `HoldsGASORC`, and
   `HoldsSSKKT`.
3. **Example 4.2**:
   the problem of Example 3.1 at `x⁰ = 0`, proving Pareto efficiency, failure of Geoffrion proper
   efficiency, `HoldsGASORC`, failure of `HoldsASORC`, failure of `HoldsSSKKT`, and solvability of
   the strict second-order lexicographic descent system at `u = 0`.
4. **Counterexample to unamended Theorem 4.3 and Remark 4.1(ii)**:
   smooth quadratic data `errataObj` and `errataCon` on `EuclideanSpace ℝ (Fin 2)` with
   `feasibleSet errataCon = {0}`, `u = EuclideanSpace.single 0 1 ∈ criticalCone`,
   `secondOrderLinearizingSet = ∅`, `HoldsASORC`, `HoldsGASORC`, and `¬ HoldsSSKKT`.

## Main declarations

- `Papers.arxiv_1612_00142.ex31Obj`, `Papers.arxiv_1612_00142.ex31Con`,
  `Papers.arxiv_1612_00142.iInter_posTangentConeAt_maedaSet_ex31_ssubset`,
  `Papers.arxiv_1612_00142.iInter_secondOrderTangentSet_maedaSet_ex31_ssubset`.
- `Papers.arxiv_1612_00142.ex41Obj`, `Papers.arxiv_1612_00142.ex41Con`,
  `Papers.arxiv_1612_00142.secondOrderSymmetricSubdiff_ex41Obj_zero`,
  `Papers.arxiv_1612_00142.holdsGASORC_ex41`, `Papers.arxiv_1612_00142.holdsSSKKT_ex41`.
- `Papers.arxiv_1612_00142.isEfficient_ex31`,
  `Papers.arxiv_1612_00142.not_isGeoffrionProperlyEfficient_ex31`,
  `Papers.arxiv_1612_00142.holdsGASORC_ex31_zero`,
  `Papers.arxiv_1612_00142.not_holdsASORC_ex31_zero`,
  `Papers.arxiv_1612_00142.not_holdsSSKKT_ex31_zero`.
- `Papers.arxiv_1612_00142.errataObj`, `Papers.arxiv_1612_00142.errataCon`,
  `Papers.arxiv_1612_00142.holdsASORC_errata`, `Papers.arxiv_1612_00142.holdsGASORC_errata`,
  `Papers.arxiv_1612_00142.not_holdsSSKKT_errata`.

## Source correspondence

Anchored to Huy, Kim, and Tuyen (`arXiv:1612.00142`):

- Section 3, Example 3.1: `ex31Obj`, `ex31Con`, and the strict tangent and second-order tangent
  inclusions.
- Section 4, Example 4.1: `ex41Obj`, `ex41Con`, and the full $C^{1,1} \setminus C^2$ `SSKKT`
  verification.
- Section 4, Example 4.2: Pareto efficiency without Geoffrion proper efficiency, `GASORC` without
  `ASORC`, failure of `SSKKT`, and lexicographic descent.
- Section 4, Theorem 4.3 & Remark 4.1(ii): `errataObj` and `errataCon` showing the need for the
  additional hypothesis when `L²(Q; x⁰, u) = ∅`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and Part 4 below (`errataObj`, `errataCon`,
`not_holdsSSKKT_errata`).
-/

@[expose] public section

open Filter Set VariationalAnalysis
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_1612_00142

/-! ### Private Euclidean and 1D calculus helpers -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma toDual_eq_innerSL_E2 (g : E2) :
    InnerProductSpace.toDual ℝ E2 g = innerSL ℝ g := by
  ext v; rfl

private lemma e2_norm_le (x : E2) : |x 0| ≤ ‖x‖ ∧ |x 1| ≤ ‖x‖ :=
  ⟨by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2),
   by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)⟩

private lemma inner_e2_left (a b : ℝ) (x : E2) :
    ⟪e2 a b, x⟫_ℝ = a * x 0 + b * x 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, e2_def]
  simp [mul_comm]

private lemma inner_e2_right (x : E2) (a b : ℝ) :
    ⟪x, e2 a b⟫_ℝ = x 0 * a + x 1 * b := by
  rw [real_inner_comm, inner_e2_left]; ring

private lemma hasFDerivAt_e2_decomp {f₀ f₁ : ℝ → ℝ} {d₀ d₁ : ℝ} {x : E2}
    (h₀ : HasDerivAt f₀ d₀ (x 0)) (h₁ : HasDerivAt f₁ d₁ (x 1)) :
    HasFDerivAt (fun y : E2 ↦ f₀ (y 0) + f₁ (y 1)) (innerSL ℝ (e2 d₀ d₁)) x := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hc0 : HasFDerivAt (fun y : E2 ↦ f₀ (y 0)) (d₀ • p0) x :=
    h₀.comp_hasFDerivAt x p0.hasFDerivAt
  have hc1 : HasFDerivAt (fun y : E2 ↦ f₁ (y 1)) (d₁ • p1) x :=
    h₁.comp_hasFDerivAt x p1.hasFDerivAt
  refine (hc0.add hc1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [add_apply, smul_apply, smul_apply, innerSL_apply_apply, inner_e2_left]
  simp [p0, p1, smul_eq_mul]

private lemma gradient_e2_decomp {f₀ f₁ : ℝ → ℝ} {d₀ d₁ : ℝ} {x : E2}
    (h₀ : HasDerivAt f₀ d₀ (x 0)) (h₁ : HasDerivAt f₁ d₁ (x 1)) :
    gradient (fun y : E2 ↦ f₀ (y 0) + f₁ (y 1)) x = e2 d₀ d₁ := by
  rw [gradient, (hasFDerivAt_e2_decomp h₀ h₁).fderiv, ← toDual_eq_innerSL_E2,
    LinearIsometryEquiv.symm_apply_apply]

private lemma hessianOperator_diag_of_gradient_linear {φ : E2 → ℝ} {a b : ℝ}
    (hg : ∀ x, gradient φ x = e2 (a * x 0) (b * x 1)) (x u : E2) :
    TauCeti.hessianOperator φ x u = e2 (a * u 0) (b * u 1) := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let e0 : E2 := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : E2 := EuclideanSpace.single (1 : Fin 2) 1
  have hfd : HasFDerivAt (gradient φ) ((a • p0).smulRight e0 + (b • p1).smulRight e1) x := by
    have h0 : HasFDerivAt (fun y : E2 ↦ (a * p0 y) • e0) ((a • p0).smulRight e0) x :=
      (p0.hasFDerivAt.const_mul a).smul_const e0
    have h1 : HasFDerivAt (fun y : E2 ↦ (b * p1 y) • e1) ((b • p1).smulRight e1) x :=
      (p1.hasFDerivAt.const_mul b).smul_const e1
    have hsum : gradient φ = fun y : E2 ↦ (a * p0 y) • e0 + (b * p1 y) • e1 := by
      ext y i; rw [hg y]; fin_cases i <;> simp [p0, p1, e0, e1]
    rw [hsum]; exact h0.add h1
  rw [← TauCeti.fderiv_gradient, hfd.fderiv]
  ext i; fin_cases i <;> simp [p0, p1, e0, e1, mul_comm]

private lemma isC11_of_hasFDerivAt_lipschitz {φ : E2 → ℝ} (g : E2 → E2) (K : NNReal)
    (hf : ∀ x, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hlip : ∀ a b, ‖g a - g b‖ ≤ (K : ℝ) * ‖a - b‖) :
    IsC11 φ := by
  have hgrad : gradient φ = g := by
    ext x
    rw [gradient, (hf x).fderiv, ← toDual_eq_innerSL_E2, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨fun x ↦ (hf x).differentiableAt, ?_⟩
  rw [hgrad]
  exact (LipschitzWith.of_dist_le_mul (K := K) fun a b ↦ by
    simpa [dist_eq_norm] using hlip a b).locallyLipschitz

private lemma hasDerivAt_mul_abs (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hloc : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] fun s ↦ -s ^ 2 :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s (hs : s < 0) ↦ by
        dsimp only; rw [abs_of_neg hs]; ring
    exact (((hasDerivAt_pow 2 t).neg).congr_of_eventuallyEq hloc).congr_deriv
      (by rw [abs_of_neg ht]; ring)
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_abs]
    exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hloc : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] fun s ↦ s ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ by
        dsimp only; rw [abs_of_pos hs]; ring
    exact ((hasDerivAt_pow 2 t).congr_of_eventuallyEq hloc).congr_deriv
      (by rw [abs_of_pos ht]; ring)

private lemma hasDerivAt_log_abs {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log |s|) t⁻¹ t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hloc : (fun s : ℝ ↦ Real.log |s|) =ᶠ[𝓝 t] fun s ↦ Real.log (-s) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s (hs : s < 0) ↦ by
        dsimp only; rw [abs_of_neg hs]
    exact (((Real.hasDerivAt_log (neg_ne_zero.mpr ht)).comp t
      (hasDerivAt_id t).neg).congr_of_eventuallyEq hloc).congr_deriv (by simp [inv_neg])
  · have hloc : (fun s : ℝ ↦ Real.log |s|) =ᶠ[𝓝 t] fun s ↦ Real.log s :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s (hs : 0 < s) ↦ by
        dsimp only; rw [abs_of_pos hs]
    exact (Real.hasDerivAt_log ht).congr_of_eventuallyEq hloc

/-! ### Part 1: Example 3.1 -/

section Example31

/-- Objective map `f : ℝ² → ℝ³` of Example 3.1:
`f₀(x) = x₁`, `f₁(x) = x₀ + x₁²`, `f₂(x) = -x₀ - x₀ |x₀| + x₁²`. -/
noncomputable def ex31Obj : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun x ↦ x 1
  | 1 => fun x ↦ x 0 + (x 1) ^ 2
  | 2 => fun x ↦ -x 0 - x 0 * |x 0| + (x 1) ^ 2

/-- Constraint map `g : ℝ² → ℝ¹` of Example 3.1 (`g₀(x) = 0`, so `Q₀ = ℝ²`). -/
def ex31Con : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun _ ↦ 0

@[simp]
theorem feasibleSet_ex31Con : feasibleSet ex31Con = Set.univ := by
  ext x; simp [ex31Con]

@[simp]
theorem activeSet_ex31Con_zero : activeSet ex31Con 0 = Set.univ := by
  ext j; fin_cases j; simp [ex31Con]

theorem gradient_ex31Obj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (ex31Obj 0) x = e2 0 1 := by
  have heq : ex31Obj 0 = fun y : E2 ↦ (0 : ℝ) + y 1 := by ext y; simp [ex31Obj]
  rw [heq]; exact gradient_e2_decomp (hasDerivAt_const (x 0) 0) (hasDerivAt_id (x 1))

theorem gradient_ex31Obj_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (ex31Obj 1) x = e2 1 (2 * x 1) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 1) (x 1) := by
    simpa using hasDerivAt_pow 2 (x 1)
  exact gradient_e2_decomp (hasDerivAt_id (x 0)) h1

theorem gradient_ex31Obj_two (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (ex31Obj 2) x = e2 (-1 - 2 * |x 0|) (2 * x 1) := by
  have heq : ex31Obj 2 = fun y : E2 ↦ (-y 0 - y 0 * |y 0|) + (y 1) ^ 2 := by ext y; rfl
  have h0 : HasDerivAt (fun s : ℝ ↦ -s - s * |s|) (-1 - 2 * |x 0|) (x 0) :=
    ((hasDerivAt_id (x 0)).neg.sub (hasDerivAt_mul_abs (x 0))).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 1) (x 1) := by
    simpa using hasDerivAt_pow 2 (x 1)
  rw [heq]; exact gradient_e2_decomp h0 h1

theorem gradient_ex31Con_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (ex31Con 0) x = 0 := by
  ext i; simp [ex31Con, gradient]

/-- Every objective component of Example 3.1 belongs to `C^{1,1}(ℝ²)`. -/
theorem isC11_ex31Obj (i : Fin 3) : IsC11 (ex31Obj i) := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  fin_cases i <;> dsimp
  · exact IsC11.of_contDiff p1.contDiff
  · exact IsC11.of_contDiff (p0.contDiff.add (p1.contDiff.pow 2))
  · refine isC11_of_hasFDerivAt_lipschitz (fun x ↦ e2 (-1 - 2 * |x 0|) (2 * x 1))
      4 (fun x ↦ ?_) (fun a b ↦ ?_)
    · have heq : ex31Obj 2 = fun y : E2 ↦ (-y 0 - y 0 * |y 0|) + (y 1) ^ 2 := by ext y; rfl
      have h0 : HasDerivAt (fun s : ℝ ↦ -s - s * |s|) (-1 - 2 * |x 0|) (x 0) :=
        ((hasDerivAt_id (x 0)).neg.sub (hasDerivAt_mul_abs (x 0))).congr_deriv (by ring)
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 1) (x 1) := by
        simpa using hasDerivAt_pow 2 (x 1)
      rw [heq]; exact hasFDerivAt_e2_decomp h0 h1
    · rw [EuclideanSpace.norm_eq]
      have h0a : |a 0| - |b 0| ≤ ‖a - b‖ :=
        (abs_sub_abs_le_abs_sub (a 0) (b 0)).trans (e2_norm_le (a - b)).1
      have h0b : |b 0| - |a 0| ≤ ‖a - b‖ :=
        (abs_sub_abs_le_abs_sub (b 0) (a 0)).trans
          (by simpa [abs_sub_comm] using (e2_norm_le (a - b)).1)
      have h1a : a 1 - b 1 ≤ ‖a - b‖ := (le_abs_self _).trans (e2_norm_le (a - b)).2
      have h1b : b 1 - a 1 ≤ ‖a - b‖ :=
        (le_abs_self _).trans (by simpa [abs_sub_comm] using (e2_norm_le (a - b)).2)
      simp only [Fin.sum_univ_two, PiLp.sub_apply, e2_apply_zero, e2_apply_one,
        Real.norm_eq_abs, sq_abs]
      have hs0 : ((-1 - 2 * |a 0|) - (-1 - 2 * |b 0|)) ^ 2 ≤ 4 * ‖a - b‖ ^ 2 := by
        nlinarith [norm_nonneg (a - b)]
      have hs1 : (2 * a 1 - 2 * b 1) ^ 2 ≤ 4 * ‖a - b‖ ^ 2 := by
        nlinarith [norm_nonneg (a - b)]
      calc Real.sqrt (((-1 - 2 * |a 0|) - (-1 - 2 * |b 0|)) ^ 2 + (2 * a 1 - 2 * b 1) ^ 2)
          ≤ Real.sqrt ((4 : ℝ) ^ 2 * ‖a - b‖ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (a - b)])
        _ = ((4 : NNReal) : ℝ) * ‖a - b‖ := by
            rw [Real.sqrt_mul (sq_nonneg 4), Real.sqrt_sq (by norm_num),
              Real.sqrt_sq (norm_nonneg _)]
            norm_num

/-- The constraint map of Example 3.1 belongs to `C^{1,1}(ℝ²)`. -/
theorem isC11_ex31Con (j : Fin 1) : IsC11 (ex31Con j) := by
  fin_cases j; exact isC11_const 0

private lemma mem_rnSet_ex31_zero_iff (x : E2) :
    x ∈ rnSet ex31Obj ex31Con 0 0 ↔ x 1 ≤ 0 := by
  simp [ex31Obj]

private lemma mem_rnSet_ex31_one_iff (x : E2) :
    x ∈ rnSet ex31Obj ex31Con 0 1 ↔ x 0 + (x 1) ^ 2 ≤ 0 := by
  simp [ex31Obj]

private lemma mem_rnSet_ex31_two_iff (x : E2) :
    x ∈ rnSet ex31Obj ex31Con 0 2 ↔ -x 0 - x 0 * |x 0| + (x 1) ^ 2 ≤ 0 := by
  simp [ex31Obj]

private lemma ex31_two_ineq_eq_zero {x : E2}
    (h1 : x 0 + (x 1) ^ 2 ≤ 0) (h2 : -x 0 - x 0 * |x 0| + (x 1) ^ 2 ≤ 0) :
    x = 0 := by
  have hx0_nonneg : 0 ≤ x 0 := by
    by_contra hlt; push Not at hlt
    have habs : x 0 * |x 0| = -(x 0) ^ 2 := by rw [abs_of_neg hlt]; ring
    nlinarith [sq_pos_of_neg hlt, sq_nonneg (x 1)]
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
  ext i; fin_cases i <;> simp [hx0, hx1]

/-- In Example 3.1, Maeda's first sublevel set `Q⁰` collapses to `{0}`. -/
theorem maedaSet_ex31_zero_eq_singleton :
    maedaSet ex31Obj ex31Con 0 0 = {0} := by
  ext x
  simp only [mem_maedaSet_iff, feasibleSet_ex31Con, mem_univ, true_and, mem_singleton_iff]
  refine ⟨fun h ↦ ex31_two_ineq_eq_zero ?_ ?_,
    fun h ↦ by subst h; intro k _; fin_cases k <;> simp [ex31Obj]⟩
  · simpa [ex31Obj] using h 1 (by decide)
  · simpa [ex31Obj] using h 2 (by decide)

/-- In Example 3.1, `⋂ i, posTangentConeAt (maedaSet ex31Obj ex31Con 0 i) 0 = {0}`. -/
theorem iInter_posTangentConeAt_maedaSet_ex31 :
    (⋂ i, posTangentConeAt (maedaSet ex31Obj ex31Con 0 i) 0) = {0} := by
  refine Subset.antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · have hu0 : u ∈ posTangentConeAt ({0} : Set E2) 0 := by
      rw [← maedaSet_ex31_zero_eq_singleton]; exact mem_iInter.1 hu 0
    rcases mem_posTangentConeAt_iff_exists_seq_pos.1 hu0 with ⟨h, w, hh_pos, _, hw, hmem⟩
    have hw0 : ∀ k, w k = 0 := fun k ↦ by
      have hk := hmem k
      simp only [zero_add, mem_singleton_iff, smul_eq_zero] at hk
      exact hk.resolve_left (hh_pos k).ne'
    exact tendsto_nhds_unique hw (tendsto_const_nhds.congr fun k ↦ (hw0 k).symm)
  · rw [mem_singleton_iff.1 hu, mem_iInter]
    exact fun i ↦ zero_mem_posTangentConeAt_of_mem (mem_maedaSet_self (by simp) i)

private lemma posTangentConeAt_rnSet_ex31_zero :
    posTangentConeAt (rnSet ex31Obj ex31Con 0 0) 0 = {u : E2 | u 1 ≤ 0} := by
  ext u
  rw [mem_posTangentConeAt_iff_exists_seq_pos, mem_ofPred_eq]
  refine ⟨fun ⟨h, w, hh_pos, _, hw, hmem⟩ ↦ ?_, fun hu ↦ ?_⟩
  · refine isClosed_Iic.mem_of_tendsto
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto u).comp hw)
      (Eventually.of_forall fun k ↦ ?_)
    have hk := (mem_rnSet_ex31_zero_iff _).1 (hmem k)
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at hk
    exact nonpos_of_mul_nonpos_right hk (hh_pos k)
  · refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ u, fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun k ↦ ?_⟩
    rw [mem_rnSet_ex31_zero_iff]
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hu

private lemma posTangentConeAt_rnSet_ex31_one :
    posTangentConeAt (rnSet ex31Obj ex31Con 0 1) 0 = {u : E2 | u 0 ≤ 0} := by
  ext u
  rw [mem_posTangentConeAt_iff_exists_seq_pos, mem_ofPred_eq]
  refine ⟨fun ⟨h, w, hh_pos, _, hw, hmem⟩ ↦ ?_, fun hu ↦ ?_⟩
  · refine isClosed_Iic.mem_of_tendsto
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto u).comp hw)
      (Eventually.of_forall fun k ↦ ?_)
    have hk := (mem_rnSet_ex31_one_iff _).1 (hmem k)
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at hk
    have hmul : h k * w k 0 ≤ 0 := by nlinarith [sq_nonneg (h k * w k 1)]
    exact nonpos_of_mul_nonpos_right hmul (hh_pos k)
  · let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let w : ℕ → E2 := fun k ↦ e2 (u 0 - t k * (u 1) ^ 2) (u 1)
    let e0 : E2 := EuclideanSpace.single (0 : Fin 2) 1
    have ht0 : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨t, w, fun _ ↦ by positivity, ht0, ?_, fun k ↦ ?_⟩
    · have hw_eq : w = fun k ↦ u - (t k * (u 1) ^ 2) • e0 := by
        ext k i; fin_cases i <;> simp [w, e0]
      rw [hw_eq]; simpa using tendsto_const_nhds.sub ((ht0.mul_const ((u 1) ^ 2)).smul_const e0)
    · rw [mem_rnSet_ex31_one_iff]
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul, w, e2_apply_zero, e2_apply_one]
      have htk : 0 < t k := by dsimp [t]; positivity
      nlinarith [sq_nonneg (t k)]

private lemma posTangentConeAt_rnSet_ex31_two :
    posTangentConeAt (rnSet ex31Obj ex31Con 0 2) 0 = {u : E2 | 0 ≤ u 0} := by
  ext u
  rw [mem_posTangentConeAt_iff_exists_seq_pos, mem_ofPred_eq]
  refine ⟨fun ⟨h, w, hh_pos, _, hw, hmem⟩ ↦ ?_, fun hu ↦ ?_⟩
  · refine isClosed_Ici.mem_of_tendsto
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto u).comp hw)
      (Eventually.of_forall fun k ↦ ?_)
    have hk := (mem_rnSet_ex31_two_iff _).1 (hmem k)
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at hk
    have hfactor : 0 < 1 + |h k * w k 0| := by positivity
    have hprod : 0 ≤ (h k * w k 0) * (1 + |h k * w k 0|) := by
      nlinarith [sq_nonneg (h k * w k 1)]
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hprod hfactor) (hh_pos k)
  · let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let w : ℕ → E2 := fun k ↦ e2 (u 0 + t k * (u 1) ^ 2) (u 1)
    let e0 : E2 := EuclideanSpace.single (0 : Fin 2) 1
    have ht0 : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨t, w, fun _ ↦ by positivity, ht0, ?_, fun k ↦ ?_⟩
    · have hw_eq : w = fun k ↦ u + (t k * (u 1) ^ 2) • e0 := by
        ext k i; fin_cases i <;> simp [w, e0]
      rw [hw_eq]; simpa using tendsto_const_nhds.add ((ht0.mul_const ((u 1) ^ 2)).smul_const e0)
    · rw [mem_rnSet_ex31_two_iff]
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul, w, e2_apply_zero, e2_apply_one]
      have htk : 0 < t k := by dsimp [t]; positivity
      have hx0_nn : 0 ≤ t k * (u 0 + t k * (u 1) ^ 2) :=
        mul_nonneg htk.le (add_nonneg hu (mul_nonneg htk.le (sq_nonneg _)))
      rw [abs_of_nonneg hx0_nn]
      nlinarith [sq_nonneg (t k * (u 0 + t k * (u 1) ^ 2))]

/-- In Example 3.1, `⋂ i, posTangentConeAt (rnSet ex31Obj ex31Con 0 i) 0` equals
`{u | u 0 = 0 ∧ u 1 ≤ 0}`. -/
theorem iInter_posTangentConeAt_rnSet_ex31 :
    (⋂ i, posTangentConeAt (rnSet ex31Obj ex31Con 0 i) 0) =
      {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0 ∧ u 1 ≤ 0} := by
  ext u
  rw [mem_iInter, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hu0, hu1⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [posTangentConeAt_rnSet_ex31_zero] at h0
    rw [posTangentConeAt_rnSet_ex31_one] at h1
    rw [posTangentConeAt_rnSet_ex31_two] at h2
    exact ⟨le_antisymm h1 h2, h0⟩
  · fin_cases i <;> dsimp
    · rw [posTangentConeAt_rnSet_ex31_zero]; exact hu1
    · rw [posTangentConeAt_rnSet_ex31_one]; exact hu0.le
    · rw [posTangentConeAt_rnSet_ex31_two]; exact hu0.ge

/-- **Example 3.1 (first-order strict inclusion)**:
`⋂ i, posTangentConeAt (maedaSet ex31Obj ex31Con 0 i) 0 ⊂ ⋂ i, posTangentConeAt (rnSet ... i) 0`.
-/
theorem iInter_posTangentConeAt_maedaSet_ex31_ssubset :
    (⋂ i, posTangentConeAt (maedaSet ex31Obj ex31Con 0 i) 0) ⊂
      ⋂ i, posTangentConeAt (rnSet ex31Obj ex31Con 0 i) 0 := by
  rw [iInter_posTangentConeAt_maedaSet_ex31, iInter_posTangentConeAt_rnSet_ex31, ssubset_iff_exists]
  refine ⟨fun u hu ↦ by simp [mem_singleton_iff.1 hu], e2 0 (-1), by simp, fun h ↦ ?_⟩
  have h1 := congr_arg (fun z : E2 ↦ z 1) h
  simp at h1

/-- **Example 3.1 (second-order strict inclusion at `u = 0`)**:
`⋂ i, secondOrderTangentSet (maedaSet ex31Obj ex31Con 0 i) 0 0 ⊂
  ⋂ i, secondOrderTangentSet (rnSet ...) 0 0`. -/
theorem iInter_secondOrderTangentSet_maedaSet_ex31_ssubset :
    (⋂ i, secondOrderTangentSet (maedaSet ex31Obj ex31Con 0 i) 0 0) ⊂
      ⋂ i, secondOrderTangentSet (rnSet ex31Obj ex31Con 0 i) 0 0 := by
  simp only [secondOrderTangentSet_zero_eq_posTangentConeAt]
  exact iInter_posTangentConeAt_maedaSet_ex31_ssubset

end Example31

/-! ### Part 2: Example 4.1 (`x₁² sin(ln |x₁|)` $C^{1,1} \setminus C^2$ illustration) -/

section Example41

private noncomputable def osc1D (t : ℝ) : ℝ :=
  if t = 0 then 0 else 2 * t ^ 2 + t ^ 2 * Real.sin (Real.log |t|)

private noncomputable def osc1D' (t : ℝ) : ℝ :=
  if t = 0 then 0 else 4 * t + 2 * t * Real.sin (Real.log |t|) + t * Real.cos (Real.log |t|)

private noncomputable def osc1D'' (t : ℝ) : ℝ :=
  4 + Real.sin (Real.log |t|) + 3 * Real.cos (Real.log |t|)

private lemma osc1D'_neg (t : ℝ) : osc1D' (-t) = -osc1D' t := by
  by_cases ht : t = 0
  · subst ht; simp [osc1D']
  · simp only [osc1D', neg_eq_zero, ht, ↓reduceIte, abs_neg]; ring

private lemma abs_osc1D'_le (t : ℝ) : |osc1D' t| ≤ 7 * |t| := by
  by_cases ht : t = 0
  · subst ht; simp [osc1D']
  · simp only [osc1D', ht, ↓reduceIte]
    have h1 : |4 * t + 2 * t * Real.sin (Real.log |t|) + t * Real.cos (Real.log |t|)| ≤
        |4 * t + 2 * t * Real.sin (Real.log |t|)| + |t * Real.cos (Real.log |t|)| :=
      abs_add_le _ _
    have h1' : |4 * t + 2 * t * Real.sin (Real.log |t|)| ≤
        |4 * t| + |2 * t * Real.sin (Real.log |t|)| := abs_add_le _ _
    have hsin : |2 * t * Real.sin (Real.log |t|)| ≤ 2 * |t| := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      nlinarith [Real.abs_sin_le_one (Real.log |t|), abs_nonneg t]
    have hcos : |t * Real.cos (Real.log |t|)| ≤ |t| := by
      rw [abs_mul]; nlinarith [Real.abs_cos_le_one (Real.log |t|), abs_nonneg t]
    have h4 : |4 * t| = 4 * |t| := by rw [abs_mul, abs_of_pos (by norm_num)]
    linarith

private lemma hasDerivAt_osc1D (t : ℝ) : HasDerivAt osc1D (osc1D' t) t := by
  by_cases ht : t = 0
  · subst ht
    simp only [osc1D', ↓reduceIte]
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc (by norm_num : (0 : ℝ) < 3))] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, osc1D, ↓reduceIte, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs]
    by_cases hh0 : h = 0
    · subst hh0; simp
    · simp only [hh0, ↓reduceIte]
      have h1 : |2 * h ^ 2 + h ^ 2 * Real.sin (Real.log |h|)| ≤
          |2 * h ^ 2| + |h ^ 2 * Real.sin (Real.log |h|)| := abs_add_le _ _
      have h2 : |2 * h ^ 2| = 2 * |h| ^ 2 := by rw [abs_mul, abs_of_pos two_pos, abs_pow]
      have h3 : |h ^ 2 * Real.sin (Real.log |h|)| ≤ |h| ^ 2 := by
        rw [abs_mul, abs_pow]; nlinarith [Real.abs_sin_le_one (Real.log |h|), sq_nonneg |h|]
      have h3h : 3 * |h| ≤ c := by linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).1 hh.le]
      calc |2 * h ^ 2 + h ^ 2 * Real.sin (Real.log |h|)|
          ≤ 3 * |h| ^ 2 := by linarith
        _ = (3 * |h|) * |h| := by ring
        _ ≤ c * |h| := mul_le_mul_of_nonneg_right h3h (abs_nonneg h)
  · simp only [osc1D', ht, ↓reduceIte]
    have hloc : osc1D =ᶠ[𝓝 t] fun s : ℝ ↦ 2 * s ^ 2 + s ^ 2 * Real.sin (Real.log |s|) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds ht) fun s (hs : s ≠ 0) ↦ by
        dsimp only; simp [osc1D, hs]
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.log |s|))
        (Real.cos (Real.log |t|) * t⁻¹) t := by
      change HasDerivAt (Real.sin ∘ fun s : ℝ ↦ Real.log |s|) (Real.cos (Real.log |t|) * t⁻¹) t
      exact (Real.hasDerivAt_sin (Real.log |t|)).comp t (hasDerivAt_log_abs ht)
    have htot : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 + s ^ 2 * Real.sin (Real.log |s|))
        (4 * t + 2 * t * Real.sin (Real.log |t|) + t * Real.cos (Real.log |t|)) t := by
      refine ((hsq.const_mul 2).add (hsq.mul hsin)).congr_deriv ?_
      field_simp [ht]; ring
    exact htot.congr_of_eventuallyEq hloc

private lemma hasDerivAt_osc1D' {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt osc1D' (osc1D'' t) t := by
  have hloc : osc1D' =ᶠ[𝓝 t]
      fun s : ℝ ↦ 4 * s + 2 * s * Real.sin (Real.log |s|) + s * Real.cos (Real.log |s|) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds ht) fun s (hs : s ≠ 0) ↦ by
      dsimp only; simp [osc1D', hs]
  have hlog := hasDerivAt_log_abs ht
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.log |s|))
      (Real.cos (Real.log |t|) * t⁻¹) t := by
    change HasDerivAt (Real.sin ∘ fun s : ℝ ↦ Real.log |s|) (Real.cos (Real.log |t|) * t⁻¹) t
    exact (Real.hasDerivAt_sin (Real.log |t|)).comp t hlog
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.log |s|))
      (-Real.sin (Real.log |t|) * t⁻¹) t := by
    change HasDerivAt (Real.cos ∘ fun s : ℝ ↦ Real.log |s|) (-Real.sin (Real.log |t|) * t⁻¹) t
    exact (Real.hasDerivAt_cos (Real.log |t|)).comp t hlog
  have htot : HasDerivAt
      (fun s : ℝ ↦ 4 * s + 2 * s * Real.sin (Real.log |s|) + s * Real.cos (Real.log |s|))
      (osc1D'' t) t := by
    have h1 := ((hasDerivAt_id t).const_mul 4).add (((hasDerivAt_id t).const_mul 2).mul hsin)
    refine (h1.add ((hasDerivAt_id t).mul hcos)).congr_deriv ?_
    dsimp [osc1D'']; field_simp [ht]; ring
  exact htot.congr_of_eventuallyEq hloc

private lemma continuous_osc1D' : Continuous osc1D' := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 8, div_pos hε (by norm_num), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    rw [Real.dist_eq]
    have h1 := abs_osc1D'_le y
    have h2 : 8 * |y| < ε := (lt_div_iff₀' (by norm_num : (0 : ℝ) < 8)).1 hy
    simp only [osc1D', ↓reduceIte, sub_zero] at h1 ⊢
    linarith [abs_nonneg y]
  · exact (hasDerivAt_osc1D' ht).continuousAt

private lemma osc1D''_mem_Icc (t : ℝ) :
    osc1D'' t ∈ Set.Icc (4 - Real.sqrt 10) (4 + Real.sqrt 10) := by
  have hcs : (Real.sin (Real.log |t|) + 3 * Real.cos (Real.log |t|)) ^ 2 ≤ 10 := by
    have hid : (Real.sin (Real.log |t|) + 3 * Real.cos (Real.log |t|)) ^ 2 +
        (3 * Real.sin (Real.log |t|) - Real.cos (Real.log |t|)) ^ 2 =
        10 * (Real.sin (Real.log |t|) ^ 2 + Real.cos (Real.log |t|) ^ 2) := by ring
    rw [Real.sin_sq_add_cos_sq, mul_one] at hid
    nlinarith [sq_nonneg (3 * Real.sin (Real.log |t|) - Real.cos (Real.log |t|))]
  have habs : |Real.sin (Real.log |t|) + 3 * Real.cos (Real.log |t|)| ≤ Real.sqrt 10 := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
  rcases abs_le.1 habs with ⟨hlo, hhi⟩
  dsimp [osc1D'']
  exact ⟨by linarith, by linarith⟩

private lemma osc1D'_diff_quotient_mem_Icc {a b : ℝ} (hab : a < b) :
    (osc1D' b - osc1D' a) / (b - a) ∈ Set.Icc (4 - Real.sqrt 10) (4 + Real.sqrt 10) := by
  have hnonneg_mvt : ∀ {p q : ℝ}, 0 ≤ p → p < q →
      (osc1D' q - osc1D' p) / (q - p) ∈ Set.Icc (4 - Real.sqrt 10) (4 + Real.sqrt 10) := by
    intro p q hp hpq
    obtain ⟨c, _, hceq⟩ := exists_hasDerivAt_eq_slope osc1D' osc1D'' hpq
      continuous_osc1D'.continuousOn fun x hx ↦ hasDerivAt_osc1D' (by linarith [hx.1])
    rw [← hceq]; exact osc1D''_mem_Icc c
  have hnonpos_mvt : ∀ {p q : ℝ}, p < q → q ≤ 0 →
      (osc1D' q - osc1D' p) / (q - p) ∈ Set.Icc (4 - Real.sqrt 10) (4 + Real.sqrt 10) := by
    intro p q hpq hq
    have heq : (osc1D' q - osc1D' p) / (q - p) = (osc1D' (-p) - osc1D' (-q)) / (-p - -q) := by
      rw [osc1D'_neg p, osc1D'_neg q]; ring
    rw [heq]; exact hnonneg_mvt (neg_nonneg.2 hq) (neg_lt_neg hpq)
  by_cases ha : 0 ≤ a
  · exact hnonneg_mvt ha hab
  · push Not at ha
    by_cases hb : b ≤ 0
    · exact hnonpos_mvt hab hb
    · push Not at hb
      have hleft := hnonpos_mvt ha le_rfl
      have hright := hnonneg_mvt le_rfl hb
      have hba : (0 : ℝ) < b - a := by linarith
      have hdecomp : (osc1D' b - osc1D' a) / (b - a) =
          (b / (b - a)) * ((osc1D' b - osc1D' 0) / (b - 0)) +
          ((-a) / (b - a)) * ((osc1D' 0 - osc1D' a) / (0 - a)) := by
        field_simp [hba.ne', hb.ne', ha.ne]; ring
      rw [hdecomp]
      have w1_nn : 0 ≤ b / (b - a) := div_nonneg hb.le hba.le
      have w2_nn : 0 ≤ (-a) / (b - a) := div_nonneg (neg_nonneg.2 ha.le) hba.le
      have wsum : b / (b - a) + (-a) / (b - a) = 1 := by field_simp [hba.ne']; ring
      have hlo1 : (b / (b - a)) * (4 - Real.sqrt 10) ≤
          (b / (b - a)) * ((osc1D' b - osc1D' 0) / (b - 0)) :=
        mul_le_mul_of_nonneg_left hright.1 w1_nn
      have hlo2 : ((-a) / (b - a)) * (4 - Real.sqrt 10) ≤
          ((-a) / (b - a)) * ((osc1D' 0 - osc1D' a) / (0 - a)) :=
        mul_le_mul_of_nonneg_left hleft.1 w2_nn
      have hhi1 : (b / (b - a)) * ((osc1D' b - osc1D' 0) / (b - 0)) ≤
          (b / (b - a)) * (4 + Real.sqrt 10) :=
        mul_le_mul_of_nonneg_left hright.2 w1_nn
      have hhi2 : ((-a) / (b - a)) * ((osc1D' 0 - osc1D' a) / (0 - a)) ≤
          ((-a) / (b - a)) * (4 + Real.sqrt 10) :=
        mul_le_mul_of_nonneg_left hleft.2 w2_nn
      have hsum_lo : (b / (b - a)) * (4 - Real.sqrt 10) +
          ((-a) / (b - a)) * (4 - Real.sqrt 10) = 4 - Real.sqrt 10 := by
        linear_combination (4 - Real.sqrt 10) * wsum
      have hsum_hi : (b / (b - a)) * (4 + Real.sqrt 10) +
          ((-a) / (b - a)) * (4 + Real.sqrt 10) = 4 + Real.sqrt 10 := by
        linear_combination (4 + Real.sqrt 10) * wsum
      exact ⟨by linarith, by linarith⟩

private lemma abs_osc1D'_sub_le (a b : ℝ) :
    |osc1D' a - osc1D' b| ≤ 8 * |a - b| := by
  have hsq : Real.sqrt 10 ≤ 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by norm_num)
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hm := osc1D'_diff_quotient_mem_Icc hab
    have hba_pos : 0 < b - a := sub_pos.2 hab
    rw [Set.mem_Icc, div_le_iff₀ hba_pos, le_div_iff₀ hba_pos] at hm
    rw [abs_sub_comm a b, abs_of_pos hba_pos, abs_le]
    exact ⟨by nlinarith [hm.1], by nlinarith [hm.2]⟩
  · simp
  · have hm := osc1D'_diff_quotient_mem_Icc hba
    have hab_pos : 0 < a - b := sub_pos.2 hba
    rw [Set.mem_Icc, div_le_iff₀ hab_pos, le_div_iff₀ hab_pos] at hm
    rw [abs_of_pos hab_pos, abs_le]
    exact ⟨by nlinarith [hm.1], by nlinarith [hm.2]⟩

/-- Objective map `f : ℝ² → ℝ²` of Example 4.1 (`f₁ = -f₀`). -/
noncomputable def ex41Obj : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun x ↦ if x 0 = 0 then (x 1) ^ 2 + x 1
      else 2 * (x 0) ^ 2 + (x 1) ^ 2 + x 1 + (x 0) ^ 2 * Real.sin (Real.log |x 0|)
  | 1 => fun x ↦ -ex41Obj 0 x

/-- Constraint map `g : ℝ² → ℝ¹` of Example 4.1 (`g₀(x) = -x₁`). -/
def ex41Con : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun x ↦ -x 1

private lemma ex41Obj_zero_eq_decomp (x : E2) :
    ex41Obj 0 x = osc1D (x 0) + ((x 1) ^ 2 + x 1) := by
  simp only [ex41Obj, osc1D]
  split_ifs <;> ring

private lemma ex41Obj_one_eq_neg : ex41Obj 1 = -ex41Obj 0 := by
  ext y; simp [ex41Obj]

theorem gradient_ex41Obj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (ex41Obj 0) x =
      e2 (if x 0 = 0 then 0
        else 4 * x 0 + 2 * x 0 * Real.sin (Real.log |x 0|) + x 0 * Real.cos (Real.log |x 0|))
        (2 * x 1 + 1) := by
  have heq : ex41Obj 0 = fun y : E2 ↦ osc1D (y 0) + ((y 1) ^ 2 + y 1) :=
    funext ex41Obj_zero_eq_decomp
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s) (2 * x 1 + 1) (x 1) :=
    ((hasDerivAt_pow 2 (x 1)).add (hasDerivAt_id (x 1))).congr_deriv (by ring)
  rw [heq]; exact gradient_e2_decomp (hasDerivAt_osc1D (x 0)) h1

theorem gradient_ex41Obj_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (ex41Obj 1) x = -gradient (ex41Obj 0) x := by
  have heq : ex41Obj 1 = fun y : E2 ↦ -osc1D (y 0) + -((y 1) ^ 2 + y 1) := by
    ext y; rw [ex41Obj_one_eq_neg, Pi.neg_apply, ex41Obj_zero_eq_decomp]; ring
  have h0 : HasDerivAt (fun s : ℝ ↦ -osc1D s) (-osc1D' (x 0)) (x 0) :=
    (hasDerivAt_osc1D (x 0)).neg
  have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 + s)) (-(2 * x 1 + 1)) (x 1) :=
    (((hasDerivAt_pow 2 (x 1)).add (hasDerivAt_id (x 1))).neg).congr_deriv (by ring)
  rw [heq, gradient_e2_decomp h0 h1, gradient_ex41Obj_zero]
  ext i; fin_cases i <;> simp [osc1D']

theorem gradient_ex41Con_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (ex41Con 0) x = e2 0 (-1) := by
  have heq : ex41Con 0 = fun y : E2 ↦ (0 : ℝ) + (-y 1) := by ext y; simp [ex41Con]
  rw [heq]; exact gradient_e2_decomp (hasDerivAt_const (x 0) 0) ((hasDerivAt_id (x 1)).neg)

/-- Every objective component of Example 4.1 belongs to `C^{1,1}(ℝ²)`. -/
theorem isC11_ex41Obj (i : Fin 2) : IsC11 (ex41Obj i) := by
  have h0 : IsC11 (ex41Obj 0) := by
    refine isC11_of_hasFDerivAt_lipschitz (fun x ↦ e2 (osc1D' (x 0)) (2 * x 1 + 1))
      10 (fun x ↦ ?_) (fun a b ↦ ?_)
    · have heq : ex41Obj 0 = fun y : E2 ↦ osc1D (y 0) + ((y 1) ^ 2 + y 1) :=
        funext ex41Obj_zero_eq_decomp
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s) (2 * x 1 + 1) (x 1) :=
        ((hasDerivAt_pow 2 (x 1)).add (hasDerivAt_id (x 1))).congr_deriv (by ring)
      rw [heq]; exact hasFDerivAt_e2_decomp (hasDerivAt_osc1D (x 0)) h1
    · rw [EuclideanSpace.norm_eq]
      have h0' : |osc1D' (a 0) - osc1D' (b 0)| ≤ 8 * ‖a - b‖ :=
        (abs_osc1D'_sub_le (a 0) (b 0)).trans
          (mul_le_mul_of_nonneg_left (e2_norm_le (a - b)).1 (by norm_num))
      have h1' : |2 * a 1 + 1 - (2 * b 1 + 1)| ≤ 2 * ‖a - b‖ := by
        rw [show 2 * a 1 + 1 - (2 * b 1 + 1) = 2 * (a 1 - b 1) by ring, abs_mul,
          abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (e2_norm_le (a - b)).2 two_pos.le
      simp only [Fin.sum_univ_two, PiLp.sub_apply, e2_apply_zero, e2_apply_one,
        Real.norm_eq_abs, sq_abs]
      have hs0 : (osc1D' (a 0) - osc1D' (b 0)) ^ 2 ≤ (8 * ‖a - b‖) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (osc1D' (a 0) - osc1D' (b 0))]) h0'
      have hs1 : (2 * a 1 + 1 - (2 * b 1 + 1)) ^ 2 ≤ (2 * ‖a - b‖) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (2 * a 1 + 1 - (2 * b 1 + 1))]) h1'
      calc Real.sqrt ((osc1D' (a 0) - osc1D' (b 0)) ^ 2 + (2 * a 1 + 1 - (2 * b 1 + 1)) ^ 2)
          ≤ Real.sqrt ((10 : ℝ) ^ 2 * ‖a - b‖ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (a - b)])
        _ = ((10 : NNReal) : ℝ) * ‖a - b‖ := by
            rw [Real.sqrt_mul (sq_nonneg 10), Real.sqrt_sq (by norm_num),
              Real.sqrt_sq (norm_nonneg _)]
            norm_num
  fin_cases i <;> dsimp
  · exact h0
  · rw [ex41Obj_one_eq_neg]; exact h0.neg

/-- The constraint map of Example 4.1 belongs to `C^{1,1}(ℝ²)`. -/
theorem isC11_ex41Con (j : Fin 1) : IsC11 (ex41Con j) := by
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  fin_cases j; dsimp
  exact IsC11.of_contDiff p1.contDiff.neg

/-- `gradient (ex41Obj 0)` is not Fréchet differentiable at `0`, so `ex41Obj 0 ∉ C²`. -/
theorem not_differentiableAt_gradient_ex41Obj_zero :
    ¬ DifferentiableAt ℝ (gradient (ex41Obj 0)) 0 := by
  intro hd
  let γ : ℝ → E2 := fun t ↦ e2 t 0
  have hγ0 : γ 0 = 0 := by ext i; fin_cases i <;> simp [γ]
  have hγ_diff : DifferentiableAt ℝ γ 0 := by
    have h1 : γ = fun t ↦ t • e2 1 0 := by ext t i; fin_cases i <;> simp [γ]
    rw [h1]; exact differentiableAt_id.smul_const (e2 1 0)
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hcomp : DifferentiableAt ℝ osc1D' 0 := by
    have h1 : DifferentiableAt ℝ (p0 ∘ gradient (ex41Obj 0) ∘ γ) 0 :=
      p0.differentiableAt.comp 0 ((hγ0 ▸ hd : DifferentiableAt ℝ _ (γ 0)).comp 0 hγ_diff)
    have heq : p0 ∘ gradient (ex41Obj 0) ∘ γ = osc1D' := by
      ext t; simp [p0, γ, gradient_ex41Obj_zero, osc1D']
    rwa [heq] at h1
  let d := deriv osc1D' 0
  have hslope : Tendsto (fun t : ℝ ↦ osc1D' t / t) (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
    refine hcomp.hasDerivAt.tendsto_slope_zero.congr'
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
    simp [osc1D', smul_eq_mul, div_eq_inv_mul]
  let s : ℕ → ℝ := fun k ↦ Real.exp (-(2 * Real.pi * (k : ℝ)))
  have hs_ne : ∀ k, s k ≠ 0 := fun k ↦ (Real.exp_pos _).ne'
  have hs_lim : Tendsto s atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hs_ne⟩
    exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi)))
  have hs_val : ∀ k, osc1D' (s k) / s k = 5 := fun k ↦ by
    dsimp only [s]
    have hpos := Real.exp_pos (-(2 * Real.pi * (k : ℝ)))
    simp only [osc1D', hpos.ne', ↓reduceIte, abs_of_pos hpos, Real.log_exp]
    have hsin : Real.sin (-(2 * Real.pi * (k : ℝ))) = 0 := by
      rw [Real.sin_neg]
      have h0 := Real.sin_add_int_mul_two_pi 0 (-(k : ℤ))
      rw [zero_add, Real.sin_zero, Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg,
        neg_eq_zero] at h0
      have harg : (2 : ℝ) * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
      rw [harg, h0, neg_zero]
    have hcos : Real.cos (-(2 * Real.pi * (k : ℝ))) = 1 := by
      rw [Real.cos_neg]
      have h0 := Real.cos_add_int_mul_two_pi 0 (-(k : ℤ))
      rw [zero_add, Real.cos_zero, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg] at h0
      have harg : (2 : ℝ) * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
      rw [harg, h0]
    rw [hsin, hcos]; field_simp [hpos.ne']; ring
  let r : ℕ → ℝ := fun k ↦ Real.exp (-(2 * Real.pi * (k : ℝ) + Real.pi))
  have hr_ne : ∀ k, r k ≠ 0 := fun k ↦ (Real.exp_pos _).ne'
  have hr_lim : Tendsto r atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hr_ne⟩
    exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop
        (by positivity : (0 : ℝ) < 2 * Real.pi)).atTop_add tendsto_const_nhds))
  have hr_val : ∀ k, osc1D' (r k) / r k = 3 := fun k ↦ by
    dsimp only [r]
    have hpos := Real.exp_pos (-(2 * Real.pi * (k : ℝ) + Real.pi))
    simp only [osc1D', hpos.ne', ↓reduceIte, abs_of_pos hpos, Real.log_exp]
    have hsin : Real.sin (-(2 * Real.pi * (k : ℝ) + Real.pi)) = 0 := by
      rw [Real.sin_neg, Real.sin_add_pi]
      have h0 := Real.sin_add_int_mul_two_pi 0 (-(k : ℤ))
      rw [zero_add, Real.sin_zero, Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg,
        neg_eq_zero] at h0
      have harg : (2 : ℝ) * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
      rw [harg, h0]; ring
    have hcos : Real.cos (-(2 * Real.pi * (k : ℝ) + Real.pi)) = -1 := by
      rw [Real.cos_neg, Real.cos_add_pi]
      have h0 := Real.cos_add_int_mul_two_pi 0 (-(k : ℤ))
      rw [zero_add, Real.cos_zero, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg] at h0
      have harg : (2 : ℝ) * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) := by ring
      rw [harg, h0]
    rw [hsin, hcos]; field_simp [hpos.ne']; ring
  have hd5 : d = 5 :=
    tendsto_nhds_unique (hslope.comp hs_lim) (tendsto_const_nhds.congr fun k ↦ (hs_val k).symm)
  have hd3 : d = 3 :=
    tendsto_nhds_unique (hslope.comp hr_lim) (tendsto_const_nhds.congr fun k ↦ (hr_val k).symm)
  linarith

/-- `0` is a Geoffrion properly efficient solution of Example 4.1 (since `f₀ + f₁ ≡ 0`). -/
theorem isGeoffrionProperlyEfficient_ex41 :
    Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet ex41Con)
      (fun x i ↦ ex41Obj i x) 0 := by
  refine Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_weightedObj
    (w := fun _ ↦ (1 : ℝ)) ?_ (fun _ ↦ zero_lt_one) (fun x _ ↦ ?_)
  · intro j; fin_cases j; simp [ex41Con]
  · simp [Multiobjective.weightedObj_apply, Fin.sum_univ_two, ex41Obj]

/-- `u = EuclideanSpace.single 0 1` belongs to `criticalCone ex41Obj ex41Con 0`. -/
theorem single_zero_mem_criticalCone_ex41 :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ∈
      criticalCone ex41Obj ex41Con 0 := by
  have hu_eq : (EuclideanSpace.single 0 1 : E2) = e2 1 0 := by
    ext i; fin_cases i <;> simp
  rw [mem_criticalCone_iff, hu_eq]
  refine ⟨fun i ↦ ?_, fun j _ ↦ ?_⟩
  · fin_cases i <;> dsimp
    · rw [gradient_ex41Obj_zero]; simp [inner_e2_left]
    · rw [gradient_ex41Obj_one, gradient_ex41Obj_zero]; simp [inner_e2_left]
  · fin_cases j; dsimp
    rw [gradient_ex41Con_zero]; simp [inner_e2_left]

private lemma osc1D'_innerLimitingSubdiff_mem_Icc {s : ℝ} (hs : s = 1 ∨ s = -1) {z : E2}
    (hz : z ∈ innerLimitingSubdiff (fun y : E2 ↦ ((s * osc1D' (y 0) : ℝ) : EReal)) 0) :
    s * z 0 ∈ Set.Icc (4 - Real.sqrt 10) (4 + Real.sqrt 10) ∧ z 1 = 0 := by
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [mem_innerLimitingSubdiff_iff_exists_seq] at hz
  rcases hz with ⟨_, _, u, η, hmem, _, _, hη_lim⟩
  have hstep : ∀ n, s * η n 0 ∈ Set.Icc (4 - Real.sqrt 10) (4 + Real.sqrt 10) ∧ η n 1 = 0 := by
    intro n
    have hfn := hmem n
    rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff] at hfn
    have hvert : ∀ c : ℝ, η n 1 * c ≤ 0 := fun c ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hfn (ε / (|c| + 1)) (by positivity))
      let t : ℝ := δ / (2 * (|c| + 1))
      have ht_pos : 0 < t := by dsimp [t]; positivity
      let y : E2 := u n + (t * c) • e2 0 1
      have hnorm : ‖y - u n‖ = t * |c| := by
        rw [show y - u n = (t * c) • e2 0 1 by dsimp [y]; abel, norm_smul, Real.norm_eq_abs,
          EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, abs_mul, abs_of_pos ht_pos]
      have hy_dist : dist y (u n) < δ := by
        rw [dist_eq_norm, hnorm]
        have h1 : t * |c| ≤ (δ / (2 * (|c| + 1))) * (|c| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
        have h2 : (δ / (2 * (|c| + 1))) * (|c| + 1) = δ / 2 := by
          field_simp [show (|c| + 1 : ℝ) ≠ 0 by positivity]
        linarith
      have hq := hball hy_dist
      have hy0 : y 0 = u n 0 := by simp [y]
      have hind : ((innerSL ℝ (η n)) (y - u n) : ℝ) = t * (η n 1 * c) := by
        rw [show y - u n = (t * c) • e2 0 1 by dsimp [y]; abel, innerSL_apply_apply,
          real_inner_smul_right, inner_e2_right]; ring
      rw [hy0, hind, hnorm] at hq
      have heps : (ε / (|c| + 1)) * (t * |c|) ≤ t * ε := by
        have h1 : (ε / (|c| + 1)) * |c| ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < |c| + 1)]
          nlinarith [abs_nonneg c]
        nlinarith [mul_le_mul_of_nonneg_left h1 ht_pos.le]
      have hmul : t * (η n 1 * c) ≤ t * ε := by linarith
      exact (mul_le_mul_iff_right₀ ht_pos).1 (by linarith)
    have hη1 : η n 1 = 0 :=
      le_antisymm (by simpa using hvert 1) (by have := hvert (-1); linarith)
    have hhoriz : ∀ dir : ℝ, dir = 1 ∨ dir = -1 →
        s * η n 0 * dir ≤ (if dir = 1 then 4 + Real.sqrt 10 else -(4 - Real.sqrt 10)) := by
      intro dir hdir
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hfn ε hε)
      let t : ℝ := δ / 2
      have ht_pos : 0 < t := half_pos hδ
      let y : E2 := u n + (t * (s * dir)) • e2 1 0
      have hsdir_abs : |s * dir| = 1 := by
        rcases hs with rfl | rfl <;> rcases hdir with rfl | rfl <;> norm_num
      have hnorm : ‖y - u n‖ = t := by
        rw [show y - u n = (t * (s * dir)) • e2 1 0 by dsimp [y]; abel, norm_smul,
          Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, hsdir_abs, mul_one,
          EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two]
      have hq := hball (by rw [dist_eq_norm, hnorm]; exact half_lt_self hδ)
      have hy0 : y 0 = u n 0 + t * (s * dir) := by simp [y]
      have hind : ((innerSL ℝ (η n)) (y - u n) : ℝ) = t * (s * η n 0 * dir) := by
        rw [show y - u n = (t * (s * dir)) • e2 1 0 by dsimp [y]; abel, innerSL_apply_apply,
          real_inner_smul_right, inner_e2_right]; ring
      rw [hy0, hind, hnorm] at hq
      have hdiff : s * (osc1D' (u n 0 + t * (s * dir)) - osc1D' (u n 0)) ≤
          t * (if dir = 1 then 4 + Real.sqrt 10 else -(4 - Real.sqrt 10)) := by
        rcases hs with rfl | rfl <;> rcases hdir with rfl | rfl
        · simp only [↓reduceIte, one_mul, mul_one]
          have hm := osc1D'_diff_quotient_mem_Icc (by linarith : u n 0 < u n 0 + t)
          rw [Set.mem_Icc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)] at hm
          linarith [hm.2]
        · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, one_mul, mul_neg, mul_one]
          have hm := osc1D'_diff_quotient_mem_Icc (by linarith : u n 0 + -t < u n 0)
          rw [Set.mem_Icc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)] at hm
          linarith [hm.1]
        · simp only [↓reduceIte, neg_mul, one_mul, mul_neg, mul_one]
          have hm := osc1D'_diff_quotient_mem_Icc (by linarith : u n 0 + -t < u n 0)
          rw [Set.mem_Icc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)] at hm
          linarith [hm.2]
        · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_mul, mul_neg, neg_neg,
            mul_one]
          have hm := osc1D'_diff_quotient_mem_Icc (by linarith : u n 0 < u n 0 + t)
          rw [Set.mem_Icc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)] at hm
          linarith [hm.1]
      have hmul : t * (s * η n 0 * dir) ≤
          t * ((if dir = 1 then 4 + Real.sqrt 10 else -(4 - Real.sqrt 10)) + ε) := by
        linarith
      exact (mul_le_mul_iff_right₀ ht_pos).1 (by linarith)
    have hhi := hhoriz 1 (Or.inl rfl)
    have hlo := hhoriz (-1) (Or.inr rfl)
    simp only [↓reduceIte, mul_one, show (-1 : ℝ) ≠ 1 by norm_num, mul_neg] at hhi hlo
    exact ⟨⟨by linarith, by linarith⟩, hη1⟩
  have hlim0 : Tendsto (fun n ↦ s * η n 0) atTop (𝓝 (s * z 0)) :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto z).comp hη_lim).const_mul s
  have hlim1 : Tendsto (fun n ↦ η n 1) atTop (𝓝 (z 1)) :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto z).comp hη_lim
  exact ⟨isClosed_Icc.mem_of_tendsto hlim0 (Eventually.of_forall fun n ↦ (hstep n).1),
    tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr fun n ↦ (hstep n).2.symm)⟩

/-- Exact second-order symmetric subdifferential of `ex41Obj 0` at `0` in direction `(1, 0)`:
`secondOrderSymmetricSubdiff (ex41Obj 0) 0 (EuclideanSpace.single 0 1) =
  {w | w 0 ∈ Set.Icc (4 - Real.sqrt 10) (4 + Real.sqrt 10) ∧ w 1 = 0}`. -/
theorem secondOrderSymmetricSubdiff_ex41Obj_zero :
    secondOrderSymmetricSubdiff (ex41Obj 0) 0 (EuclideanSpace.single 0 1) =
      {w : EuclideanSpace ℝ (Fin 2) |
        w 0 ∈ Set.Icc (4 - Real.sqrt 10) (4 + Real.sqrt 10) ∧ w 1 = 0} := by
  let u : E2 := EuclideanSpace.single 0 1
  have hu_eq : u = e2 1 0 := by ext i; fin_cases i <;> simp [u]
  let ψ : E2 → ℝ := fun y ↦ osc1D' (y 0)
  have hinner_eq : (fun y : E2 ↦ (⟪u, gradient (ex41Obj 0) y⟫_ℝ : EReal)) =
      fun y ↦ (ψ y : EReal) := by
    ext y; congr 1; rw [hu_eq, gradient_ex41Obj_zero, inner_e2_left]; simp [ψ, osc1D']
  rw [secondOrderSymmetricSubdiff_def, hinner_eq]
  refine Subset.antisymm (fun w hw ↦ ?_) (fun w ⟨hw0, hw1⟩ ↦ ?_)
  · rcases hw with hw_lim | hw_up
    · have h1 : w ∈ innerLimitingSubdiff (fun y : E2 ↦ ((1 * osc1D' (y 0) : ℝ) : EReal)) 0 := by
        simpa [ψ] using hw_lim
      simpa using osc1D'_innerLimitingSubdiff_mem_Icc (Or.inl rfl) h1
    · rw [mem_innerUpperSubdiff_iff_neg_mem_innerLimitingSubdiff] at hw_up
      have h1 : -w ∈
          innerLimitingSubdiff (fun y : E2 ↦ ((-1 * osc1D' (y 0) : ℝ) : EReal)) 0 := by
        have hfn : (-fun y : E2 ↦ (ψ y : EReal)) =
            fun y : E2 ↦ ((-1 * osc1D' (y 0) : ℝ) : EReal) := by
          ext y; change -((osc1D' (y 0) : ℝ) : EReal) = _; simp [← EReal.coe_neg]
        rwa [hfn] at hw_up
      obtain ⟨h0, h1'⟩ := osc1D'_innerLimitingSubdiff_mem_Icc (Or.inr rfl) h1
      simp only [PiLp.neg_apply, neg_mul, one_mul, neg_neg, neg_eq_zero] at h0 h1'
      exact ⟨h0, h1'⟩
  · let θmax : ℝ := Real.arccos (3 / Real.sqrt 10)
    have hsqrt10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
    have hcos_hi : 3 / Real.sqrt 10 ≤ 1 := (div_le_one hsqrt10_pos).2 <| by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hcos_lo : -1 ≤ 3 / Real.sqrt 10 := by
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hsqrt10_pos.le]
    have hcos_max : Real.cos θmax = 3 / Real.sqrt 10 := Real.cos_arccos hcos_lo hcos_hi
    have hsin_max : Real.sin θmax = 1 / Real.sqrt 10 := by
      rw [Real.sin_arccos]
      have h1 : 1 - (3 / Real.sqrt 10) ^ 2 = (1 / Real.sqrt 10) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
      rw [h1, Real.sqrt_sq (by positivity)]
    let fθ : ℝ → ℝ := fun θ ↦ 4 + Real.sin θ + 3 * Real.cos θ
    have hfθ_max : fθ θmax = 4 + Real.sqrt 10 := by
      dsimp [fθ]; rw [hsin_max, hcos_max]
      have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      field_simp [hsqrt10_pos.ne']; nlinarith
    have hfθ_min : fθ (θmax + Real.pi) = 4 - Real.sqrt 10 := by
      dsimp [fθ]; rw [Real.sin_add_pi, Real.cos_add_pi, hsin_max, hcos_max]
      have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      field_simp [hsqrt10_pos.ne']; nlinarith
    have hmem_img : w 0 ∈ fθ '' Set.Icc θmax (θmax + Real.pi) :=
      intermediate_value_Icc' (by linarith [Real.pi_pos]) (by dsimp [fθ]; fun_prop)
        ⟨hfθ_min ▸ hw0.1, hfθ_max ▸ hw0.2⟩
    rcases hmem_img with ⟨θ, _, hθ_eq⟩
    let t : ℕ → ℝ := fun k ↦ Real.exp (θ - 2 * Real.pi * (k : ℝ))
    let xSeq : ℕ → E2 := fun k ↦ e2 (t k) 0
    have ht_pos : ∀ k, 0 < t k := fun k ↦ Real.exp_pos _
    have ht0 : Tendsto t atTop (𝓝 (0 : ℝ)) := by
      have harg : Tendsto (fun k : ℕ ↦ θ - 2 * Real.pi * (k : ℝ)) atTop atBot := by
        have h1 : Tendsto (fun k : ℕ ↦ θ + -(2 * Real.pi * (k : ℝ))) atTop atBot :=
          tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp
            (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi)))
        exact h1.congr fun k ↦ by ring
      exact Real.tendsto_exp_atBot.comp harg
    have hx_lim : Tendsto xSeq atTop (𝓝 (0 : E2)) := by
      have hx_eq : xSeq = fun k ↦ t k • e2 1 0 := by ext k i; fin_cases i <;> simp [xSeq]
      rw [hx_eq]; simpa using ht0.smul_const (e2 1 0)
    have hosc_k : ∀ k, osc1D'' (t k) = w 0 := fun k ↦ by
      dsimp [osc1D'']
      rw [abs_of_pos (ht_pos k), Real.log_exp]
      have hsin : Real.sin (θ - 2 * Real.pi * (k : ℝ)) = Real.sin θ := by
        simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
          Real.sin_add_int_mul_two_pi θ (-(k : ℤ))
      have hcos : Real.cos (θ - 2 * Real.pi * (k : ℝ)) = Real.cos θ := by
        simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
          Real.cos_add_int_mul_two_pi θ (-(k : ℤ))
      rw [hsin, hcos]; exact hθ_eq
    have hw_eq : w = e2 (w 0) 0 := by ext i; fin_cases i <;> simp [hw1]
    refine innerLimitingSubdiff_subset_innerSymmetricSubdiff _ 0 ?_
    rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, xSeq, fun _ ↦ innerSL ℝ w, fun k ↦ ?_,
      hx_lim, ?_, tendsto_const_nhds⟩
    · have hfd : HasFDerivAt ψ (innerSL ℝ w) (xSeq k) := by
        let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
        have hp0x : p0 (xSeq k) = t k := by simp [p0, xSeq]
        have hd0 : HasDerivAt osc1D' (osc1D'' (t k)) (p0 (xSeq k)) := by
          rw [hp0x]; exact hasDerivAt_osc1D' (ht_pos k).ne'
        have h1 : HasFDerivAt (fun y : E2 ↦ osc1D' (y 0)) (osc1D'' (t k) • p0) (xSeq k) :=
          hd0.comp_hasFDerivAt (xSeq k) p0.hasFDerivAt
        refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        rw [smul_apply, innerSL_apply_apply, hw_eq, inner_e2_left, hosc_k k]
        simp [p0, smul_eq_mul]
      rw [mem_frechetSubdiff_coe_iff]
      intro ε hε; filter_upwards [hfd.isLittleO.bound hε] with y hy
      rw [Real.norm_eq_abs] at hy; linarith [(abs_le.1 hy).1]
    · have hcont : Continuous ψ :=
        (LipschitzWith.of_dist_le_mul (K := ⟨8, by norm_num⟩) fun a b ↦
          (abs_osc1D'_sub_le (a 0) (b 0)).trans
            (mul_le_mul_of_nonneg_left (e2_norm_le (a - b)).1 (by norm_num))).continuous
      exact ((hcont.tendsto 0).comp hx_lim).congr fun n ↦ by simp

/-- `secondOrderSymmMax (ex41Obj 0) 0 (EuclideanSpace.single 0 1) = 4 + Real.sqrt 10`. -/
theorem secondOrderSymmMax_ex41Obj_zero :
    secondOrderSymmMax (ex41Obj 0) 0 (EuclideanSpace.single 0 1) = 4 + Real.sqrt 10 := by
  have hsqrt10_nn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  have hu_eq : (EuclideanSpace.single 0 1 : E2) = e2 1 0 := by
    ext i; fin_cases i <;> simp
  have hstar : e2 (4 + Real.sqrt 10) 0 ∈
      secondOrderSymmetricSubdiff (ex41Obj 0) 0 (EuclideanSpace.single 0 1) := by
    rw [secondOrderSymmetricSubdiff_ex41Obj_zero]
    simp only [mem_ofPred_eq, e2_apply_zero, e2_apply_one, Set.mem_Icc, and_true]
    exact ⟨by linarith, le_rfl⟩
  have hmax : ∀ ξ ∈ secondOrderSymmetricSubdiff (ex41Obj 0) 0 (EuclideanSpace.single 0 1),
      ⟪ξ, (EuclideanSpace.single 0 1 : E2)⟫_ℝ ≤
        ⟪e2 (4 + Real.sqrt 10) 0, (EuclideanSpace.single 0 1 : E2)⟫_ℝ := by
    intro ξ hξ
    rw [secondOrderSymmetricSubdiff_ex41Obj_zero] at hξ
    rw [hu_eq, inner_e2_right, inner_e2_right]; simp [hξ.1.2]
  rw [secondOrderSymmMax_eq_of_isMaxOn hstar hmax, hu_eq, inner_e2_right]; simp

/-- `secondOrderSymmMax (ex41Obj 1) 0 (EuclideanSpace.single 0 1) = -4 + Real.sqrt 10`. -/
theorem secondOrderSymmMax_ex41Obj_one :
    secondOrderSymmMax (ex41Obj 1) 0 (EuclideanSpace.single 0 1) = -4 + Real.sqrt 10 := by
  have hsub1 : secondOrderSymmetricSubdiff (ex41Obj 1) 0 (EuclideanSpace.single 0 1) =
      (-1 : ℝ) • secondOrderSymmetricSubdiff (ex41Obj 0) 0 (EuclideanSpace.single 0 1) := by
    have hsm := secondOrderSymmetricSubdiff_smul_left
      ((isC11_ex41Obj 0).isC11On isOpen_univ) (Set.mem_univ (0 : E2)) (-1)
      (EuclideanSpace.single 0 1)
    have hfn : (fun y ↦ (-1 : ℝ) * ex41Obj 0 y) = ex41Obj 1 := by
      ext y; rw [ex41Obj_one_eq_neg]; simp
    rwa [hfn] at hsm
  have hsqrt10_nn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  have hu_eq : (EuclideanSpace.single 0 1 : E2) = e2 1 0 := by
    ext i; fin_cases i <;> simp
  have hstar : e2 (-4 + Real.sqrt 10) 0 ∈
      secondOrderSymmetricSubdiff (ex41Obj 1) 0 (EuclideanSpace.single 0 1) := by
    rw [hsub1, Set.mem_smul_set]
    refine ⟨e2 (4 - Real.sqrt 10) 0, ?_, ?_⟩
    · rw [secondOrderSymmetricSubdiff_ex41Obj_zero]
      simp only [mem_ofPred_eq, e2_apply_zero, e2_apply_one, Set.mem_Icc, and_true]
      exact ⟨le_rfl, by linarith⟩
    · ext i; fin_cases i <;> simp; ring
  have hmax : ∀ ξ ∈ secondOrderSymmetricSubdiff (ex41Obj 1) 0 (EuclideanSpace.single 0 1),
      ⟪ξ, (EuclideanSpace.single 0 1 : E2)⟫_ℝ ≤
        ⟪e2 (-4 + Real.sqrt 10) 0, (EuclideanSpace.single 0 1 : E2)⟫_ℝ := by
    intro ξ hξ
    rw [hsub1, Set.mem_smul_set] at hξ
    rcases hξ with ⟨η, hη, rfl⟩
    rw [secondOrderSymmetricSubdiff_ex41Obj_zero] at hη
    rw [hu_eq, real_inner_smul_left, inner_e2_right, inner_e2_right]
    simp only [mul_one, mul_zero, add_zero, e2_apply_zero]
    linarith [hη.1.1]
  rw [secondOrderSymmMax_eq_of_isMaxOn hstar hmax, hu_eq, inner_e2_right]; simp

/-- In Example 4.1, `secondOrderLinearizingSet ex41Obj ex41Con 0 (EuclideanSpace.single 0 1) = ∅`.
-/
theorem secondOrderLinearizingSet_ex41_eq_empty :
    secondOrderLinearizingSet ex41Obj ex41Con 0 (EuclideanSpace.single 0 1) = ∅ := by
  ext v
  simp only [mem_empty_iff_false, iff_false]
  intro hv
  have hmem := (mem_secondOrderLinearizingSet_iff_of_mem_criticalCone
    single_zero_mem_criticalCone_ex41).1 hv
  have h0 := hmem.1 0
  have h1 := hmem.1 1
  rw [gradient_ex41Obj_zero, inner_e2_left, secondOrderSymmMax_ex41Obj_zero] at h0
  rw [gradient_ex41Obj_one, gradient_ex41Obj_zero, inner_neg_left, inner_e2_left,
    secondOrderSymmMax_ex41Obj_one] at h1
  simp at h0 h1
  have hsqrt10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  linarith

/-- `GASORC` holds in Example 4.1 at `x⁰ = 0` for `u = EuclideanSpace.single 0 1`. -/
theorem holdsGASORC_ex41 :
    HoldsGASORC ex41Obj ex41Con 0 (EuclideanSpace.single 0 1) := by
  rw [holdsGASORC_iff, secondOrderLinearizingSet_ex41_eq_empty]
  exact empty_subset _

/-- `SSKKT` holds in Example 4.1 at `x⁰ = 0` for `u = EuclideanSpace.single 0 1` with
`λ = (1, 1)` and `μ = 0`. -/
theorem holdsSSKKT_ex41 :
    HoldsSSKKT ex41Obj ex41Con 0 (EuclideanSpace.single 0 1) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ zero_lt_one, fun _ ↦ le_rfl, fun _ _ ↦ rfl, ?_, ?_⟩
  · simp [Fin.sum_univ_two, gradient_ex41Obj_one]
  · simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      one_mul, zero_mul, add_zero, secondOrderSymmMax_ex41Obj_zero, secondOrderSymmMax_ex41Obj_one]
    have hsqrt10_nn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
    linarith

end Example41

/-! ### Part 3: Example 4.2 -/

section Example42

/-- In Example 4.2, `0` is a Pareto efficient solution for `(ex31Obj, ex31Con)`. -/
theorem isEfficient_ex31 :
    Multiobjective.IsEfficient (feasibleSet ex31Con) (fun x i ↦ ex31Obj i x) 0 := by
  refine ⟨by simp, fun x _ hdom ↦ ?_⟩
  have hx_eq : x = 0 := by
    refine ex31_two_ineq_eq_zero ?_ ?_
    · simpa [ex31Obj] using hdom.1 1
    · simpa [ex31Obj] using hdom.1 2
  subst hx_eq
  exact hdom.2 fun i ↦ le_rfl

/-- **Example 4.2**: `0` is not a Geoffrion properly efficient solution for
`(ex31Obj, ex31Con)`. -/
theorem not_isGeoffrionProperlyEfficient_ex31 :
    ¬ Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet ex31Con)
      (fun x i ↦ ex31Obj i x) 0 := by
  rintro ⟨_, M, hM, hbound⟩
  let a : ℝ := 1 / (M + 1)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let x : E2 := e2 0 (-a)
  have hx0 : ex31Obj 0 x < ex31Obj 0 0 := by simp [x, ex31Obj, ha_pos]
  obtain ⟨j, hj_lt, hratio⟩ := hbound x (by simp) 0 hx0
  have hMa : M * a < 1 := by
    dsimp [a]; rw [mul_one_div, div_lt_one (by linarith)]; linarith
  fin_cases j
  · change ex31Obj 0 0 < ex31Obj 0 x at hj_lt
    simp [x, ex31Obj] at hj_lt; linarith
  · change ex31Obj 0 0 - ex31Obj 0 x ≤ M * (ex31Obj 1 x - ex31Obj 1 0) at hratio
    simp only [x, ex31Obj, e2_apply_zero, e2_apply_one, WithLp.ofLp_zero, Pi.zero_apply,
      zero_add, neg_sq, sub_neg_eq_add] at hratio
    have h1 : 1 ≤ M * a := (mul_le_mul_iff_right₀ ha_pos).1
      (by linarith [show M * a ^ 2 = (M * a) * a by ring])
    linarith
  · change ex31Obj 0 0 - ex31Obj 0 x ≤ M * (ex31Obj 2 x - ex31Obj 2 0) at hratio
    simp only [x, ex31Obj, e2_apply_zero, e2_apply_one, WithLp.ofLp_zero, Pi.zero_apply,
      neg_zero, sub_self, abs_zero, mul_zero, zero_add, neg_sq, sub_neg_eq_add] at hratio
    have h1 : 1 ≤ M * a := (mul_le_mul_iff_right₀ ha_pos).1
      (by linarith [show M * a ^ 2 = (M * a) * a by ring])
    linarith

/-- In Example 4.2, `linearizingCone ex31Obj ex31Con 0 = {u | u 0 = 0 ∧ u 1 ≤ 0}`. -/
theorem linearizingCone_ex31_zero :
    linearizingCone ex31Obj ex31Con 0 =
      {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0 ∧ u 1 ≤ 0} := by
  ext u
  rw [mem_linearizingCone_iff, activeSet_ex31Con_zero, mem_ofPred_eq]
  refine ⟨fun ⟨hf, _⟩ ↦ ?_, fun ⟨hu0, hu1⟩ ↦ ⟨fun i ↦ ?_, fun j _ ↦ ?_⟩⟩
  · have h0 := hf 0; have h1 := hf 1; have h2 := hf 2
    simp only [gradient_ex31Obj_zero, gradient_ex31Obj_one, gradient_ex31Obj_two,
      inner_e2_left, WithLp.ofLp_zero, Pi.zero_apply, abs_zero, mul_zero, sub_zero,
      zero_mul, add_zero, one_mul] at h0 h1 h2
    exact ⟨by linarith, by linarith⟩
  · fin_cases i <;>
      simp [gradient_ex31Obj_zero, gradient_ex31Obj_one, gradient_ex31Obj_two,
        inner_e2_left, hu0, hu1]
  · fin_cases j; simp [gradient_ex31Con_zero]

/-- In Example 4.2, `GASORC` holds at `x⁰ = 0` for `u = 0` (`GAFORC`). -/
theorem holdsGASORC_ex31_zero : HoldsGASORC ex31Obj ex31Con 0 0 := by
  rw [holdsGASORC_iff, secondOrderLinearizingSet_zero_eq_linearizingCone,
    linearizingCone_ex31_zero]
  simp only [secondOrderTangentSet_zero_eq_posTangentConeAt]
  rw [iInter_posTangentConeAt_rnSet_ex31]

/-- In Example 4.2, `ASORC` fails at `x⁰ = 0` for `u = 0` (`¬ AFORC`). -/
theorem not_holdsASORC_ex31_zero : ¬ HoldsASORC ex31Obj ex31Con 0 0 := by
  rw [holdsASORC_iff, secondOrderLinearizingSet_zero_eq_linearizingCone,
    linearizingCone_ex31_zero]
  have h0 : (⋂ i, secondOrderTangentSet (maedaSet ex31Obj ex31Con 0 i) 0 0) = {0} := by
    simp only [secondOrderTangentSet_zero_eq_posTangentConeAt]
    exact iInter_posTangentConeAt_maedaSet_ex31
  rw [h0]
  intro hsub
  have hmem := hsub (show e2 0 (-1) ∈ {u : E2 | u 0 = 0 ∧ u 1 ≤ 0} by simp)
  have h1 := congr_arg (fun z : E2 ↦ z 1) hmem
  simp at h1

/-- In Example 4.2, `SSKKT` fails at `x⁰ = 0` for `u = 0`. -/
theorem not_holdsSSKKT_ex31_zero : ¬ HoldsSSKKT ex31Obj ex31Con 0 0 := by
  rintro ⟨lam, mu, hlam, -, -, hstat, -⟩
  have h1 := congr_arg (fun z : E2 ↦ z 1) hstat
  simp [Fin.sum_univ_three, gradient_ex31Obj_zero, gradient_ex31Obj_one,
    gradient_ex31Obj_two, gradient_ex31Con_zero] at h1
  linarith [hlam 0]

/-- In Example 4.2, `v = (0, -1)` solves the strict second-order lexicographic descent system
at `x⁰ = 0`, `u = 0` (witnessing failure of Theorem 4.2 without Geoffrion proper efficiency). -/
theorem exists_strict_lex_descent_ex31_zero :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      (∀ i, lexLe (secondOrderObjPair ex31Obj 0 0 v i) (0, 0)) ∧
      (∃ i, lexLt (secondOrderObjPair ex31Obj 0 0 v i) (0, 0)) ∧
      (∀ j ∈ activeSet ex31Con 0, lexLe (secondOrderConPair ex31Con 0 0 v j) (0, 0)) := by
  refine ⟨e2 0 (-1), fun i ↦ ?_, ⟨0, ?_⟩, fun j _ ↦ ?_⟩
  · fin_cases i <;> dsimp
    · simp [secondOrderObjPair_zero, gradient_ex31Obj_zero, inner_e2_left]
    · simp [secondOrderObjPair_zero, gradient_ex31Obj_one, inner_e2_left]
    · simp [secondOrderObjPair_zero, gradient_ex31Obj_two, inner_e2_left]
  · simp [secondOrderObjPair_zero, gradient_ex31Obj_zero, inner_e2_left]
  · fin_cases j; dsimp
    simp [secondOrderConPair_zero, gradient_ex31Con_zero]

end Example42

/-! ### Part 4: Counterexample to unamended Theorem 4.3 and Remark 4.1(ii) -/

section ErrataCounterexample

/-- Objective map `f : ℝ² → ℝ²` of the Theorem 4.3 counterexample:
`f₀(x) = x₁`, `f₁(x) = x₀²`. -/
def errataObj : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun x ↦ x 1
  | 1 => fun x ↦ (x 0) ^ 2

/-- Constraint map `g : ℝ² → ℝ²` of the Theorem 4.3 counterexample:
`g₀(x) = x₁ + x₀²`, `g₁(x) = x₁²`, so `Q₀ = {(0, 0)}`. -/
def errataCon : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun x ↦ x 1 + (x 0) ^ 2
  | 1 => fun x ↦ (x 1) ^ 2

theorem contDiff_errataObj (i : Fin 2) : ContDiff ℝ 2 (errataObj i) := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  fin_cases i <;> dsimp
  · exact p1.contDiff
  · exact p0.contDiff.pow 2

theorem isC11_errataObj (i : Fin 2) : IsC11 (errataObj i) :=
  IsC11.of_contDiff (contDiff_errataObj i)

theorem contDiff_errataCon (j : Fin 2) : ContDiff ℝ 2 (errataCon j) := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  fin_cases j <;> dsimp
  · exact p1.contDiff.add (p0.contDiff.pow 2)
  · exact p1.contDiff.pow 2

theorem isC11_errataCon (j : Fin 2) : IsC11 (errataCon j) :=
  IsC11.of_contDiff (contDiff_errataCon j)

/-- The feasible set `Q₀` of the Theorem 4.3 counterexample collapses to `{0}`. -/
theorem feasibleSet_errataCon : feasibleSet errataCon = {0} := by
  ext x
  rw [mem_feasibleSet_iff, Fin.forall_fin_two]
  simp only [errataCon, mem_singleton_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
  ext i; fin_cases i <;> simp [hx0, hx1]

/-- `0` is trivially Geoffrion properly efficient on `feasibleSet errataCon = {0}`. -/
theorem isGeoffrionProperlyEfficient_errata :
    Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet errataCon)
      (fun x i ↦ errataObj i x) 0 := by
  rw [feasibleSet_errataCon]
  exact Multiobjective.isGeoffrionProperlyEfficient_singleton _ 0

theorem gradient_errataObj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (errataObj 0) x = e2 0 1 := by
  have heq : errataObj 0 = fun y : E2 ↦ (0 : ℝ) + y 1 := by ext y; simp [errataObj]
  rw [heq]; exact gradient_e2_decomp (hasDerivAt_const (x 0) 0) (hasDerivAt_id (x 1))

theorem gradient_errataObj_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (errataObj 1) x = e2 (2 * x 0) 0 := by
  have heq : errataObj 1 = fun y : E2 ↦ (y 0) ^ 2 + (0 : ℝ) := by ext y; simp [errataObj]
  have h0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 0) (x 0) := by
    simpa using hasDerivAt_pow 2 (x 0)
  rw [heq]; exact gradient_e2_decomp h0 (hasDerivAt_const (x 1) 0)

theorem gradient_errataCon_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (errataCon 0) x = e2 (2 * x 0) 1 := by
  have heq : errataCon 0 = fun y : E2 ↦ (y 0) ^ 2 + y 1 := by ext y; simp [errataCon, add_comm]
  have h0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 0) (x 0) := by
    simpa using hasDerivAt_pow 2 (x 0)
  rw [heq]; exact gradient_e2_decomp h0 (hasDerivAt_id (x 1))

theorem gradient_errataCon_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (errataCon 1) x = e2 0 (2 * x 1) := by
  have heq : errataCon 1 = fun y : E2 ↦ (0 : ℝ) + (y 1) ^ 2 := by ext y; simp [errataCon]
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 1) (x 1) := by
    simpa using hasDerivAt_pow 2 (x 1)
  rw [heq]; exact gradient_e2_decomp (hasDerivAt_const (x 0) 0) h1

/-- `u = EuclideanSpace.single 0 1` belongs to `criticalCone errataObj errataCon 0`. -/
theorem single_zero_mem_criticalCone_errata :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ∈
      criticalCone errataObj errataCon 0 := by
  have hu_eq : (EuclideanSpace.single 0 1 : E2) = e2 1 0 := by
    ext i; fin_cases i <;> simp
  rw [mem_criticalCone_iff, hu_eq]
  refine ⟨fun i ↦ ?_, fun j _ ↦ ?_⟩
  · fin_cases i <;> dsimp
    · rw [gradient_errataObj_zero]; simp [inner_e2_left]
    · rw [gradient_errataObj_one]; simp [inner_e2_left]
  · fin_cases j <;> dsimp
    · rw [gradient_errataCon_zero]; simp [inner_e2_left]
    · rw [gradient_errataCon_one]; simp [inner_e2_left]

/-- In the Theorem 4.3 counterexample,
`secondOrderLinearizingSet errataObj errataCon 0 (EuclideanSpace.single 0 1) = ∅`. -/
theorem secondOrderLinearizingSet_errata_eq_empty :
    secondOrderLinearizingSet errataObj errataCon 0 (EuclideanSpace.single 0 1) = ∅ := by
  ext v
  simp only [mem_empty_iff_false, iff_false]
  intro hv
  have hmem := (mem_secondOrderLinearizingSet_iff_of_mem_criticalCone
    single_zero_mem_criticalCone_errata).1 hv
  have h1 := hmem.1 1
  rw [gradient_errataObj_one,
    secondOrderSymmMax_eq_hessianOperator_of_contDiffAt (contDiff_errataObj 1).contDiffAt,
    hessianOperator_diag_of_gradient_linear (a := 2) (b := 0) (fun x ↦ by
      rw [gradient_errataObj_one]; simp)]
    at h1
  have hu_eq : (EuclideanSpace.single 0 1 : E2) = e2 1 0 := by
    ext i; fin_cases i <;> simp
  rw [hu_eq, inner_e2_left, inner_e2_left] at h1
  simp at h1
  linarith

/-- `ASORC` holds vacuously in the Theorem 4.3 counterexample since `L²(Q; 0, u) = ∅`. -/
theorem holdsASORC_errata :
    HoldsASORC errataObj errataCon 0 (EuclideanSpace.single 0 1) := by
  rw [holdsASORC_iff, secondOrderLinearizingSet_errata_eq_empty]
  exact empty_subset _

/-- `GASORC` holds vacuously in the Theorem 4.3 counterexample since `L²(Q; 0, u) = ∅`. -/
theorem holdsGASORC_errata :
    HoldsGASORC errataObj errataCon 0 (EuclideanSpace.single 0 1) :=
  holdsASORC_errata.holdsGASORC

/-- **Counterexample to unamended Theorem 4.3 and Remark 4.1(ii)**:
`0` is Geoffrion properly efficient, `u = (1, 0) ∈ K(0)`, and both `ASORC` and `GASORC` hold
at `(0, u)`, yet `SSKKT` fails at `(0, u)` because first-order stationarity forces
`λ₀ + μ₀ = 0` with `λ₀ > 0` and `μ₀ ≥ 0`. -/
theorem not_holdsSSKKT_errata :
    ¬ HoldsSSKKT errataObj errataCon 0 (EuclideanSpace.single 0 1) := by
  rintro ⟨lam, mu, hlam, hmu, -, hstat, -⟩
  have h1 := congr_arg (fun z : E2 ↦ z 1) hstat
  simp [Fin.sum_univ_two, gradient_errataObj_zero, gradient_errataObj_one,
    gradient_errataCon_zero, gradient_errataCon_one] at h1
  linarith [hlam 0, hmu 0]

end ErrataCounterexample

end Papers.arxiv_1612_00142
