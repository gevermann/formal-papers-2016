module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaohang Yu, Zefeng Yu, Yi Xu, and Yisheng
   Song, "An adaptive gradient method for computing generalized tensor eigenpairs",
   arXiv:1601.01399v1 (Gradient_methods.tex), https://arxiv.org/abs/1601.01399. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_1601_01399.GeneralizedEigenpair
public import Papers.arxiv_1601_01399.ExistingMethods

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Algorithm 3 (Adaptive Gradient Method) and Global Convergence

Formalization of Section 3 (Algorithm 3, curvilinear line-search derivative and displacement
estimates, quadratic lower bound along the search arc, Armijo backtracking step-size lower bound,
and Theorem 2 global convergence) of Gaohang Yu, Zefeng Yu, Yi Xu, and Yisheng Song,
*"An adaptive gradient method for computing generalized tensor eigenpairs"*, `arXiv:1601.01399v1`
(`Gradient_methods.tex`, lines 270–338).

## Main declarations

* Curvilinear arc derivative and directional derivative: `curvilinearCurveDeriv`,
  `curvilinearCurveDeriv_def`, `curvilinearCurveDeriv_apply`, `curvilinearCurveDeriv_zero`,
  `hasDerivAt_curvilinearCurve`, `hasDerivAt_rayleighQuot_curvilinearCurve`,
  `deriv_rayleighQuot_curvilinearCurve_zero`.
* Arc displacement and derivative variation bounds: `one_div_sqrt_le_two`,
  `l2Norm_curvilinearCurveDeriv_sub_zero_le`, `l2Norm_curvilinearCurve_sub_zero_le`.
* Quadratic lower bound along the curvilinear arc: `rayleighQuot_curvilinearCurve_sub_ge`.
* Armijo curvilinear search and backtracking step size: `armijoStepBound`,
  `armijoStepBound_def`, `armijoStepBound_pos`, `armijoStepBound_half`,
  `armijo_curvilinear_holds`, `ArmijoCurvilinear`, `armijoCurvilinear_def`,
  `armijoCurvilinear_iff`, `backtrackAlpha`, `backtrackAlpha_def`,
  `exists_armijoCurvilinear_half_pow`, `backtrackAlpha_pos`, `backtrackAlpha_le`,
  `armijoCurvilinear_backtrackAlpha`, `min_armijoStepBound_le_backtrackAlpha`,
  `quarter_inv_le_backtrackAlpha_half`.
* Algorithm 3 sequence and Theorem 2 global convergence: `IsAGSequence`, `isAGSequence_def`,
  `isAGSequence_iff`, `agBacktrackStep`, `agBacktrackStep_def`, `agBacktrackStep_apply`,
  `agBacktrackIter`, `agBacktrackIter_def`, `agBacktrackIter_zero`, `agBacktrackIter_succ`,
  `agBacktrackAlpha`, `agBacktrackAlpha_def`, `agBacktrackAlpha_apply`,
  `isAGSequence_agBacktrack`, `global_convergence_ag`, `global_convergence_ag_backtrack`,
  `isGenEigenpair_of_tendsto_agSequence`, `ag_vanishing_stepsize_counterexample`.

## Source correspondence

* `Gradient_methods.tex` (`arXiv:1601.01399v1`, Section 3):
  - Algorithm 3 (Adaptive Gradient method, Eq. (10), lines 270–282) and step-size lower bound
    (lines 335–337): `ArmijoCurvilinear`, `armijoStepBound`, `armijoStepBound_half`,
    `armijo_curvilinear_holds`, `backtrackAlpha`, `min_armijoStepBound_le_backtrackAlpha`,
    `quarter_inv_le_backtrackAlpha_half`, `IsAGSequence`, `agBacktrackIter`, `agBacktrackAlpha`,
    `isAGSequence_agBacktrack`.
  - Curvilinear arc derivative Eq. (13) (lines 303–305): `curvilinearCurveDeriv`,
    `hasDerivAt_curvilinearCurve`.
  - Directional derivative at `\alpha = 0`, Eq. (14) (lines 307–309):
    `hasDerivAt_rayleighQuot_curvilinearCurve`, `deriv_rayleighQuot_curvilinearCurve_zero`.
  - Arc displacement and derivative variation estimates (lines 322–329): `one_div_sqrt_le_two`,
    `l2Norm_curvilinearCurveDeriv_sub_zero_le`, `l2Norm_curvilinearCurve_sub_zero_le`.
  - Quadratic lower bound Eq. (15) (lines 314–333):
    `rayleighQuot_curvilinearCurve_sub_ge`.
  - Theorem 2 and Eq. (12) (lines 295–338):
    `global_convergence_ag`, `global_convergence_ag_backtrack`,
    `isGenEigenpair_of_tendsto_agSequence`, `ag_vanishing_stepsize_counterexample`.

## Formalization notes

* `Gradient_methods.tex` (`arXiv:1601.01399v1`, Section 3, lines 274–277, 295–300, and 335–337):
  Algorithm 3 states only Eq. (10) without a stepsize lower bound, while the proof of Theorem 2
  uses backtracking to bound `\alpha_k` uniformly away from `0`.
  `ag_vanishing_stepsize_counterexample` constructs an explicit `Fin 2` sequence satisfying Eq. (10)
  with vanishing stepsizes where `‖g(x_k)‖ ≥ 3 / 4` for all `k`. `IsAGSequence` makes explicit the
  uniform lower bound `∃ α_min > 0` at nonstationary iterates (plus the stationary fixed-point
  clause `rayleighGrad A B (x k) = 0 → x (k + 1) = x k`), `isAGSequence_agBacktrack` proves that
  halving Armijo backtracking satisfies `IsAGSequence` for every `ρ ∈ (0, 1)` and `α_init > 0`,
  and `global_convergence_ag_backtrack` discharges Theorem 2 unconditionally for backtracking.
-/

public section

open CubicTensor Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_1601_01399

/-! ### Private analytic helpers -/

private lemma gc_sq_mul_dot_lt_one {n : ℕ} {g : Fin n → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α * l2Norm g < 1) :
    α ^ 2 * (g ⬝ᵥ g) < 1 := by
  have hprod_nonneg : 0 ≤ α * l2Norm g := mul_nonneg hα0 (l2Norm_nonneg g)
  have hsq : (α * l2Norm g) ^ 2 < 1 ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_nonneg hprod_nonneg, abs_of_pos zero_lt_one])
  rw [mul_pow, l2Norm_sq, one_pow] at hsq
  exact hsq

private lemma gc_sq_mul_dot_le_one {n : ℕ} {g : Fin n → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α * l2Norm g ≤ 1) :
    α ^ 2 * (g ⬝ᵥ g) ≤ 1 := by
  have hprod_nonneg : 0 ≤ α * l2Norm g := mul_nonneg hα0 (l2Norm_nonneg g)
  have hsq : (α * l2Norm g) ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg hprod_nonneg, abs_of_pos zero_lt_one])
  rw [mul_pow, l2Norm_sq, one_pow] at hsq
  exact hsq

private lemma gc_one_sub_sq_mul_dot_pos {n : ℕ} {g : Fin n → ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α * l2Norm g < 1) :
    0 < 1 - α ^ 2 * (g ⬝ᵥ g) :=
  sub_pos.mpr (gc_sq_mul_dot_lt_one hα0 hα)

private lemma gc_sq_mul_dot_le_three_quarters {n : ℕ} {g : Fin n → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (htg : t * l2Norm g ≤ Real.sqrt 3 / 2) :
    t ^ 2 * (g ⬝ᵥ g) ≤ 3 / 4 := by
  have hprod_nonneg : 0 ≤ t * l2Norm g := mul_nonneg ht0 (l2Norm_nonneg g)
  have hsq : (t * l2Norm g) ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hprod_nonneg, abs_of_nonneg (by positivity)]; exact htg)
  rw [mul_pow, l2Norm_sq, div_pow, Real.sq_sqrt (by norm_num)] at hsq
  linarith

private lemma gc_mul_l2Norm_lt_one_of_le_sqrt_three_half {n : ℕ} {g : Fin n → ℝ} {t : ℝ}
    (htg : t * l2Norm g ≤ Real.sqrt 3 / 2) :
    t * l2Norm g < 1 := by
  have h3 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma gc_continuousOn_dotProduct {n : ℕ} {s : Set ℝ} {u v : ℝ → Fin n → ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ u t ⬝ᵥ v t) s := by
  have hfin : ∀ F : Finset (Fin n), ContinuousOn (fun t ↦ ∑ i ∈ F, u t i * v t i) s := by
    intro F
    induction F using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a F ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((continuous_apply a).comp_continuousOn hu).mul
        ((continuous_apply a).comp_continuousOn hv)).add ih
  simpa [dotProduct] using hfin Finset.univ

/-! ### Section 1: Curvilinear arc derivative and directional derivative -/

section CurvilinearDeriv

variable {n : ℕ}

/-- Derivative vector `x'(α) = (-α ‖g‖² / √(1 - α² ‖g‖²)) x + g` along `curvilinearCurve x g α`
(Eq. (13), lines 303–305). -/
@[expose] noncomputable def curvilinearCurveDeriv (x g : Fin n → ℝ) (α : ℝ) : Fin n → ℝ :=
  ((-α * (g ⬝ᵥ g)) / Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g))) • x + g

theorem curvilinearCurveDeriv_def (x g : Fin n → ℝ) (α : ℝ) :
    curvilinearCurveDeriv x g α =
      ((-α * (g ⬝ᵥ g)) / Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g))) • x + g := rfl

@[simp, grind =] theorem curvilinearCurveDeriv_apply (x g : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    curvilinearCurveDeriv x g α i =
      ((-α * (g ⬝ᵥ g)) / Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g))) * x i + g i := rfl

@[simp, grind =] theorem curvilinearCurveDeriv_zero (x g : Fin n → ℝ) :
    curvilinearCurveDeriv x g 0 = g := by
  funext i; simp [curvilinearCurveDeriv_apply]

/-- Derivative of `curvilinearCurve x g` with respect to `α` (`0 ≤ α`, `α * l2Norm g < 1`). -/
theorem hasDerivAt_curvilinearCurve (x g : Fin n → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α * l2Norm g < 1) :
    HasDerivAt (curvilinearCurve x g) (curvilinearCurveDeriv x g α) α := by
  have hu_pos : 0 < 1 - α ^ 2 * (g ⬝ᵥ g) := gc_one_sub_sq_mul_dot_pos hα0 hα
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 * (g ⬝ᵥ g))
      (-(2 * α * (g ⬝ᵥ g))) α := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * α ^ (2 - 1)) α := hasDerivAt_pow 2 α
    have hsub := (hasDerivAt_const α (1 : ℝ)).fun_sub (hpow.mul_const (g ⬝ᵥ g))
    refine hsub.congr_deriv ?_
    simp
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g)))
      ((-α * (g ⬝ᵥ g)) / Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g))) α := by
    refine ((Real.hasDerivAt_sqrt hu_pos.ne').comp α hpoly).congr_deriv ?_
    have hsqrt_ne : Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g)) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    field_simp [hsqrt_ne]
  have hlin : HasDerivAt (fun t : ℝ ↦ t • g) g α := by
    simpa using (hasDerivAt_id α).smul_const g
  rw [show curvilinearCurve x g = fun t ↦ Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g)) • x + t • g from
    funext (curvilinearCurve_def x g)]
  exact (hsqrt.smul_const x).add hlin

/-- Chain-rule derivative of `α ↦ rayleighQuot A B (curvilinearCurve x (rayleighGrad A B x) α)`
for `0 ≤ α` and `α * l2Norm (rayleighGrad A B x) < 1`. -/
theorem hasDerivAt_rayleighQuot_curvilinearCurve {m : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBpos : B.IsPosDef)
    {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα : α * l2Norm (rayleighGrad A B x) < 1) :
    let g := rayleighGrad A B x
    HasDerivAt (fun t ↦ rayleighQuot A B (curvilinearCurve x g t))
      (rayleighGrad A B (curvilinearCurve x g α) ⬝ᵥ curvilinearCurveDeriv x g α) α := by
  intro g
  have horth : x ⬝ᵥ g = 0 := dotProduct_self_rayleighGrad (by omega) A B x
  have hα_sq : α ^ 2 * (g ⬝ᵥ g) ≤ 1 := (gc_sq_mul_dot_lt_one hα0 hα).le
  have hmem : curvilinearCurve x g α ∈ l2UnitSphere n :=
    curvilinearCurve_mem_l2UnitSphere hx horth hα_sq
  have hBne : B.homogForm (curvilinearCurve x g α) ≠ 0 :=
    (hBpos _ (ne_zero_of_mem_l2UnitSphere hmem)).ne'
  have hf := hasFDerivAt_rayleighQuot hm hA hB hBne
  have hc := hasDerivAt_curvilinearCurve x g hα0 hα
  simpa [Function.comp_def, dotCLM_apply] using hf.comp_hasDerivAt α hc

/-- Directional derivative along the curvilinear search at `α = 0` equals `l2Norm g ^ 2`
(Eq. (14), lines 307–309). -/
theorem deriv_rayleighQuot_curvilinearCurve_zero {m : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBpos : B.IsPosDef)
    {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) :
    let g := rayleighGrad A B x
    HasDerivAt (fun α ↦ rayleighQuot A B (curvilinearCurve x g α)) (l2Norm g ^ 2) 0 := by
  intro g
  have h0 : (0 : ℝ) * l2Norm g < 1 := by simp
  have hd := hasDerivAt_rayleighQuot_curvilinearCurve hm hA hB hBpos hx le_rfl h0
  simpa [curvilinearCurve_zero, curvilinearCurveDeriv_zero, l2Norm_sq] using hd

end CurvilinearDeriv

/-! ### Section 2: Arc displacement and derivative variation bounds -/

section CurvilinearBounds

variable {n : ℕ}

/-- Reciprocal square-root bound `1 / √(1 - t² ‖g‖²) ≤ 2` for `0 ≤ t` and
`t * l2Norm g ≤ √3 / 2`. -/
theorem one_div_sqrt_le_two (g : Fin n → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (htg : t * l2Norm g ≤ Real.sqrt 3 / 2) :
    (Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g)))⁻¹ ≤ 2 := by
  have hsq : t ^ 2 * (g ⬝ᵥ g) ≤ 3 / 4 := gc_sq_mul_dot_le_three_quarters ht0 htg
  have hu : (1 / 4 : ℝ) ≤ 1 - t ^ 2 * (g ⬝ᵥ g) := by linarith
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g)) := by
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g)) := Real.sqrt_le_sqrt hu
  calc (Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g)))⁻¹
      ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt_ge
    _ = 2 := by norm_num

/-- Derivative variation bound `‖x'(t) - x'(0)‖ ≤ 2 t ‖g‖²` for `0 ≤ t` and `t ‖g‖ ≤ √3 / 2`. -/
theorem l2Norm_curvilinearCurveDeriv_sub_zero_le {x g : Fin n → ℝ}
    (hx : x ∈ l2UnitSphere n) {t : ℝ} (ht0 : 0 ≤ t) (htg : t * l2Norm g ≤ Real.sqrt 3 / 2) :
    l2Norm (curvilinearCurveDeriv x g t - curvilinearCurveDeriv x g 0) ≤
      2 * t * l2Norm g ^ 2 := by
  have hdiff : curvilinearCurveDeriv x g t - curvilinearCurveDeriv x g 0 =
      ((-t * (g ⬝ᵥ g)) / Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g))) • x := by
    rw [curvilinearCurveDeriv_def, curvilinearCurveDeriv_zero, add_sub_cancel_right]
  rw [hdiff, l2Norm_smul, mem_l2UnitSphere_iff_l2Norm.mp hx, mul_one]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g)) := Real.sqrt_nonneg _
  have hnum_nonneg : 0 ≤ t * l2Norm g ^ 2 := mul_nonneg ht0 (sq_nonneg _)
  have habs : |(-t * (g ⬝ᵥ g)) / Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g))| =
      t * l2Norm g ^ 2 * (Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g)))⁻¹ := by
    rw [abs_div, neg_mul, abs_neg, abs_of_nonneg hsqrt_nonneg, ← l2Norm_sq (x := g),
      abs_of_nonneg hnum_nonneg, div_eq_mul_inv]
  rw [habs]
  calc t * l2Norm g ^ 2 * (Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g)))⁻¹
      ≤ t * l2Norm g ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (one_div_sqrt_le_two g ht0 htg) hnum_nonneg
    _ = 2 * t * l2Norm g ^ 2 := by ring

/-- Arc chord displacement bound `‖x(t) - x(0)‖ ≤ 2 t ‖g‖` for `x ∈ l2UnitSphere n`,
`x ⬝ᵥ g = 0`, `0 ≤ t`, and `t ‖g‖ ≤ √3 / 2`. -/
theorem l2Norm_curvilinearCurve_sub_zero_le {x g : Fin n → ℝ}
    (hx : x ∈ l2UnitSphere n) (horth : x ⬝ᵥ g = 0) {t : ℝ}
    (ht0 : 0 ≤ t) (htg : t * l2Norm g ≤ Real.sqrt 3 / 2) :
    l2Norm (curvilinearCurve x g t - x) ≤ 2 * t * l2Norm g := by
  set u : ℝ := 1 - t ^ 2 * (g ⬝ᵥ g)
  have hu_pos : 0 < u :=
    gc_one_sub_sq_mul_dot_pos ht0 (gc_mul_l2Norm_lt_one_of_le_sqrt_three_half htg)
  have hdiff : curvilinearCurve x g t - x = (Real.sqrt u - 1) • x + t • g := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, curvilinearCurve_apply, smul_eq_mul, u]
    ring
  have hsq_eq : l2Norm (curvilinearCurve x g t - x) ^ 2 = 2 - 2 * Real.sqrt u := by
    rw [hdiff, l2Norm_add_sq, l2Norm_smul, l2Norm_smul, mem_l2UnitSphere_iff_l2Norm.mp hx,
      mul_one, dotProduct_smul, smul_dotProduct, horth, smul_eq_mul, smul_eq_mul, mul_zero,
      mul_zero, mul_zero, add_zero, sq_abs, abs_of_nonneg ht0,
      sub_sq, Real.sq_sqrt hu_pos.le]
    dsimp [u]
    rw [mul_pow, l2Norm_sq]
    ring
  have hsqrt_nonneg : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hfac : (1 - Real.sqrt u) * (1 + Real.sqrt u) = t ^ 2 * l2Norm g ^ 2 := by
    have h1 : (1 - Real.sqrt u) * (1 + Real.sqrt u) = 1 - Real.sqrt u ^ 2 := by ring
    rw [h1, Real.sq_sqrt hu_pos.le, l2Norm_sq]
    dsimp [u]
    ring
  have h1_sub_le : 1 - Real.sqrt u ≤ t ^ 2 * l2Norm g ^ 2 := by
    nlinarith [sq_nonneg (t * l2Norm g)]
  have hsq_le : l2Norm (curvilinearCurve x g t - x) ^ 2 ≤ (2 * t * l2Norm g) ^ 2 := by
    rw [hsq_eq]
    have h4 : (2 * t * l2Norm g) ^ 2 = 4 * (t ^ 2 * l2Norm g ^ 2) := by ring
    rw [h4]
    nlinarith [sq_nonneg t, sq_nonneg (l2Norm g)]
  have hrhs_nonneg : 0 ≤ 2 * t * l2Norm g :=
    mul_nonneg (mul_nonneg (by norm_num) ht0) (l2Norm_nonneg g)
  exact (sq_le_sq₀ (l2Norm_nonneg _) hrhs_nonneg).mp hsq_le

end CurvilinearBounds

/-! ### Section 3: Quadratic lower bound along the curvilinear search -/

section QuadraticLowerBound

/-- Quadratic lower bound along the curvilinear arc (Eq. (15), lines 314–333):
`f(x(α)) - f(x) ≥ (1 - M α - L α) α ‖g‖²` whenever `0 ≤ α` and `α ‖g‖ ≤ √3 / 2`. -/
theorem rayleighQuot_curvilinearCurve_sub_ge {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBpos : B.IsPosDef)
    {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) {M L : ℝ}
    (hM : ∀ y ∈ l2UnitSphere n, l2Norm (rayleighGrad A B y) ≤ M)
    (hL : ∀ y ∈ l2UnitSphere n, ∀ z ∈ l2UnitSphere n,
      l2Norm (rayleighGrad A B y - rayleighGrad A B z) ≤ L * l2Norm (y - z))
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α * l2Norm (rayleighGrad A B x) ≤ Real.sqrt 3 / 2) :
    let g := rayleighGrad A B x
    rayleighQuot A B (curvilinearCurve x g α) - rayleighQuot A B x ≥
      (1 - M * α - L * α) * α * l2Norm g ^ 2 := by
  intro g
  have horth : x ⬝ᵥ g = 0 := dotProduct_self_rayleighGrad (by omega) A B x
  let φ : ℝ → ℝ := fun t ↦ rayleighQuot A B (curvilinearCurve x g t)
  let φ' : ℝ → ℝ := fun t ↦
    rayleighGrad A B (curvilinearCurve x g t) ⬝ᵥ curvilinearCurveDeriv x g t
  have hmem_on : ∀ t ∈ Set.Icc (0 : ℝ) α, curvilinearCurve x g t ∈ l2UnitSphere n := by
    intro t ht
    have htg : t * l2Norm g ≤ Real.sqrt 3 / 2 :=
      (mul_le_mul_of_nonneg_right ht.2 (l2Norm_nonneg g)).trans hα
    exact curvilinearCurve_mem_l2UnitSphere hx horth
      (gc_sq_mul_dot_lt_one ht.1 (gc_mul_l2Norm_lt_one_of_le_sqrt_three_half htg)).le
  have hderiv_on : ∀ t ∈ Set.uIcc (0 : ℝ) α, HasDerivAt φ (φ' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hα0] at ht
    have htg : t * l2Norm g ≤ Real.sqrt 3 / 2 :=
      (mul_le_mul_of_nonneg_right ht.2 (l2Norm_nonneg g)).trans hα
    exact hasDerivAt_rayleighQuot_curvilinearCurve hm hA hB hBpos hx ht.1
      (gc_mul_l2Norm_lt_one_of_le_sqrt_three_half htg)
  have hint_φ' : IntervalIntegrable φ' volume 0 α := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hα0]
    have hcurve_cont : Continuous (fun t ↦ curvilinearCurve x g t) := by
      rw [show (fun t ↦ curvilinearCurve x g t) = fun t ↦
        Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g)) • x + t • g from funext (curvilinearCurve_def x g)]
      fun_prop
    have hgrad_cont : ContinuousOn (fun t ↦ rayleighGrad A B (curvilinearCurve x g t))
        (Set.Icc 0 α) :=
      (continuousOn_rayleighGrad A B).comp hcurve_cont.continuousOn fun t ht ↦
        (hBpos _ (ne_zero_of_mem_l2UnitSphere (hmem_on t ht))).ne'
    have hderiv_cont : ContinuousOn (fun t ↦ curvilinearCurveDeriv x g t) (Set.Icc 0 α) := by
      have hnum : ContinuousOn (fun t : ℝ ↦ -t * (g ⬝ᵥ g)) (Set.Icc 0 α) := by fun_prop
      have hden : ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g))) (Set.Icc 0 α) := by
        fun_prop
      have hden_ne : ∀ t ∈ Set.Icc (0 : ℝ) α, Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g)) ≠ 0 := by
        intro t ht
        have htg : t * l2Norm g ≤ Real.sqrt 3 / 2 :=
          (mul_le_mul_of_nonneg_right ht.2 (l2Norm_nonneg g)).trans hα
        exact (Real.sqrt_pos.mpr
          (gc_one_sub_sq_mul_dot_pos ht.1 (gc_mul_l2Norm_lt_one_of_le_sqrt_three_half htg))).ne'
      have hcoeff : ContinuousOn
          (fun t : ℝ ↦ (-t * (g ⬝ᵥ g)) / Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g))) (Set.Icc 0 α) :=
        hnum.div hden hden_ne
      rw [show (fun t ↦ curvilinearCurveDeriv x g t) = fun t ↦
        ((-t * (g ⬝ᵥ g)) / Real.sqrt (1 - t ^ 2 * (g ⬝ᵥ g))) • x + g from
        funext (curvilinearCurveDeriv_def x g)]
      exact (hcoeff.smul continuousOn_const).add continuousOn_const
    exact gc_continuousOn_dotProduct hgrad_cont hderiv_cont
  have hftc : ∫ t in (0 : ℝ)..α, φ' t =
      rayleighQuot A B (curvilinearCurve x g α) - rayleighQuot A B x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on hint_φ'
    simpa [φ, curvilinearCurve_zero] using h
  let ψ : ℝ → ℝ := fun t ↦ l2Norm g ^ 2 - (M + L) * (2 * t * l2Norm g ^ 2)
  have hint_ψ : IntervalIntegrable ψ volume 0 α := by
    apply Continuous.intervalIntegrable
    dsimp [ψ]
    fun_prop
  have hmono : ∀ t ∈ Set.Icc (0 : ℝ) α, ψ t ≤ φ' t := by
    intro t ht
    have htg : t * l2Norm g ≤ Real.sqrt 3 / 2 :=
      (mul_le_mul_of_nonneg_right ht.2 (l2Norm_nonneg g)).trans hα
    set y := curvilinearCurve x g t
    set gy := rayleighGrad A B y
    set d := curvilinearCurveDeriv x g t
    have hy_mem : y ∈ l2UnitSphere n := hmem_on t ht
    have hdecomp : φ' t = l2Norm g ^ 2 + gy ⬝ᵥ (d - curvilinearCurveDeriv x g 0) +
        (gy - g) ⬝ᵥ g := by
      dsimp [φ']
      rw [curvilinearCurveDeriv_zero, dotProduct_sub, sub_dotProduct, l2Norm_sq]
      ring
    have hb1 : |gy ⬝ᵥ (d - curvilinearCurveDeriv x g 0)| ≤ M * (2 * t * l2Norm g ^ 2) := by
      calc |gy ⬝ᵥ (d - curvilinearCurveDeriv x g 0)|
          ≤ l2Norm gy * l2Norm (d - curvilinearCurveDeriv x g 0) :=
            abs_dotProduct_le_l2Norm_mul _ _
        _ ≤ M * (2 * t * l2Norm g ^ 2) :=
            mul_le_mul (hM y hy_mem) (l2Norm_curvilinearCurveDeriv_sub_zero_le hx ht.1 htg)
              (l2Norm_nonneg _) ((l2Norm_nonneg gy).trans (hM y hy_mem))
    have hb2 : |(gy - g) ⬝ᵥ g| ≤ L * (2 * t * l2Norm g ^ 2) := by
      calc |(gy - g) ⬝ᵥ g|
          ≤ l2Norm (gy - g) * l2Norm g := abs_dotProduct_le_l2Norm_mul _ _
        _ ≤ (L * l2Norm (y - x)) * l2Norm g :=
            mul_le_mul_of_nonneg_right (hL y hy_mem x hx) (l2Norm_nonneg g)
        _ ≤ (L * (2 * t * l2Norm g)) * l2Norm g := by
            by_cases hL0 : 0 ≤ L
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (l2Norm_curvilinearCurve_sub_zero_le hx horth ht.1 htg)
                  hL0) (l2Norm_nonneg g)
            · push Not at hL0
              have hyx0 : l2Norm (y - x) = 0 := by
                by_contra hne
                have hpos : 0 < l2Norm (y - x) :=
                  lt_of_le_of_ne (l2Norm_nonneg _) (Ne.symm hne)
                have hneg : L * l2Norm (y - x) < 0 := mul_neg_of_neg_of_pos hL0 hpos
                linarith [l2Norm_nonneg (gy - g), hL y hy_mem x hx]
              have hyx_eq : y = x := sub_eq_zero.mp (l2Norm_eq_zero_iff.mp hyx0)
              have htg_zero : t * l2Norm g ^ 2 = 0 := by
                have hdot := dotProduct_curvilinearCurve_sub horth t
                change g ⬝ᵥ (y - x) = t * (g ⬝ᵥ g) at hdot
                rw [hyx_eq, sub_self, dotProduct_zero, ← l2Norm_sq] at hdot
                exact hdot.symm
              have hLHS : L * l2Norm (y - x) * l2Norm g = 0 := by rw [hyx0, mul_zero, zero_mul]
              have hRHS : L * (2 * t * l2Norm g) * l2Norm g = 0 := by
                calc L * (2 * t * l2Norm g) * l2Norm g
                    = 2 * L * (t * l2Norm g ^ 2) := by ring
                  _ = 0 := by rw [htg_zero, mul_zero]
              linarith
        _ = L * (2 * t * l2Norm g ^ 2) := by ring
    have hlow1 : -(M * (2 * t * l2Norm g ^ 2)) ≤ gy ⬝ᵥ (d - curvilinearCurveDeriv x g 0) :=
      (abs_le.mp hb1).1
    have hlow2 : -(L * (2 * t * l2Norm g ^ 2)) ≤ (gy - g) ⬝ᵥ g := (abs_le.mp hb2).1
    dsimp [ψ]
    linarith
  have hint_le : ∫ t in (0 : ℝ)..α, ψ t ≤ ∫ t in (0 : ℝ)..α, φ' t :=
    intervalIntegral.integral_mono_on hα0 hint_ψ hint_φ' hmono
  have hψ_val : ∫ t in (0 : ℝ)..α, ψ t = (1 - M * α - L * α) * α * l2Norm g ^ 2 := by
    let Ψ : ℝ → ℝ := fun t ↦ t * l2Norm g ^ 2 - (M + L) * t ^ 2 * l2Norm g ^ 2
    have hΨ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) α, HasDerivAt Ψ (ψ t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ s * l2Norm g ^ 2) (1 * l2Norm g ^ 2) t :=
        (hasDerivAt_id t).mul_const (l2Norm g ^ 2)
      have h2 : HasDerivAt (fun s : ℝ ↦ (M + L) * s ^ 2 * l2Norm g ^ 2)
          ((M + L) * (2 * t ^ (2 - 1)) * l2Norm g ^ 2) t :=
        ((hasDerivAt_pow 2 t).const_mul (M + L)).mul_const (l2Norm g ^ 2)
      refine (h1.sub h2).congr_deriv ?_
      dsimp [ψ]
      simp only [pow_one]
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ_deriv hint_ψ
    dsimp [Ψ] at h
    rw [h]
    ring
  linarith

end QuadraticLowerBound

/-! ### Section 4: Armijo curvilinear search and backtracking step size -/

section ArmijoBacktracking

/-- Explicit step-size threshold `min (√3 / (2 M)) ((1 - ρ) / (M + L))` guaranteeing the Armijo
curvilinear ascent condition. -/
@[expose] noncomputable def armijoStepBound (M L ρ : ℝ) : ℝ :=
  min (Real.sqrt 3 / (2 * M)) ((1 - ρ) / (M + L))

theorem armijoStepBound_def (M L ρ : ℝ) :
    armijoStepBound M L ρ = min (Real.sqrt 3 / (2 * M)) ((1 - ρ) / (M + L)) := rfl

/-- `armijoStepBound M L ρ` is strictly positive when `0 < M`, `0 < L`, and `ρ < 1`. -/
theorem armijoStepBound_pos {M L ρ : ℝ} (hM : 0 < M) (hL : 0 < L) (hρ : ρ < 1) :
    0 < armijoStepBound M L ρ := by
  rw [armijoStepBound_def]
  exact lt_min (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity))
    (div_pos (sub_pos.mpr hρ) (by positivity))

/-- For `ρ = 1 / 2` and `0 < M`, `0 < L`, `armijoStepBound M L (1 / 2) = 1 / (2 * (M + L))`
(line 335). -/
theorem armijoStepBound_half {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    armijoStepBound M L (1 / 2) = 1 / (2 * (M + L)) := by
  rw [armijoStepBound_def]
  have hML : 0 < M + L := by linarith
  have h1 : (1 - (1 / 2 : ℝ)) / (M + L) = 1 / (2 * (M + L)) := by
    field_simp [hML.ne']
    ring
  rw [h1]
  apply min_eq_right
  have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  calc 1 / (2 * (M + L))
      ≤ 1 / (2 * M) := one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ Real.sqrt 3 / (2 * M) :=
        div_le_div_of_nonneg_right hsqrt.le (by positivity)

/-- Armijo curvilinear line-search condition `f(x(α)) ≥ f(x) + ρ α ‖g‖²`
(Eq. (10), lines 275–277). -/
@[expose] def ArmijoCurvilinear {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ : ℝ)
    (x g : Fin n → ℝ) (α : ℝ) : Prop :=
  rayleighQuot A B (curvilinearCurve x g α) ≥
    rayleighQuot A B x + ρ * α * l2Norm g ^ 2

theorem armijoCurvilinear_def {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ : ℝ)
    (x g : Fin n → ℝ) (α : ℝ) :
    ArmijoCurvilinear A B ρ x g α =
      (rayleighQuot A B (curvilinearCurve x g α) ≥
        rayleighQuot A B x + ρ * α * l2Norm g ^ 2) := rfl

@[simp, grind =] theorem armijoCurvilinear_iff {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ : ℝ)
    (x g : Fin n → ℝ) (α : ℝ) :
    ArmijoCurvilinear A B ρ x g α ↔
      rayleighQuot A B (curvilinearCurve x g α) ≥
        rayleighQuot A B x + ρ * α * l2Norm g ^ 2 := Iff.rfl

/-- Every step size `0 < α ≤ armijoStepBound M L ρ` satisfies `α ≤ ‖g‖⁻¹` and the Armijo
curvilinear ascent condition (`g = rayleighGrad A B x ≠ 0`). -/
theorem armijo_curvilinear_holds {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBpos : B.IsPosDef)
    {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) {M L ρ α : ℝ}
    (hMpos : 0 < M) (hM : ∀ y ∈ l2UnitSphere n, l2Norm (rayleighGrad A B y) ≤ M)
    (hLpos : 0 < L) (hL : ∀ y ∈ l2UnitSphere n, ∀ z ∈ l2UnitSphere n,
      l2Norm (rayleighGrad A B y - rayleighGrad A B z) ≤ L * l2Norm (y - z))
    (hg : rayleighGrad A B x ≠ 0)
    (hα0 : 0 < α) (hα : α ≤ armijoStepBound M L ρ) :
    let g := rayleighGrad A B x
    α ≤ (l2Norm g)⁻¹ ∧ ArmijoCurvilinear A B ρ x g α := by
  intro g
  rw [armijoStepBound_def] at hα
  have hα_M : α ≤ Real.sqrt 3 / (2 * M) := hα.trans (min_le_left _ _)
  have hα_ML : α ≤ (1 - ρ) / (M + L) := hα.trans (min_le_right _ _)
  have hgM : l2Norm g ≤ M := hM x hx
  have hαg_le : α * l2Norm g ≤ Real.sqrt 3 / 2 := by
    calc α * l2Norm g
        ≤ α * M := mul_le_mul_of_nonneg_left hgM hα0.le
      _ ≤ (Real.sqrt 3 / (2 * M)) * M := mul_le_mul_of_nonneg_right hα_M hMpos.le
      _ = Real.sqrt 3 / 2 := by field_simp [hMpos.ne']
  have hαg_lt_one : α * l2Norm g < 1 := gc_mul_l2Norm_lt_one_of_le_sqrt_three_half hαg_le
  have hg_pos : 0 < l2Norm g := l2Norm_pos_iff.mpr hg
  have hα_inv : α ≤ (l2Norm g)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hg_pos]
    exact hαg_lt_one.le
  have hML_pos : 0 < M + L := add_pos hMpos hLpos
  have hρ_le : ρ ≤ 1 - M * α - L * α := by
    have hmul : α * (M + L) ≤ 1 - ρ := (le_div_iff₀ hML_pos).mp hα_ML
    linarith
  have hquad := rayleighQuot_curvilinearCurve_sub_ge hm hA hB hBpos hx hM hL hα0.le hαg_le
  have harmijo : ArmijoCurvilinear A B ρ x g α := by
    rw [armijoCurvilinear_iff]
    have hmul_nonneg : 0 ≤ α * l2Norm g ^ 2 := mul_nonneg hα0.le (sq_nonneg _)
    have hstep : ρ * α * l2Norm g ^ 2 ≤ (1 - M * α - L * α) * α * l2Norm g ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hρ_le hmul_nonneg
      linarith
    linarith
  exact ⟨hα_inv, harmijo⟩

/-- Backtracking curvilinear step size obtained by halving an initial trial step `α₀` until
`ArmijoCurvilinear` holds (or `0` if no halving index satisfies the condition). -/
@[expose] noncomputable def backtrackAlpha {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ : ℝ)
    (x g : Fin n → ℝ) (α₀ : ℝ) : ℝ :=
  @dite ℝ (∃ j : ℕ, ArmijoCurvilinear A B ρ x g ((1 / 2 : ℝ) ^ j * α₀))
    (Classical.propDecidable _)
    (fun h ↦ (1 / 2 : ℝ) ^ (@Nat.find _ (Classical.decPred _) h) * α₀)
    (fun _ ↦ 0)

theorem backtrackAlpha_def {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ : ℝ)
    (x g : Fin n → ℝ) (α₀ : ℝ) :
    backtrackAlpha A B ρ x g α₀ =
      @dite ℝ (∃ j : ℕ, ArmijoCurvilinear A B ρ x g ((1 / 2 : ℝ) ^ j * α₀))
        (Classical.propDecidable _)
        (fun h ↦ (1 / 2 : ℝ) ^ (@Nat.find _ (Classical.decPred _) h) * α₀)
        (fun _ ↦ 0) := rfl

/-- Finite termination witness for backtracking curvilinear search whenever `0 < α₀` and
`rayleighGrad A B x ≠ 0`. -/
theorem exists_armijoCurvilinear_half_pow {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBpos : B.IsPosDef)
    {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) {M L ρ α₀ : ℝ}
    (hMpos : 0 < M) (hM : ∀ y ∈ l2UnitSphere n, l2Norm (rayleighGrad A B y) ≤ M)
    (hLpos : 0 < L) (hL : ∀ y ∈ l2UnitSphere n, ∀ z ∈ l2UnitSphere n,
      l2Norm (rayleighGrad A B y - rayleighGrad A B z) ≤ L * l2Norm (y - z))
    (hρ : ρ < 1) (hg : rayleighGrad A B x ≠ 0) (hα₀ : 0 < α₀) :
    ∃ j : ℕ, ArmijoCurvilinear A B ρ x (rayleighGrad A B x) ((1 / 2 : ℝ) ^ j * α₀) := by
  have hb_pos : 0 < armijoStepBound M L ρ := armijoStepBound_pos hMpos hLpos hρ
  have htend : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * α₀) atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    simpa using hpow.mul_const α₀
  obtain ⟨j, hj⟩ := ((tendsto_order.mp htend).2 (armijoStepBound M L ρ) hb_pos).exists
  refine ⟨j, (armijo_curvilinear_holds hm hA hB hBpos hx hMpos hM hLpos hL hg ?_ hj.le).2⟩
  positivity

/-- Positivity of `backtrackAlpha` when `0 < α₀` and a valid halving index exists. -/
theorem backtrackAlpha_pos {m n : ℕ} {A B : CubicTensor m n ℝ} {ρ : ℝ}
    {x g : Fin n → ℝ} {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hex : ∃ j : ℕ, ArmijoCurvilinear A B ρ x g ((1 / 2 : ℝ) ^ j * α₀)) :
    0 < backtrackAlpha A B ρ x g α₀ := by
  classical
  rw [backtrackAlpha_def]
  split_ifs
  positivity

/-- `backtrackAlpha` never exceeds the initial trial step `α₀` (`0 < α₀`). -/
theorem backtrackAlpha_le {m n : ℕ} {A B : CubicTensor m n ℝ} {ρ : ℝ}
    {x g : Fin n → ℝ} {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hex : ∃ j : ℕ, ArmijoCurvilinear A B ρ x g ((1 / 2 : ℝ) ^ j * α₀)) :
    backtrackAlpha A B ρ x g α₀ ≤ α₀ := by
  classical
  rw [backtrackAlpha_def]
  split_ifs
  have hpow : (1 / 2 : ℝ) ^ (Nat.find hex) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

/-- `backtrackAlpha` satisfies `ArmijoCurvilinear` whenever a valid halving index exists. -/
theorem armijoCurvilinear_backtrackAlpha {m n : ℕ} {A B : CubicTensor m n ℝ} {ρ : ℝ}
    {x g : Fin n → ℝ} {α₀ : ℝ}
    (hex : ∃ j : ℕ, ArmijoCurvilinear A B ρ x g ((1 / 2 : ℝ) ^ j * α₀)) :
    ArmijoCurvilinear A B ρ x g (backtrackAlpha A B ρ x g α₀) := by
  classical
  rw [backtrackAlpha_def]
  split_ifs
  exact Nat.find_spec hex

/-- Uniform lower bound `min α₀ ((1 / 2) * armijoStepBound M L ρ) ≤ backtrackAlpha` for
backtracking curvilinear search. -/
theorem min_armijoStepBound_le_backtrackAlpha {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBpos : B.IsPosDef)
    {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) {M L ρ α₀ : ℝ}
    (hMpos : 0 < M) (hM : ∀ y ∈ l2UnitSphere n, l2Norm (rayleighGrad A B y) ≤ M)
    (hLpos : 0 < L) (hL : ∀ y ∈ l2UnitSphere n, ∀ z ∈ l2UnitSphere n,
      l2Norm (rayleighGrad A B y - rayleighGrad A B z) ≤ L * l2Norm (y - z))
    (hρ : ρ < 1) (hg : rayleighGrad A B x ≠ 0) (hα₀ : 0 < α₀) :
    min α₀ ((1 / 2 : ℝ) * armijoStepBound M L ρ) ≤
      backtrackAlpha A B ρ x (rayleighGrad A B x) α₀ := by
  classical
  have hex := exists_armijoCurvilinear_half_pow hm hA hB hBpos hx hMpos hM hLpos hL hρ hg hα₀
  rw [backtrackAlpha_def]
  split_ifs
  generalize hfind : Nat.find hex = k
  cases k with
  | zero =>
    simp
  | succ j =>
    have hnot : ¬ ArmijoCurvilinear A B ρ x (rayleighGrad A B x) ((1 / 2 : ℝ) ^ j * α₀) :=
      Nat.find_min hex (hfind ▸ Nat.lt_succ_self j)
    have hgt : armijoStepBound M L ρ < (1 / 2 : ℝ) ^ j * α₀ := by
      by_contra hle
      push Not at hle
      exact hnot (armijo_curvilinear_holds hm hA hB hBpos hx hMpos hM hLpos hL hg
        (by positivity) hle).2
    have hhalf : (1 / 2 : ℝ) * armijoStepBound M L ρ ≤ (1 / 2 : ℝ) ^ (j + 1) * α₀ := by
      have hmul : (1 / 2 : ℝ) * armijoStepBound M L ρ < (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * α₀) :=
        mul_lt_mul_of_pos_left hgt (by norm_num)
      have hpow : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * α₀) = (1 / 2 : ℝ) ^ (j + 1) * α₀ := by
        rw [pow_succ']
        ring
      linarith
    exact (min_le_right _ _).trans hhalf

/-- For `ρ = 1 / 2` and initial step `α₀ ≥ 1 / (2 * (M + L))`, backtracking yields step size at
least `1 / (4 * (M + L))` (line 337). -/
theorem quarter_inv_le_backtrackAlpha_half {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBpos : B.IsPosDef)
    {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) {M L α₀ : ℝ}
    (hMpos : 0 < M) (hM : ∀ y ∈ l2UnitSphere n, l2Norm (rayleighGrad A B y) ≤ M)
    (hLpos : 0 < L) (hL : ∀ y ∈ l2UnitSphere n, ∀ z ∈ l2UnitSphere n,
      l2Norm (rayleighGrad A B y - rayleighGrad A B z) ≤ L * l2Norm (y - z))
    (hg : rayleighGrad A B x ≠ 0) (hα₀ : 1 / (2 * (M + L)) ≤ α₀) :
    1 / (4 * (M + L)) ≤ backtrackAlpha A B (1 / 2) x (rayleighGrad A B x) α₀ := by
  have hML : 0 < M + L := by linarith
  have hpos2 : 0 < 1 / (2 * (M + L)) := div_pos zero_lt_one (mul_pos (by norm_num) hML)
  have hα₀_pos : 0 < α₀ := hpos2.trans_le hα₀
  have hρ : (1 / 2 : ℝ) < 1 := by norm_num
  have hmin := min_armijoStepBound_le_backtrackAlpha hm hA hB hBpos hx hMpos hM hLpos hL
    hρ hg hα₀_pos
  rw [armijoStepBound_half hMpos hLpos] at hmin
  have hq : 1 / (4 * (M + L)) ≤ min α₀ ((1 / 2 : ℝ) * (1 / (2 * (M + L)))) := by
    refine le_min ?_ ?_
    · have hle : 1 / (4 * (M + L)) ≤ 1 / (2 * (M + L)) :=
        one_div_le_one_div_of_le (mul_pos (by norm_num) hML) (by linarith)
      exact hle.trans hα₀
    · have heq : (1 / 2 : ℝ) * (1 / (2 * (M + L))) = 1 / (4 * (M + L)) := by
        field_simp [hML.ne']
        ring
      exact heq.ge
  exact hq.trans hmin

end ArmijoBacktracking

/-! ### Section 5: Algorithm 3 sequences and Theorem 2 global convergence -/

section GlobalConvergence

/-- A sequence `(x, α)` generated by Algorithm 3 (Adaptive Gradient method with curvilinear Armijo
line search and uniformly positive step sizes at nonstationary iterates). -/
@[expose] def IsAGSequence {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ : ℝ)
    (x : ℕ → Fin n → ℝ) (α : ℕ → ℝ) : Prop :=
  x 0 ∈ l2UnitSphere n ∧
    (∀ k : ℕ,
      (rayleighGrad A B (x k) = 0 → x (k + 1) = x k) ∧
      (rayleighGrad A B (x k) ≠ 0 →
        0 < α k ∧
        α k ≤ (l2Norm (rayleighGrad A B (x k)))⁻¹ ∧
        x (k + 1) = curvilinearCurve (x k) (rayleighGrad A B (x k)) (α k) ∧
        ArmijoCurvilinear A B ρ (x k) (rayleighGrad A B (x k)) (α k))) ∧
    ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, rayleighGrad A B (x k) ≠ 0 → α_min ≤ α k

theorem isAGSequence_def {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ : ℝ)
    (x : ℕ → Fin n → ℝ) (α : ℕ → ℝ) :
    IsAGSequence A B ρ x α =
      (x 0 ∈ l2UnitSphere n ∧
        (∀ k : ℕ,
          (rayleighGrad A B (x k) = 0 → x (k + 1) = x k) ∧
          (rayleighGrad A B (x k) ≠ 0 →
            0 < α k ∧
            α k ≤ (l2Norm (rayleighGrad A B (x k)))⁻¹ ∧
            x (k + 1) = curvilinearCurve (x k) (rayleighGrad A B (x k)) (α k) ∧
            ArmijoCurvilinear A B ρ (x k) (rayleighGrad A B (x k)) (α k))) ∧
        ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, rayleighGrad A B (x k) ≠ 0 → α_min ≤ α k) := rfl

@[simp, grind =] theorem isAGSequence_iff {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ : ℝ)
    (x : ℕ → Fin n → ℝ) (α : ℕ → ℝ) :
    IsAGSequence A B ρ x α ↔
      x 0 ∈ l2UnitSphere n ∧
        (∀ k : ℕ,
          (rayleighGrad A B (x k) = 0 → x (k + 1) = x k) ∧
          (rayleighGrad A B (x k) ≠ 0 →
            0 < α k ∧
            α k ≤ (l2Norm (rayleighGrad A B (x k)))⁻¹ ∧
            x (k + 1) = curvilinearCurve (x k) (rayleighGrad A B (x k)) (α k) ∧
            ArmijoCurvilinear A B ρ (x k) (rayleighGrad A B (x k)) (α k))) ∧
        ∃ α_min : ℝ, 0 < α_min ∧ ∀ k : ℕ, rayleighGrad A B (x k) ≠ 0 → α_min ≤ α k := Iff.rfl

/-- One step of Algorithm 3 using backtracking from `min α_init ‖g(x)‖⁻¹` (fixing `x` when
`g(x) = 0`). -/
@[expose] noncomputable def agBacktrackStep {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ α_init : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  @ite (Fin n → ℝ) (rayleighGrad A B x = 0) (Classical.propDecidable _) x
    (curvilinearCurve x (rayleighGrad A B x)
      (backtrackAlpha A B ρ x (rayleighGrad A B x)
        (min α_init (l2Norm (rayleighGrad A B x))⁻¹)))

theorem agBacktrackStep_def {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ α_init : ℝ)
    (x : Fin n → ℝ) :
    agBacktrackStep A B ρ α_init x =
      @ite (Fin n → ℝ) (rayleighGrad A B x = 0) (Classical.propDecidable _) x
        (curvilinearCurve x (rayleighGrad A B x)
          (backtrackAlpha A B ρ x (rayleighGrad A B x)
            (min α_init (l2Norm (rayleighGrad A B x))⁻¹))) := rfl

@[simp, grind =] theorem agBacktrackStep_apply {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ α_init : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    agBacktrackStep A B ρ α_init x i =
      (@ite (Fin n → ℝ) (rayleighGrad A B x = 0) (Classical.propDecidable _) x
        (curvilinearCurve x (rayleighGrad A B x)
          (backtrackAlpha A B ρ x (rayleighGrad A B x)
            (min α_init (l2Norm (rayleighGrad A B x))⁻¹)))) i := rfl

/-- The `k`-th iterate of Algorithm 3 with backtracking starting from `x₀`. -/
@[expose] noncomputable def agBacktrackIter {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ α_init : ℝ)
    (x₀ : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (agBacktrackStep A B ρ α_init)^[k] x₀

theorem agBacktrackIter_def {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ α_init : ℝ)
    (x₀ : Fin n → ℝ) (k : ℕ) :
    agBacktrackIter A B ρ α_init x₀ k = (agBacktrackStep A B ρ α_init)^[k] x₀ := rfl

@[simp, grind =] theorem agBacktrackIter_zero {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ α_init : ℝ)
    (x₀ : Fin n → ℝ) : agBacktrackIter A B ρ α_init x₀ 0 = x₀ := rfl

@[simp, grind =] theorem agBacktrackIter_succ {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ α_init : ℝ)
    (x₀ : Fin n → ℝ) (k : ℕ) :
    agBacktrackIter A B ρ α_init x₀ (k + 1) =
      agBacktrackStep A B ρ α_init (agBacktrackIter A B ρ α_init x₀ k) :=
  Function.iterate_succ_apply' (agBacktrackStep A B ρ α_init) k x₀

/-- The `k`-th backtracking step size of Algorithm 3 starting from `x₀`. -/
@[expose] noncomputable def agBacktrackAlpha {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ α_init : ℝ)
    (x₀ : Fin n → ℝ) (k : ℕ) : ℝ :=
  let x := agBacktrackIter A B ρ α_init x₀ k
  let g := rayleighGrad A B x
  backtrackAlpha A B ρ x g (min α_init (l2Norm g)⁻¹)

theorem agBacktrackAlpha_def {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ α_init : ℝ)
    (x₀ : Fin n → ℝ) (k : ℕ) :
    agBacktrackAlpha A B ρ α_init x₀ k =
      let x := agBacktrackIter A B ρ α_init x₀ k
      let g := rayleighGrad A B x
      backtrackAlpha A B ρ x g (min α_init (l2Norm g)⁻¹) := rfl

@[simp, grind =] theorem agBacktrackAlpha_apply {m n : ℕ} (A B : CubicTensor m n ℝ) (ρ α_init : ℝ)
    (x₀ : Fin n → ℝ) (k : ℕ) :
    agBacktrackAlpha A B ρ α_init x₀ k =
      backtrackAlpha A B ρ (agBacktrackIter A B ρ α_init x₀ k)
        (rayleighGrad A B (agBacktrackIter A B ρ α_init x₀ k))
        (min α_init (l2Norm (rayleighGrad A B (agBacktrackIter A B ρ α_init x₀ k)))⁻¹) := rfl

/-- Backtracking Algorithm 3 constructs a valid `IsAGSequence` whenever `1 ≤ m`, `A, B` are
symmetric, `B.IsPosDef`, `ρ < 1`, `x₀ ∈ l2UnitSphere n`, and `0 < α_init`. -/
theorem isAGSequence_agBacktrack {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBpos : B.IsPosDef)
    {ρ α_init : ℝ} (hρ : ρ < 1) (hα_init : 0 < α_init)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ l2UnitSphere n) :
    IsAGSequence A B ρ (agBacktrackIter A B ρ α_init x₀)
      (agBacktrackAlpha A B ρ α_init x₀) := by
  classical
  obtain ⟨M, hMpos, hMb⟩ := exists_pos_bound_rayleighQuot_and_rayleighGrad A hBpos
  obtain ⟨L, hLpos, hL⟩ := exists_lipschitzOn_rayleighGrad_l2UnitSphere A hBpos
  have hM : ∀ y ∈ l2UnitSphere n, l2Norm (rayleighGrad A B y) ≤ M := fun y hy ↦ (hMb y hy).2
  have hsph : ∀ k : ℕ, agBacktrackIter A B ρ α_init x₀ k ∈ l2UnitSphere n := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih =>
      rw [agBacktrackIter_succ, agBacktrackStep_def]
      split_ifs with hg
      · exact ih
      · set xk := agBacktrackIter A B ρ α_init x₀ k
        set gk := rayleighGrad A B xk
        set α₀ := min α_init (l2Norm gk)⁻¹
        have hα₀_pos : 0 < α₀ := lt_min hα_init (inv_pos.mpr (l2Norm_pos_iff.mpr hg))
        have hex := exists_armijoCurvilinear_half_pow hm hA hB hBpos ih hMpos hM hLpos hL hρ hg
          hα₀_pos
        have hle_inv : backtrackAlpha A B ρ xk gk α₀ ≤ (l2Norm gk)⁻¹ :=
          (backtrackAlpha_le hα₀_pos hex).trans (min_le_right _ _)
        have hpos_α := backtrackAlpha_pos hα₀_pos hex
        have hmul : backtrackAlpha A B ρ xk gk α₀ * l2Norm gk ≤ 1 := by
          rw [inv_eq_one_div, le_div_iff₀ (l2Norm_pos_iff.mpr hg)] at hle_inv
          exact hle_inv
        have hsq : backtrackAlpha A B ρ xk gk α₀ ^ 2 * (gk ⬝ᵥ gk) ≤ 1 :=
          gc_sq_mul_dot_le_one hpos_α.le hmul
        exact curvilinearCurve_mem_l2UnitSphere ih (dotProduct_self_rayleighGrad (by omega) A B xk)
          hsq
  refine ⟨hx₀, fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · intro hg
    rw [agBacktrackIter_succ, agBacktrackStep_def]
    split_ifs
    rfl
  · intro hg
    set xk := agBacktrackIter A B ρ α_init x₀ k
    set gk := rayleighGrad A B xk
    set α₀ := min α_init (l2Norm gk)⁻¹
    have hα₀_pos : 0 < α₀ := lt_min hα_init (inv_pos.mpr (l2Norm_pos_iff.mpr hg))
    have hex := exists_armijoCurvilinear_half_pow hm hA hB hBpos (hsph k) hMpos hM hLpos hL hρ hg
      hα₀_pos
    refine ⟨backtrackAlpha_pos hα₀_pos hex,
      (backtrackAlpha_le hα₀_pos hex).trans (min_le_right _ _), ?_,
      armijoCurvilinear_backtrackAlpha hex⟩
    rw [agBacktrackIter_succ, agBacktrackStep_def]
    split_ifs with h0
    · exact absurd h0 hg
    · rfl
  · refine ⟨min (min α_init M⁻¹) ((1 / 2 : ℝ) * armijoStepBound M L ρ), ?_, ?_⟩
    · exact lt_min (lt_min hα_init (inv_pos.mpr hMpos))
        (mul_pos (by norm_num) (armijoStepBound_pos hMpos hLpos hρ))
    · intro k hg
      set xk := agBacktrackIter A B ρ α_init x₀ k
      set gk := rayleighGrad A B xk
      set α₀ := min α_init (l2Norm gk)⁻¹
      have hα₀_pos : 0 < α₀ := lt_min hα_init (inv_pos.mpr (l2Norm_pos_iff.mpr hg))
      have hmin_le : min α_init M⁻¹ ≤ α₀ :=
        min_le_min_left α_init (inv_anti₀ (l2Norm_pos_iff.mpr hg) (hM xk (hsph k)))
      have hb := min_armijoStepBound_le_backtrackAlpha hm hA hB hBpos (hsph k) hMpos hM hLpos hL
        hρ hg hα₀_pos
      have hle : min (min α_init M⁻¹) ((1 / 2 : ℝ) * armijoStepBound M L ρ) ≤
          min α₀ ((1 / 2 : ℝ) * armijoStepBound M L ρ) :=
        min_le_min_right _ hmin_le
      exact hle.trans hb

/-- **Theorem 2** (Eq. (12), lines 295–300; source tags `"\label{the:globalconvergence}"`,
`"\label{eq:boundofstepsize}"`):
For any sequence `(x, α)` generated by Algorithm 3 with `1 ≤ m`, symmetric tensors `A, B`,
`B.IsPosDef`, and `0 < ρ < 1`:
1. Every iterate `x k` remains on the unit sphere `l2UnitSphere n`.
2. There exists `c > 0` such that `f(x_{k+1}) - f(x_k) ≥ c ‖g(x_k)‖²` for all `k`.
3. `∑ k, ‖g(x_k)‖² < ∞` (`Summable`).
4. `lim_{k → ∞} ‖g(x_k)‖ = 0` and `lim_{k → ∞} g(x_k) = 0`. -/
theorem global_convergence_ag {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hBpos : B.IsPosDef)
    {ρ : ℝ} (hρ0 : 0 < ρ) {x : ℕ → Fin n → ℝ} {α : ℕ → ℝ}
    (hag : IsAGSequence A B ρ x α) :
    (∀ k : ℕ, x k ∈ l2UnitSphere n) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
        rayleighQuot A B (x (k + 1)) - rayleighQuot A B (x k) ≥
          c * l2Norm (rayleighGrad A B (x k)) ^ 2) ∧
      Summable (fun k : ℕ ↦ l2Norm (rayleighGrad A B (x k)) ^ 2) ∧
      Tendsto (fun k : ℕ ↦ l2Norm (rayleighGrad A B (x k))) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ ↦ rayleighGrad A B (x k)) atTop (nhds 0) := by
  rcases hag with ⟨hx0, hstep, α_min, hα_min_pos, hα_min⟩
  have hsph : ∀ k : ℕ, x k ∈ l2UnitSphere n := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k ih =>
      by_cases hg : rayleighGrad A B (x k) = 0
      · rw [(hstep k).1 hg]
        exact ih
      · rcases (hstep k).2 hg with ⟨hα0, hαinv, hxsucc, _⟩
        rw [hxsucc]
        have hmul : α k * l2Norm (rayleighGrad A B (x k)) ≤ 1 := by
          rw [inv_eq_one_div, le_div_iff₀ (l2Norm_pos_iff.mpr hg)] at hαinv
          exact hαinv
        have hsq : α k ^ 2 * (rayleighGrad A B (x k) ⬝ᵥ rayleighGrad A B (x k)) ≤ 1 :=
          gc_sq_mul_dot_le_one hα0.le hmul
        exact curvilinearCurve_mem_l2UnitSphere ih (dotProduct_self_rayleighGrad (by omega) A B _)
          hsq
  have hascent : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      rayleighQuot A B (x (k + 1)) - rayleighQuot A B (x k) ≥
        c * l2Norm (rayleighGrad A B (x k)) ^ 2 := by
    refine ⟨ρ * α_min, mul_pos hρ0 hα_min_pos, fun k ↦ ?_⟩
    by_cases hg : rayleighGrad A B (x k) = 0
    · rw [(hstep k).1 hg, hg]
      simp
    · rcases (hstep k).2 hg with ⟨_, _, hxsucc, harmijo⟩
      rw [armijoCurvilinear_iff, ← hxsucc] at harmijo
      have hle : ρ * α_min * l2Norm (rayleighGrad A B (x k)) ^ 2 ≤
          ρ * α k * l2Norm (rayleighGrad A B (x k)) ^ 2 := by
        have h1 : ρ * α_min ≤ ρ * α k := mul_le_mul_of_nonneg_left (hα_min k hg) hρ0.le
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      linarith
  obtain ⟨c, hc_pos, hc_step⟩ := hascent
  obtain ⟨M, hMpos, hMb⟩ := exists_pos_bound_rayleighQuot_and_rayleighGrad A hBpos
  have hsum : Summable (fun k : ℕ ↦ l2Norm (rayleighGrad A B (x k)) ^ 2) := by
    refine summable_of_sum_range_le (fun k ↦ sq_nonneg _) (c := (2 * M) / c) fun N ↦ ?_
    have hmul_le : c * ∑ k ∈ Finset.range N, l2Norm (rayleighGrad A B (x k)) ^ 2 ≤ 2 * M := by
      calc c * ∑ k ∈ Finset.range N, l2Norm (rayleighGrad A B (x k)) ^ 2
          = ∑ k ∈ Finset.range N, c * l2Norm (rayleighGrad A B (x k)) ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ Finset.range N, (rayleighQuot A B (x (k + 1)) - rayleighQuot A B (x k)) :=
            Finset.sum_le_sum fun k _ ↦ hc_step k
        _ = rayleighQuot A B (x N) - rayleighQuot A B (x 0) :=
            Finset.sum_range_sub (fun k ↦ rayleighQuot A B (x k)) N
        _ ≤ M - (-M) := by
            have hN := (abs_le.mp (hMb (x N) (hsph N)).1).2
            have h0 := (abs_le.mp (hMb (x 0) (hsph 0)).1).1
            linarith
        _ = 2 * M := by ring
    exact (le_div_iff₀' hc_pos).mpr hmul_le
  have htend_sq : Tendsto (fun k : ℕ ↦ l2Norm (rayleighGrad A B (x k)) ^ 2) atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  have htend_norm : Tendsto (fun k : ℕ ↦ l2Norm (rayleighGrad A B (x k))) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    exact Real.sqrt_sq (l2Norm_nonneg _)
  have htend_grad : Tendsto (fun k : ℕ ↦ rayleighGrad A B (x k)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_le_l2Norm _) htend_norm
  exact ⟨hsph, ⟨c, hc_pos, hc_step⟩, hsum, htend_norm, htend_grad⟩

/-- **Theorem 2** for Armijo backtracking (Eq. (12), lines 295–338; source tags
`"\label{the:globalconvergence}"`, `"\label{eq:boundofstepsize}"`):
For `1 ≤ m`, symmetric tensors `A, B` with `B.IsPosDef`, `0 < ρ < 1`, `0 < α_init`, and
`x₀ ∈ l2UnitSphere n`, the backtracking Algorithm 3 sequence `x := agBacktrackIter A B ρ α_init x₀`
satisfies all conclusions of Theorem 2 without any auxiliary sequence assumption. -/
theorem global_convergence_ag_backtrack {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBpos : B.IsPosDef)
    {ρ α_init : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα_init : 0 < α_init)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ l2UnitSphere n) :
    let x := agBacktrackIter A B ρ α_init x₀
    (∀ k : ℕ, x k ∈ l2UnitSphere n) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
        rayleighQuot A B (x (k + 1)) - rayleighQuot A B (x k) ≥
          c * l2Norm (rayleighGrad A B (x k)) ^ 2) ∧
      Summable (fun k : ℕ ↦ l2Norm (rayleighGrad A B (x k)) ^ 2) ∧
      Tendsto (fun k : ℕ ↦ l2Norm (rayleighGrad A B (x k))) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ ↦ rayleighGrad A B (x k)) atTop (nhds 0) :=
  global_convergence_ag hm hBpos hρ0 (isAGSequence_agBacktrack hm hA hB hBpos hρ1 hα_init hx₀)

/-- **KKT accumulation-point corollary (line 292)**: any limit point `x_*` of an Algorithm 3
sequence is a constrained stationary point of the spherical Rayleigh quotient problem and
`(rayleighQuot A B x_*, x_*)` is a generalized eigenpair of `(A, B)`. -/
theorem isGenEigenpair_of_tendsto_agSequence {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hBpos : B.IsPosDef)
    {ρ : ℝ} (hρ0 : 0 < ρ) {x : ℕ → Fin n → ℝ} {α : ℕ → ℝ}
    (hag : IsAGSequence A B ρ x α) {x_star : Fin n → ℝ}
    (hconv : Tendsto x atTop (nhds x_star)) :
    x_star ∈ l2UnitSphere n ∧
      rayleighGrad A B x_star = 0 ∧
      IsConstrainedStationary (rayleighGrad A B x_star) x_star ∧
      IsGenEigenpair A B (rayleighQuot A B x_star) x_star := by
  obtain ⟨hsph, _, _, _, htend_grad⟩ := global_convergence_ag hm hBpos hρ0 hag
  have hx_sph : x_star ∈ l2UnitSphere n :=
    (isCompact_l2UnitSphere n).isClosed.mem_of_tendsto hconv (Eventually.of_forall hsph)
  have hBne : B.homogForm x_star ≠ 0 := (hBpos x_star (ne_zero_of_mem_l2UnitSphere hx_sph)).ne'
  have hg_cont : Tendsto (fun k : ℕ ↦ rayleighGrad A B (x k)) atTop
      (nhds (rayleighGrad A B x_star)) :=
    ((continuousOn_rayleighGrad A B).continuousAt
      ((isOpen_ne.preimage (continuous_homogForm B)).mem_nhds hBne)).tendsto.comp hconv
  have hg_zero : rayleighGrad A B x_star = 0 := tendsto_nhds_unique hg_cont htend_grad
  refine ⟨hx_sph, hg_zero, ?_, ?_⟩
  · exact (isConstrainedStationary_iff_rayleighGrad_eq_zero (by omega)).mpr hg_zero
  · exact isGenEigenpair_of_rayleighGrad_eq_zero (by omega) hBpos
      (ne_zero_of_mem_l2UnitSphere hx_sph) hg_zero

/-- **Counterexample to Theorem 2 without a uniform stepsize lower bound** (lines 283–315):
on `A = diagonal ![1, 2]` and `B = zEigenTensor 4 2` starting at `x₀ = ![1 / √2, 1 / √2]`,
there exist `x : ℕ → Fin 2 → ℝ` and `α : ℕ → ℝ` satisfying every condition of Eq. (10)
(`0 < α k ≤ ‖g(x_k)‖⁻¹`, `x (k + 1) = x_k(α_k)`, `ArmijoCurvilinear`) at `ρ = 1 / 2`, yet
`‖g(x_k)‖ ≥ 3 / 4` for all `k` so both `lim_{k → ∞} ‖g(x_k)‖ = 0` and Eq. (12) fail. -/
theorem ag_vanishing_stepsize_counterexample :
    let A : CubicTensor 4 2 ℝ := diagonal (m := 4) ![(1 : ℝ), 2]
    let B : CubicTensor 4 2 ℝ := zEigenTensor 4 2
    ∃ (x : ℕ → Fin 2 → ℝ) (α : ℕ → ℝ),
      x 0 ∈ l2UnitSphere 2 ∧
      (∀ k : ℕ, x k ∈ l2UnitSphere 2 ∧ rayleighGrad A B (x k) ≠ 0 ∧
        0 < α k ∧ α k ≤ (l2Norm (rayleighGrad A B (x k)))⁻¹ ∧
        x (k + 1) = curvilinearCurve (x k) (rayleighGrad A B (x k)) (α k) ∧
        ArmijoCurvilinear A B (1 / 2) (x k) (rayleighGrad A B (x k)) (α k)) ∧
      (∀ k : ℕ, (3 / 4 : ℝ) ≤ l2Norm (rayleighGrad A B (x k))) ∧
      ¬ Tendsto (fun k : ℕ ↦ l2Norm (rayleighGrad A B (x k))) atTop (nhds 0) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
        rayleighQuot A B (x (k + 1)) - rayleighQuot A B (x k) ≥
          c * l2Norm (rayleighGrad A B (x k)) ^ 2 := by
  intro A B
  let x₀ : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  obtain ⟨hx₀, _, _, hBsym, hBpos, _, hg₀_eq, _, _, _⟩ := rayleigh_diag_zEigenTensor_diagPoint
  have hAsym : A.IsSymmetric := (isDiagonal_diagonal _).isSymmetric
  have hg₀_norm : l2Norm (rayleighGrad A B x₀) = 1 := by
    have hsq : l2Norm (rayleighGrad A B x₀) ^ 2 = 1 := by
      rw [l2Norm_sq, hg₀_eq]
      simp [dotProduct, Fin.sum_univ_two]
      ring_nf
      simp [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    nlinarith [l2Norm_nonneg (rayleighGrad A B x₀)]
  obtain ⟨M, hMpos, hMb⟩ := exists_pos_bound_rayleighQuot_and_rayleighGrad A hBpos
  obtain ⟨L, hLpos, hL⟩ := exists_lipschitzOn_rayleighGrad_l2UnitSphere A hBpos
  have hM : ∀ y ∈ l2UnitSphere 2, l2Norm (rayleighGrad A B y) ≤ M := fun y hy ↦ (hMb y hy).2
  let r : ℝ := min (armijoStepBound M L (1 / 2)) (1 / (8 * M * L))
  have hr_pos : 0 < r :=
    lt_min (armijoStepBound_pos hMpos hLpos (by norm_num)) (by positivity)
  have hr_arm : r ≤ armijoStepBound M L (1 / 2) := min_le_left _ _
  have hr_lip : 8 * M * L * r ≤ 1 := by
    have h1 : r ≤ 1 / (8 * M * L) := min_le_right _ _
    have h2 : r * (8 * M * L) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  let α : ℕ → ℝ := fun k ↦ r * (1 / 2 : ℝ) ^ (k + 1)
  let x : ℕ → Fin 2 → ℝ := fun k ↦
    Nat.recOn k x₀ (fun k xk ↦ curvilinearCurve xk (rayleighGrad A B xk) (α k))
  have hx_succ : ∀ k : ℕ,
      x (k + 1) = curvilinearCurve (x k) (rayleighGrad A B (x k)) (α k) := fun _ ↦ rfl
  have hinv : ∀ k : ℕ,
      x k ∈ l2UnitSphere 2 ∧ l2Norm (x k - x₀) ≤ 2 * M * r * (1 - (1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hx₀, ?_⟩
      change l2Norm (x₀ - x₀) ≤ 2 * M * r * (1 - (1 / 2 : ℝ) ^ 0)
      simp
    | succ k ih =>
      obtain ⟨hxk, hdist⟩ := ih
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      have hdist_r : l2Norm (x k - x₀) ≤ 2 * M * r := by
        calc l2Norm (x k - x₀)
            ≤ 2 * M * r * (1 - (1 / 2 : ℝ) ^ k) := hdist
          _ ≤ 2 * M * r * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 * M * r := mul_one _
      have hgrad_diff : l2Norm (rayleighGrad A B (x k) - rayleighGrad A B x₀) ≤ 1 / 4 := by
        calc l2Norm (rayleighGrad A B (x k) - rayleighGrad A B x₀)
            ≤ L * l2Norm (x k - x₀) := hL (x k) hxk x₀ hx₀
          _ ≤ L * (2 * M * r) := mul_le_mul_of_nonneg_left hdist_r hLpos.le
          _ = (8 * M * L * r) / 4 := by ring
          _ ≤ 1 / 4 := by linarith
      have hgrad_lb : (3 / 4 : ℝ) ≤ l2Norm (rayleighGrad A B (x k)) := by
        have htri : l2Norm (rayleighGrad A B x₀) ≤
            l2Norm (rayleighGrad A B (x k)) +
              l2Norm (rayleighGrad A B (x k) - rayleighGrad A B x₀) := by
          have heq : rayleighGrad A B x₀ =
              rayleighGrad A B (x k) - (rayleighGrad A B (x k) - rayleighGrad A B x₀) := by abel
          conv_lhs => rw [heq]
          exact l2Norm_sub_le _ _
        linarith
      have hαk_pos : 0 < α k := mul_pos hr_pos (by positivity)
      have hαk_le_r : α k ≤ r := by
        dsimp [α]
        have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc r * (1 / 2 : ℝ) ^ (k + 1) ≤ r * 1 := mul_le_mul_of_nonneg_left hpow_le hr_pos.le
          _ = r := mul_one _
      have hαk_arm : α k ≤ armijoStepBound M L (1 / 2) := hαk_le_r.trans hr_arm
      have hαg_le : α k * l2Norm (rayleighGrad A B (x k)) ≤ Real.sqrt 3 / 2 := by
        have h1 : α k ≤ Real.sqrt 3 / (2 * M) := hαk_arm.trans (min_le_left _ _)
        calc α k * l2Norm (rayleighGrad A B (x k))
            ≤ α k * M := mul_le_mul_of_nonneg_left (hM (x k) hxk) hαk_pos.le
          _ ≤ (Real.sqrt 3 / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 hMpos.le
          _ = Real.sqrt 3 / 2 := by field_simp [hMpos.ne']
      have hsq : α k ^ 2 * (rayleighGrad A B (x k) ⬝ᵥ rayleighGrad A B (x k)) ≤ 1 :=
        gc_sq_mul_dot_le_one hαk_pos.le (gc_mul_l2Norm_lt_one_of_le_sqrt_three_half hαg_le).le
      have hxsph : x (k + 1) ∈ l2UnitSphere 2 := by
        rw [hx_succ]
        exact curvilinearCurve_mem_l2UnitSphere hxk (dotProduct_self_rayleighGrad (by decide) A B _)
          hsq
      have hdisp : l2Norm (x (k + 1) - x k) ≤ 2 * M * r * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [hx_succ]
        have hcur := l2Norm_curvilinearCurve_sub_zero_le hxk
          (dotProduct_self_rayleighGrad (by decide) A B _) hαk_pos.le hαg_le
        calc l2Norm (curvilinearCurve (x k) (rayleighGrad A B (x k)) (α k) - x k)
            ≤ 2 * α k * l2Norm (rayleighGrad A B (x k)) := hcur
          _ ≤ 2 * α k * M := mul_le_mul_of_nonneg_left (hM (x k) hxk) (by positivity)
          _ = 2 * M * r * (1 / 2 : ℝ) ^ (k + 1) := by dsimp [α]; ring
      refine ⟨hxsph, ?_⟩
      calc l2Norm (x (k + 1) - x₀)
          ≤ l2Norm (x (k + 1) - x k) + l2Norm (x k - x₀) :=
              l2Norm_sub_le_l2Norm_sub_add _ _ _
        _ ≤ 2 * M * r * (1 / 2 : ℝ) ^ (k + 1) + 2 * M * r * (1 - (1 / 2 : ℝ) ^ k) :=
            add_le_add hdisp hdist
        _ = 2 * M * r * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
            rw [pow_succ]; ring
  have hgrad_lb : ∀ k : ℕ, (3 / 4 : ℝ) ≤ l2Norm (rayleighGrad A B (x k)) := by
    intro k
    obtain ⟨hxk, hdist⟩ := hinv k
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hdist_r : l2Norm (x k - x₀) ≤ 2 * M * r := by
      calc l2Norm (x k - x₀)
          ≤ 2 * M * r * (1 - (1 / 2 : ℝ) ^ k) := hdist
        _ ≤ 2 * M * r * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * M * r := mul_one _
    have hgrad_diff : l2Norm (rayleighGrad A B (x k) - rayleighGrad A B x₀) ≤ 1 / 4 := by
      calc l2Norm (rayleighGrad A B (x k) - rayleighGrad A B x₀)
          ≤ L * l2Norm (x k - x₀) := hL (x k) hxk x₀ hx₀
        _ ≤ L * (2 * M * r) := mul_le_mul_of_nonneg_left hdist_r hLpos.le
        _ = (8 * M * L * r) / 4 := by ring
        _ ≤ 1 / 4 := by linarith
    have htri : l2Norm (rayleighGrad A B x₀) ≤
        l2Norm (rayleighGrad A B (x k)) +
          l2Norm (rayleighGrad A B (x k) - rayleighGrad A B x₀) := by
      have heq : rayleighGrad A B x₀ =
          rayleighGrad A B (x k) - (rayleighGrad A B (x k) - rayleighGrad A B x₀) := by abel
      conv_lhs => rw [heq]
      exact l2Norm_sub_le _ _
    linarith
  have hstep : ∀ k : ℕ, x k ∈ l2UnitSphere 2 ∧ rayleighGrad A B (x k) ≠ 0 ∧
      0 < α k ∧ α k ≤ (l2Norm (rayleighGrad A B (x k)))⁻¹ ∧
      x (k + 1) = curvilinearCurve (x k) (rayleighGrad A B (x k)) (α k) ∧
      ArmijoCurvilinear A B (1 / 2) (x k) (rayleighGrad A B (x k)) (α k) := by
    intro k
    have hxk := (hinv k).1
    have hgk_ne : rayleighGrad A B (x k) ≠ 0 := by
      intro hzero
      have h1 := hgrad_lb k
      rw [hzero, l2Norm_zero] at h1
      linarith
    have hαk_pos : 0 < α k := mul_pos hr_pos (by positivity)
    have hαk_arm : α k ≤ armijoStepBound M L (1 / 2) := by
      have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hαk_le_r : α k ≤ r := by
        dsimp [α]
        calc r * (1 / 2 : ℝ) ^ (k + 1) ≤ r * 1 := mul_le_mul_of_nonneg_left hpow_le hr_pos.le
          _ = r := mul_one _
      exact hαk_le_r.trans hr_arm
    obtain ⟨hinv_k, harm_k⟩ := armijo_curvilinear_holds (by decide) hAsym hBsym hBpos hxk
      hMpos hM hLpos hL hgk_ne hαk_pos hαk_arm
    exact ⟨hxk, hgk_ne, hαk_pos, hinv_k, hx_succ k, harm_k⟩
  refine ⟨x, α, hx₀, hstep, hgrad_lb, ?_, ?_⟩
  · intro htend
    obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 (3 / 4) (by norm_num)).exists
    linarith [hgrad_lb k]
  · rintro ⟨c, hc_pos, hc_step⟩
    have hc_lb : ∀ k : ℕ,
        c * (3 / 4 : ℝ) ^ 2 ≤ rayleighQuot A B (x (k + 1)) - rayleighQuot A B (x k) := by
      intro k
      have hg_sq : (3 / 4 : ℝ) ^ 2 ≤ l2Norm (rayleighGrad A B (x k)) ^ 2 :=
        sq_le_sq' (by linarith [hgrad_lb k]) (hgrad_lb k)
      have hmul : c * (3 / 4 : ℝ) ^ 2 ≤ c * l2Norm (rayleighGrad A B (x k)) ^ 2 :=
        mul_le_mul_of_nonneg_left hg_sq hc_pos.le
      linarith [hc_step k]
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M) / (c * (3 / 4 : ℝ) ^ 2))
    have hsum_lb : (N : ℝ) * (c * (3 / 4 : ℝ) ^ 2) ≤ 2 * M := by
      calc (N : ℝ) * (c * (3 / 4 : ℝ) ^ 2)
          = ∑ _k ∈ Finset.range N, (c * (3 / 4 : ℝ) ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range N, (rayleighQuot A B (x (k + 1)) - rayleighQuot A B (x k)) :=
            Finset.sum_le_sum fun k _ ↦ hc_lb k
        _ = rayleighQuot A B (x N) - rayleighQuot A B (x 0) :=
            Finset.sum_range_sub (fun k ↦ rayleighQuot A B (x k)) N
        _ ≤ M - (-M) := by
            have hN_b := (abs_le.mp (hMb (x N) (hinv N).1).1).2
            have h0_b := (abs_le.mp (hMb (x 0) (hinv 0).1).1).1
            linarith
        _ = 2 * M := by ring
    have hlt : 2 * M < (N : ℝ) * (c * (3 / 4 : ℝ) ^ 2) :=
      (div_lt_iff₀ (by positivity)).mp hN
    linarith

end GlobalConvergence

end Papers.arxiv_1601_01399
