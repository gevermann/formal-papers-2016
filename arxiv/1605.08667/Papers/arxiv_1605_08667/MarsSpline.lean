module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kucharczyk, Agnieszka Wylomanska,
   Radoslaw Zimroz, "Structural break detection method based on the Adaptive Regression Splines
   technique", arXiv:1605.08667 (v1), https://arxiv.org/abs/1605.08667. Original paper copyright
   (c) 2016 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_1605_08667.RegimeModel

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-!
# Adaptive Regression Splines, Knot Continuity Equivalence, and Change-Point Identifiability

This module formalizes the univariate reflected hockey-stick spline basis, the single-knot linear
spline parameterization and its repaired equivalence with continuous broken-line regressions, the
multivariate Adaptive Regression Splines (MARS) dictionary, stepwise orthogonal-projection residual
sum of squares, generalized cross-validation (GCV), and unique integer change-point knot
identifiability for `arXiv:1605.08667v1` (*Structural break detection method based on the Adaptive
Regression Splines technique*, by Daniel Kucharczyk, Agnieszka Wyłomańska, and Radosław Zimroz).

## Main declarations

- **Reflected hockey-stick basis**: `Papers.arxiv_1605_08667.hockeyStickRight`,
  `hockeyStickLeft`, `hockeyStickRight_sub_hockeyStickLeft`, `hockeyStickRight_add_hockeyStickLeft`,
  `hockeyStickRight_mul_hockeyStickLeft`, `lipschitzWith_hockeyStickRight`,
  `lipschitzWith_hockeyStickLeft`, `convexOn_hockeyStickRight`, `convexOn_hockeyStickLeft`.
- **Single-knot spline and broken-line equivalence**: `Papers.arxiv_1605_08667.marsKnotModel`,
  `exists_affine_marsKnotModel_iff`, `IsContinuousAtKnot`, `brokenLineEval`,
  `continuous_brokenLineEval_iff`, `marsKnotParamEquiv`, `marsKnotModel_eq_brokenLineEval`,
  `brokenLineEval_eq_marsKnotModel`, `IsTwoRegimeSample.integral_cumAbsDevCenter_eq_marsKnotModel`,
  `IsTwoRegimeSample.marsKnot_slope_change_cumAbsDevCenter`.
- **Multivariate MARS model, dictionary, stepwise RSS, and GCV**:
  `Papers.arxiv_1605_08667.IsAdditiveNoiseRegression`,
  `IsAdditiveNoiseRegression.integral_sum_sq_sub_eq`, `isAdditiveNoiseRegression_gaussianPi`,
  `MarsHingeFactor`, `MarsHingeFactor.eval`, `marsBasisSet`, `mem_marsBasisSet_iff`,
  `card_marsBasisSet_le`, `card_marsBasisSet_eq_iff`, `MarsTerm`, `evalMarsTerm`, `marsModelEval`,
  `marsModelEval_fin_two_eq_marsKnotModel`, `marsDesignSubspace`, `marsStepwiseMinRSS`,
  `marsStepwiseMinRSS_empty_eq`, `marsStepwiseMinRSS_anti`, `marsStepwiseMinRSS_le_erase`,
  `marsGCV`, `rss_le_marsGCV`, `rss_lt_marsGCV`, `marsGCV_mono_effParams`.
- **Single-knot change-point RSS and knot identifiability**:
  `Papers.arxiv_1605_08667.marsKnotDesignSubspace`, `marsKnotMinRSS`,
  `exists_coeff_marsKnotMinRSS`, `marsKnotMinRSS_eq_ciInf`, `marsKnotMinRSS_self_eq_zero`,
  `add_sq_div_six_le_marsKnotMinRSS_of_ne`, `marsKnotMinRSS_pos_of_ne`,
  `marsKnotMinRSS_eq_zero_iff`,
  `IsTwoRegimeSample.marsKnotMinRSS_integral_cumAbsDevCenter_eq_zero_iff`.

## Source correspondence

From `kucharczyk_wylomanska_zimroz.tex` (`arXiv:1605.08667v1`):
- Section 2.1, `\label{eq:basicMarsModel}` (lines 248–260): `marsKnotModel`, `marsKnotModel_of_le`,
  `marsKnotModel_of_ge`, `marsKnotModel_eq_ite`, `exists_affine_marsKnotModel_iff`,
  `IsContinuousAtKnot`, `brokenLineEval`, `continuous_brokenLineEval_iff`, `marsKnotParamEquiv`,
  `marsKnotModel_eq_brokenLineEval`, `brokenLineEval_eq_marsKnotModel`,
  `IsTwoRegimeSample.integral_cumAbsDevCenter_eq_marsKnotModel`,
  `IsTwoRegimeSample.marsKnot_slope_change_cumAbsDevCenter`, `marsKnotDesignSubspace`,
  `marsKnotMinRSS`, `add_sq_div_six_le_marsKnotMinRSS_of_ne`, `marsKnotMinRSS_pos_of_ne`,
  `marsKnotMinRSS_eq_zero_iff`.
- Section 2.1.1, `\label{sec:MARS}`, `\label{eq:trueRel}` (lines 286–291):
  `IsAdditiveNoiseRegression`, `IsAdditiveNoiseRegression.integral_sum_sq_sub_eq`,
  `IsAdditiveNoiseRegression.variance_sum_mul`, `isAdditiveNoiseRegression_gaussianPi`.
- Section 2.1.1, `\label{eq:hockeyStick}` (lines 291–311): `hockeyStickRight`, `hockeyStickLeft`,
  `hockeyStickRight_eq_ite`, `hockeyStickLeft_eq_ite`, `hockeyStickRight_sub_hockeyStickLeft`,
  `hockeyStickRight_add_hockeyStickLeft`, `hockeyStickRight_mul_hockeyStickLeft`,
  `lipschitzWith_hockeyStickRight`, `lipschitzWith_hockeyStickLeft`, `convexOn_hockeyStickRight`,
  `convexOn_hockeyStickLeft`.
- Section 2.1.1, `\label{eq:setBasisFunctions}` and `\label{eq:MARSModel}` (lines 312–320):
  `MarsHingeFactor`, `MarsHingeFactor.eval`, `marsBasisSet`, `mem_marsBasisSet_iff`,
  `card_marsBasisSet_le`, `card_marsBasisSet_eq_iff`, `MarsTerm`, `evalMarsTerm`, `marsModelEval`,
  `marsModelEval_fin_two_eq_marsKnotModel`, `marsDesignSubspace`, `marsStepwiseMinRSS`,
  `marsStepwiseMinRSS_empty_eq`, `marsStepwiseMinRSS_anti`, `marsStepwiseMinRSS_le_erase`.
- Section 2.1.1, `\label{eq:MARSGCV}` (lines 320–325): `marsGCV`, `marsGCV_nonneg`,
  `marsGCV_zero_effParams`, `rss_le_marsGCV`, `rss_lt_marsGCV`, `marsGCV_mono_effParams`,
  `marsGCV_smul`.

## Formalization notes

In Section 2.1 of `arXiv:1605.08667v1` (lines 252–259), the displayed piecewise expansion of
$V_j = \beta_0 + \beta_1 \max(0, j - l) + \beta_2 \max(0, l - j)$ transposes the two regime
branches and omits knot continuity between $(a_1, b_1)$ and $(a_2, b_2)$: for $j \le l$ the spline
is $(\beta_0 + \beta_2 l) - \beta_2 j$ rather than $\beta_0 - \beta_1 l + \beta_1 j$, for $j > l$
it is $(\beta_0 - \beta_1 l) + \beta_1 j$ rather than $\beta_0 + \beta_2 l - \beta_2 j$
(`marsKnotModel_of_le`, `marsKnotModel_of_ge`, `marsKnotModel_ne_transposed_of_lt`), and
$(a_1, b_1), (a_2, b_2)$ arise from $(\beta_0, \beta_1, \beta_2)$ iff $a_1 + b_1 l = a_2 + b_2 l$
(`IsContinuousAtKnot`, `marsKnotParamEquiv`, `brokenLineEval_eq_marsKnotModel`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1605_08667

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Reflected hockey-stick spline basis pair -/

section HockeyStickBasis

/-- Right-sided univariate MARS hockey-stick basis function $(x - t)_+ = \max(0, x - t)$. -/
def hockeyStickRight (t x : ℝ) : ℝ := max 0 (x - t)
lemma hockeyStickRight_def (t x : ℝ) : hockeyStickRight t x = max 0 (x - t) := rfl
/-- Left-sided reflected MARS hockey-stick basis function $(t - x)_+ = \max(0, t - x)$. -/
def hockeyStickLeft (t x : ℝ) : ℝ := max 0 (t - x)
lemma hockeyStickLeft_def (t x : ℝ) : hockeyStickLeft t x = max 0 (t - x) := rfl

/-- Below or at the knot (`x ≤ t`), `hockeyStickRight t x` vanishes. -/
@[grind =] theorem hockeyStickRight_of_le {t x : ℝ} (hx : x ≤ t) : hockeyStickRight t x = 0 :=
  max_eq_left (sub_nonpos.mpr hx)
/-- Above or at the knot (`t ≤ x`), `hockeyStickRight t x` equals `x - t`. -/
@[grind =] theorem hockeyStickRight_of_ge {t x : ℝ} (hx : t ≤ x) : hockeyStickRight t x = x - t :=
  max_eq_right (sub_nonneg.mpr hx)
@[simp, grind =] lemma hockeyStickRight_self (t : ℝ) : hockeyStickRight t t = 0 := by
  simp [hockeyStickRight_def]
/-- Below or at the knot (`x ≤ t`), `hockeyStickLeft t x` equals `t - x`. -/
@[grind =] theorem hockeyStickLeft_of_le {t x : ℝ} (hx : x ≤ t) : hockeyStickLeft t x = t - x :=
  max_eq_right (sub_nonneg.mpr hx)
/-- Above or at the knot (`t ≤ x`), `hockeyStickLeft t x` vanishes. -/
@[grind =] theorem hockeyStickLeft_of_ge {t x : ℝ} (hx : t ≤ x) : hockeyStickLeft t x = 0 :=
  max_eq_left (sub_nonpos.mpr hx)
@[simp, grind =] lemma hockeyStickLeft_self (t : ℝ) : hockeyStickLeft t t = 0 := by
  simp [hockeyStickLeft_def]

/-- Nonnegativity of `hockeyStickRight`. -/
theorem hockeyStickRight_nonneg (t x : ℝ) : 0 ≤ hockeyStickRight t x := le_max_left 0 (x - t)
/-- Nonnegativity of `hockeyStickLeft`. -/
theorem hockeyStickLeft_nonneg (t x : ℝ) : 0 ≤ hockeyStickLeft t x := le_max_left 0 (t - x)
/-- Piecewise representation $(x - t)_+ = x - t$ for $t < x$ and $0$ otherwise. -/
theorem hockeyStickRight_eq_ite (t x : ℝ) :
    hockeyStickRight t x = if t < x then x - t else 0 := by
  split_ifs with h; exacts [hockeyStickRight_of_ge h.le, hockeyStickRight_of_le (not_lt.mp h)]
/-- Piecewise representation $(t - x)_+ = t - x$ for $x < t$ and $0$ otherwise. -/
theorem hockeyStickLeft_eq_ite (t x : ℝ) :
    hockeyStickLeft t x = if x < t then t - x else 0 := by
  split_ifs with h; exacts [hockeyStickLeft_of_le h.le, hockeyStickLeft_of_ge (not_lt.mp h)]

/-- Linear difference identity $(x - t)_+ - (t - x)_+ = x - t$. -/
@[simp, grind =] theorem hockeyStickRight_sub_hockeyStickLeft (t x : ℝ) :
    hockeyStickRight t x - hockeyStickLeft t x = x - t := by
  rcases le_total x t with hx | hx
  · rw [hockeyStickRight_of_le hx, hockeyStickLeft_of_le hx]; ring
  · rw [hockeyStickRight_of_ge hx, hockeyStickLeft_of_ge hx]; ring
/-- Absolute-deviation sum identity $(x - t)_+ + (t - x)_+ = |x - t|$. -/
@[simp, grind =] theorem hockeyStickRight_add_hockeyStickLeft (t x : ℝ) :
    hockeyStickRight t x + hockeyStickLeft t x = |x - t| := by
  rcases le_total x t with hx | hx
  · rw [hockeyStickRight_of_le hx, hockeyStickLeft_of_le hx, zero_add,
      abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
  · rw [hockeyStickRight_of_ge hx, hockeyStickLeft_of_ge hx, add_zero,
      abs_of_nonneg (sub_nonneg.mpr hx)]
/-- Disjoint-support orthogonality $(x - t)_+ (t - x)_+ = 0$. -/
@[simp, grind =] theorem hockeyStickRight_mul_hockeyStickLeft (t x : ℝ) :
    hockeyStickRight t x * hockeyStickLeft t x = 0 := by
  rcases le_total x t with hx | hx
  · rw [hockeyStickRight_of_le hx, zero_mul]
  · rw [hockeyStickLeft_of_ge hx, mul_zero]

/-- `hockeyStickRight t` is $1$-Lipschitz on `ℝ`. -/
theorem lipschitzWith_hockeyStickRight (t : ℝ) : LipschitzWith 1 (hockeyStickRight t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, hockeyStickRight_def]
  refine (abs_max_sub_max_le_max 0 (x - t) 0 (y - t)).trans ?_
  rw [sub_self, abs_zero, sub_sub_sub_cancel_right]; exact max_le (abs_nonneg _) le_rfl
/-- `hockeyStickLeft t` is $1$-Lipschitz on `ℝ`. -/
theorem lipschitzWith_hockeyStickLeft (t : ℝ) : LipschitzWith 1 (hockeyStickLeft t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, hockeyStickLeft_def]
  refine (abs_max_sub_max_le_max 0 (t - x) 0 (t - y)).trans ?_
  rw [sub_self, abs_zero, show t - x - (t - y) = -(x - y) by ring, abs_neg]
  exact max_le (abs_nonneg _) le_rfl

/-- Continuity of `hockeyStickRight t`. -/
@[fun_prop] theorem continuous_hockeyStickRight (t : ℝ) : Continuous (hockeyStickRight t) :=
  (lipschitzWith_hockeyStickRight t).continuous
/-- Continuity of `hockeyStickLeft t`. -/
@[fun_prop] theorem continuous_hockeyStickLeft (t : ℝ) : Continuous (hockeyStickLeft t) :=
  (lipschitzWith_hockeyStickLeft t).continuous
/-- Borel measurability of `hockeyStickRight t`. -/
@[fun_prop] theorem measurable_hockeyStickRight (t : ℝ) : Measurable (hockeyStickRight t) :=
  (continuous_hockeyStickRight t).measurable
/-- Borel measurability of `hockeyStickLeft t`. -/
@[fun_prop] theorem measurable_hockeyStickLeft (t : ℝ) : Measurable (hockeyStickLeft t) :=
  (continuous_hockeyStickLeft t).measurable

/-- Global convexity of `hockeyStickRight t` on `ℝ`. -/
theorem convexOn_hockeyStickRight (t : ℝ) : ConvexOn ℝ Set.univ (hockeyStickRight t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [hockeyStickRight_def, smul_eq_mul]
  have hcomb : a * x + b * y - t = a * (x - t) + b * (y - t) := by
    calc a * x + b * y - t = a * x + b * y - (a + b) * t := by rw [hab, one_mul]
      _ = a * (x - t) + b * (y - t) := by ring
  rw [hcomb]
  refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

/-- Global convexity of `hockeyStickLeft t` on `ℝ`. -/
theorem convexOn_hockeyStickLeft (t : ℝ) : ConvexOn ℝ Set.univ (hockeyStickLeft t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [hockeyStickLeft_def, smul_eq_mul]
  have hcomb : t - (a * x + b * y) = a * (t - x) + b * (t - y) := by
    calc t - (a * x + b * y) = (a + b) * t - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (t - x) + b * (t - y) := by ring
  rw [hcomb]
  refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

end HockeyStickBasis

/-! ### Single-knot linear spline and continuous broken-line equivalence -/

section SingleKnotSpline

/-- Single-knot MARS spline $f(x) = \beta_0 + \beta_1 \max(0, x - l) + \beta_2 \max(0, l - x)$. -/
def marsKnotModel (β₀ β₁ β₂ l x : ℝ) : ℝ :=
  β₀ + β₁ * hockeyStickRight l x + β₂ * hockeyStickLeft l x
lemma marsKnotModel_def (β₀ β₁ β₂ l x : ℝ) :
    marsKnotModel β₀ β₁ β₂ l x = β₀ + β₁ * hockeyStickRight l x + β₂ * hockeyStickLeft l x := rfl
@[simp, grind =] theorem marsKnotModel_self (β₀ β₁ β₂ l : ℝ) : marsKnotModel β₀ β₁ β₂ l l = β₀ := by
  simp [marsKnotModel_def]
/-- Pre-knot affine form: for `x ≤ l`, `marsKnotModel β₀ β₁ β₂ l x = (β₀ + β₂ * l) + (-β₂) * x`. -/
theorem marsKnotModel_of_le (β₀ β₁ β₂ : ℝ) {l x : ℝ} (hx : x ≤ l) :
    marsKnotModel β₀ β₁ β₂ l x = (β₀ + β₂ * l) + (-β₂) * x := by
  rw [marsKnotModel_def, hockeyStickRight_of_le hx, hockeyStickLeft_of_le hx]; ring
/-- Post-knot affine form: for `l ≤ x`, `marsKnotModel β₀ β₁ β₂ l x = (β₀ - β₁ * l) + β₁ * x`. -/
theorem marsKnotModel_of_ge (β₀ β₁ β₂ : ℝ) {l x : ℝ} (hx : l ≤ x) :
    marsKnotModel β₀ β₁ β₂ l x = (β₀ - β₁ * l) + β₁ * x := by
  rw [marsKnotModel_def, hockeyStickRight_of_ge hx, hockeyStickLeft_of_ge hx]; ring
/-- Repaired piecewise-affine expansion of `marsKnotModel` across `x ≤ l` and `l < x`. -/
theorem marsKnotModel_eq_ite (β₀ β₁ β₂ l x : ℝ) :
    marsKnotModel β₀ β₁ β₂ l x =
      if x ≤ l then (β₀ + β₂ * l) + (-β₂) * x else (β₀ - β₁ * l) + β₁ * x := by
  split_ifs with hx
  exacts [marsKnotModel_of_le β₀ β₁ β₂ hx, marsKnotModel_of_ge β₀ β₁ β₂ (not_le.mp hx).le]

/-- Whenever `x < l` and `β₁ + β₂ ≠ 0`, `marsKnotModel β₀ β₁ β₂ l x` strictly differs from the
transposed post-knot affine formula `(β₀ - β₁ * l) + β₁ * x`. -/
theorem marsKnotModel_ne_transposed_of_lt {β₀ β₁ β₂ l x : ℝ} (hx : x < l) (hβ : β₁ + β₂ ≠ 0) :
    marsKnotModel β₀ β₁ β₂ l x ≠ (β₀ - β₁ * l) + β₁ * x := by
  rw [marsKnotModel_of_le β₀ β₁ β₂ hx.le]
  exact fun heq ↦ mul_ne_zero hβ (sub_ne_zero.mpr hx.ne') (by linarith)

/-- Continuity of `marsKnotModel β₀ β₁ β₂ l`. -/
@[fun_prop] theorem continuous_marsKnotModel (β₀ β₁ β₂ l : ℝ) :
    Continuous (marsKnotModel β₀ β₁ β₂ l) := by rw [funext (marsKnotModel_def β₀ β₁ β₂ l)]; fun_prop
/-- Borel measurability of `marsKnotModel β₀ β₁ β₂ l`. -/
@[fun_prop] theorem measurable_marsKnotModel (β₀ β₁ β₂ l : ℝ) :
    Measurable (marsKnotModel β₀ β₁ β₂ l) := (continuous_marsKnotModel β₀ β₁ β₂ l).measurable

/-- `marsKnotModel β₀ β₁ β₂ l` is globally affine on `ℝ` if and only if `β₁ + β₂ = 0`. -/
theorem exists_affine_marsKnotModel_iff (β₀ β₁ β₂ l : ℝ) :
    (∃ a b : ℝ, ∀ x : ℝ, marsKnotModel β₀ β₁ β₂ l x = a + b * x) ↔ β₁ + β₂ = 0 := by
  refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, fun hsum ↦ ⟨β₀ - β₁ * l, β₁, fun x ↦ ?_⟩⟩
  · have hleft := hab (l - 1); have hmid := hab l; have hright := hab (l + 1)
    rw [marsKnotModel_of_le β₀ β₁ β₂ (by linarith : l - 1 ≤ l)] at hleft
    rw [marsKnotModel_self] at hmid
    rw [marsKnotModel_of_ge β₀ β₁ β₂ (by linarith : l ≤ l + 1)] at hright; linarith
  · have hβ₂ : β₂ = -β₁ := eq_neg_of_add_eq_zero_right hsum
    calc marsKnotModel β₀ β₁ β₂ l x
        = β₀ + β₁ * (hockeyStickRight l x - hockeyStickLeft l x) := by
            rw [marsKnotModel_def, hβ₂]; ring
      _ = β₀ - β₁ * l + β₁ * x := by rw [hockeyStickRight_sub_hockeyStickLeft]; ring

/-- Knot continuity condition $a_1 + b_1 l = a_2 + b_2 l$ between two affine segments. -/
def IsContinuousAtKnot (l a₁ b₁ a₂ b₂ : ℝ) : Prop := a₁ + b₁ * l = a₂ + b₂ * l
lemma isContinuousAtKnot_def (l a₁ b₁ a₂ b₂ : ℝ) :
    IsContinuousAtKnot l a₁ b₁ a₂ b₂ ↔ a₁ + b₁ * l = a₂ + b₂ * l := Iff.rfl
@[simp, grind =] theorem isContinuousAtKnot_iff {l a₁ b₁ a₂ b₂ : ℝ} :
    IsContinuousAtKnot l a₁ b₁ a₂ b₂ ↔ a₁ + b₁ * l = a₂ + b₂ * l := Iff.rfl

/-- Two-regime broken line equal to `a₁ + b₁ * x` (`x ≤ l`) and `a₂ + b₂ * x` (`l < x`). -/
def brokenLineEval (l a₁ b₁ a₂ b₂ x : ℝ) : ℝ := if x ≤ l then a₁ + b₁ * x else a₂ + b₂ * x
lemma brokenLineEval_def (l a₁ b₁ a₂ b₂ x : ℝ) :
    brokenLineEval l a₁ b₁ a₂ b₂ x = if x ≤ l then a₁ + b₁ * x else a₂ + b₂ * x := rfl
/-- Evaluation of `brokenLineEval` on the left segment `x ≤ l`. -/
@[grind =] theorem brokenLineEval_of_le (a₁ b₁ a₂ b₂ : ℝ) {l x : ℝ} (hx : x ≤ l) :
    brokenLineEval l a₁ b₁ a₂ b₂ x = a₁ + b₁ * x := ite_eq_left hx
/-- Evaluation of `brokenLineEval` on the strict right segment `l < x`. -/
@[grind =] theorem brokenLineEval_of_gt (a₁ b₁ a₂ b₂ : ℝ) {l x : ℝ} (hx : l < x) :
    brokenLineEval l a₁ b₁ a₂ b₂ x = a₂ + b₂ * x := ite_eq_right (not_le.mpr hx)
/-- Every `marsKnotModel` coincides pointwise with `brokenLineEval` under the repaired pre- and
post-knot affine coefficients `((β₀ + β₂ * l, -β₂), (β₀ - β₁ * l, β₁))`. -/
theorem marsKnotModel_eq_brokenLineEval (β₀ β₁ β₂ l x : ℝ) :
    marsKnotModel β₀ β₁ β₂ l x =
      brokenLineEval l (β₀ + β₂ * l) (-β₂) (β₀ - β₁ * l) β₁ x := marsKnotModel_eq_ite β₀ β₁ β₂ l x
/-- Every broken line satisfying `IsContinuousAtKnot l a₁ b₁ a₂ b₂` coincides pointwise with
`marsKnotModel (a₁ + b₁ * l) b₂ (-b₁) l`. -/
theorem brokenLineEval_eq_marsKnotModel {l a₁ b₁ a₂ b₂ : ℝ}
    (h : IsContinuousAtKnot l a₁ b₁ a₂ b₂) (x : ℝ) :
    brokenLineEval l a₁ b₁ a₂ b₂ x = marsKnotModel (a₁ + b₁ * l) b₂ (-b₁) l x := by
  rw [isContinuousAtKnot_iff] at h
  rw [marsKnotModel_eq_brokenLineEval]; simp only [brokenLineEval_def]; split_ifs <;> linarith

/-- `brokenLineEval l a₁ b₁ a₂ b₂` is continuous on `ℝ` iff `IsContinuousAtKnot l a₁ b₁ a₂ b₂`. -/
theorem continuous_brokenLineEval_iff (l a₁ b₁ a₂ b₂ : ℝ) :
    Continuous (brokenLineEval l a₁ b₁ a₂ b₂) ↔ IsContinuousAtKnot l a₁ b₁ a₂ b₂ := by
  refine ⟨fun hc ↦ ?_, fun h ↦ ?_⟩
  · rw [isContinuousAtKnot_iff]
    let u : ℕ → ℝ := fun k ↦ l + 1 / ((k : ℝ) + 1)
    have hu_gt : ∀ k : ℕ, l < u k := fun k ↦ by
      dsimp only [u]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds l) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := l)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim₁ : Filter.Tendsto (brokenLineEval l a₁ b₁ a₂ b₂ ∘ u) Filter.atTop
        (nhds (a₁ + b₁ * l)) := by
      rw [← brokenLineEval_of_le a₁ b₁ a₂ b₂ (le_rfl : l ≤ l)]
      exact hc.continuousAt.tendsto.comp hu_lim
    have hlim₂ : Filter.Tendsto (brokenLineEval l a₁ b₁ a₂ b₂ ∘ u) Filter.atTop
        (nhds (a₂ + b₂ * l)) := by
      rw [show brokenLineEval l a₁ b₁ a₂ b₂ ∘ u = fun k ↦ a₂ + b₂ * u k from
        funext fun k ↦ brokenLineEval_of_gt a₁ b₁ a₂ b₂ (hu_gt k)]
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul hu_lim)
    exact tendsto_nhds_unique hlim₁ hlim₂
  · rw [funext (brokenLineEval_eq_marsKnotModel h)]
    exact continuous_marsKnotModel (a₁ + b₁ * l) b₂ (-b₁) l

/-- Bijection between MARS single-knot parameters `(β₀, β₁, β₂)` and pairs of pre/post-knot affine
segment parameters `((a₁, b₁), (a₂, b₂))` continuous at knot `l`. -/
def marsKnotParamEquiv (l : ℝ) :
    (ℝ × ℝ × ℝ) ≃ { p : (ℝ × ℝ) × (ℝ × ℝ) // IsContinuousAtKnot l p.1.1 p.1.2 p.2.1 p.2.2 } where
  toFun β := ⟨((β.1 + β.2.2 * l, -β.2.2), (β.1 - β.2.1 * l, β.2.1)), by
    rw [isContinuousAtKnot_iff]; ring⟩
  invFun q := (q.1.1.1 + q.1.1.2 * l, q.1.2.2, -q.1.1.2)
  left_inv β := by rcases β with ⟨β₀, β₁, β₂⟩; ext <;> dsimp <;> ring
  right_inv q := by
    rcases q with ⟨⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩, hq⟩; rw [isContinuousAtKnot_iff] at hq
    ext <;> dsimp <;> linarith
@[simp, grind =] lemma marsKnotParamEquiv_apply (l : ℝ) (β : ℝ × ℝ × ℝ) :
    (marsKnotParamEquiv l β : (ℝ × ℝ) × (ℝ × ℝ)) =
      ((β.1 + β.2.2 * l, -β.2.2), (β.1 - β.2.1 * l, β.2.1)) := rfl
@[simp, grind =] lemma marsKnotParamEquiv_symm_apply (l : ℝ)
    (q : { p : (ℝ × ℝ) × (ℝ × ℝ) // IsContinuousAtKnot l p.1.1 p.1.2 p.2.1 p.2.2 }) :
    (marsKnotParamEquiv l).symm q = (q.1.1.1 + q.1.1.2 * l, q.1.2.2, -q.1.1.2) := rfl

/-- Bridge to `RegimeModel`: for any two-regime sample with integrable first moments,
`𝔼[cumAbsDevCenter m (X · ω) j]` (`j ≤ n`) is an exact `marsKnotModel` spline at knot `l`. -/
theorem IsTwoRegimeSample.integral_cumAbsDevCenter_eq_marsKnotModel {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μY]
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (id : ℝ → ℝ) μT)
    (hY : Integrable (id : ℝ → ℝ) μY) (m : ℝ) {j : ℕ} (hjn : j ≤ n) :
    ∫ ω, cumAbsDevCenter m (X · ω) j ∂P =
      marsKnotModel ((l : ℝ) * ∫ u, |u - m| ∂μT) (∫ u, |u - m| ∂μY)
        (-(∫ u, |u - m| ∂μT)) (l : ℝ) (j : ℝ) := by
  rw [h.integral_cumAbsDevCenter_eq_hockeyStick hT hY m hjn, marsKnotModel_def,
    hockeyStickRight_def, hockeyStickLeft_def]; ring

/-- Discrete second difference of `𝔼[cumAbsDevCenter m (X · ω) ·]` across `1 ≤ l < n`, equal to the
MARS slope jump `β₁ + β₂ = ∫ |u - m| dμY - ∫ |u - m| dμT`. -/
theorem IsTwoRegimeSample.marsKnot_slope_change_cumAbsDevCenter {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μY]
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (id : ℝ → ℝ) μT)
    (hY : Integrable (id : ℝ → ℝ) μY) (m : ℝ) (hl : 1 ≤ l) (hln : l < n) :
    ((∫ ω, cumAbsDevCenter m (X · ω) (l + 1) ∂P) - ∫ ω, cumAbsDevCenter m (X · ω) l ∂P) -
      ((∫ ω, cumAbsDevCenter m (X · ω) l ∂P) - ∫ ω, cumAbsDevCenter m (X · ω) (l - 1) ∂P) =
      (∫ u, |u - m| ∂μY) - ∫ u, |u - m| ∂μT := by
  rw [h.integral_cumAbsDevCenter_of_break_le hT hY m (Nat.le_succ l) hln,
    h.integral_cumAbsDevCenter_of_le_break hT m le_rfl,
    h.integral_cumAbsDevCenter_of_le_break hT m (Nat.sub_le l 1), Nat.cast_sub hl]
  push_cast; ring

end SingleKnotSpline

/-! ### Additive white-noise regression, multivariate MARS dictionary, stepwise RSS, and GCV -/

section MultivariateMars

/-- Fixed-design additive white-noise regression $Y_i(\omega) = f(X_i) + \varepsilon_i(\omega)$
whose innovations $\varepsilon_i \in L^2(P)$ have mean zero, variance $\sigma^2$, and zero
off-diagonal covariances. -/
def IsAdditiveNoiseRegression {N d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Y : Fin N → Ω → ℝ) (X : Fin N → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (ε : Fin N → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) : Prop :=
  (∀ i : Fin N, ∀ ω : Ω, Y i ω = f (X i) + ε i ω) ∧ (∀ i : Fin N, MemLp (ε i) 2 P) ∧
    (∀ i : Fin N, ∫ ω, ε i ω ∂P = 0) ∧ (∀ i : Fin N, Var[ε i; P] = σSq) ∧
    (∀ i j : Fin N, i ≠ j → cov[ε i, ε j; P] = 0)
lemma isAdditiveNoiseRegression_def {N d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Y : Fin N → Ω → ℝ) (X : Fin N → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (ε : Fin N → Ω → ℝ) (σSq : ℝ) (P : Measure Ω) :
    IsAdditiveNoiseRegression Y X f ε σSq P ↔
      (∀ i : Fin N, ∀ ω : Ω, Y i ω = f (X i) + ε i ω) ∧ (∀ i : Fin N, MemLp (ε i) 2 P) ∧
        (∀ i : Fin N, ∫ ω, ε i ω ∂P = 0) ∧ (∀ i : Fin N, Var[ε i; P] = σSq) ∧
        (∀ i j : Fin N, i ≠ j → cov[ε i, ε j; P] = 0) := Iff.rfl
@[simp, grind =] theorem isAdditiveNoiseRegression_iff {N d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin N → Ω → ℝ} {X : Fin N → Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    {ε : Fin N → Ω → ℝ} {σSq : ℝ} {P : Measure Ω} :
    IsAdditiveNoiseRegression Y X f ε σSq P ↔
      (∀ i : Fin N, ∀ ω : Ω, Y i ω = f (X i) + ε i ω) ∧ (∀ i : Fin N, MemLp (ε i) 2 P) ∧
        (∀ i : Fin N, ∫ ω, ε i ω ∂P = 0) ∧ (∀ i : Fin N, Var[ε i; P] = σSq) ∧
        (∀ i j : Fin N, i ≠ j → cov[ε i, ε j; P] = 0) := Iff.rfl

/-- Expected squared prediction error decomposition under `IsAdditiveNoiseRegression`:
`∫ ω, ∑ i, (Y i ω - g (X i)) ^ 2 ∂P = (∑ i, (f (X i) - g (X i)) ^ 2) + N * σSq`. -/
theorem IsAdditiveNoiseRegression.integral_sum_sq_sub_eq {N d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {Y : Fin N → Ω → ℝ} {X : Fin N → Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ} {ε : Fin N → Ω → ℝ} {σSq : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsAdditiveNoiseRegression Y X f ε σSq P)
    (g : (Fin d → ℝ) → ℝ) :
    (∫ ω, ∑ i : Fin N, (Y i ω - g (X i)) ^ 2 ∂P) =
      (∑ i : Fin N, (f (X i) - g (X i)) ^ 2) + (N : ℝ) * σSq := by
  rcases h with ⟨hY, hLp, hmean, hvar, _⟩
  have hterm : ∀ i : Fin N, Integrable (fun ω ↦ (Y i ω - g (X i)) ^ 2) P ∧
      (∫ ω, (Y i ω - g (X i)) ^ 2 ∂P) = (f (X i) - g (X i)) ^ 2 + σSq := fun i ↦ by
    let δ : ℝ := f (X i) - g (X i)
    have hexpand : (fun ω ↦ (Y i ω - g (X i)) ^ 2) =
        fun ω ↦ (δ ^ 2 + 2 * δ * ε i ω) + (ε i ω) ^ 2 := by
      ext ω; rw [hY i ω]; dsimp only [δ]; ring
    have hint_ε : Integrable (ε i) P := (hLp i).integrable one_le_two
    have hint_sq : Integrable (fun ω ↦ (ε i ω) ^ 2) P := (hLp i).integrable_sq
    have hint_lin : Integrable (fun ω ↦ δ ^ 2 + 2 * δ * ε i ω) P :=
      (integrable_const (δ ^ 2)).add (hint_ε.const_mul (2 * δ))
    have hsq_int : (∫ ω, (ε i ω) ^ 2 ∂P) = σSq := by
      have hv := variance_eq_sub (hLp i); rw [hvar i, hmean i] at hv
      simpa only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
        using hv.symm
    rw [hexpand]; refine ⟨hint_lin.add hint_sq, ?_⟩
    rw [integral_add hint_lin hint_sq, integral_add (integrable_const _) (hint_ε.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hmean i, mul_zero, add_zero,
      hsq_int]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hterm i).1,
    Finset.sum_congr rfl fun i _ ↦ (hterm i).2, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Variance orthogonality of linear combinations `∑ i, w i * Y i ω` under
`IsAdditiveNoiseRegression`. -/
theorem IsAdditiveNoiseRegression.variance_sum_mul {N d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : Fin N → Ω → ℝ} {X : Fin N → Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    {ε : Fin N → Ω → ℝ} {σSq : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsAdditiveNoiseRegression Y X f ε σSq P) (w : Fin N → ℝ) :
    Var[fun ω ↦ ∑ i : Fin N, w i * Y i ω; P] = σSq * ∑ i : Fin N, (w i) ^ 2 := by
  rcases h with ⟨hY, hLp, _, hvar, hcov⟩
  have hshift : (fun ω ↦ ∑ i : Fin N, w i * Y i ω) =
      fun ω ↦ (∑ i : Fin N, w i * ε i ω) + ∑ i : Fin N, w i * f (X i) := by
    ext ω; simp only [hY, mul_add, Finset.sum_add_distrib, add_comm]
  have haesm : AEStronglyMeasurable (fun ω ↦ ∑ i : Fin N, w i * ε i ω) P :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hLp i).aestronglyMeasurable.const_mul (w i)
  rw [hshift, variance_add_const haesm]
  rw [show (fun ω ↦ ∑ i : Fin N, w i * ε i ω) = ∑ i : Fin N, fun ω ↦ w i * ε i ω by
    ext ω; simp [Finset.sum_apply], variance_sum' fun i _ ↦ (hLp i).const_mul (w i)]
  have hrow : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      (∑ j : Fin N, cov[fun ω ↦ w i * ε i ω, fun ω ↦ w j * ε j ω; P]) = (w i) ^ 2 * σSq := by
    intro i _; rw [Finset.sum_eq_single i]
    · rw [covariance_self ((hLp i).const_mul (w i)).aemeasurable, variance_const_mul, hvar i]
    · intro j _ hji
      rw [covariance_const_mul_left, covariance_const_mul_right, hcov i j hji.symm, mul_zero,
        mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, mul_comm]

/-- Canonical Gaussian white-noise instantiation of `IsAdditiveNoiseRegression` on `Fin N → ℝ`
equipped with `Measure.pi (fun _ ↦ gaussianReal 0 v)`. -/
theorem isAdditiveNoiseRegression_gaussianPi {N d : ℕ} (X : Fin N → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (v : ℝ≥0) :
    IsAdditiveNoiseRegression
      (fun i (ω : Fin N → ℝ) ↦ f (X i) + ω i) X f (fun i (ω : Fin N → ℝ) ↦ ω i) (v : ℝ)
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v) := by
  let P := Measure.pi fun _ : Fin N ↦ gaussianReal 0 v
  have hLaw : ∀ i : Fin N, HasLaw (fun ω : Fin N → ℝ ↦ ω i) (gaussianReal 0 v) P := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 v) i).hasLaw
  have hIndep : iIndepFun (fun i (ω : Fin N → ℝ) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hLp_id : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hLp : ∀ i : Fin N, MemLp (fun ω : Fin N → ℝ ↦ ω i) 2 P := fun i ↦
    hLp_id.comp_measurePreserving (MeasureTheory.measurePreserving_eval _ i)
  refine ⟨fun _ _ ↦ rfl, hLp, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa [integral_id_gaussianReal] using
      (hLaw i).integral_comp (f := (id : ℝ → ℝ)) aestronglyMeasurable_id
  · rw [← variance_id_map (hLaw i).aemeasurable, (hLaw i).map_eq, variance_id_gaussianReal]
  · exact (hIndep.indepFun hij).covariance_eq_zero (hLp i) (hLp j)

/-- Elementary univariate MARS hinge factor $(x_{\mathrm{coord}} - t)_+$ (`isRight = true`) or
$(t - x_{\mathrm{coord}})_+$ (`isRight = false`) in ambient input dimension `d`. -/
@[ext] structure MarsHingeFactor (d : ℕ) where
  /-- Input variable coordinate index $j \in \{0, \ldots, d - 1\}$. -/
  coord : Fin d
  /-- Knot location $t \in \mathbb{R}$. -/
  knot : ℝ
  /-- Orientation flag: `true` for $(x_j - t)_+$, `false` for $(t - x_j)_+$. -/
  isRight : Bool

noncomputable instance instDecidableEqMarsHingeFactor {d : ℕ} :
    DecidableEq (MarsHingeFactor d) :=
  Classical.typeDecidableEq _

/-- Pointwise evaluation of a `MarsHingeFactor` on an input vector `x : Fin d → ℝ`. -/
def MarsHingeFactor.eval {d : ℕ} (h : MarsHingeFactor d) (x : Fin d → ℝ) : ℝ :=
  if h.isRight then hockeyStickRight h.knot (x h.coord) else hockeyStickLeft h.knot (x h.coord)
lemma MarsHingeFactor.eval_def {d : ℕ} (h : MarsHingeFactor d) (x : Fin d → ℝ) :
    h.eval x = if h.isRight then hockeyStickRight h.knot (x h.coord)
      else hockeyStickLeft h.knot (x h.coord) := rfl
@[simp, grind =] lemma MarsHingeFactor.eval_mk_true {d : ℕ} (j : Fin d) (t : ℝ) (x : Fin d → ℝ) :
    (MarsHingeFactor.mk j t true).eval x = hockeyStickRight t (x j) := rfl
@[simp, grind =] lemma MarsHingeFactor.eval_mk_false {d : ℕ} (j : Fin d) (t : ℝ) (x : Fin d → ℝ) :
    (MarsHingeFactor.mk j t false).eval x = hockeyStickLeft t (x j) := rfl
/-- Nonnegativity of `MarsHingeFactor.eval`. -/
theorem MarsHingeFactor.eval_nonneg {d : ℕ} (h : MarsHingeFactor d) (x : Fin d → ℝ) :
    0 ≤ h.eval x := by
  rw [MarsHingeFactor.eval_def]; split_ifs
  exacts [hockeyStickRight_nonneg h.knot (x h.coord), hockeyStickLeft_nonneg h.knot (x h.coord)]
/-- Continuity of `MarsHingeFactor.eval h` on `Fin d → ℝ`. -/
@[fun_prop] theorem MarsHingeFactor.continuous_eval {d : ℕ} (h : MarsHingeFactor d) :
    Continuous h.eval := by rw [funext h.eval_def]; split_ifs <;> fun_prop
/-- Borel measurability of `MarsHingeFactor.eval h` on `Fin d → ℝ`. -/
@[fun_prop] theorem MarsHingeFactor.measurable_eval {d : ℕ} (h : MarsHingeFactor d) :
    Measurable h.eval := h.continuous_eval.measurable

/-- Finite reflected MARS dictionary generated by all observed design coordinates of
`X : Fin N → Fin d → ℝ`. -/
def marsBasisSet {N d : ℕ} (X : Fin N → Fin d → ℝ) : Finset (MarsHingeFactor d) :=
  @Finset.image (Fin N × Fin d × Bool) (MarsHingeFactor d) (Classical.typeDecidableEq _)
    (fun p ↦ ⟨p.2.1, X p.1 p.2.1, p.2.2⟩) Finset.univ
lemma marsBasisSet_def {N d : ℕ} (X : Fin N → Fin d → ℝ) :
    marsBasisSet X =
      @Finset.image (Fin N × Fin d × Bool) (MarsHingeFactor d) (Classical.typeDecidableEq _)
        (fun p ↦ ⟨p.2.1, X p.1 p.2.1, p.2.2⟩) Finset.univ := rfl
/-- Membership characterization for `marsBasisSet X`. -/
@[simp, grind =] theorem mem_marsBasisSet_iff {N d : ℕ} {X : Fin N → Fin d → ℝ}
    {h : MarsHingeFactor d} : h ∈ marsBasisSet X ↔ ∃ i : Fin N, h.knot = X i h.coord := by
  classical
  change h ∈ Finset.univ.image (fun p : Fin N × Fin d × Bool ↦
    (⟨p.2.1, X p.1 p.2.1, p.2.2⟩ : MarsHingeFactor d)) ↔ _
  rw [Finset.mem_image]
  refine ⟨fun ⟨⟨i, _, _⟩, _, heq⟩ ↦ ⟨i, by cases heq; rfl⟩,
    fun ⟨i, hi⟩ ↦ ⟨(i, h.coord, h.isRight), Finset.mem_univ _, by ext <;> simp [hi]⟩⟩
/-- Upper bound `|marsBasisSet X| ≤ 2 * N * d` on the reflected MARS dictionary size. -/
theorem card_marsBasisSet_le {N d : ℕ} (X : Fin N → Fin d → ℝ) :
    (marsBasisSet X).card ≤ 2 * N * d := by
  classical
  change (Finset.univ.image (fun p : Fin N × Fin d × Bool ↦
    (⟨p.2.1, X p.1 p.2.1, p.2.2⟩ : MarsHingeFactor d))).card ≤ 2 * N * d
  refine Finset.card_image_le.trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
/-- Exact dictionary cardinality `(marsBasisSet X).card = 2 * N * d` holds iff each explanatory
column `i ↦ X i j` is injective across `i : Fin N`. -/
theorem card_marsBasisSet_eq_iff {N d : ℕ} (X : Fin N → Fin d → ℝ) :
    (marsBasisSet X).card = 2 * N * d ↔
      ∀ j : Fin d, Function.Injective (fun i : Fin N ↦ X i j) := by
  classical
  let φ : Fin N × Fin d × Bool → MarsHingeFactor d := fun p ↦ ⟨p.2.1, X p.1 p.2.1, p.2.2⟩
  have huniv : (Finset.univ : Finset (Fin N × Fin d × Bool)).card = 2 * N * d := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  change (Finset.univ.image φ).card = 2 * N * d ↔ _; rw [← huniv, Finset.card_image_iff]
  refine ⟨fun hinj j i₁ i₂ hx ↦ ?_, fun hinj p₁ _ p₂ _ hp ↦ ?_⟩
  · have heq : φ (i₁, j, true) = φ (i₂, j, true) := by simp [φ, hx]
    exact congrArg Prod.fst (hinj (Finset.mem_univ _) (Finset.mem_univ _) heq)
  · rcases p₁ with ⟨i₁, j₁, b₁⟩; rcases p₂ with ⟨i₂, j₂, b₂⟩
    have hj : j₁ = j₂ := congrArg MarsHingeFactor.coord hp; subst hj
    have hb : b₁ = b₂ := congrArg MarsHingeFactor.isRight hp; subst hb
    exact congrArg (fun i ↦ (i, j₁, b₁)) (hinj j₁ (congrArg MarsHingeFactor.knot hp))

/-- Multivariate MARS interaction term (`[]` represents the constant basis function $h_0 = 1$). -/
abbrev MarsTerm (d : ℕ) : Type := List (MarsHingeFactor d)
/-- Multiplicative evaluation $h_m(x) = \prod_{g \in t} g(x)$ of a MARS interaction term `t`. -/
def evalMarsTerm {d : ℕ} (t : MarsTerm d) (x : Fin d → ℝ) : ℝ := (t.map fun h ↦ h.eval x).prod
lemma evalMarsTerm_def {d : ℕ} (t : MarsTerm d) (x : Fin d → ℝ) :
    evalMarsTerm t x = (t.map fun h ↦ h.eval x).prod := rfl
@[simp, grind =] lemma evalMarsTerm_nil {d : ℕ} (x : Fin d → ℝ) :
    evalMarsTerm ([] : MarsTerm d) x = 1 := rfl
@[simp, grind =] lemma evalMarsTerm_cons {d : ℕ} (h : MarsHingeFactor d) (t : MarsTerm d)
    (x : Fin d → ℝ) : evalMarsTerm (h :: t) x = h.eval x * evalMarsTerm t x := by
  simp [evalMarsTerm_def]
/-- Evaluating a single-factor MARS term `[h]` yields `h.eval x`. -/
@[grind =] theorem evalMarsTerm_singleton {d : ℕ} (h : MarsHingeFactor d) (x : Fin d → ℝ) :
    evalMarsTerm [h] x = h.eval x := by simp
/-- Multiplicativity of `evalMarsTerm` under list concatenation (`t₁ ++ t₂`). -/
@[simp, grind =] theorem evalMarsTerm_append {d : ℕ} (t₁ t₂ : MarsTerm d) (x : Fin d → ℝ) :
    evalMarsTerm (t₁ ++ t₂) x = evalMarsTerm t₁ x * evalMarsTerm t₂ x := by simp [evalMarsTerm_def]
/-- Nonnegativity of `evalMarsTerm`. -/
theorem evalMarsTerm_nonneg {d : ℕ} (t : MarsTerm d) (x : Fin d → ℝ) : 0 ≤ evalMarsTerm t x := by
  induction t with
  | nil => exact zero_le_one
  | cons h rest ih => exact mul_nonneg (h.eval_nonneg x) ih
/-- Continuity of `evalMarsTerm t` on `Fin d → ℝ`. -/
@[fun_prop] theorem continuous_evalMarsTerm {d : ℕ} (t : MarsTerm d) :
    Continuous (evalMarsTerm t) := by
  induction t with
  | nil => simpa [funext evalMarsTerm_nil] using continuous_const
  | cons h rest ih => rw [funext (evalMarsTerm_cons h rest)]; exact h.continuous_eval.mul ih
/-- Borel measurability of `evalMarsTerm t` on `Fin d → ℝ`. -/
@[fun_prop] theorem measurable_evalMarsTerm {d : ℕ} (t : MarsTerm d) :
    Measurable (evalMarsTerm t) := (continuous_evalMarsTerm t).measurable

/-- Multivariate MARS expansion $f(x) = \beta_0 + \sum_{m < M} \beta_m h_m(x)$. -/
def marsModelEval {d M : ℕ} (β₀ : ℝ) (β : Fin M → ℝ) (terms : Fin M → MarsTerm d)
    (x : Fin d → ℝ) : ℝ := β₀ + ∑ m : Fin M, β m * evalMarsTerm (terms m) x
lemma marsModelEval_def {d M : ℕ} (β₀ : ℝ) (β : Fin M → ℝ) (terms : Fin M → MarsTerm d)
    (x : Fin d → ℝ) :
    marsModelEval β₀ β terms x = β₀ + ∑ m : Fin M, β m * evalMarsTerm (terms m) x := rfl
@[simp, grind =] lemma marsModelEval_zero {d : ℕ} (β₀ : ℝ) (β : Fin 0 → ℝ)
    (terms : Fin 0 → MarsTerm d) (x : Fin d → ℝ) : marsModelEval β₀ β terms x = β₀ := by
  simp [marsModelEval_def]
/-- Continuity of `marsModelEval β₀ β terms` on `Fin d → ℝ`. -/
@[fun_prop] theorem continuous_marsModelEval {d M : ℕ} (β₀ : ℝ) (β : Fin M → ℝ)
    (terms : Fin M → MarsTerm d) : Continuous (marsModelEval β₀ β terms) := by
  rw [funext (marsModelEval_def β₀ β terms)]; fun_prop
/-- Borel measurability of `marsModelEval β₀ β terms` on `Fin d → ℝ`. -/
@[fun_prop] theorem measurable_marsModelEval {d M : ℕ} (β₀ : ℝ) (β : Fin M → ℝ)
    (terms : Fin M → MarsTerm d) : Measurable (marsModelEval β₀ β terms) :=
  (continuous_marsModelEval β₀ β terms).measurable
/-- Univariate single-knot specialization (`d = 1`, `M = 2`) recovering `marsKnotModel`. -/
theorem marsModelEval_fin_two_eq_marsKnotModel (β₀ β₁ β₂ l : ℝ) (x : Fin 1 → ℝ) :
    marsModelEval β₀ ![β₁, β₂]
      ![[MarsHingeFactor.mk 0 l true], [MarsHingeFactor.mk 0 l false]] x =
      marsKnotModel β₀ β₁ β₂ l (x 0) := by
  rw [marsModelEval_def, Fin.sum_univ_two, marsKnotModel_def]; simp [add_assoc]

/-- Stepwise MARS linear design subspace in `EuclideanSpace ℝ (Fin N)` spanned by `h₀ ≡ 1` and
`i ↦ evalMarsTerm t (X i)` for `t ∈ ℳ`. -/
def marsDesignSubspace {N d : ℕ} (X : Fin N → Fin d → ℝ) (ℳ : Finset (MarsTerm d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.span ℝ (insert (WithLp.toLp 2 fun _ : Fin N ↦ (1 : ℝ))
    ((fun t : MarsTerm d ↦ WithLp.toLp 2 fun i : Fin N ↦ evalMarsTerm t (X i)) ''
      (ℳ : Set (MarsTerm d))))
lemma marsDesignSubspace_def {N d : ℕ} (X : Fin N → Fin d → ℝ) (ℳ : Finset (MarsTerm d)) :
    marsDesignSubspace X ℳ = Submodule.span ℝ (insert (WithLp.toLp 2 fun _ : Fin N ↦ (1 : ℝ))
      ((fun t : MarsTerm d ↦ WithLp.toLp 2 fun i : Fin N ↦ evalMarsTerm t (X i)) ''
        (ℳ : Set (MarsTerm d)))) := rfl
/-- Inclusion monotonicity of `marsDesignSubspace`: enlarging `ℳ₁ ⊆ ℳ₂` enlarges the subspace. -/
theorem marsDesignSubspace_mono {N d : ℕ} (X : Fin N → Fin d → ℝ)
    {ℳ₁ ℳ₂ : Finset (MarsTerm d)} (h : ℳ₁ ⊆ ℳ₂) :
    marsDesignSubspace X ℳ₁ ≤ marsDesignSubspace X ℳ₂ := by
  rw [marsDesignSubspace_def, marsDesignSubspace_def]
  exact Submodule.span_mono (Set.insert_subset_insert (Set.image_mono (Finset.coe_subset.mpr h)))

/-- Coordinate characterization of `marsDesignSubspace X ℳ`. -/
theorem mem_marsDesignSubspace_iff {N d : ℕ} (X : Fin N → Fin d → ℝ) (ℳ : Finset (MarsTerm d))
    (u : EuclideanSpace ℝ (Fin N)) :
    u ∈ marsDesignSubspace X ℳ ↔
      ∃ (β₀ : ℝ) (β : MarsTerm d → ℝ),
        ∀ i : Fin N, u.ofLp i = β₀ + ∑ t ∈ ℳ, β t * evalMarsTerm t (X i) := by
  classical
  let φ : (ℝ × (MarsTerm d → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun p ↦ WithLp.toLp 2 fun i : Fin N ↦ p.1 + ∑ t ∈ ℳ, p.2 t * evalMarsTerm t (X i)
      map_add' := fun p q ↦ by
        ext i; simp only [WithLp.ofLp_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_mul,
          Finset.sum_add_distrib]; ring
      map_smul' := fun r p ↦ by
        ext i; simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc] }
  have hrange : marsDesignSubspace X ℳ = LinearMap.range φ := by
    apply le_antisymm
    · rw [marsDesignSubspace_def, Submodule.span_le]
      rintro v (rfl | ⟨t₀, ht₀, rfl⟩)
      · exact ⟨(1, 0), by ext i; simp [φ]⟩
      · exact ⟨(0, fun t ↦ if t = t₀ then 1 else 0), by ext i; simp [φ, Finset.mem_coe.mp ht₀]⟩
    · rintro _ ⟨⟨β₀, β⟩, rfl⟩
      have hdecomp : φ (β₀, β) = β₀ • (WithLp.toLp 2 fun _ : Fin N ↦ (1 : ℝ)) +
          ∑ t ∈ ℳ, β t • (WithLp.toLp 2 fun i : Fin N ↦ evalMarsTerm t (X i)) := by ext i; simp [φ]
      rw [hdecomp, marsDesignSubspace_def]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))) ?_
      exact Submodule.sum_mem _ fun t ht ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨t, ht, rfl⟩))
  rw [hrange, LinearMap.mem_range]
  exact ⟨fun ⟨⟨β₀, β⟩, hφ⟩ ↦ ⟨β₀, β, fun i ↦ by rw [← hφ]; rfl⟩,
    fun ⟨β₀, β, hu⟩ ↦ ⟨(β₀, β), by ext i; exact (hu i).symm⟩⟩

/-- Minimum residual sum of squares over active MARS term set `ℳ`, defined via
`Submodule.starProjection` onto `(marsDesignSubspace X ℳ)ᗮ`. -/
def marsStepwiseMinRSS {N d : ℕ} (y : Fin N → ℝ) (X : Fin N → Fin d → ℝ)
    (ℳ : Finset (MarsTerm d)) : ℝ :=
  ‖(marsDesignSubspace X ℳ)ᗮ.starProjection (WithLp.toLp 2 y)‖ ^ 2
lemma marsStepwiseMinRSS_def {N d : ℕ} (y : Fin N → ℝ) (X : Fin N → Fin d → ℝ)
    (ℳ : Finset (MarsTerm d)) : marsStepwiseMinRSS y X ℳ =
      ‖(marsDesignSubspace X ℳ)ᗮ.starProjection (WithLp.toLp 2 y)‖ ^ 2 := rfl

private lemma orth_starProjection_eq_sub {N : ℕ} (U : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin N)) : Uᗮ.starProjection y = y - U.starProjection y :=
  eq_sub_of_add_eq' (U.starProjection_add_starProjection_orthogonal y)
private lemma norm_sq_starProjection_orthogonal_le_sub {N : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (y u : EuclideanSpace ℝ (Fin N)) (hu : u ∈ U) :
    ‖Uᗮ.starProjection y‖ ^ 2 ≤ ‖y - u‖ ^ 2 := by
  have horth : Uᗮ.starProjection (y - u) = Uᗮ.starProjection y := by
    rw [map_sub, U.starProjection_orthogonal_apply_eq_zero hu, sub_zero]
  have hpyth := U.norm_sq_eq_add_norm_sq_starProjection (y - u)
  rw [horth] at hpyth; linarith [sq_nonneg ‖U.starProjection (y - u)‖]
private lemma norm_sq_sub_toLp_eq_sum {N : ℕ} (y g : Fin N → ℝ) :
    ‖WithLp.toLp 2 y - WithLp.toLp 2 g‖ ^ 2 = ∑ i : Fin N, (y i - g i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `marsStepwiseMinRSS`. -/
theorem marsStepwiseMinRSS_nonneg {N d : ℕ} (y : Fin N → ℝ) (X : Fin N → Fin d → ℝ)
    (ℳ : Finset (MarsTerm d)) : 0 ≤ marsStepwiseMinRSS y X ℳ := sq_nonneg _
/-- Attainment of `marsStepwiseMinRSS y X ℳ` by least-squares coefficients `(β₀, β)`. -/
theorem exists_coeff_marsStepwiseMinRSS {N d : ℕ} (y : Fin N → ℝ) (X : Fin N → Fin d → ℝ)
    (ℳ : Finset (MarsTerm d)) :
    ∃ (β₀ : ℝ) (β : MarsTerm d → ℝ),
      (∑ i : Fin N, (y i - (β₀ + ∑ t ∈ ℳ, β t * evalMarsTerm t (X i))) ^ 2) =
        marsStepwiseMinRSS y X ℳ := by
  let U := marsDesignSubspace X ℳ; let yLp : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 y
  obtain ⟨β₀, β, hproj⟩ :=
    (mem_marsDesignSubspace_iff X ℳ (U.starProjection yLp)).mp (U.starProjection_apply_mem yLp)
  have heq : U.starProjection yLp =
      WithLp.toLp 2 fun i : Fin N ↦ β₀ + ∑ t ∈ ℳ, β t * evalMarsTerm t (X i) := by
    ext i; exact hproj i
  exact ⟨β₀, β, by rw [marsStepwiseMinRSS_def, orth_starProjection_eq_sub, heq,
    norm_sq_sub_toLp_eq_sum]⟩
/-- Lower-bound optimality of `marsStepwiseMinRSS` against every candidate `(β₀, β)`. -/
theorem marsStepwiseMinRSS_le {N d : ℕ} (y : Fin N → ℝ) (X : Fin N → Fin d → ℝ)
    (ℳ : Finset (MarsTerm d)) (β₀ : ℝ) (β : MarsTerm d → ℝ) :
    marsStepwiseMinRSS y X ℳ ≤
      ∑ i : Fin N, (y i - (β₀ + ∑ t ∈ ℳ, β t * evalMarsTerm t (X i))) ^ 2 := by
  let u : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i : Fin N ↦ β₀ + ∑ t ∈ ℳ, β t * evalMarsTerm t (X i)
  have hu : u ∈ marsDesignSubspace X ℳ :=
    (mem_marsDesignSubspace_iff X ℳ u).mpr ⟨β₀, β, fun _ ↦ rfl⟩
  rw [marsStepwiseMinRSS_def, ← norm_sq_sub_toLp_eq_sum]
  exact norm_sq_starProjection_orthogonal_le_sub (marsDesignSubspace X ℳ) (WithLp.toLp 2 y) u hu
/-- Variational characterization of `marsStepwiseMinRSS` as an infimum over `(β₀, β)`. -/
theorem marsStepwiseMinRSS_eq_ciInf {N d : ℕ} (y : Fin N → ℝ) (X : Fin N → Fin d → ℝ)
    (ℳ : Finset (MarsTerm d)) :
    marsStepwiseMinRSS y X ℳ = ⨅ p : ℝ × (MarsTerm d → ℝ),
      ∑ i : Fin N, (y i - (p.1 + ∑ t ∈ ℳ, p.2 t * evalMarsTerm t (X i))) ^ 2 := by
  obtain ⟨β₀, β, hmin⟩ := exists_coeff_marsStepwiseMinRSS y X ℳ
  refine le_antisymm (le_ciInf fun p ↦ marsStepwiseMinRSS_le y X ℳ p.1 p.2) ?_
  rw [← hmin]
  exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ (β₀, β)

/-- Initial forward-stepwise model (`ℳ = ∅`, constant basis function $h_0 \equiv 1$ only): on a
nonempty sample (`[NeZero N]`), `marsStepwiseMinRSS y X ∅ = ∑ i, (y i - sampleMean y) ^ 2`. -/
theorem marsStepwiseMinRSS_empty_eq {N d : ℕ} [NeZero N] (y : Fin N → ℝ)
    (X : Fin N → Fin d → ℝ) :
    marsStepwiseMinRSS y X ∅ = ∑ i : Fin N, (y i - sampleMean y) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum_center : (∑ i : Fin N, (y i - sampleMean y)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sampleMean_apply]; rw [mul_div_cancel₀ _ hN, sub_self]
  refine le_antisymm (by simpa using marsStepwiseMinRSS_le y X ∅ (sampleMean y) 0) ?_
  obtain ⟨β₀, _, hmin⟩ := exists_coeff_marsStepwiseMinRSS y X ∅
  simp only [Finset.sum_empty, add_zero] at hmin; rw [← hmin]
  have hdecomp : (∑ i : Fin N, (y i - β₀) ^ 2) =
      (∑ i : Fin N, (y i - sampleMean y) ^ 2) + (N : ℝ) * (sampleMean y - β₀) ^ 2 := by
    have hpt : ∀ i : Fin N, (y i - β₀) ^ 2 = (y i - sampleMean y) ^ 2 +
        2 * (sampleMean y - β₀) * (y i - sampleMean y) + (sampleMean y - β₀) ^ 2 := fun _ ↦ by ring
    simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_center, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdecomp]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))

/-- Forward-stepwise monotonicity: enlarging `ℳ₁ ⊆ ℳ₂` cannot increase `marsStepwiseMinRSS`. -/
theorem marsStepwiseMinRSS_anti {N d : ℕ} (y : Fin N → ℝ) (X : Fin N → Fin d → ℝ)
    {ℳ₁ ℳ₂ : Finset (MarsTerm d)} (h : ℳ₁ ⊆ ℳ₂) :
    marsStepwiseMinRSS y X ℳ₂ ≤ marsStepwiseMinRSS y X ℳ₁ := by
  let U₁ := marsDesignSubspace X ℳ₁; let U₂ := marsDesignSubspace X ℳ₂
  let yLp : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 y
  have hmem : U₁.starProjection yLp ∈ U₂ :=
    marsDesignSubspace_mono X h (U₁.starProjection_apply_mem yLp)
  rw [marsStepwiseMinRSS_def, marsStepwiseMinRSS_def, orth_starProjection_eq_sub U₁ yLp]
  exact norm_sq_starProjection_orthogonal_le_sub U₂ yLp (U₁.starProjection yLp) hmem
/-- Backward-pruning monotonicity: deleting `t` from `ℳ` cannot decrease `marsStepwiseMinRSS`. -/
theorem marsStepwiseMinRSS_le_erase {N d : ℕ}
    (y : Fin N → ℝ) (X : Fin N → Fin d → ℝ) (ℳ : Finset (MarsTerm d)) (t : MarsTerm d) :
    marsStepwiseMinRSS y X ℳ ≤ marsStepwiseMinRSS y X (ℳ.erase t) :=
  marsStepwiseMinRSS_anti y X (Finset.erase_subset t ℳ)

/-- MARS generalized cross-validation criterion $\mathrm{GCV} = \mathrm{rss} / (1 - M / N)^2$. -/
def marsGCV (N : ℕ) (rss effParams : ℝ) : ℝ := rss / (1 - effParams / (N : ℝ)) ^ 2
lemma marsGCV_def (N : ℕ) (rss effParams : ℝ) :
    marsGCV N rss effParams = rss / (1 - effParams / (N : ℝ)) ^ 2 := rfl
/-- Nonnegativity of `marsGCV` for nonnegative residual sum of squares `0 ≤ rss`. -/
theorem marsGCV_nonneg (N : ℕ) {rss : ℝ} (hrss : 0 ≤ rss) (effParams : ℝ) :
    0 ≤ marsGCV N rss effParams := div_nonneg hrss (sq_nonneg _)
/-- At zero effective parameters, `marsGCV N rss 0` equals `rss`. -/
@[simp, grind =] theorem marsGCV_zero_effParams (N : ℕ) (rss : ℝ) : marsGCV N rss 0 = rss := by
  simp [marsGCV_def]
/-- Penalty lower bound `rss ≤ marsGCV N rss effParams` whenever `0 ≤ rss` and
`0 ≤ effParams < N`. -/
theorem rss_le_marsGCV {N : ℕ} {rss effParams : ℝ} (hrss : 0 ≤ rss) (hm₀ : 0 ≤ effParams)
    (hmN : effParams < (N : ℝ)) : rss ≤ marsGCV N rss effParams := by
  have hNpos : 0 < (N : ℝ) := lt_of_le_of_lt hm₀ hmN
  have hdiv_nonneg : 0 ≤ effParams / (N : ℝ) := div_nonneg hm₀ hNpos.le
  have hdiv_lt : effParams / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hmN
  rw [marsGCV_def]; exact le_div_self hrss (sq_pos_of_pos (by linarith)) (by nlinarith)
/-- Strict complexity penalty `rss < marsGCV N rss effParams` whenever `0 < rss` and
`0 < effParams < N`. -/
theorem rss_lt_marsGCV {N : ℕ} {rss effParams : ℝ} (hrss : 0 < rss) (hm₀ : 0 < effParams)
    (hmN : effParams < (N : ℝ)) : rss < marsGCV N rss effParams := by
  have hNpos : 0 < (N : ℝ) := hm₀.trans hmN
  have hdiv_pos : 0 < effParams / (N : ℝ) := div_pos hm₀ hNpos
  have hdiv_lt : effParams / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hmN
  have hd_pos : 0 < (1 - effParams / (N : ℝ)) ^ 2 := sq_pos_of_pos (by linarith)
  have hd_lt : (1 - effParams / (N : ℝ)) ^ 2 < 1 := by nlinarith
  rw [marsGCV_def, lt_div_iff₀ hd_pos]; nlinarith
/-- Monotonicity of `marsGCV` in the effective parameter count on `[0, N)` for `0 ≤ rss`. -/
theorem marsGCV_mono_effParams {N : ℕ} {rss m₁ m₂ : ℝ} (hrss : 0 ≤ rss) (hm₁ : 0 ≤ m₁)
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ < (N : ℝ)) : marsGCV N rss m₁ ≤ marsGCV N rss m₂ := by
  have hNpos : 0 < (N : ℝ) := lt_of_le_of_lt (hm₁.trans hm₁₂) hm₂
  have hd₂_pos : 0 < 1 - m₂ / (N : ℝ) := sub_pos.mpr ((div_lt_one hNpos).mpr hm₂)
  have hd_le : 1 - m₂ / (N : ℝ) ≤ 1 - m₁ / (N : ℝ) :=
    sub_le_sub_left (div_le_div_of_nonneg_right hm₁₂ hNpos.le) 1
  rw [marsGCV_def, marsGCV_def]
  exact div_le_div_of_nonneg_left hrss (sq_pos_of_pos hd₂_pos)
    (pow_le_pow_left₀ hd₂_pos.le hd_le 2)
/-- Scalar homogeneity of `marsGCV` in the residual sum of squares `rss`. -/
theorem marsGCV_smul (N : ℕ) (c rss effParams : ℝ) :
    marsGCV N (c * rss) effParams = c * marsGCV N rss effParams := mul_div_assoc c rss _

end MultivariateMars

/-! ### Single-knot change-point RSS and unique integer knot identifiability -/

section SingleKnotIdentifiability

/-- Single-knot MARS design subspace in `EuclideanSpace ℝ (Fin n)` at candidate integer knot `k`,
evaluated on the 1-based time grid `i ↦ (i.val : ℝ) + 1` (`1, …, n`). -/
def marsKnotDesignSubspace (n k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range
    ({ toFun := fun p : ℝ × ℝ × ℝ ↦
        WithLp.toLp 2 fun i : Fin n ↦ marsKnotModel p.1 p.2.1 p.2.2 (k : ℝ) ((i.val : ℝ) + 1)
       map_add' := fun p q ↦ by
        ext i; simp only [WithLp.ofLp_add, Pi.add_apply, Prod.fst_add, Prod.snd_add,
          marsKnotModel_def]; ring
       map_smul' := fun r p ↦ by
        ext i; simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, marsKnotModel_def]; ring } :
      (ℝ × ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
/-- Coordinate characterization of membership in `marsKnotDesignSubspace n k`. -/
theorem mem_marsKnotDesignSubspace_iff {n k : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ marsKnotDesignSubspace n k ↔
      ∃ β₀ β₁ β₂ : ℝ, ∀ i : Fin n,
        u.ofLp i = marsKnotModel β₀ β₁ β₂ (k : ℝ) ((i.val : ℝ) + 1) := by
  rw [marsKnotDesignSubspace, LinearMap.mem_range]
  exact ⟨fun ⟨⟨β₀, β₁, β₂⟩, hu⟩ ↦ ⟨β₀, β₁, β₂, fun i ↦ by rw [← hu]; rfl⟩,
    fun ⟨β₀, β₁, β₂, hu⟩ ↦ ⟨(β₀, β₁, β₂), by ext i; exact (hu i).symm⟩⟩

/-- Minimum residual sum of squares when fitting a single-knot MARS spline with candidate integer
knot `k` to `v : Fin n → ℝ`, defined via `Submodule.starProjection` onto
`(marsKnotDesignSubspace n k)ᗮ`. -/
def marsKnotMinRSS {n : ℕ} (v : Fin n → ℝ) (k : ℕ) : ℝ :=
  ‖(marsKnotDesignSubspace n k)ᗮ.starProjection (WithLp.toLp 2 v)‖ ^ 2
lemma marsKnotMinRSS_def {n : ℕ} (v : Fin n → ℝ) (k : ℕ) : marsKnotMinRSS v k =
    ‖(marsKnotDesignSubspace n k)ᗮ.starProjection (WithLp.toLp 2 v)‖ ^ 2 := rfl
/-- Nonnegativity of `marsKnotMinRSS`. -/
theorem marsKnotMinRSS_nonneg {n : ℕ} (v : Fin n → ℝ) (k : ℕ) : 0 ≤ marsKnotMinRSS v k :=
  sq_nonneg _
/-- Attainment of the single-knot least-squares minimum `marsKnotMinRSS v k`. -/
theorem exists_coeff_marsKnotMinRSS {n : ℕ} (v : Fin n → ℝ) (k : ℕ) :
    ∃ β₀ β₁ β₂ : ℝ,
      (∑ i : Fin n, (v i - marsKnotModel β₀ β₁ β₂ (k : ℝ) ((i.val : ℝ) + 1)) ^ 2) =
        marsKnotMinRSS v k := by
  let U := marsKnotDesignSubspace n k; let vLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  obtain ⟨β₀, β₁, β₂, hproj⟩ :=
    (mem_marsKnotDesignSubspace_iff (U.starProjection vLp)).mp (U.starProjection_apply_mem vLp)
  have heq : U.starProjection vLp =
      WithLp.toLp 2 fun i : Fin n ↦ marsKnotModel β₀ β₁ β₂ (k : ℝ) ((i.val : ℝ) + 1) := by
    ext i; exact hproj i
  exact ⟨β₀, β₁, β₂, by rw [marsKnotMinRSS_def, orth_starProjection_eq_sub, heq,
    norm_sq_sub_toLp_eq_sum]⟩
/-- Lower bound of `marsKnotMinRSS v k` against every candidate spline `(β₀, β₁, β₂)`. -/
theorem marsKnotMinRSS_le {n : ℕ} (v : Fin n → ℝ) (k : ℕ) (β₀ β₁ β₂ : ℝ) :
    marsKnotMinRSS v k ≤
      ∑ i : Fin n, (v i - marsKnotModel β₀ β₁ β₂ (k : ℝ) ((i.val : ℝ) + 1)) ^ 2 := by
  let u : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ marsKnotModel β₀ β₁ β₂ (k : ℝ) ((i.val : ℝ) + 1)
  have hu : u ∈ marsKnotDesignSubspace n k :=
    (mem_marsKnotDesignSubspace_iff u).mpr ⟨β₀, β₁, β₂, fun _ ↦ rfl⟩
  rw [marsKnotMinRSS_def, ← norm_sq_sub_toLp_eq_sum]
  exact norm_sq_starProjection_orthogonal_le_sub (marsKnotDesignSubspace n k) (WithLp.toLp 2 v) u hu
/-- Variational characterization of `marsKnotMinRSS v k` as an infimum over `ℝ × ℝ × ℝ`. -/
theorem marsKnotMinRSS_eq_ciInf {n : ℕ} (v : Fin n → ℝ) (k : ℕ) :
    marsKnotMinRSS v k = ⨅ p : ℝ × ℝ × ℝ,
      ∑ i : Fin n, (v i - marsKnotModel p.1 p.2.1 p.2.2 (k : ℝ) ((i.val : ℝ) + 1)) ^ 2 := by
  obtain ⟨β₀, β₁, β₂, hmin⟩ := exists_coeff_marsKnotMinRSS v k
  refine le_antisymm (le_ciInf fun p ↦ marsKnotMinRSS_le v k p.1 p.2.1 p.2.2) ?_
  rw [← hmin]
  exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
    (β₀, β₁, β₂)
/-- Exact zero residual error at the true knot `k = l`. -/
@[simp] theorem marsKnotMinRSS_self_eq_zero {n : ℕ} (β₀ β₁ β₂ : ℝ) (l : ℕ) :
    marsKnotMinRSS (fun i : Fin n ↦ marsKnotModel β₀ β₁ β₂ (l : ℝ) ((i.val : ℝ) + 1)) l = 0 := by
  refine le_antisymm ?_ (marsKnotMinRSS_nonneg _ l)
  simpa using marsKnotMinRSS_le
    (fun i : Fin n ↦ marsKnotModel β₀ β₁ β₂ (l : ℝ) ((i.val : ℝ) + 1)) l β₀ β₁ β₂

private lemma second_diff_marsKnotModel_eq_zero_of_ne {l k : ℕ} (c₀ c₁ c₂ : ℝ) (hk : k ≠ l) :
    marsKnotModel c₀ c₁ c₂ (k : ℝ) ((l : ℝ) - 1) - 2 * marsKnotModel c₀ c₁ c₂ (k : ℝ) (l : ℝ) +
      marsKnotModel c₀ c₁ c₂ (k : ℝ) ((l : ℝ) + 1) = 0 := by
  rcases (by omega : k + 1 ≤ l ∨ l + 1 ≤ k) with hleft | hright
  · have hkl : (k : ℝ) ≤ (l : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hleft
      linarith
    rw [marsKnotModel_of_ge c₀ c₁ c₂ hkl,
      marsKnotModel_of_ge c₀ c₁ c₂ (by linarith : (k : ℝ) ≤ (l : ℝ)),
      marsKnotModel_of_ge c₀ c₁ c₂ (by linarith : (k : ℝ) ≤ (l : ℝ) + 1)]; ring
  · have hlk : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hright
    rw [marsKnotModel_of_le c₀ c₁ c₂ (by linarith : (l : ℝ) - 1 ≤ (k : ℝ)),
      marsKnotModel_of_le c₀ c₁ c₂ (by linarith : (l : ℝ) ≤ (k : ℝ)),
      marsKnotModel_of_le c₀ c₁ c₂ hlk]; ring

/-- Quantitative knot-separation lower bound: for `2 ≤ l < n` and any wrong integer knot `k ≠ l`,
fitting a knot-`k` MARS spline to a knot-`l` trajectory has RSS at least `(β₁ + β₂) ^ 2 / 6`. -/
theorem add_sq_div_six_le_marsKnotMinRSS_of_ne {n l k : ℕ} (β₀ β₁ β₂ : ℝ)
    (hl : 2 ≤ l) (hln : l < n) (hk : k ≠ l) :
    (β₁ + β₂) ^ 2 / 6 ≤
      marsKnotMinRSS (fun i : Fin n ↦ marsKnotModel β₀ β₁ β₂ (l : ℝ) ((i.val : ℝ) + 1)) k := by
  let v : Fin n → ℝ := fun i ↦ marsKnotModel β₀ β₁ β₂ (l : ℝ) ((i.val : ℝ) + 1)
  obtain ⟨c₀, c₁, c₂, hmin⟩ := exists_coeff_marsKnotMinRSS v k; rw [← hmin]
  let i₀ : Fin n := ⟨l - 2, by omega⟩; let i₁ : Fin n := ⟨l - 1, by omega⟩
  let i₂ : Fin n := ⟨l, hln⟩
  have hx₀ : (i₀.val : ℝ) + 1 = (l : ℝ) - 1 := by dsimp [i₀]; rw [Nat.cast_sub hl]; push_cast; ring
  have hx₁ : (i₁.val : ℝ) + 1 = (l : ℝ) := by
    dsimp [i₁]; rw [Nat.cast_sub (by omega : 1 ≤ l)]; push_cast; ring
  let f : Fin n → ℝ := fun i ↦ v i - marsKnotModel c₀ c₁ c₂ (k : ℝ) ((i.val : ℝ) + 1)
  have hsub_sum : (f i₀) ^ 2 + (f i₁) ^ 2 + (f i₂) ^ 2 ≤ ∑ i : Fin n, (f i) ^ 2 := by
    have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    have h02 : i₀ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₂] at this; omega
    have h12 : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
    calc (f i₀) ^ 2 + (f i₁) ^ 2 + (f i₂) ^ 2
        = ∑ i ∈ ({i₀, i₁, i₂} : Finset (Fin n)), (f i) ^ 2 := by
            rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12, add_assoc]
      _ ≤ ∑ i : Fin n, (f i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hv_diff : v i₀ - 2 * v i₁ + v i₂ = β₁ + β₂ := by
    dsimp only [v]; rw [hx₀, hx₁, show (i₂.val : ℝ) + 1 = (l : ℝ) + 1 from rfl,
      marsKnotModel_of_le β₀ β₁ β₂ (by linarith : (l : ℝ) - 1 ≤ (l : ℝ)), marsKnotModel_self,
      marsKnotModel_of_ge β₀ β₁ β₂ (by linarith : (l : ℝ) ≤ (l : ℝ) + 1)]; ring
  have hg_diff := second_diff_marsKnotModel_eq_zero_of_ne c₀ c₁ c₂ hk
  have hf_diff : f i₀ - 2 * f i₁ + f i₂ = β₁ + β₂ := by
    dsimp only [f]; rw [hx₀, hx₁, show (i₂.val : ℝ) + 1 = (l : ℝ) + 1 from rfl]
    linarith [hv_diff, hg_diff]
  exact (by rw [← hf_diff]; nlinarith [sq_nonneg (f i₀ + f i₁ + f i₂), sq_nonneg (f i₀ - f i₂)] :
    (β₁ + β₂) ^ 2 / 6 ≤ (f i₀) ^ 2 + (f i₁) ^ 2 + (f i₂) ^ 2).trans hsub_sum

/-- Strict positivity of `marsKnotMinRSS` at every wrong integer knot `k ≠ l` whenever `2 ≤ l < n`
and `β₁ + β₂ ≠ 0`. -/
theorem marsKnotMinRSS_pos_of_ne {n l k : ℕ} {β₀ β₁ β₂ : ℝ}
    (hl : 2 ≤ l) (hln : l < n) (hβ : β₁ + β₂ ≠ 0) (hk : k ≠ l) :
    0 < marsKnotMinRSS (fun i : Fin n ↦ marsKnotModel β₀ β₁ β₂ (l : ℝ) ((i.val : ℝ) + 1)) k :=
  lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hβ) (by norm_num))
    (add_sq_div_six_le_marsKnotMinRSS_of_ne β₀ β₁ β₂ hl hln hk)
/-- Unique integer change-point knot identifiability: for `2 ≤ l < n` and `β₁ + β₂ ≠ 0`,
`marsKnotMinRSS` on the knot-`l` trajectory vanishes at integer knot `k` if and only if `k = l`. -/
theorem marsKnotMinRSS_eq_zero_iff {n l k : ℕ} {β₀ β₁ β₂ : ℝ}
    (hl : 2 ≤ l) (hln : l < n) (hβ : β₁ + β₂ ≠ 0) :
    marsKnotMinRSS (fun i : Fin n ↦ marsKnotModel β₀ β₁ β₂ (l : ℝ) ((i.val : ℝ) + 1)) k = 0 ↔
      k = l :=
  ⟨fun h0 ↦ by_contra fun hk ↦ (marsKnotMinRSS_pos_of_ne hl hln hβ hk).ne' h0,
    fun hk ↦ by rw [hk]; exact marsKnotMinRSS_self_eq_zero β₀ β₁ β₂ l⟩

/-- Two-regime population identifiability: when `2 ≤ l < n` and the pre/post-break centered first
absolute moments differ, `marsKnotMinRSS` on `(𝔼[V_1], …, 𝔼[V_n])` vanishes at `k` iff `k = l`. -/
theorem IsTwoRegimeSample.marsKnotMinRSS_integral_cumAbsDevCenter_eq_zero_iff {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l k : ℕ} {μT μY : Measure ℝ}
    {P : Measure Ω} [IsProbabilityMeasure μT] [IsProbabilityMeasure μY]
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (id : ℝ → ℝ) μT)
    (hY : Integrable (id : ℝ → ℝ) μY) (m : ℝ) (hl : 2 ≤ l) (hln : l < n)
    (hdev : (∫ u, |u - m| ∂μT) ≠ ∫ u, |u - m| ∂μY) :
    marsKnotMinRSS (fun i : Fin n ↦ ∫ ω, cumAbsDevCenter m (X · ω) (i.val + 1) ∂P) k = 0 ↔
      k = l := by
  have heq : (fun i : Fin n ↦ ∫ ω, cumAbsDevCenter m (X · ω) (i.val + 1) ∂P) =
      fun i : Fin n ↦ marsKnotModel ((l : ℝ) * ∫ u, |u - m| ∂μT) (∫ u, |u - m| ∂μY)
        (-(∫ u, |u - m| ∂μT)) (l : ℝ) ((i.val : ℝ) + 1) := by
    ext i; simpa [Nat.cast_add, Nat.cast_one] using
      h.integral_cumAbsDevCenter_eq_marsKnotModel hT hY m (Nat.succ_le_of_lt i.isLt)
  rw [heq]; exact marsKnotMinRSS_eq_zero_iff hl hln fun hsum ↦ hdev (by linarith)

end SingleKnotIdentifiability
end Papers.arxiv_1605_08667
