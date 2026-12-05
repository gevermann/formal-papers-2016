module

public import PaperLib.Analysis.Convex.TakagiFunction
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Scalar Means, Matrix Functional Calculus Monotonicity, and Dyadic Refinement Operators

This module establishes the foundational definitions and basic properties for Mohammad Sababheh's
*Means refinements via convexity* (`arXiv:1606.06845v1`):

1. **Weighted and unweighted scalar means**: the weighted arithmetic mean
   `weightedArithMean t x y = (1 - t) * x + t * y`, weighted geometric mean
   `weightedGeomMean t x y = x ^ (1 - t) * y ^ t`, and weighted harmonic mean
   `weightedHarmMean t x y = ((1 - t) * x⁻¹ + t * y⁻¹)⁻¹`, together with their symmetric
   specializations at `t = 1 / 2`, convexity and log-convexity in the weight parameter `t`, and the
   classical harmonic--geometric--arithmetic mean inequalities.
2. **Continuous functional calculus monotonicity for Hermitian matrices**: order preservation
   `cfc g X ≤ cfc f X` in the Loewner partial order whenever `g ≤ f` pointwise on `spectrum ℝ X`.
3. **Sababheh dyadic indices, sawtooth weights, and second-difference operators**: the floor
   indices `sababhehK` and `sababhehR`, the dyadic sawtooth weight `sababhehWeight`
   identified with the nearest-integer distance `Real.distToInt (2 ^ (j - 1) * ν)` for `1 ≤ j`,
   the dyadic interpolation weights and interval nodes `sababhehAlpha`, `sababhehBeta`,
   `sababhehGamma`, `sababhehNodeX`, `sababhehNodeY`, `sababhehNodeZ`, and the
   midpoint second-difference operator `sababhehDelta`.

## Main declarations

* `weightedArithMean`, `arithMean`, `weightedGeomMean`, `geomMean`,
  `weightedHarmMean`, `harmMean`: standing scalar means and their convexity,
  log-convexity, and comparison inequalities `weightedHarmMean_le_weightedGeomMean` and
  `weightedGeomMean_le_weightedArithMean`.
* `cfc_le_cfc_of_le_on_spectrum`, `cfc_le_cfc_of_forall_spectrum`: monotonicity of the continuous
  functional calculus on Hermitian matrices with respect to the Loewner order.
* `sababhehK`, `sababhehR`, `sababhehWeight`, `sababhehAlpha`,
  `sababhehBeta`, `sababhehGamma`, `sababhehNodeX`, `sababhehNodeY`,
  `sababhehNodeZ`, `sababhehDelta`: dyadic refinement weights, nodes, and second
  differences.
* `sababhehWeight_eq_distToInt`: exact identification of `sababhehWeight j ν` with
  `Real.distToInt ((2 : ℝ) ^ (j - 1) * ν)` for `1 ≤ j`, yielding nonnegativity, upper bound
  `1 / 2`, periodicity, reflection symmetry, dyadic vanishing, and continuity.

## Source correspondence

Read against `arXiv:1606.06845v1` (`arxiv.tex`):
* Section 1 standing scalar means and mean inequalities (lines 50--51, 523):
  `weightedArithMean`, `arithMean`, `weightedGeomMean`, `geomMean`,
  `weightedHarmMean`, `harmMean`, `convexOn_Icc_weightedGeomMean`,
  `convexOn_Icc_weightedHarmMean`, `convexOn_Icc_log_weightedHarmMean`,
  `weightedHarmMean_le_weightedGeomMean`, `weightedGeomMean_le_weightedArithMean`,
  `weightedHarmMean_le_weightedArithMean`.
* Lemma 1.1 (`\label{monotone}`, lines 58--60):
  `cfc_le_cfc_of_le_on_spectrum`, `cfc_le_cfc_of_forall_spectrum`.
* Section 2 standing dyadic notations (`\label{k_j_definition}`,
  Eqs. (2.1)--(2.2), lines 115--124, and `\alpha_j, \beta_j, \gamma_j` in lines 519, 527, 535):
  `sababhehK`, `sababhehR`, `sababhehWeight`, `sababhehAlpha`,
  `sababhehBeta`, `sababhehGamma`, `sababhehNodeX`, `sababhehNodeY`,
  `sababhehNodeZ`, `sababhehDelta`, `sababhehWeight_eq_distToInt`.

## Formalization Notes

None in the definitions or Section 1 preliminaries; note that for `j ≥ 1`, the interval membership
`sababhehNodeY j ν a b ∈ Set.Icc a b` and `sababhehNodeZ j ν a b ∈ Set.Icc a b` holds on the
half-open parameter range `0 ≤ ν < 1` (at `ν = 1`, `sababhehK j 1 = 2 ^ (j - 1)` shifts both nodes
past `b` whenever `a < b`, while `sababhehWeight j 1 = 0`).
-/

@[expose] public section

namespace Papers.arxiv_1606_06845

open Real Set
open scoped MatrixOrder

/-! ### Standing scalar means -/

/-- The `t`-weighted arithmetic mean `(1 - t) * x + t * y` of two real numbers `x` and `y`. -/
def weightedArithMean (t x y : ℝ) : ℝ := (1 - t) * x + t * y

/-- Definitional unfolding lemma for `weightedArithMean`. -/
theorem weightedArithMean_def (t x y : ℝ) : weightedArithMean t x y = (1 - t) * x + t * y := rfl

/-- The unweighted arithmetic mean `weightedArithMean (1 / 2) x y` of two real numbers. -/
noncomputable def arithMean (x y : ℝ) : ℝ := weightedArithMean (1 / 2) x y

/-- Definitional unfolding lemma for `arithMean`. -/
theorem arithMean_def (x y : ℝ) : arithMean x y = weightedArithMean (1 / 2) x y := rfl

/-- The `t`-weighted geometric mean `x ^ (1 - t) * y ^ t` of two real numbers `x` and `y`. -/
noncomputable def weightedGeomMean (t x y : ℝ) : ℝ := x ^ (1 - t) * y ^ t

/-- Definitional unfolding lemma for `weightedGeomMean`. -/
theorem weightedGeomMean_def (t x y : ℝ) : weightedGeomMean t x y = x ^ (1 - t) * y ^ t := rfl

/-- The unweighted geometric mean `weightedGeomMean (1 / 2) x y` of two real numbers. -/
noncomputable def geomMean (x y : ℝ) : ℝ := weightedGeomMean (1 / 2) x y

/-- Definitional unfolding lemma for `geomMean`. -/
theorem geomMean_def (x y : ℝ) : geomMean x y = weightedGeomMean (1 / 2) x y := rfl

/-- The `t`-weighted harmonic mean `((1 - t) * x⁻¹ + t * y⁻¹)⁻¹` of two real numbers `x` and `y`. -/
noncomputable def weightedHarmMean (t x y : ℝ) : ℝ := ((1 - t) * x⁻¹ + t * y⁻¹)⁻¹

/-- Definitional unfolding lemma for `weightedHarmMean`. -/
theorem weightedHarmMean_def (t x y : ℝ) :
    weightedHarmMean t x y = ((1 - t) * x⁻¹ + t * y⁻¹)⁻¹ := rfl

/-- The unweighted harmonic mean `weightedHarmMean (1 / 2) x y` of two real numbers. -/
noncomputable def harmMean (x y : ℝ) : ℝ := weightedHarmMean (1 / 2) x y

/-- Definitional unfolding lemma for `harmMean`. -/
theorem harmMean_def (x y : ℝ) : harmMean x y = weightedHarmMean (1 / 2) x y := rfl

/-! #### Algebraic, boundary, and positivity properties of scalar means -/

@[simp, grind =]
theorem weightedArithMean_zero (x y : ℝ) : weightedArithMean 0 x y = x := by
  simp [weightedArithMean]

@[simp, grind =]
theorem weightedArithMean_one (x y : ℝ) : weightedArithMean 1 x y = y := by
  simp [weightedArithMean]

@[simp, grind =]
theorem weightedArithMean_self (t x : ℝ) : weightedArithMean t x x = x := by
  rw [weightedArithMean]
  ring

/-- Swapping the arguments of `weightedArithMean` replaces the weight `t` by `1 - t`. -/
theorem weightedArithMean_one_sub (t x y : ℝ) :
    weightedArithMean (1 - t) x y = weightedArithMean t y x := by
  rw [weightedArithMean, weightedArithMean]
  ring

/-- The unweighted arithmetic mean equals `(x + y) / 2`. -/
theorem arithMean_eq_add_div_two (x y : ℝ) : arithMean x y = (x + y) / 2 := by
  rw [arithMean, weightedArithMean]
  ring

@[simp, grind =]
theorem arithMean_self (x : ℝ) : arithMean x x = x :=
  weightedArithMean_self (1 / 2) x

/-- Symmetry of the unweighted arithmetic mean. -/
theorem arithMean_comm (x y : ℝ) : arithMean x y = arithMean y x := by
  rw [arithMean_eq_add_div_two, arithMean_eq_add_div_two, add_comm]

/-- Nonnegativity of `weightedArithMean t x y` for `0 ≤ x`, `0 ≤ y`, and `t ∈ [0, 1]`. -/
theorem weightedArithMean_nonneg {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ weightedArithMean t x y := by
  rw [weightedArithMean]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)

/-- Strict positivity of `weightedArithMean t x y` for `0 < x`, `0 < y`, and `t ∈ [0, 1]`. -/
theorem weightedArithMean_pos {t x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < weightedArithMean t x y := by
  rw [weightedArithMean]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [hx]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos ht0 hy)

/-- Interval containment of `weightedArithMean t x y` for `x ≤ y` and `t ∈ [0, 1]`. -/
theorem weightedArithMean_mem_Icc {t x y : ℝ} (hxy : x ≤ y) (ht : t ∈ Icc (0 : ℝ) 1) :
    weightedArithMean t x y ∈ Icc x y := by
  rw [weightedArithMean]
  exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

/-- Strict positivity of `arithMean x y` for `0 < x` and `0 < y`. -/
theorem arithMean_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < arithMean x y :=
  weightedArithMean_pos hx hy ⟨by norm_num, by norm_num⟩

/-- Nonnegativity of `arithMean x y` for `0 ≤ x` and `0 ≤ y`. -/
theorem arithMean_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ arithMean x y :=
  weightedArithMean_nonneg hx hy ⟨by norm_num, by norm_num⟩

@[simp, grind =]
theorem weightedGeomMean_zero (x y : ℝ) : weightedGeomMean 0 x y = x := by
  simp [weightedGeomMean]

@[simp, grind =]
theorem weightedGeomMean_one (x y : ℝ) : weightedGeomMean 1 x y = y := by
  simp [weightedGeomMean]

/-- Idempotence of `weightedGeomMean` on nonnegative reals. -/
theorem weightedGeomMean_self {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : weightedGeomMean t x x = x := by
  rw [weightedGeomMean]
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · by_cases ht : t = 0
    · subst ht
      simp
    · simp [zero_rpow ht]
  · rw [← rpow_add hxpos, sub_add_cancel, rpow_one]

/-- Swapping the arguments of `weightedGeomMean` replaces the weight `t` by `1 - t`. -/
theorem weightedGeomMean_one_sub (t x y : ℝ) :
    weightedGeomMean (1 - t) x y = weightedGeomMean t y x := by
  rw [weightedGeomMean, weightedGeomMean, sub_sub_cancel, mul_comm]

/-- Nonnegativity of `weightedGeomMean t x y` for `0 ≤ x` and `0 ≤ y`. -/
theorem weightedGeomMean_nonneg {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ weightedGeomMean t x y :=
  mul_nonneg (rpow_nonneg hx _) (rpow_nonneg hy _)

/-- Strict positivity of `weightedGeomMean t x y` for `0 < x` and `0 < y`. -/
theorem weightedGeomMean_pos {t x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < weightedGeomMean t x y :=
  mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)

/-- Logarithm of `weightedGeomMean t x y` for positive `x` and `y`. -/
theorem log_weightedGeomMean {t x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log (weightedGeomMean t x y) = (1 - t) * log x + t * log y := by
  rw [weightedGeomMean, log_mul (rpow_pos_of_pos hx _).ne' (rpow_pos_of_pos hy _).ne',
    log_rpow hx, log_rpow hy]

/-- Strict positivity of `geomMean x y` for `0 < x` and `0 < y`. -/
theorem geomMean_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < geomMean x y :=
  weightedGeomMean_pos hx hy

/-- Nonnegativity of `geomMean x y` for `0 ≤ x` and `0 ≤ y`. -/
theorem geomMean_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ geomMean x y :=
  weightedGeomMean_nonneg hx hy

/-- Expresses `geomMean x y` as `√(x * y)` for nonnegative `x` and `y`. -/
theorem geomMean_eq_sqrt_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    geomMean x y = √(x * y) := by
  rw [eq_comm, sqrt_eq_iff_eq_sq (mul_nonneg hx hy) (geomMean_nonneg hx hy),
    geomMean, weightedGeomMean, mul_pow, ← rpow_natCast, ← rpow_natCast,
    ← rpow_mul hx, ← rpow_mul hy]
  norm_num

/-- Expresses `geomMean x y` as `√x * √y` for nonnegative `x` and `y`. -/
theorem geomMean_eq_sqrt_mul_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    geomMean x y = √x * √y := by
  rw [geomMean_eq_sqrt_mul hx hy, sqrt_mul hx]

/-- Idempotence of `geomMean` on nonnegative reals. -/
theorem geomMean_self {x : ℝ} (hx : 0 ≤ x) : geomMean x x = x :=
  weightedGeomMean_self hx (1 / 2)

/-- Symmetry of the unweighted geometric mean. -/
theorem geomMean_comm (x y : ℝ) : geomMean x y = geomMean y x := by
  conv_lhs => rw [geomMean, show (1 : ℝ) / 2 = 1 - 1 / 2 by norm_num, weightedGeomMean_one_sub]
  rfl

@[simp, grind =]
theorem weightedHarmMean_zero (x y : ℝ) : weightedHarmMean 0 x y = x := by
  simp [weightedHarmMean]

@[simp, grind =]
theorem weightedHarmMean_one (x y : ℝ) : weightedHarmMean 1 x y = y := by
  simp [weightedHarmMean]

@[simp, grind =]
theorem weightedHarmMean_self (t x : ℝ) : weightedHarmMean t x x = x := by
  rw [weightedHarmMean, show (1 - t) * x⁻¹ + t * x⁻¹ = x⁻¹ by ring, inv_inv]

/-- Swapping the arguments of `weightedHarmMean` replaces the weight `t` by `1 - t`. -/
theorem weightedHarmMean_one_sub (t x y : ℝ) :
    weightedHarmMean (1 - t) x y = weightedHarmMean t y x := by
  rw [weightedHarmMean, weightedHarmMean]
  congr 1
  ring

/-- Expresses `weightedHarmMean` as the reciprocal of the weighted arithmetic mean of
reciprocals. -/
theorem weightedHarmMean_eq_inv_weightedArithMean_inv (t x y : ℝ) :
    weightedHarmMean t x y = (weightedArithMean t x⁻¹ y⁻¹)⁻¹ := rfl

/-- Strict positivity of `weightedHarmMean t x y` for `0 < x`, `0 < y`, and `t ∈ [0, 1]`. -/
theorem weightedHarmMean_pos {t x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < weightedHarmMean t x y :=
  inv_pos.mpr (weightedArithMean_pos (inv_pos.mpr hx) (inv_pos.mpr hy) ht)

/-- Nonnegativity of `weightedHarmMean t x y` for `0 ≤ x`, `0 ≤ y`, and `t ∈ [0, 1]`. -/
theorem weightedHarmMean_nonneg {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ weightedHarmMean t x y :=
  inv_nonneg.mpr (weightedArithMean_nonneg (inv_nonneg.mpr hx) (inv_nonneg.mpr hy) ht)

/-- Closed rational formula `2 * x * y / (x + y)` for `harmMean x y` when `0 < x` and `0 < y`. -/
theorem harmMean_eq_two_mul_div_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    harmMean x y = 2 * x * y / (x + y) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  rw [harmMean, weightedHarmMean]
  field_simp
  ring

@[simp, grind =]
theorem harmMean_self (x : ℝ) : harmMean x x = x :=
  weightedHarmMean_self (1 / 2) x

/-- Symmetry of the unweighted harmonic mean. -/
theorem harmMean_comm (x y : ℝ) : harmMean x y = harmMean y x := by
  conv_lhs => rw [harmMean, show (1 : ℝ) / 2 = 1 - 1 / 2 by norm_num, weightedHarmMean_one_sub]
  rfl

/-- Strict positivity of `harmMean x y` for `0 < x` and `0 < y`. -/
theorem harmMean_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < harmMean x y :=
  weightedHarmMean_pos hx hy ⟨by norm_num, by norm_num⟩

/-! #### Convexity, log-convexity, and classical mean inequalities -/

/-- Convexity of `t ↦ log (weightedGeomMean t x y)` on `ℝ` for `0 < x` and `0 < y`. -/
theorem convexOn_univ_log_weightedGeomMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ConvexOn ℝ univ (fun t ↦ log (weightedGeomMean t x y)) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b _ _ hab ↦ ?_⟩
  simp only [log_weightedGeomMean hx hy, smul_eq_mul]
  linarith [congrArg (· * log x) hab]

/-- Convexity of `t ↦ log (weightedGeomMean t x y)` on `[0, 1]` for `0 < x` and `0 < y`. -/
theorem convexOn_Icc_log_weightedGeomMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ log (weightedGeomMean t x y)) :=
  (convexOn_univ_log_weightedGeomMean hx hy).subset (subset_univ _) (convex_Icc 0 1)

/-- Convexity of `t ↦ weightedGeomMean t x y` on `ℝ` for `0 < x` and `0 < y`. -/
theorem convexOn_univ_weightedGeomMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ConvexOn ℝ univ (fun t ↦ weightedGeomMean t x y) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have h1 : weightedGeomMean (a • t₁ + b • t₂) x y =
      exp (a • log (weightedGeomMean t₁ x y) + b • log (weightedGeomMean t₂ x y)) := by
    rw [← exp_log (weightedGeomMean_pos hx hy)]
    congr 1
    simp only [log_weightedGeomMean hx hy, smul_eq_mul]
    linear_combination -hab * log x
  dsimp only
  rw [h1]
  calc exp (a • log (weightedGeomMean t₁ x y) + b • log (weightedGeomMean t₂ x y))
      ≤ a • exp (log (weightedGeomMean t₁ x y)) + b • exp (log (weightedGeomMean t₂ x y)) :=
        convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
    _ = a • weightedGeomMean t₁ x y + b • weightedGeomMean t₂ x y := by
        rw [exp_log (weightedGeomMean_pos hx hy), exp_log (weightedGeomMean_pos hx hy)]

/-- Convexity of `t ↦ weightedGeomMean t x y` on `[0, 1]` for `0 < x` and `0 < y`. -/
theorem convexOn_Icc_weightedGeomMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ weightedGeomMean t x y) :=
  (convexOn_univ_weightedGeomMean hx hy).subset (subset_univ _) (convex_Icc 0 1)

/-- Log-convexity of the weighted harmonic mean: `t ↦ log (weightedHarmMean t x y)` is convex on
`[0, 1]` for `0 < x` and `0 < y`. -/
theorem convexOn_Icc_log_weightedHarmMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ log (weightedHarmMean t x y)) := by
  refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  let u : ℝ → ℝ := fun t ↦ weightedArithMean t x⁻¹ y⁻¹
  have hu₁ : u t₁ ∈ Ioi (0 : ℝ) := weightedArithMean_pos (inv_pos.mpr hx) (inv_pos.mpr hy) ht₁
  have hu₂ : u t₂ ∈ Ioi (0 : ℝ) := weightedArithMean_pos (inv_pos.mpr hx) (inv_pos.mpr hy) ht₂
  have hu_aff : u (a • t₁ + b • t₂) = a • u t₁ + b • u t₂ := by
    simp only [u, weightedArithMean, smul_eq_mul]
    linear_combination -hab * x⁻¹
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hu₁ hu₂ ha hb hab
  simp only [weightedHarmMean_eq_inv_weightedArithMean_inv, log_inv, smul_eq_mul] at hconc ⊢
  rw [show weightedArithMean (a * t₁ + b * t₂) x⁻¹ y⁻¹ = a * u t₁ + b * u t₂ from hu_aff]
  linarith

/-- Convexity of `t ↦ weightedHarmMean t x y` on `[0, 1]` for `0 < x` and `0 < y`. -/
theorem convexOn_Icc_weightedHarmMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ weightedHarmMean t x y) := by
  have hlog := convexOn_Icc_log_weightedHarmMean hx hy
  refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a • t₁ + b • t₂ ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 ht₁ ht₂ ha hb hab
  dsimp only
  calc weightedHarmMean (a • t₁ + b • t₂) x y
      = exp (log (weightedHarmMean (a • t₁ + b • t₂) x y)) :=
        (exp_log (weightedHarmMean_pos hx hy hcomb)).symm
    _ ≤ exp (a • log (weightedHarmMean t₁ x y) + b • log (weightedHarmMean t₂ x y)) :=
        exp_le_exp.mpr (hlog.2 ht₁ ht₂ ha hb hab)
    _ ≤ a • exp (log (weightedHarmMean t₁ x y)) + b • exp (log (weightedHarmMean t₂ x y)) :=
        convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
    _ = a • weightedHarmMean t₁ x y + b • weightedHarmMean t₂ x y := by
        rw [exp_log (weightedHarmMean_pos hx hy ht₁), exp_log (weightedHarmMean_pos hx hy ht₂)]

/-- Weighted Young inequality: the weighted geometric mean is at most the weighted arithmetic mean
for `0 ≤ x`, `0 ≤ y`, and `t ∈ [0, 1]`. -/
theorem weightedGeomMean_le_weightedArithMean {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    weightedGeomMean t x y ≤ weightedArithMean t x y := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [weightedGeomMean, zero_rpow (by linarith), zero_mul]
    exact weightedArithMean_nonneg le_rfl hy ht
  rcases eq_or_lt_of_le hy with rfl | hypos
  · rw [weightedGeomMean, zero_rpow ht0.ne', mul_zero]
    exact weightedArithMean_nonneg hxpos.le le_rfl ht
  have hconv := (convexOn_Icc_weightedGeomMean hxpos hypos).2
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa [weightedArithMean] using hconv

/-- Weighted geometric--harmonic mean inequality: `weightedHarmMean t x y ≤ weightedGeomMean t x y`
for `0 < x`, `0 < y`, and `t ∈ [0, 1]`. -/
theorem weightedHarmMean_le_weightedGeomMean {t x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    weightedHarmMean t x y ≤ weightedGeomMean t x y := by
  have hlog := (convexOn_Icc_log_weightedHarmMean hx hy).2
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, weightedHarmMean_zero,
    weightedHarmMean_one, ← log_weightedGeomMean hx hy] at hlog
  exact (log_le_log_iff (weightedHarmMean_pos hx hy ht) (weightedGeomMean_pos hx hy)).mp hlog

/-- Weighted arithmetic--harmonic mean inequality:
`weightedHarmMean t x y ≤ weightedArithMean t x y` for `0 < x`, `0 < y`, and `t ∈ [0, 1]`. -/
theorem weightedHarmMean_le_weightedArithMean {t x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    weightedHarmMean t x y ≤ weightedArithMean t x y :=
  (weightedHarmMean_le_weightedGeomMean hx hy ht).trans
    (weightedGeomMean_le_weightedArithMean hx.le hy.le ht)

/-- Unweighted geometric--arithmetic mean inequality for `0 ≤ x` and `0 ≤ y`. -/
theorem geomMean_le_arithMean {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    geomMean x y ≤ arithMean x y :=
  weightedGeomMean_le_weightedArithMean hx hy ⟨by norm_num, by norm_num⟩

/-- Unweighted harmonic--geometric mean inequality for `0 < x` and `0 < y`. -/
theorem harmMean_le_geomMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    harmMean x y ≤ geomMean x y :=
  weightedHarmMean_le_weightedGeomMean hx hy ⟨by norm_num, by norm_num⟩

/-- Unweighted harmonic--arithmetic mean inequality for `0 < x` and `0 < y`. -/
theorem harmMean_le_arithMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    harmMean x y ≤ arithMean x y :=
  weightedHarmMean_le_weightedArithMean hx hy ⟨by norm_num, by norm_num⟩

/-! ### Continuous functional calculus monotonicity for Hermitian matrices -/

/-- Monotonicity of the continuous functional calculus on Hermitian matrices: if `X` is Hermitian
and `f, g : ℝ → ℝ` are continuous functions satisfying `g t ≤ f t` for every `t ∈ spectrum ℝ X`,
then `cfc g X ≤ cfc f X` in the Loewner partial order. -/
theorem cfc_le_cfc_of_le_on_spectrum {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {X : Matrix n n 𝕜} (hX : X.IsHermitian) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ t ∈ spectrum ℝ X, g t ≤ f t) :
    cfc g X ≤ cfc f X :=
  (cfc_le_iff g f X hg.continuousOn hf.continuousOn hX.isSelfAdjoint).mpr hfg

/-- Finite-dimensional spectral monotonicity of the continuous functional calculus on Hermitian
matrices without global continuity assumptions, using finiteness of `spectrum ℝ X`. -/
theorem cfc_le_cfc_of_forall_spectrum {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {X : Matrix n n 𝕜} (hX : X.IsHermitian) {f g : ℝ → ℝ}
    (hfg : ∀ t ∈ spectrum ℝ X, g t ≤ f t) :
    cfc g X ≤ cfc f X := by
  have hcont : ∀ h : ℝ → ℝ, ContinuousOn h (spectrum ℝ X) := fun h ↦ by
    rw [hX.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range hX.eigenvalues).continuousOn _
  exact (cfc_le_iff g f X (hcont g) (hcont f) hX.isSelfAdjoint).mpr hfg

/-! ### Sababheh dyadic indices, sawtooth weights, and second-difference operators -/

/-- The coarse dyadic floor index `⌊2 ^ (j - 1) * ν⌋`. -/
noncomputable def sababhehK (j : ℕ) (ν : ℝ) : ℤ := ⌊(2 : ℝ) ^ (j - 1) * ν⌋

/-- Definitional unfolding lemma for `sababhehK`. -/
theorem sababhehK_def (j : ℕ) (ν : ℝ) : sababhehK j ν = ⌊(2 : ℝ) ^ (j - 1) * ν⌋ := rfl

/-- The fine dyadic floor index `⌊2 ^ j * ν⌋`. -/
noncomputable def sababhehR (j : ℕ) (ν : ℝ) : ℤ := ⌊(2 : ℝ) ^ j * ν⌋

/-- Definitional unfolding lemma for `sababhehR`. -/
theorem sababhehR_def (j : ℕ) (ν : ℝ) : sababhehR j ν = ⌊(2 : ℝ) ^ j * ν⌋ := rfl

/-- The Sababheh dyadic sawtooth weight
`(-1) ^ r * 2 ^ (j - 1) * ν + (-1) ^ (r + 1) * ⌊(r + 1) / 2⌋` with `r = sababhehR j ν`. -/
noncomputable def sababhehWeight (j : ℕ) (ν : ℝ) : ℝ :=
  (-1 : ℝ) ^ sababhehR j ν * (2 : ℝ) ^ (j - 1) * ν +
    (-1 : ℝ) ^ (sababhehR j ν + 1) * (⌊((sababhehR j ν : ℝ) + 1) / 2⌋ : ℝ)

/-- Definitional unfolding lemma for `sababhehWeight`. -/
theorem sababhehWeight_def (j : ℕ) (ν : ℝ) :
    sababhehWeight j ν =
      (-1 : ℝ) ^ sababhehR j ν * (2 : ℝ) ^ (j - 1) * ν +
        (-1 : ℝ) ^ (sababhehR j ν + 1) * (⌊((sababhehR j ν : ℝ) + 1) / 2⌋ : ℝ) := rfl

/-- The left dyadic endpoint weight `sababhehK j ν / 2 ^ (j - 1)`. -/
noncomputable def sababhehAlpha (j : ℕ) (ν : ℝ) : ℝ :=
  (sababhehK j ν : ℝ) / (2 : ℝ) ^ (j - 1)

/-- Definitional unfolding lemma for `sababhehAlpha`. -/
theorem sababhehAlpha_def (j : ℕ) (ν : ℝ) :
    sababhehAlpha j ν = (sababhehK j ν : ℝ) / (2 : ℝ) ^ (j - 1) := rfl

/-- The right dyadic endpoint weight `(sababhehK j ν + 1) / 2 ^ (j - 1)`. -/
noncomputable def sababhehBeta (j : ℕ) (ν : ℝ) : ℝ :=
  ((sababhehK j ν : ℝ) + 1) / (2 : ℝ) ^ (j - 1)

/-- Definitional unfolding lemma for `sababhehBeta`. -/
theorem sababhehBeta_def (j : ℕ) (ν : ℝ) :
    sababhehBeta j ν = ((sababhehK j ν : ℝ) + 1) / (2 : ℝ) ^ (j - 1) := rfl

/-- The dyadic midpoint weight `(2 * sababhehK j ν + 1) / 2 ^ j`. -/
noncomputable def sababhehGamma (j : ℕ) (ν : ℝ) : ℝ :=
  (2 * (sababhehK j ν : ℝ) + 1) / (2 : ℝ) ^ j

/-- Definitional unfolding lemma for `sababhehGamma`. -/
theorem sababhehGamma_def (j : ℕ) (ν : ℝ) :
    sababhehGamma j ν = (2 * (sababhehK j ν : ℝ) + 1) / (2 : ℝ) ^ j := rfl

/-- The left dyadic node `(1 - sababhehAlpha j ν) * a + sababhehAlpha j ν * b` in `[a, b]`. -/
noncomputable def sababhehNodeX (j : ℕ) (ν a b : ℝ) : ℝ :=
  (1 - sababhehAlpha j ν) * a + sababhehAlpha j ν * b

/-- Definitional unfolding lemma for `sababhehNodeX`. -/
theorem sababhehNodeX_def (j : ℕ) (ν a b : ℝ) :
    sababhehNodeX j ν a b = (1 - sababhehAlpha j ν) * a + sababhehAlpha j ν * b := rfl

/-- The right dyadic node `(1 - sababhehBeta j ν) * a + sababhehBeta j ν * b` in `[a, b]`. -/
noncomputable def sababhehNodeY (j : ℕ) (ν a b : ℝ) : ℝ :=
  (1 - sababhehBeta j ν) * a + sababhehBeta j ν * b

/-- Definitional unfolding lemma for `sababhehNodeY`. -/
theorem sababhehNodeY_def (j : ℕ) (ν a b : ℝ) :
    sababhehNodeY j ν a b = (1 - sababhehBeta j ν) * a + sababhehBeta j ν * b := rfl

/-- The midpoint dyadic node `(1 - sababhehGamma j ν) * a + sababhehGamma j ν * b` in `[a, b]`. -/
noncomputable def sababhehNodeZ (j : ℕ) (ν a b : ℝ) : ℝ :=
  (1 - sababhehGamma j ν) * a + sababhehGamma j ν * b

/-- Definitional unfolding lemma for `sababhehNodeZ`. -/
theorem sababhehNodeZ_def (j : ℕ) (ν a b : ℝ) :
    sababhehNodeZ j ν a b = (1 - sababhehGamma j ν) * a + sababhehGamma j ν * b := rfl

/-- The Sababheh dyadic second-difference operator
`f (sababhehNodeX j ν a b) + f (sababhehNodeY j ν a b) - 2 * f (sababhehNodeZ j ν a b)`. -/
noncomputable def sababhehDelta (f : ℝ → ℝ) (j : ℕ) (ν a b : ℝ) : ℝ :=
  f (sababhehNodeX j ν a b) + f (sababhehNodeY j ν a b) - 2 * f (sababhehNodeZ j ν a b)

/-- Definitional unfolding lemma for `sababhehDelta`. -/
theorem sababhehDelta_def (f : ℝ → ℝ) (j : ℕ) (ν a b : ℝ) :
    sababhehDelta f j ν a b =
      f (sababhehNodeX j ν a b) + f (sababhehNodeY j ν a b) - 2 * f (sababhehNodeZ j ν a b) := rfl

/-! #### Takagi nearest-integer bridge and properties of `sababhehWeight` -/

/-- Exact bridge between Sababheh's alternating floor formula and the nearest-integer distance:
for every `j ≥ 1` and `ν : ℝ`, `sababhehWeight j ν = distToInt (2 ^ (j - 1) * ν)`. -/
theorem sababhehWeight_eq_distToInt {j : ℕ} (hj : 1 ≤ j) (ν : ℝ) :
    sababhehWeight j ν = distToInt ((2 : ℝ) ^ (j - 1) * ν) := by
  set x : ℝ := (2 : ℝ) ^ (j - 1) * ν
  have h2x : (2 : ℝ) ^ j * ν = 2 * x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [Nat.add_sub_cancel, pow_succ', x]
    ring
  let k : ℤ := ⌊x⌋
  have hkx : (k : ℝ) ≤ x := Int.floor_le x
  have hxk1 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hfract : Int.fract x = x - k := rfl
  rw [sababhehWeight_def, sababhehR_def, h2x, mul_assoc ((-1 : ℝ) ^ ⌊2 * x⌋),
    show (2 : ℝ) ^ (j - 1) * ν = x from rfl, distToInt_eq_min_fract, hfract]
  by_cases hhalf : x - k < 1 / 2
  · have hr : ⌊2 * x⌋ = 2 * k := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hfl : ⌊(((2 * k : ℤ) : ℝ) + 1) / 2⌋ = k := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by
      rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), heven, zpow_one, one_mul]
    rw [hr, heven, hodd, hfl, min_eq_left (by linarith)]
    ring
  · push Not at hhalf
    have hr : ⌊2 * x⌋ = 2 * k + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hfl : ⌊(((2 * k + 1 : ℤ) : ℝ) + 1) / 2⌋ = k + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by
      rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), heven, zpow_one, one_mul]
    have heven2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      rw [zpow_add₀ (by norm_num), hodd, zpow_one]
      norm_num
    rw [hr, hodd, heven2, hfl, min_eq_right (by linarith)]
    push_cast
    ring

/-- Nonnegativity of `sababhehWeight j ν` for `1 ≤ j`. -/
theorem sababhehWeight_nonneg {j : ℕ} (hj : 1 ≤ j) (ν : ℝ) : 0 ≤ sababhehWeight j ν := by
  rw [sababhehWeight_eq_distToInt hj]
  exact distToInt_nonneg _

/-- Sharp upper bound `sababhehWeight j ν ≤ 1 / 2` for `1 ≤ j`. -/
theorem sababhehWeight_le_half {j : ℕ} (hj : 1 ≤ j) (ν : ℝ) : sababhehWeight j ν ≤ 1 / 2 := by
  rw [sababhehWeight_eq_distToInt hj]
  exact distToInt_le_half _

/-- Integer-shift invariance of `sababhehWeight j` for `1 ≤ j`. -/
theorem sababhehWeight_add_intCast {j : ℕ} (hj : 1 ≤ j) (ν : ℝ) (m : ℤ) :
    sababhehWeight j (ν + m) = sababhehWeight j ν := by
  rw [sababhehWeight_eq_distToInt hj, sababhehWeight_eq_distToInt hj, mul_add,
    show (2 : ℝ) ^ (j - 1) * (m : ℝ) = (((2 ^ (j - 1) : ℕ) * m : ℤ) : ℝ) by push_cast; ring,
    distToInt_add_intCast]

/-- Periodicity of `sababhehWeight j` with period `1` for `1 ≤ j`. -/
theorem sababhehWeight_periodic {j : ℕ} (hj : 1 ≤ j) :
    Function.Periodic (sababhehWeight j) 1 := fun ν ↦ by
  simpa only [Int.cast_one] using sababhehWeight_add_intCast hj ν 1

/-- Periodicity identity `sababhehWeight j (1 - 2 * ν) = sababhehWeight j (2 - 2 * ν)` for
`1 ≤ j`. -/
theorem sababhehWeight_one_sub_two_mul_eq {j : ℕ} (hj : 1 ≤ j) (ν : ℝ) :
    sababhehWeight j (1 - 2 * ν) = sababhehWeight j (2 - 2 * ν) := by
  rw [show (2 : ℝ) - 2 * ν = (1 - 2 * ν) + 1 by ring, sababhehWeight_periodic hj]

/-- Evenness of `sababhehWeight j` for `1 ≤ j`. -/
theorem sababhehWeight_neg {j : ℕ} (hj : 1 ≤ j) (ν : ℝ) :
    sababhehWeight j (-ν) = sababhehWeight j ν := by
  rw [sababhehWeight_eq_distToInt hj, sababhehWeight_eq_distToInt hj, mul_neg, distToInt_neg]

/-- Symmetry of `sababhehWeight j` under `ν ↦ 1 - ν` for `1 ≤ j`. -/
theorem sababhehWeight_one_sub {j : ℕ} (hj : 1 ≤ j) (ν : ℝ) :
    sababhehWeight j (1 - ν) = sababhehWeight j ν := by
  rw [show (1 : ℝ) - ν = -ν + (1 : ℤ) by push_cast; ring,
    sababhehWeight_add_intCast hj, sababhehWeight_neg hj]

/-- At `ν = 0`, `sababhehWeight j 0 = 0` for `1 ≤ j`. -/
theorem sababhehWeight_zero {j : ℕ} (hj : 1 ≤ j) : sababhehWeight j 0 = 0 := by
  rw [sababhehWeight_eq_distToInt hj, mul_zero, distToInt_zero]

/-- At `ν = 1`, `sababhehWeight j 1 = 0` for `1 ≤ j`. -/
theorem sababhehWeight_one {j : ℕ} (hj : 1 ≤ j) : sababhehWeight j 1 = 0 := by
  simpa only [zero_add] using sababhehWeight_periodic hj 0 |>.trans (sababhehWeight_zero hj)

/-- At any dyadic rational `m / 2 ^ k` with `k < j`, the weight `sababhehWeight j` vanishes. -/
theorem sababhehWeight_dyadic {j k : ℕ} (hjk : k < j) (m : ℤ) :
    sababhehWeight j ((m : ℝ) / (2 : ℝ) ^ k) = 0 := by
  have hj : 1 ≤ j := Nat.one_le_of_lt hjk
  have hle : k ≤ j - 1 := Nat.le_sub_one_of_lt hjk
  rw [sababhehWeight_eq_distToInt hj]
  have hpow : (2 : ℝ) ^ (j - 1) * ((m : ℝ) / (2 : ℝ) ^ k) =
      (((2 ^ (j - 1 - k) : ℕ) * m : ℤ) : ℝ) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hsub : j - 1 - k = d := by omega
    rw [hsub, hd, pow_add]
    push_cast
    field_simp
  rw [hpow, distToInt_intCast]

/-- On `[0, 1 / 2]`, the first weight satisfies `sababhehWeight 1 ν = ν`. -/
theorem sababhehWeight_one_of_le_half {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) (1 / 2)) :
    sababhehWeight 1 ν = ν := by
  rw [sababhehWeight_eq_distToInt le_rfl]
  simpa using distToInt_eq_of_mem_Icc_zero_half hν

/-- On `[1 / 2, 1]`, the first weight satisfies `sababhehWeight 1 ν = 1 - ν`. -/
theorem sababhehWeight_one_of_half_le {ν : ℝ} (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    sababhehWeight 1 ν = 1 - ν := by
  rw [sababhehWeight_eq_distToInt le_rfl]
  simpa using distToInt_eq_of_mem_Icc_half_one hν

/-- On `[0, 1]`, the first weight equals `min ν (1 - ν)`. -/
theorem sababhehWeight_one_eq_min {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    sababhehWeight 1 ν = min ν (1 - ν) := by
  by_cases h : ν ≤ 1 / 2
  · rw [sababhehWeight_one_of_le_half ⟨hν.1, h⟩, min_eq_left (by linarith)]
  · push Not at h
    rw [sababhehWeight_one_of_half_le ⟨h.le, hν.2⟩, min_eq_right (by linarith)]

/-- Continuity of `sababhehWeight j` on `ℝ` for `1 ≤ j`. -/
theorem continuous_sababhehWeight {j : ℕ} (hj : 1 ≤ j) : Continuous (sababhehWeight j) := by
  have h : sababhehWeight j = fun ν ↦ distToInt ((2 : ℝ) ^ (j - 1) * ν) :=
    funext (sababhehWeight_eq_distToInt hj)
  rw [h]
  exact continuous_distToInt.comp (continuous_const.mul continuous_id)

/-! #### Dyadic nodes and second-difference properties -/

@[simp, grind =]
theorem sababhehNodeX_zero_one (j : ℕ) (ν : ℝ) : sababhehNodeX j ν 0 1 = sababhehAlpha j ν := by
  simp [sababhehNodeX]

@[simp, grind =]
theorem sababhehNodeY_zero_one (j : ℕ) (ν : ℝ) : sababhehNodeY j ν 0 1 = sababhehBeta j ν := by
  simp [sababhehNodeY]

@[simp, grind =]
theorem sababhehNodeZ_zero_one (j : ℕ) (ν : ℝ) : sababhehNodeZ j ν 0 1 = sababhehGamma j ν := by
  simp [sababhehNodeZ]

/-- Unit-interval specialization of `sababhehDelta`. -/
theorem sababhehDelta_zero_one (f : ℝ → ℝ) (j : ℕ) (ν : ℝ) :
    sababhehDelta f j ν 0 1 =
      f (sababhehAlpha j ν) + f (sababhehBeta j ν) - 2 * f (sababhehGamma j ν) := by
  simp [sababhehDelta]

/-- For `1 ≤ j`, `sababhehGamma j ν` is the midpoint of `sababhehAlpha j ν` and
`sababhehBeta j ν`. -/
theorem sababhehGamma_eq_midpoint {j : ℕ} (hj : 1 ≤ j) (ν : ℝ) :
    sababhehGamma j ν = (sababhehAlpha j ν + sababhehBeta j ν) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [sababhehGamma_def, sababhehAlpha_def, sababhehBeta_def, Nat.add_sub_cancel, pow_succ]
  ring

/-- For `1 ≤ j`, `sababhehNodeZ j ν a b` is the midpoint of `sababhehNodeX j ν a b` and
`sababhehNodeY j ν a b`. -/
theorem sababhehNodeZ_eq_midpoint {j : ℕ} (hj : 1 ≤ j) (ν a b : ℝ) :
    sababhehNodeZ j ν a b = (sababhehNodeX j ν a b + sababhehNodeY j ν a b) / 2 := by
  rw [sababhehNodeZ_def, sababhehNodeX_def, sababhehNodeY_def, sababhehGamma_eq_midpoint hj ν]
  ring

/-- Nonnegativity and upper bound of `sababhehK j ν` for `0 ≤ ν < 1`. -/
theorem sababhehK_nonneg {j : ℕ} {ν : ℝ} (hν0 : 0 ≤ ν) : 0 ≤ sababhehK j ν :=
  Int.floor_nonneg.mpr (mul_nonneg (by positivity) hν0)

/-- Strict upper bound `sababhehK j ν < 2 ^ (j - 1)` for `ν < 1`. -/
theorem sababhehK_lt_two_pow {j : ℕ} {ν : ℝ} (hν1 : ν < 1) :
    sababhehK j ν < (2 : ℤ) ^ (j - 1) := by
  rw [sababhehK_def, Int.floor_lt, Int.cast_pow, Int.cast_ofNat]
  exact mul_lt_of_lt_one_right (by positivity) hν1

/-- Membership `sababhehAlpha j ν ∈ [0, 1]` for `0 ≤ ν < 1`. -/
theorem sababhehAlpha_mem_Icc {j : ℕ} {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    sababhehAlpha j ν ∈ Icc (0 : ℝ) 1 := by
  have hk0 : (0 : ℝ) ≤ sababhehK j ν := by exact_mod_cast sababhehK_nonneg hν0
  have hk1 : (sababhehK j ν : ℝ) ≤ (2 : ℝ) ^ (j - 1) := by
    exact_mod_cast (sababhehK_lt_two_pow hν1).le
  rw [sababhehAlpha_def]
  exact ⟨div_nonneg hk0 (by positivity), (div_le_one (by positivity)).mpr hk1⟩

/-- Membership `sababhehBeta j ν ∈ [0, 1]` for `0 ≤ ν < 1`. -/
theorem sababhehBeta_mem_Icc {j : ℕ} {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    sababhehBeta j ν ∈ Icc (0 : ℝ) 1 := by
  have hk0 : (0 : ℝ) ≤ (sababhehK j ν : ℝ) + 1 := by
    have : (0 : ℝ) ≤ sababhehK j ν := by exact_mod_cast sababhehK_nonneg hν0
    linarith
  have hk1 : (sababhehK j ν : ℝ) + 1 ≤ (2 : ℝ) ^ (j - 1) := by
    have hlt := sababhehK_lt_two_pow (j := j) hν1
    exact_mod_cast Int.add_one_le_iff.mpr hlt
  rw [sababhehBeta_def]
  exact ⟨div_nonneg hk0 (by positivity), (div_le_one (by positivity)).mpr hk1⟩

/-- Membership `sababhehGamma j ν ∈ [0, 1]` for `1 ≤ j` and `0 ≤ ν < 1`. -/
theorem sababhehGamma_mem_Icc {j : ℕ} (hj : 1 ≤ j) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    sababhehGamma j ν ∈ Icc (0 : ℝ) 1 := by
  have hα := sababhehAlpha_mem_Icc (j := j) hν0 hν1
  have hβ := sababhehBeta_mem_Icc (j := j) hν0 hν1
  rw [sababhehGamma_eq_midpoint hj]
  exact ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩

/-- Membership `sababhehNodeX j ν a b ∈ [a, b]` for `a ≤ b` and `0 ≤ ν < 1`. -/
theorem sababhehNodeX_mem_Icc {j : ℕ} {ν a b : ℝ} (hab : a ≤ b) (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    sababhehNodeX j ν a b ∈ Icc a b :=
  weightedArithMean_mem_Icc hab (sababhehAlpha_mem_Icc hν0 hν1)

/-- Membership `sababhehNodeY j ν a b ∈ [a, b]` for `a ≤ b` and `0 ≤ ν < 1`. -/
theorem sababhehNodeY_mem_Icc {j : ℕ} {ν a b : ℝ} (hab : a ≤ b) (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    sababhehNodeY j ν a b ∈ Icc a b :=
  weightedArithMean_mem_Icc hab (sababhehBeta_mem_Icc hν0 hν1)

/-- Membership `sababhehNodeZ j ν a b ∈ [a, b]` for `a ≤ b`, `1 ≤ j`, and `0 ≤ ν < 1`. -/
theorem sababhehNodeZ_mem_Icc {j : ℕ} (hj : 1 ≤ j) {ν a b : ℝ} (hab : a ≤ b)
    (hν0 : 0 ≤ ν) (hν1 : ν < 1) :
    sababhehNodeZ j ν a b ∈ Icc a b :=
  weightedArithMean_mem_Icc hab (sababhehGamma_mem_Icc hj hν0 hν1)

/-- Affine reparametrization identity for `sababhehDelta`: pulling `f` back along the segment
parametrization `t ↦ (1 - t) * a + t * b` transports `[c, d]` to the corresponding subsegment of
`[a, b]`. -/
theorem sababhehDelta_comp_affine (f : ℝ → ℝ) (j : ℕ) (ν a b c d : ℝ) :
    sababhehDelta (fun t ↦ f ((1 - t) * a + t * b)) j ν c d =
      sababhehDelta f j ν ((1 - c) * a + c * b) ((1 - d) * a + d * b) := by
  have hx : (1 - sababhehNodeX j ν c d) * a + sababhehNodeX j ν c d * b =
      sababhehNodeX j ν ((1 - c) * a + c * b) ((1 - d) * a + d * b) := by
    simp only [sababhehNodeX_def]
    ring
  have hy : (1 - sababhehNodeY j ν c d) * a + sababhehNodeY j ν c d * b =
      sababhehNodeY j ν ((1 - c) * a + c * b) ((1 - d) * a + d * b) := by
    simp only [sababhehNodeY_def]
    ring
  have hz : (1 - sababhehNodeZ j ν c d) * a + sababhehNodeZ j ν c d * b =
      sababhehNodeZ j ν ((1 - c) * a + c * b) ((1 - d) * a + d * b) := by
    simp only [sababhehNodeZ_def]
    ring
  simp only [sababhehDelta_def, hx, hy, hz]

/-- Specialization of `sababhehDelta_comp_affine` reducing `sababhehDelta f j ν a b` to the unit
interval `[0, 1]`. -/
theorem sababhehDelta_comp_unit (f : ℝ → ℝ) (j : ℕ) (ν a b : ℝ) :
    sababhehDelta (fun t ↦ f ((1 - t) * a + t * b)) j ν 0 1 = sababhehDelta f j ν a b := by
  simpa using sababhehDelta_comp_affine f j ν a b 0 1

/-- For `0 ≤ ν < 1`, the level-`1` second difference `sababhehDelta f 1 ν a b` equals the full
interval midpoint difference `f a + f b - 2 * f ((a + b) / 2)`. -/
theorem sababhehDelta_one_of_lt_one (f : ℝ → ℝ) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) (a b : ℝ) :
    sababhehDelta f 1 ν a b = f a + f b - 2 * f ((a + b) / 2) := by
  have hk : sababhehK 1 ν = 0 := by
    rw [sababhehK_def, Nat.sub_self, pow_zero, one_mul]
    exact Int.floor_eq_iff.mpr ⟨by simpa using hν0, by simpa using hν1⟩
  have hx : sababhehNodeX 1 ν a b = a := by
    simp [sababhehNodeX_def, sababhehAlpha_def, hk]
  have hy : sababhehNodeY 1 ν a b = b := by
    simp [sababhehNodeY_def, sababhehBeta_def, hk]
  have hz : sababhehNodeZ 1 ν a b = (a + b) / 2 := by
    rw [sababhehNodeZ_def, sababhehGamma_def, hk]
    ring
  rw [sababhehDelta_def, hx, hy, hz]

end Papers.arxiv_1606_06845
