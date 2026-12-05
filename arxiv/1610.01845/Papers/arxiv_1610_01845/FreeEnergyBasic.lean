module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. V. Kozitsky, M. P. Kozlovskii, O. A.
   Dobush, "A phase transition in a Curie-Weiss system with binary interactions",
   arXiv:1610.01845 (v4), https://arxiv.org/abs/1610.01845, DOI:
   https://doi.org/10.5488/CMP.23.23502. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Cell Moments, Free Energy, Analyticity, and Gibbs Phases (`arXiv:1610.01845v4`)

Formalization of the single-cell generating sums, free-energy landscape, analyticity in
thermodynamic parameters, upper bounds, global maxima, critical points, and single-cell and
infinite-product Gibbs phases from Yu. V. Kozitsky, M. P. Kozlovskii, and O. A. Dobush,
*A phase transition in a Curie-Weiss system with binary interactions* (`arXiv:1610.01845v4`).

## Main declarations

- **Cell-moment sums and free energy**:
  `cellMomentSum`, `cellMomentSumC`, `phi`, `phi₁`, `phi₂`, `phi₁C`, `phi₂C`, `singleCellZ`,
  `singleCellZ₁`, `singleCellZ₂`, `freeEnergy`, `freeEnergyDeriv₁`, `freeEnergyDeriv₂`.
- **Summability, positivity, derivatives, smoothness, and analyticity**:
  `summable_cellMomentSum`, `summable_cellMomentSumC`, `one_le_cellMomentSum_zero`,
  `pos_cellMomentSum`, `one_le_singleCellZ`, `pos_singleCellZ`, `pos_singleCellZ₁`,
  `pos_singleCellZ₂`, `hasDerivAt_cellMomentSum`, `hasDerivAt_cellMomentSumC`,
  `analyticOnNhd_cellMomentSumC`, `analyticOnNhd_cellMomentSum`,
  `analyticOnNhd_cellMomentSum_triple`, `analyticOnNhd_phi`, `analyticOnNhd_phi₁`,
  `analyticOnNhd_phi₂`, `analyticOnNhd_freeEnergy`, `analyticOnNhd_freeEnergyDeriv₁`,
  `analyticOnNhd_freeEnergyDeriv₂`, `contDiffOn_cellMomentSum`, `contDiffOn_phi`,
  `contDiffOn_phi₁`, `contDiffOn_phi₂`, `contDiffOn_freeEnergy`, `contDiffOn_freeEnergyDeriv₁`,
  `contDiffOn_freeEnergyDeriv₂`, `hasDerivAt_phi`, `hasDerivAt_phi₁`, `hasDerivAt_freeEnergy`,
  `hasDerivAt_freeEnergyDeriv₁`, `hasDerivAt_freeEnergyDeriv₁_mu`, `deriv_freeEnergyDeriv₁_mu`.
- **Double-sum variance identity**:
  `phi₂_eq_doubleSum`, `freeEnergyDeriv₂_eq_neg_inv_add_doubleSum`, `pos_phi₂`,
  `pos_deriv_freeEnergyDeriv₁_mu`.
- **Upper bounds, global maxima, and Gibbs measures**:
  `phi_le`, `freeEnergy_le`, `freeEnergy_le_of_bounds`,
  `exists_uniform_quadratic_bound_freeEnergy`, `tendsto_freeEnergy_cocompact`,
  `exists_isMaxOn_freeEnergy`, `freeEnergyDeriv₁_eq_zero_of_isMaxOn`,
  `exists_freeEnergyDeriv₁_eq_zero`, `pos_of_freeEnergyDeriv₁_eq_zero`, `singleCellGibbs`,
  `prodCellGibbs`, `isProbabilityMeasure_singleCellGibbs`, `isProbabilityMeasure_prodCellGibbs`,
  `singleCellGibbs_apply_singleton`, `singleCellGibbs_real_singleton`,
  `tsum_nat_mul_singleCellGibbs_eq`, `tsum_nat_mul_singleCellGibbs_eq_div`,
  `injOn_singleCellGibbs`, `injOn_singleCellGibbs_crit`, `injOn_prodCellGibbs`,
  `injOn_prodCellGibbs_crit`.

## Source correspondence

- `Dobush_cor.tex`:
  - Eqs. `(2.14)`–`(2.15)`: `freeEnergy`, `singleCellZ`.
  - Eq. `(2.17)` and Remark 2.1(b): `freeEnergy_le`, `exists_isMaxOn_freeEnergy`,
    `freeEnergyDeriv₁_eq_zero_of_isMaxOn`.
  - Eqs. `(2.18)`–`(2.19)` and Remark 2.2: `freeEnergyDeriv₁`, `singleCellZ₁`,
    `exists_freeEnergyDeriv₁_eq_zero`, `pos_of_freeEnergyDeriv₁_eq_zero`.
  - Eqs. `(2.20)` and `(2.23)`: `freeEnergyDeriv₂`, `freeEnergyDeriv₂_eq_neg_inv_add_doubleSum`.
  - Eqs. `(2.21)`–`(2.22)` and `(2.26)`: `singleCellGibbs`, `prodCellGibbs`,
    `tsum_nat_mul_singleCellGibbs_eq`, `tsum_nat_mul_singleCellGibbs_eq_div`.
  - Eqs. `(2.29)`–`(2.30)` and `(2.34)`: `phi`, `phi₁`, `phi₂`, `phi_le`, `phi₂_eq_doubleSum`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_1610_01845
/-! ### 1. Cell-moment sums and free-energy definitions -/

/-- The `k`-th unnormalized cell-moment sum `∑' n, n^k * v^n / n! * exp (x*n - (a*p/2)*n^2)`. -/
@[expose]
def cellMomentSum (k : ℕ) (a v x p : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ k * v ^ n / (n.factorial : ℝ) *
    Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2)

/-- Unfolding formula for `cellMomentSum`. -/
theorem cellMomentSum_def (k : ℕ) (a v x p : ℝ) :
    cellMomentSum k a v x p = ∑' n : ℕ, (n : ℝ) ^ k * v ^ n / (n.factorial : ℝ) *
      Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2) := rfl

/-- Complex extension of `cellMomentSum` to complex parameter `z`. -/
@[expose]
def cellMomentSumC (k : ℕ) (a v : ℝ) (z : ℂ) (p : ℝ) : ℂ :=
  ∑' n : ℕ, (n : ℂ) ^ k * (v : ℂ) ^ n / (n.factorial : ℂ) *
    Complex.exp (z * n - ((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2)

/-- Unfolding formula for `cellMomentSumC`. -/
theorem cellMomentSumC_def (k : ℕ) (a v : ℝ) (z : ℂ) (p : ℝ) :
    cellMomentSumC k a v z p = ∑' n : ℕ, (n : ℂ) ^ k * (v : ℂ) ^ n / (n.factorial : ℂ) *
      Complex.exp (z * n - ((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2) := rfl

@[simp] theorem cellMomentSumC_ofReal (k : ℕ) (a v x p : ℝ) :
    cellMomentSumC k a v (x : ℂ) p = (cellMomentSum k a v x p : ℂ) := by
  rw [cellMomentSumC_def, cellMomentSum_def, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by push_cast; rfl

/-- Single-cell cumulant generating function `log (cellMomentSum 0 a v x p)`. -/
@[expose]
def phi (a v x p : ℝ) : ℝ := Real.log (cellMomentSum 0 a v x p)

/-- Unfolding formula for `phi`. -/
theorem phi_def (a v x p : ℝ) : phi a v x p = Real.log (cellMomentSum 0 a v x p) := rfl

/-- First derivative of `phi` with respect to `x`: ratio `K₁ / K`. -/
@[expose]
def phi₁ (a v x p : ℝ) : ℝ := cellMomentSum 1 a v x p / cellMomentSum 0 a v x p

/-- Unfolding formula for `phi₁`. -/
theorem phi₁_def (a v x p : ℝ) :
    phi₁ a v x p = cellMomentSum 1 a v x p / cellMomentSum 0 a v x p := rfl

/-- Second derivative of `phi` with respect to `x`: cell-occupation variance. -/
@[expose]
def phi₂ (a v x p : ℝ) : ℝ :=
  cellMomentSum 2 a v x p / cellMomentSum 0 a v x p -
    (cellMomentSum 1 a v x p / cellMomentSum 0 a v x p) ^ 2

/-- Unfolding formula for `phi₂`. -/
theorem phi₂_def (a v x p : ℝ) :
    phi₂ a v x p = cellMomentSum 2 a v x p / cellMomentSum 0 a v x p -
      (cellMomentSum 1 a v x p / cellMomentSum 0 a v x p) ^ 2 := rfl

/-- Complex extension of `phi₁` to complex argument `z`. -/
@[expose]
def phi₁C (a v : ℝ) (z : ℂ) (p : ℝ) : ℂ :=
  cellMomentSumC 1 a v z p / cellMomentSumC 0 a v z p

/-- Unfolding formula for `phi₁C`. -/
theorem phi₁C_def (a v : ℝ) (z : ℂ) (p : ℝ) :
    phi₁C a v z p = cellMomentSumC 1 a v z p / cellMomentSumC 0 a v z p := rfl

@[simp] theorem phi₁C_ofReal (a v x p : ℝ) : phi₁C a v (x : ℂ) p = (phi₁ a v x p : ℂ) := by
  simp [phi₁C_def, phi₁_def]

/-- Complex extension of `phi₂` to complex argument `z`. -/
@[expose]
def phi₂C (a v : ℝ) (z : ℂ) (p : ℝ) : ℂ :=
  cellMomentSumC 2 a v z p / cellMomentSumC 0 a v z p -
    (cellMomentSumC 1 a v z p / cellMomentSumC 0 a v z p) ^ 2

/-- Unfolding formula for `phi₂C`. -/
theorem phi₂C_def (a v : ℝ) (z : ℂ) (p : ℝ) :
    phi₂C a v z p = cellMomentSumC 2 a v z p / cellMomentSumC 0 a v z p -
      (cellMomentSumC 1 a v z p / cellMomentSumC 0 a v z p) ^ 2 := rfl

@[simp] theorem phi₂C_ofReal (a v x p : ℝ) : phi₂C a v (x : ℂ) p = (phi₂ a v x p : ℂ) := by
  simp [phi₂C_def, phi₂_def]

/-- Single-cell partition sum `K(y, p, μ)` at effective chemical potential `y + μ`. -/
@[expose]
def singleCellZ (a v y p μ : ℝ) : ℝ := cellMomentSum 0 a v (y + μ) p

/-- Unfolding formula for `singleCellZ`. -/
theorem singleCellZ_def (a v y p μ : ℝ) :
    singleCellZ a v y p μ = cellMomentSum 0 a v (y + μ) p := rfl

/-- First-moment single-cell partition sum `K₁(y, p, μ)`. -/
@[expose]
def singleCellZ₁ (a v y p μ : ℝ) : ℝ := cellMomentSum 1 a v (y + μ) p

/-- Unfolding formula for `singleCellZ₁`. -/
theorem singleCellZ₁_def (a v y p μ : ℝ) :
    singleCellZ₁ a v y p μ = cellMomentSum 1 a v (y + μ) p := rfl

/-- Second-moment single-cell partition sum `K₂(y, p, μ)`. -/
@[expose]
def singleCellZ₂ (a v y p μ : ℝ) : ℝ := cellMomentSum 2 a v (y + μ) p

/-- Unfolding formula for `singleCellZ₂`. -/
theorem singleCellZ₂_def (a v y p μ : ℝ) :
    singleCellZ₂ a v y p μ = cellMomentSum 2 a v (y + μ) p := rfl

/-- Free energy function `E(y, p, μ) = -y^2 / (2*p) + log (K(y, p, μ))`. -/
@[expose]
def freeEnergy (a v y p μ : ℝ) : ℝ := -(y ^ 2) / (2 * p) + Real.log (singleCellZ a v y p μ)

/-- Unfolding formula for `freeEnergy`. -/
theorem freeEnergy_def (a v y p μ : ℝ) :
    freeEnergy a v y p μ = -(y ^ 2) / (2 * p) + Real.log (singleCellZ a v y p μ) := rfl

/-- Rewrites `freeEnergy` in terms of `phi`. -/
theorem freeEnergy_eq_neg_add_phi (a v y p μ : ℝ) :
    freeEnergy a v y p μ = -(y ^ 2) / (2 * p) + phi a v (y + μ) p := rfl

/-- First partial derivative `E₁(y, p, μ) = -y / p + K₁ / K` of `freeEnergy` in `y`. -/
@[expose]
def freeEnergyDeriv₁ (a v y p μ : ℝ) : ℝ :=
  -(y / p) + singleCellZ₁ a v y p μ / singleCellZ a v y p μ

/-- Unfolding formula for `freeEnergyDeriv₁`. -/
theorem freeEnergyDeriv₁_def (a v y p μ : ℝ) :
    freeEnergyDeriv₁ a v y p μ = -(y / p) + singleCellZ₁ a v y p μ / singleCellZ a v y p μ := rfl

/-- Rewrites `freeEnergyDeriv₁` in terms of `phi₁`. -/
theorem freeEnergyDeriv₁_eq_neg_add_phi₁ (a v y p μ : ℝ) :
    freeEnergyDeriv₁ a v y p μ = -(y / p) + phi₁ a v (y + μ) p := rfl

/-- Second partial derivative `E₂(y, p, μ) = -1 / p + phi₂` of `freeEnergy` in `y`. -/
@[expose]
def freeEnergyDeriv₂ (a v y p μ : ℝ) : ℝ := -(1 / p) + phi₂ a v (y + μ) p

/-- Unfolding formula for `freeEnergyDeriv₂`. -/
theorem freeEnergyDeriv₂_def (a v y p μ : ℝ) :
    freeEnergyDeriv₂ a v y p μ = -(1 / p) + phi₂ a v (y + μ) p := rfl

/-! ### 2. Summability, positivity, derivatives, smoothness, and analyticity -/

private lemma summable_pow_mul_pow_div_factorial_mul_exp (k : ℕ) (r R : ℝ) (hr : 0 ≤ r) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n / (n.factorial : ℝ) * Real.exp (R * n) := by
  refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((Real.summable_pow_div_factorial (r * Real.exp (R + 1))).mul_left (k.factorial : ℝ))
  have h1 : (n : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
    (Finset.single_le_sum (f := fun i : ℕ ↦ (n : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (k + 1))
  have hk : (n : ℝ) ^ k ≤ (k.factorial : ℝ) * (Real.exp 1) ^ n := by
    rw [div_le_iff₀ (by positivity), show Real.exp (n : ℝ) = (Real.exp 1) ^ n by
      rw [← Real.exp_nat_mul, mul_one], mul_comm] at h1
    exact h1
  have hexp : Real.exp (R * n) * (Real.exp 1) ^ n = (Real.exp (R + 1)) ^ n := by
    rw [← Real.exp_nat_mul 1 n, ← Real.exp_add, ← Real.exp_nat_mul (R + 1) n]; congr 1; ring
  calc (n : ℝ) ^ k * r ^ n / (n.factorial : ℝ) * Real.exp (R * n)
      ≤ ((k.factorial : ℝ) * (Real.exp 1) ^ n) * r ^ n / (n.factorial : ℝ) *
          Real.exp (R * n) := by gcongr
    _ = (k.factorial : ℝ) * ((r * Real.exp (R + 1)) ^ n / (n.factorial : ℝ)) := by
        rw [mul_pow, ← hexp]; ring

private lemma norm_cellTermC_le (k : ℕ) (a v R : ℝ) {z p : ℂ}
    (hz : z.re ≤ R) (hp : 0 ≤ a * p.re) (n : ℕ) :
    ‖(n : ℂ) ^ k * (v : ℂ) ^ n / (n.factorial : ℂ) *
        Complex.exp (z * n - (a : ℂ) * p / 2 * (n : ℂ) ^ 2)‖ ≤
      (n : ℝ) ^ k * |v| ^ n / (n.factorial : ℝ) * Real.exp (R * n) := by
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_exp]
  have hnp : ((n : ℂ) ^ 2) = (((n ^ 2 : ℕ) : ℝ) : ℂ) := by norm_cast
  have hre : (z * n - (a : ℂ) * p / 2 * (n : ℂ) ^ 2).re ≤ R * n := by
    rw [hnp]
    simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, zero_mul]
    linarith [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg n),
      show 0 ≤ a * p.re / 2 * ((n ^ 2 : ℕ) : ℝ) by positivity]
  have hexp : Real.exp (z * n - (a : ℂ) * p / 2 * (n : ℂ) ^ 2).re ≤ Real.exp (R * n) :=
    Real.exp_le_exp.mpr hre
  gcongr

/-- Summability of the real cell-moment series for `0 ≤ a * p`. -/
theorem summable_cellMomentSum (k : ℕ) {a v p : ℝ} (hap : 0 ≤ a * p) (x : ℝ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * v ^ n / (n.factorial : ℝ) *
      Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2) := by
  refine .of_norm_bounded (summable_pow_mul_pow_div_factorial_mul_exp k |v| x (abs_nonneg v))
    fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, Nat.abs_cast,
    Nat.abs_cast, Real.abs_exp]
  have hexp : Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2) ≤ Real.exp (x * n) :=
    Real.exp_le_exp.mpr (by linarith [show 0 ≤ (a * p / 2) * (n : ℝ) ^ 2 by positivity])
  gcongr

/-- Summability of the complex cell-moment series for `0 ≤ a * p`. -/
theorem summable_cellMomentSumC (k : ℕ) {a v p : ℝ} (hap : 0 ≤ a * p) (z : ℂ) :
    Summable fun n : ℕ ↦ (n : ℂ) ^ k * (v : ℂ) ^ n / (n.factorial : ℂ) *
      Complex.exp (z * n - ((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2) := by
  refine .of_norm_bounded
    (summable_pow_mul_pow_div_factorial_mul_exp k |v| z.re (abs_nonneg v)) fun n ↦ ?_
  have h := norm_cellTermC_le k a v z.re (p := (p : ℂ)) le_rfl (by simpa using hap) n
  have hcast : ((a * p / 2 : ℝ) : ℂ) = (a : ℂ) * (p : ℂ) / 2 := by push_cast; rfl
  simpa [hcast] using h

/-- Lower bound `1 ≤ cellMomentSum 0 a v x p` when `0 ≤ v` and `0 ≤ a * p`. -/
theorem one_le_cellMomentSum_zero {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) (x : ℝ) :
    1 ≤ cellMomentSum 0 a v x p := by
  simpa [cellMomentSum_def] using
    (summable_cellMomentSum 0 hap x).le_tsum 0 fun n _ ↦ by positivity

/-- Strict positivity of `cellMomentSum k a v x p` for `0 < v` and `0 ≤ a * p`. -/
theorem pos_cellMomentSum (k : ℕ) {a v p : ℝ} (hv : 0 < v) (hap : 0 ≤ a * p) (x : ℝ) :
    0 < cellMomentSum k a v x p := by
  rw [cellMomentSum_def]
  exact lt_of_lt_of_le (by positivity : 0 < ((1 : ℕ) : ℝ) ^ k * v ^ 1 /
    ((1 : ℕ).factorial : ℝ) * Real.exp (x * ((1 : ℕ) : ℝ) -
      (a * p / 2) * ((1 : ℕ) : ℝ) ^ 2))
    ((summable_cellMomentSum k hap x).le_tsum 1 fun n _ ↦ by positivity)

/-- Lower bound `1 ≤ singleCellZ a v y p μ` when `0 < a`, `0 ≤ v`, `0 < p`. -/
theorem one_le_singleCellZ {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hp : 0 < p) (y μ : ℝ) :
    1 ≤ singleCellZ a v y p μ := one_le_cellMomentSum_zero hv (mul_pos ha hp).le (y + μ)

/-- Strict positivity of `singleCellZ` for `0 < a`, `0 ≤ v`, `0 < p`. -/
theorem pos_singleCellZ {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hp : 0 < p) (y μ : ℝ) :
    0 < singleCellZ a v y p μ := lt_of_lt_of_le zero_lt_one (one_le_singleCellZ ha hv hp y μ)

/-- Strict positivity of `singleCellZ₁` for `0 < a`, `0 < v`, `0 < p`. -/
theorem pos_singleCellZ₁ {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (y μ : ℝ) :
    0 < singleCellZ₁ a v y p μ := pos_cellMomentSum 1 hv (mul_pos ha hp).le (y + μ)

/-- Strict positivity of `singleCellZ₂` for `0 < a`, `0 < v`, `0 < p`. -/
theorem pos_singleCellZ₂ {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (y μ : ℝ) :
    0 < singleCellZ₂ a v y p μ := pos_cellMomentSum 2 hv (mul_pos ha hp).le (y + μ)

/-- Term-by-term derivative of `cellMomentSum k a v x p` with respect to `x`. -/
theorem hasDerivAt_cellMomentSum (k : ℕ) {a v p : ℝ} (hap : 0 ≤ a * p) (x : ℝ) :
    HasDerivAt (fun t ↦ cellMomentSum k a v t p) (cellMomentSum (k + 1) a v x p) x := by
  let g : ℕ → ℝ → ℝ := fun n t ↦ (n : ℝ) ^ k * v ^ n / (n.factorial : ℝ) *
    Real.exp (t * n - (a * p / 2) * (n : ℝ) ^ 2)
  let g' : ℕ → ℝ → ℝ := fun n t ↦ (n : ℝ) ^ (k + 1) * v ^ n / (n.factorial : ℝ) *
    Real.exp (t * n - (a * p / 2) * (n : ℝ) ^ 2)
  have hg : ∀ n y, y ∈ Metric.ball x 1 → HasDerivAt (g n) (g' n y) y := fun n y _ ↦ by
    have hlin : HasDerivAt (fun t ↦ t * n - (a * p / 2) * (n : ℝ) ^ 2) (n : ℝ) y := by
      simpa using ((hasDerivAt_id y).mul_const (n : ℝ)).sub_const ((a * p / 2) * (n : ℝ) ^ 2)
    convert hlin.exp.const_mul ((n : ℝ) ^ k * v ^ n / (n.factorial : ℝ)) using 1
    simp only [g', pow_succ]; ring
  have hg' : ∀ n y, y ∈ Metric.ball x 1 → ‖g' n y‖ ≤ (n : ℝ) ^ (k + 1) * |v| ^ n /
      (n.factorial : ℝ) * Real.exp ((x + 1) * n) := fun n y hy ↦ by
    have hyx : y ≤ x + 1 := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hy)).2]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, Nat.abs_cast,
      Nat.abs_cast, Real.abs_exp]
    have hexp : Real.exp (y * n - (a * p / 2) * (n : ℝ) ^ 2) ≤ Real.exp ((x + 1) * n) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hyx (Nat.cast_nonneg n),
        show 0 ≤ (a * p / 2) * (n : ℝ) ^ 2 by positivity])
    gcongr
  exact hasDerivAt_tsum_of_isPreconnected
    (summable_pow_mul_pow_div_factorial_mul_exp (k + 1) |v| (x + 1) (abs_nonneg v))
    Metric.isOpen_ball (convex_ball x 1).isPreconnected hg hg' (Metric.mem_ball_self zero_lt_one)
    (summable_cellMomentSum k hap x) (Metric.mem_ball_self zero_lt_one)

/-- Complex term-by-term derivative of `cellMomentSumC k a v z p` with respect to `z`. -/
theorem hasDerivAt_cellMomentSumC (k : ℕ) {a v p : ℝ} (hap : 0 ≤ a * p) (z : ℂ) :
    HasDerivAt (fun w ↦ cellMomentSumC k a v w p) (cellMomentSumC (k + 1) a v z p) z := by
  let g : ℕ → ℂ → ℂ := fun n w ↦ (n : ℂ) ^ k * (v : ℂ) ^ n / (n.factorial : ℂ) *
    Complex.exp (w * n - ((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2)
  let g' : ℕ → ℂ → ℂ := fun n w ↦ (n : ℂ) ^ (k + 1) * (v : ℂ) ^ n / (n.factorial : ℂ) *
    Complex.exp (w * n - ((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2)
  have hg : ∀ n w, w ∈ Metric.ball z 1 → HasDerivAt (g n) (g' n w) w := fun n w _ ↦ by
    have hlin : HasDerivAt (fun t : ℂ ↦ t * n - ((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2)
        (n : ℂ) w := by
      simpa using ((hasDerivAt_id w).mul_const (n : ℂ)).sub_const
        (((a * p / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2)
    convert hlin.cexp.const_mul ((n : ℂ) ^ k * (v : ℂ) ^ n / (n.factorial : ℂ)) using 1
    simp only [g', pow_succ]; ring
  have hg' : ∀ n w, w ∈ Metric.ball z 1 → ‖g' n w‖ ≤ (n : ℝ) ^ (k + 1) * |v| ^ n /
      (n.factorial : ℝ) * Real.exp ((‖z‖ + 1) * n) := fun n w hw ↦ by
    have hw_re : w.re ≤ ‖z‖ + 1 := by
      have hdist : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      linarith [Complex.re_le_norm w, norm_sub_norm_le w z]
    have h := norm_cellTermC_le (k + 1) a v (‖z‖ + 1) hw_re
      (by simpa using hap : 0 ≤ a * (p : ℂ).re) n
    have hcast : ((a * p / 2 : ℝ) : ℂ) = (a : ℂ) * (p : ℂ) / 2 := by push_cast; rfl
    simpa [g', hcast] using h
  exact hasDerivAt_tsum_of_isPreconnected
    (summable_pow_mul_pow_div_factorial_mul_exp (k + 1) |v| (‖z‖ + 1) (abs_nonneg v))
    Metric.isOpen_ball (convex_ball z 1).isPreconnected hg hg' (Metric.mem_ball_self zero_lt_one)
    (summable_cellMomentSumC k hap z) (Metric.mem_ball_self zero_lt_one)

/-- Complex analyticity of `z ↦ cellMomentSumC k a v z p` on `ℂ` for `0 ≤ a * p`. -/
theorem analyticOnNhd_cellMomentSumC (k : ℕ) (a v : ℝ) {p : ℝ} (hap : 0 ≤ a * p) :
    AnalyticOnNhd ℂ (fun z ↦ cellMomentSumC k a v z p) Set.univ :=
  DifferentiableOn.analyticOnNhd
    (fun z _ ↦ (hasDerivAt_cellMomentSumC k hap z).differentiableAt.differentiableWithinAt)
    isOpen_univ

private noncomputable def cellMomentSumC2 (k : ℕ) (a v : ℝ) (w : ℂ × ℂ) : ℂ :=
  ∑' n : ℕ, (n : ℂ) ^ k * (v : ℂ) ^ n / (n.factorial : ℂ) *
    Complex.exp (w.1 * n - (a : ℂ) * w.2 / 2 * (n : ℂ) ^ 2)

private lemma differentiableOn_cellMomentSumC2 (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (v : ℝ) :
    DifferentiableOn ℂ (cellMomentSumC2 k a v) {w : ℂ × ℂ | 0 < w.2.re} := by
  intro w₀ hw₀
  let r : ℝ := min 1 (w₀.2.re / 2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hw₀)
  let g : ℕ → ℂ × ℂ → ℂ := fun n w ↦ (n : ℂ) ^ k * (v : ℂ) ^ n / (n.factorial : ℂ) *
    Complex.exp (w.1 * n - (a : ℂ) * w.2 / 2 * (n : ℂ) ^ 2)
  let L : ℕ → (ℂ × ℂ) →L[ℂ] ℂ := fun n ↦ (n : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ -
    ((a : ℂ) / 2 * (n : ℂ) ^ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ
  have hg : ∀ n w, w ∈ Metric.ball w₀ r → HasFDerivAt (g n) (g n w • L n) w := fun n w _ ↦ by
    have hf1 : HasFDerivAt (fun q : ℂ × ℂ ↦ q.1 * n)
        ((n : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) w := by
      simpa [mul_comm] using
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := w)).const_mul (n : ℂ)
    have hf2 : HasFDerivAt (fun q : ℂ × ℂ ↦ (a : ℂ) * q.2 / 2 * (n : ℂ) ^ 2)
        (((a : ℂ) / 2 * (n : ℂ) ^ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
      convert ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := w)).const_mul
        ((a : ℂ) / 2 * (n : ℂ) ^ 2) using 1
      ext q; simp; ring
    simpa [g, L, smul_smul] using
      ((hf1.sub hf2).cexp).const_mul ((n : ℂ) ^ k * (v : ℂ) ^ n / (n.factorial : ℂ))
  let R : ℝ := ‖w₀‖ + 1
  let u : ℕ → ℝ := fun n ↦
    ((n : ℝ) ^ (k + 1) + a / 2 * (n : ℝ) ^ (k + 2)) * |v| ^ n / (n.factorial : ℝ) * Real.exp (R * n)
  have hu : Summable u :=
    ((summable_pow_mul_pow_div_factorial_mul_exp (k + 1) |v| R (abs_nonneg v)).add
      ((summable_pow_mul_pow_div_factorial_mul_exp (k + 2) |v| R
        (abs_nonneg v)).mul_left (a / 2))).congr fun n ↦ by ring
  have hfst : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by simpa using norm_fst_le q
  have hsnd : ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by simpa using norm_snd_le q
  have hg' : ∀ n w, w ∈ Metric.ball w₀ r → ‖g n w • L n‖ ≤ u n := fun n w hw ↦ by
    have hdist : ‖w - w₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hw2 : 0 ≤ w.2.re := by
      have hsub : |w.2.re - w₀.2.re| ≤ ‖w.2 - w₀.2‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w.2 - w₀.2)
      linarith [abs_le.mp (hsub.trans ((norm_snd_le (w - w₀)).trans
        (hdist.le.trans (min_le_right _ _))))]
    have hw1 : w.1.re ≤ R := by
      linarith [Complex.re_le_norm w.1, norm_fst_le w, norm_sub_norm_le w w₀,
        hdist.le.trans (min_le_left _ _)]
    have hgn := norm_cellTermC_le k a v R hw1 (mul_nonneg ha hw2) n
    have hLn : ‖L n‖ ≤ (n : ℝ) + a / 2 * (n : ℝ) ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_natCast, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ha, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
      linarith [mul_le_of_le_one_right (Nat.cast_nonneg n) hfst,
        mul_le_of_le_one_right (by positivity : 0 ≤ a / 2 * (n : ℝ) ^ 2) hsnd]
    calc ‖g n w • L n‖ = ‖g n w‖ * ‖L n‖ := norm_smul _ _
      _ ≤ _ := mul_le_mul hgn hLn (norm_nonneg _) (by positivity)
      _ = u n := by simp only [u, pow_succ]; ring
  have hs0 : Summable fun n : ℕ ↦ g n w₀ :=
    .of_norm_bounded (summable_pow_mul_pow_div_factorial_mul_exp k |v| w₀.1.re (abs_nonneg v))
      fun n ↦ norm_cellTermC_le k a v w₀.1.re le_rfl (mul_nonneg ha hw₀.le) n
  exact (hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball w₀ r).isPreconnected hg hg' (Metric.mem_ball_self hr) hs0
    (Metric.mem_ball_self hr)).differentiableAt.differentiableWithinAt

/-- Real analyticity of `(x, p) ↦ cellMomentSum k a v x p` on `ℝ × (0, ∞)` for `0 ≤ a`. -/
theorem analyticOnNhd_cellMomentSum (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (v : ℝ) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ cellMomentSum k a v q.1 q.2) (Set.univ ×ˢ Set.Ioi 0) := by
  let Ω : Set (ℂ × ℂ) := {w | 0 < w.2.re}
  have hC : AnalyticOnNhd ℂ (cellMomentSumC2 k a v) Ω :=
    (differentiableOn_cellMomentSumC2 k ha v).analyticOnNhd_of_finiteDimensional
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))
  let ι : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  intro q hq
  have hre_at : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (cellMomentSumC2 k a v (ι p)).re) q :=
    (Complex.reCLM.analyticAt _).comp
      (((hC (ι q) (by simpa [Ω, ι] using hq.2)).restrictScalars).comp (ι.analyticAt q))
  refine hre_at.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  have hsum : cellMomentSumC2 k a v (ι p) = (cellMomentSum k a v p.1 p.2 : ℂ) := by
    rw [cellMomentSumC2, cellMomentSum_def, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by simp [ι]
  simp [hsum]

private def tripleToPairCLM : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private lemma analyticOnNhd_fst₃ (s : Set (ℝ × ℝ × ℝ)) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1) s :=
  fun q _ ↦ (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).analyticAt q

private lemma analyticOnNhd_snd_fst₃ (s : Set (ℝ × ℝ × ℝ)) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) s :=
  fun q _ ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt q

/-- Real analyticity of `(y, p, μ) ↦ cellMomentSum k a v (y + μ) p` on `ℝ × (0, ∞) × ℝ`. -/
theorem analyticOnNhd_cellMomentSum_triple (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (v : ℝ) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ × ℝ ↦ cellMomentSum k a v (q.1 + q.2.2) q.2.1)
      (Set.univ ×ˢ Set.Ioi 0 ×ˢ Set.univ) :=
  fun q hq ↦ (analyticOnNhd_cellMomentSum k ha v _ ⟨trivial, hq.2.1⟩).comp
    (tripleToPairCLM.analyticAt q)

private lemma analyticOnNhd_log_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : AnalyticOnNhd ℝ f s) (hpos : ∀ x ∈ s, 0 < f x) :
    AnalyticOnNhd ℝ (fun x ↦ Real.log (f x)) s :=
  fun x hx ↦ (analyticAt_log (hpos x hx)).comp (hf x hx)

/-- Real analyticity of `(x, p) ↦ phi a v x p` on `ℝ × (0, ∞)` for `0 ≤ a`, `0 ≤ v`. -/
theorem analyticOnNhd_phi {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ phi a v q.1 q.2) (Set.univ ×ˢ Set.Ioi 0) :=
  analyticOnNhd_log_comp (analyticOnNhd_cellMomentSum 0 ha v) fun q hq ↦
    lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv (mul_nonneg ha hq.2.le) q.1)

/-- Real analyticity of `(x, p) ↦ phi₁ a v x p` on `ℝ × (0, ∞)` for `0 ≤ a`, `0 ≤ v`. -/
theorem analyticOnNhd_phi₁ {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ phi₁ a v q.1 q.2) (Set.univ ×ˢ Set.Ioi 0) :=
  fun q hq ↦ (analyticOnNhd_cellMomentSum 1 ha v q hq).div
    (analyticOnNhd_cellMomentSum 0 ha v q hq)
    (lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv (mul_nonneg ha hq.2.le) q.1)).ne'

/-- Real analyticity of `(x, p) ↦ phi₂ a v x p` on `ℝ × (0, ∞)` for `0 ≤ a`, `0 ≤ v`. -/
theorem analyticOnNhd_phi₂ {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ ↦ phi₂ a v q.1 q.2) (Set.univ ×ˢ Set.Ioi 0) :=
  fun q hq ↦ ((analyticOnNhd_cellMomentSum 2 ha v q hq).div
    (analyticOnNhd_cellMomentSum 0 ha v q hq)
    (lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv
      (mul_nonneg ha hq.2.le) q.1)).ne').sub ((analyticOnNhd_phi₁ ha hv q hq).pow 2)

/-- Real analyticity of `(y, p, μ) ↦ freeEnergy a v y p μ` on `ℝ × (0, ∞) × ℝ`. -/
theorem analyticOnNhd_freeEnergy {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ × ℝ ↦ freeEnergy a v q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.Ioi 0 ×ˢ Set.univ) := by
  have hlog := analyticOnNhd_log_comp (analyticOnNhd_cellMomentSum_triple 0 ha v) fun q hq ↦
    lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv (mul_nonneg ha hq.2.1.le) _)
  intro q hq
  exact ((((analyticOnNhd_fst₃ _ q hq).pow 2).neg.div
    (analyticAt_const.mul (analyticOnNhd_snd_fst₃ _ q hq))
    (mul_pos two_pos hq.2.1).ne')).add (hlog q hq)

/-- Real analyticity of `(y, p, μ) ↦ freeEnergyDeriv₁ a v y p μ` on `ℝ × (0, ∞) × ℝ`. -/
theorem analyticOnNhd_freeEnergyDeriv₁ {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ × ℝ ↦ freeEnergyDeriv₁ a v q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.Ioi 0 ×ˢ Set.univ) := fun q hq ↦ by
  have hZ := (lt_of_lt_of_le zero_lt_one
    (one_le_cellMomentSum_zero hv (mul_nonneg ha hq.2.1.le) (q.1 + q.2.2))).ne'
  exact ((analyticOnNhd_fst₃ _ q hq).div (analyticOnNhd_snd_fst₃ _ q hq) hq.2.1.ne').neg.add
    ((analyticOnNhd_cellMomentSum_triple 1 ha v q hq).div
      (analyticOnNhd_cellMomentSum_triple 0 ha v q hq) hZ)

/-- Real analyticity of `(y, p, μ) ↦ freeEnergyDeriv₂ a v y p μ` on `ℝ × (0, ∞) × ℝ`. -/
theorem analyticOnNhd_freeEnergyDeriv₂ {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ × ℝ ↦ freeEnergyDeriv₂ a v q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.Ioi 0 ×ˢ Set.univ) := fun q hq ↦
  (analyticAt_const.div (analyticOnNhd_snd_fst₃ _ q hq) hq.2.1.ne').neg.add
    ((analyticOnNhd_phi₂ ha hv _ ⟨trivial, hq.2.1⟩).comp (tripleToPairCLM.analyticAt q))

/-- Smoothness (`C^⊤`) of `(x, p) ↦ cellMomentSum k a v x p` on `ℝ × (0, ∞)`. -/
theorem contDiffOn_cellMomentSum (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (v : ℝ) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ cellMomentSum k a v q.1 q.2) (Set.univ ×ˢ Set.Ioi 0) :=
  (analyticOnNhd_cellMomentSum k ha v).contDiffOn_of_completeSpace

/-- Smoothness (`C^⊤`) of `(x, p) ↦ phi a v x p` on `ℝ × (0, ∞)`. -/
theorem contDiffOn_phi {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ phi a v q.1 q.2) (Set.univ ×ˢ Set.Ioi 0) :=
  (analyticOnNhd_phi ha hv).contDiffOn_of_completeSpace

/-- Smoothness (`C^⊤`) of `(x, p) ↦ phi₁ a v x p` on `ℝ × (0, ∞)`. -/
theorem contDiffOn_phi₁ {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ phi₁ a v q.1 q.2) (Set.univ ×ˢ Set.Ioi 0) :=
  (analyticOnNhd_phi₁ ha hv).contDiffOn_of_completeSpace

/-- Smoothness (`C^⊤`) of `(x, p) ↦ phi₂ a v x p` on `ℝ × (0, ∞)`. -/
theorem contDiffOn_phi₂ {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ phi₂ a v q.1 q.2) (Set.univ ×ˢ Set.Ioi 0) :=
  (analyticOnNhd_phi₂ ha hv).contDiffOn_of_completeSpace

/-- Smoothness (`C^⊤`) of `(y, p, μ) ↦ freeEnergy a v y p μ` on `ℝ × (0, ∞) × ℝ`. -/
theorem contDiffOn_freeEnergy {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ freeEnergy a v q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.Ioi 0 ×ˢ Set.univ) :=
  (analyticOnNhd_freeEnergy ha hv).contDiffOn_of_completeSpace

/-- Smoothness (`C^⊤`) of `(y, p, μ) ↦ freeEnergyDeriv₁ a v y p μ` on `ℝ × (0, ∞) × ℝ`. -/
theorem contDiffOn_freeEnergyDeriv₁ {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ freeEnergyDeriv₁ a v q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.Ioi 0 ×ˢ Set.univ) :=
  (analyticOnNhd_freeEnergyDeriv₁ ha hv).contDiffOn_of_completeSpace

/-- Smoothness (`C^⊤`) of `(y, p, μ) ↦ freeEnergyDeriv₂ a v y p μ` on `ℝ × (0, ∞) × ℝ`. -/
theorem contDiffOn_freeEnergyDeriv₂ {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ freeEnergyDeriv₂ a v q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.Ioi 0 ×ˢ Set.univ) :=
  (analyticOnNhd_freeEnergyDeriv₂ ha hv).contDiffOn_of_completeSpace

/-- Exact derivative of `phi a v x p` with respect to `x`. -/
theorem hasDerivAt_phi {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) (x : ℝ) :
    HasDerivAt (fun t ↦ phi a v t p) (phi₁ a v x p) x := by
  have hpos := (lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv hap x)).ne'
  simpa [phi_def, phi₁_def, div_eq_mul_inv] using (hasDerivAt_cellMomentSum 0 hap x).log hpos

/-- Exact derivative of `phi₁ a v x p` with respect to `x`. -/
theorem hasDerivAt_phi₁ {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) (x : ℝ) :
    HasDerivAt (fun t ↦ phi₁ a v t p) (phi₂ a v x p) x := by
  have hpos := (lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv hap x)).ne'
  have hd := (hasDerivAt_cellMomentSum 1 (v := v) hap x).fun_div
    (hasDerivAt_cellMomentSum 0 (v := v) hap x) hpos
  convert hd using 1
  · ext t; rfl
  · rw [phi₂_def]; field_simp [hpos]

/-- Exact derivative of `freeEnergy a v y p μ` with respect to `y`. -/
theorem hasDerivAt_freeEnergy {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) (y μ : ℝ) :
    HasDerivAt (fun t ↦ freeEnergy a v t p μ) (freeEnergyDeriv₁ a v y p μ) y := by
  have hlin : HasDerivAt (fun t ↦ t + μ) 1 y := by simpa using (hasDerivAt_id y).add_const μ
  have hphi : HasDerivAt (fun t ↦ phi a v (t + μ) p) (phi₁ a v (y + μ) p) y := by
    simpa [Function.comp_def] using (hasDerivAt_phi hv hap (y + μ)).comp y hlin
  have hq : HasDerivAt (fun t ↦ -(t ^ 2) / (2 * p)) (-(y / p)) y := by
    convert ((hasDerivAt_id y).fun_mul (hasDerivAt_id y)).const_mul (-(1 / (2 * p))) using 1
    · ext t; simp; ring
    · simp; ring
  exact hq.fun_add hphi

/-- Exact derivative of `freeEnergyDeriv₁ a v y p μ` with respect to `y`. -/
theorem hasDerivAt_freeEnergyDeriv₁ {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) (y μ : ℝ) :
    HasDerivAt (fun t ↦ freeEnergyDeriv₁ a v t p μ) (freeEnergyDeriv₂ a v y p μ) y := by
  have hlin : HasDerivAt (fun t ↦ t + μ) 1 y := by simpa using (hasDerivAt_id y).add_const μ
  have hphi : HasDerivAt (fun t ↦ phi₁ a v (t + μ) p) (phi₂ a v (y + μ) p) y := by
    simpa [Function.comp_def] using (hasDerivAt_phi₁ hv hap (y + μ)).comp y hlin
  have hq : HasDerivAt (fun t ↦ -(t / p)) (-(1 / p)) y := by
    convert (hasDerivAt_id y).const_mul (-(1 / p)) using 1
    · ext t; simp; ring
    · simp
  exact hq.fun_add hphi

/-- Exact derivative of `freeEnergyDeriv₁ a v y p μ` with respect to `μ`. -/
theorem hasDerivAt_freeEnergyDeriv₁_mu {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) (y μ : ℝ) :
    HasDerivAt (fun t ↦ freeEnergyDeriv₁ a v y p t) (phi₂ a v (y + μ) p) μ := by
  have hlin : HasDerivAt (fun t ↦ y + t) 1 μ := by
    simpa using (hasDerivAt_const μ y).fun_add (hasDerivAt_id μ)
  have hphi : HasDerivAt (fun t ↦ phi₁ a v (y + t) p) (phi₂ a v (y + μ) p) μ := by
    simpa [Function.comp_def] using (hasDerivAt_phi₁ hv hap (y + μ)).comp μ hlin
  simpa [freeEnergyDeriv₁_eq_neg_add_phi₁] using (hasDerivAt_const μ (-(y / p))).fun_add hphi

/-- Derivative identity `d/dμ E₁(y, p, μ) = E₂(y, p, μ) + 1/p = φ₂(y + μ, p)`. -/
theorem deriv_freeEnergyDeriv₁_mu {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) (y μ : ℝ) :
    deriv (fun t ↦ freeEnergyDeriv₁ a v y p t) μ = phi₂ a v (y + μ) p ∧
      deriv (fun t ↦ freeEnergyDeriv₁ a v y p t) μ = freeEnergyDeriv₂ a v y p μ + 1 / p := by
  have hd := (hasDerivAt_freeEnergyDeriv₁_mu hv hap y μ).deriv
  exact ⟨hd, by rw [hd, freeEnergyDeriv₂_def]; ring⟩

/-! ### 3. Double-sum variance identity and strict positivity of `phi₂` -/

private noncomputable def cellTerm (a v x p : ℝ) (n : ℕ) : ℝ :=
  v ^ n / (n.factorial : ℝ) * Real.exp (x * n - (a * p / 2) * (n : ℝ) ^ 2)

private lemma cellMomentSum_eq_tsum_pow_mul_cellTerm (k : ℕ) (a v x p : ℝ) :
    cellMomentSum k a v x p = ∑' n : ℕ, (n : ℝ) ^ k * cellTerm a v x p n :=
  tsum_congr fun n ↦ by simp only [cellTerm]; ring

private lemma summable_norm_pow_mul_cellTerm (k : ℕ) {a v p : ℝ} (hap : 0 ≤ a * p) (x : ℝ) :
    Summable fun n : ℕ ↦ ‖(n : ℝ) ^ k * cellTerm a v x p n‖ :=
  (summable_cellMomentSum k (v := v) hap x).abs.congr fun n ↦ by
    simp only [cellTerm, Real.norm_eq_abs]; ring_nf

private lemma doubleTerm_eq (a v x p : ℝ) (q : ℕ × ℕ) :
    v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
        Real.exp (x * (q.1 + q.2) - (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2)) =
      ((q.1 : ℝ) ^ 2 * cellTerm a v x p q.1) * ((q.2 : ℝ) ^ 0 * cellTerm a v x p q.2) +
        ((q.1 : ℝ) ^ 0 * cellTerm a v x p q.1) * ((q.2 : ℝ) ^ 2 * cellTerm a v x p q.2) -
        2 * (((q.1 : ℝ) ^ 1 * cellTerm a v x p q.1) *
          ((q.2 : ℝ) ^ 1 * cellTerm a v x p q.2)) := by
  have harg : x * ((q.1 : ℝ) + q.2) - a * p / 2 * ((q.1 : ℝ) ^ 2 + q.2 ^ 2) =
      (x * q.1 - a * p / 2 * (q.1 : ℝ) ^ 2) + (x * q.2 - a * p / 2 * (q.2 : ℝ) ^ 2) := by ring
  simp only [cellTerm, pow_add, pow_zero, one_mul, pow_one]; rw [harg, Real.exp_add]; ring

private lemma summable_doubleTerm {a v p : ℝ} (hap : 0 ≤ a * p) (x : ℝ) :
    Summable fun q : ℕ × ℕ ↦
      v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
        Real.exp (x * (q.1 + q.2) - (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2)) := by
  have hw0 := summable_norm_pow_mul_cellTerm 0 hap x (v := v)
  have hw1 := summable_norm_pow_mul_cellTerm 1 hap x (v := v)
  have hw2 := summable_norm_pow_mul_cellTerm 2 hap x (v := v)
  exact (((summable_mul_of_summable_norm hw2 hw0).add
    (summable_mul_of_summable_norm hw0 hw2)).sub
    ((summable_mul_of_summable_norm hw1 hw1).mul_left 2)).congr fun q ↦
      (doubleTerm_eq a v x p q).symm

/-- Double-sum variance identity for `phi₂`. -/
theorem phi₂_eq_doubleSum {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p) (x : ℝ) :
    phi₂ a v x p = 1 / (2 * cellMomentSum 0 a v x p ^ 2) *
      ∑' q : ℕ × ℕ,
        v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
          Real.exp (x * (q.1 + q.2) - (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2)) := by
  have hw0 := summable_norm_pow_mul_cellTerm 0 hap x (v := v)
  have hw1 := summable_norm_pow_mul_cellTerm 1 hap x (v := v)
  have hw2 := summable_norm_pow_mul_cellTerm 2 hap x (v := v)
  have hs1 := summable_mul_of_summable_norm hw2 hw0
  have hs2 := summable_mul_of_summable_norm hw0 hw2
  have hs3 := (summable_mul_of_summable_norm hw1 hw1).mul_left 2
  have hsum : (∑' q : ℕ × ℕ,
      v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
        Real.exp (x * (q.1 + q.2) - (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2))) =
      2 * (cellMomentSum 2 a v x p * cellMomentSum 0 a v x p -
        cellMomentSum 1 a v x p ^ 2) := by
    rw [tsum_congr (doubleTerm_eq a v x p), Summable.tsum_sub (hs1.add hs2) hs3,
      Summable.tsum_add hs1 hs2, tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hw2 hw0,
      ← tsum_mul_tsum_of_summable_norm hw0 hw2, ← tsum_mul_tsum_of_summable_norm hw1 hw1]
    simp only [← cellMomentSum_eq_tsum_pow_mul_cellTerm]; ring
  have hK := (lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv hap x)).ne'
  rw [hsum, phi₂_def]; field_simp [hK]

/-- Double-sum variance identity for `freeEnergyDeriv₂`. -/
theorem freeEnergyDeriv₂_eq_neg_inv_add_doubleSum {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p)
    (y μ : ℝ) :
    freeEnergyDeriv₂ a v y p μ = -(1 / p) + 1 / (2 * singleCellZ a v y p μ ^ 2) *
      ∑' q : ℕ × ℕ,
        v ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * q.2.factorial) * ((q.1 : ℝ) - q.2) ^ 2 *
          Real.exp ((y + μ) * (q.1 + q.2) - (a * p / 2) * ((q.1 : ℝ) ^ 2 + q.2 ^ 2)) := by
  rw [freeEnergyDeriv₂_def, singleCellZ_def, phi₂_eq_doubleSum hv hap (y + μ)]

/-- Strict positivity of `phi₂ a v x p` for `0 < a`, `0 < v`, `0 < p`. -/
theorem pos_phi₂ {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (x : ℝ) :
    0 < phi₂ a v x p := by
  have hap : 0 ≤ a * p := (mul_pos ha hp).le
  rw [phi₂_eq_doubleSum hv.le hap x]
  have hK := pos_cellMomentSum 0 hv hap x
  have hterm : 0 < v ^ ((1 : ℕ) + 0) / (((1 : ℕ).factorial : ℝ) * (0 : ℕ).factorial) *
      ((1 : ℝ) - 0) ^ 2 * Real.exp (x * ((1 : ℕ) + 0) - (a * p / 2) * ((1 : ℝ) ^ 2 + 0 ^ 2)) := by
    positivity
  have hsum := hterm.trans_le (by simpa using
    (summable_doubleTerm hap x (v := v)).le_tsum (1, 0) fun q _ ↦ by positivity)
  positivity

/-- Strict positivity of `d/dμ E₁(y, p, μ)` for `0 < a`, `0 < v`, `0 < p`. -/
theorem pos_deriv_freeEnergyDeriv₁_mu {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p)
    (y μ : ℝ) : 0 < deriv (fun t ↦ freeEnergyDeriv₁ a v y p t) μ := by
  rw [(deriv_freeEnergyDeriv₁_mu hv.le (mul_pos ha hp).le y μ).1]
  exact pos_phi₂ ha hv hp (y + μ)

/-! ### 5. Upper bounds, global maxima, and critical points -/

/-- Upper bound `φ(x, p) ≤ v + x^2 / (2*a*p)` for `0 < a`, `0 ≤ v`, `0 < p`. -/
theorem phi_le {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hp : 0 < p) (x : ℝ) :
    phi a v x p ≤ v + x ^ 2 / (2 * a * p) := by
  have hap := mul_pos ha hp
  have hterm_le : ∀ n : ℕ, cellTerm a v x p n ≤
      (v ^ n / (n.factorial : ℝ)) * Real.exp (x ^ 2 / (2 * a * p)) := fun n ↦ by
    have hsq : 0 ≤ (x - a * p * n) ^ 2 / (2 * a * p) := by positivity
    have hquad : x * n - (a * p / 2) * (n : ℝ) ^ 2 ≤ x ^ 2 / (2 * a * p) := by
      linarith [show x ^ 2 / (2 * a * p) - (x * n - (a * p / 2) * (n : ℝ) ^ 2) =
        (x - a * p * n) ^ 2 / (2 * a * p) by field_simp; ring]
    simp only [cellTerm]; gcongr
  have hs1 : Summable (cellTerm a v x p) :=
    (summable_cellMomentSum 0 hap.le x (v := v)).congr fun n ↦ by simp [cellTerm]
  have hs2 : Summable fun n : ℕ ↦ (v ^ n / (n.factorial : ℝ)) * Real.exp (x ^ 2 / (2 * a * p)) :=
    (Real.summable_pow_div_factorial v).mul_right _
  have hsum_le : cellMomentSum 0 a v x p ≤ Real.exp (v + x ^ 2 / (2 * a * p)) := by
    calc cellMomentSum 0 a v x p
        = ∑' n : ℕ, cellTerm a v x p n := by
          simpa using cellMomentSum_eq_tsum_pow_mul_cellTerm 0 a v x p
      _ ≤ ∑' n : ℕ, (v ^ n / (n.factorial : ℝ)) * Real.exp (x ^ 2 / (2 * a * p)) :=
          hs1.tsum_le_tsum hterm_le hs2
      _ = Real.exp v * Real.exp (x ^ 2 / (2 * a * p)) := by
          rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      _ = Real.exp (v + x ^ 2 / (2 * a * p)) := (Real.exp_add _ _).symm
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_cellMomentSum_zero hv hap.le x)
  calc phi a v x p = Real.log (cellMomentSum 0 a v x p) := phi_def a v x p
    _ ≤ Real.log (Real.exp (v + x ^ 2 / (2 * a * p))) := Real.log_le_log hpos hsum_le
    _ = v + x ^ 2 / (2 * a * p) := Real.log_exp _

/-- Global quadratic upper bound on `freeEnergy` for `0 < a`, `0 ≤ v`, `0 < p`. -/
theorem freeEnergy_le {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hp : 0 < p) (y μ : ℝ) :
    freeEnergy a v y p μ ≤
      -((a - 1) / (2 * a * p)) * y ^ 2 + (μ / (2 * a * p)) * (2 * y + μ) + v := by
  have heq : -(y ^ 2) / (2 * p) + (v + (y + μ) ^ 2 / (2 * a * p)) =
      -((a - 1) / (2 * a * p)) * y ^ 2 + (μ / (2 * a * p)) * (2 * y + μ) + v := by
    field_simp [ha.ne', hp.ne']; ring
  rw [freeEnergy_eq_neg_add_phi]; linarith [phi_le ha hv hp (y + μ)]

/-- Explicit uniform quadratic bound on `freeEnergy` over `p ∈ [p₁, p₂]` and `|μ| ≤ M`. -/
theorem freeEnergy_le_of_bounds {a v p₁ p₂ M : ℝ} (ha : 1 < a) (hv : 0 ≤ v)
    (hp₁ : 0 < p₁) {p μ : ℝ} (hp_lo : p₁ ≤ p) (hp_hi : p ≤ p₂) (hμ : |μ| ≤ M) (y : ℝ) :
    freeEnergy a v y p μ ≤ -((a - 1) / (4 * a * p₂)) * y ^ 2 +
      (M ^ 2 * p₂ / (a * (a - 1) * p₁ ^ 2) + M ^ 2 / (2 * a * p₁) + v) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hp : 0 < p := lt_of_lt_of_le hp₁ hp_lo
  have hp₂ : 0 < p₂ := lt_of_lt_of_le hp hp_hi
  have hM : 0 ≤ M := (abs_nonneg μ).trans hμ
  have hbase := freeEnergy_le ha0 hv hp y μ
  have hquad : -((a - 1) / (2 * a * p)) * y ^ 2 ≤ -((a - 1) / (2 * a * p₂)) * y ^ 2 := by
    have hcoeff : (a - 1) / (2 * a * p₂) ≤ (a - 1) / (2 * a * p) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr ha.le) (by positivity) (by gcongr)
    nlinarith [sq_nonneg y]
  have hlin : (μ / (2 * a * p)) * (2 * y + μ) ≤
      (M / (a * p₁)) * |y| + M ^ 2 / (2 * a * p₁) := by
    have hsplit : (μ / (2 * a * p)) * (2 * y + μ) = μ * y / (a * p) + μ ^ 2 / (2 * a * p) := by
      field_simp [ha0.ne', hp.ne']
    have h1 : μ * y / (a * p) ≤ M / (a * p₁) * |y| := by
      calc μ * y / (a * p) ≤ |μ * y / (a * p)| := le_abs_self _
        _ = |μ| * |y| / (a * p) := by rw [abs_div, abs_mul, abs_of_pos (mul_pos ha0 hp)]
        _ ≤ M * |y| / (a * p₁) := by gcongr
        _ = M / (a * p₁) * |y| := by ring
    have h2 : μ ^ 2 / (2 * a * p) ≤ M ^ 2 / (2 * a * p₁) := by
      have hsq : μ ^ 2 ≤ M ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg μ]) hμ
      gcongr
    linarith
  have hcomplete : (M / (a * p₁)) * |y| ≤ ((a - 1) / (4 * a * p₂)) * y ^ 2 +
      M ^ 2 * p₂ / (a * (a - 1) * p₁ ^ 2) := by
    let c : ℝ := (a - 1) / (4 * a * p₂)
    have hc : 0 < c := div_pos (sub_pos.mpr ha) (by positivity)
    have hsq : 0 ≤ (2 * c * |y| - M / (a * p₁)) ^ 2 / (4 * c) := by positivity
    have hid : c * y ^ 2 + (M / (a * p₁)) ^ 2 / (4 * c) - (M / (a * p₁)) * |y| =
        (2 * c * |y| - M / (a * p₁)) ^ 2 / (4 * c) := by rw [← sq_abs y]; field_simp [hc.ne']; ring
    have hC : (M / (a * p₁)) ^ 2 / (4 * c) = M ^ 2 * p₂ / (a * (a - 1) * p₁ ^ 2) := by
      simp only [c]; field_simp [ha0.ne', (sub_pos.mpr ha).ne', hp₁.ne', hp₂.ne']
    change (M / (a * p₁)) * |y| ≤ c * y ^ 2 + M ^ 2 * p₂ / (a * (a - 1) * p₁ ^ 2)
    linarith
  have hquad2 : -((a - 1) / (2 * a * p₂)) * y ^ 2 =
      -2 * (((a - 1) / (4 * a * p₂)) * y ^ 2) := by ring
  linarith

/-- Uniform quadratic upper bound for `freeEnergy` on any compact subset of `(0, ∞) × ℝ`. -/
theorem exists_uniform_quadratic_bound_freeEnergy {a v : ℝ} (ha : 1 < a) (hv : 0 ≤ v)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ q ∈ K, 0 < q.1) :
    ∃ c > 0, ∃ C : ℝ, ∀ q ∈ K, ∀ y : ℝ, freeEnergy a v y q.1 q.2 ≤ -c * y ^ 2 + C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 0, fun _ h _ ↦ by cases h⟩
  · obtain ⟨q₁, hq₁, hmin⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
    obtain ⟨q₂, hq₂, hmax⟩ := hK.exists_isMaxOn hne continuous_fst.continuousOn
    obtain ⟨q₃, hq₃, hM⟩ := hK.exists_isMaxOn hne (continuous_abs.comp continuous_snd).continuousOn
    have hp₁ : 0 < q₁.1 := hpos q₁ hq₁
    have hp₂ : 0 < q₂.1 := hpos q₂ hq₂
    exact ⟨(a - 1) / (4 * a * q₂.1), div_pos (sub_pos.mpr ha) (by positivity),
      (|q₃.2| ^ 2 * q₂.1 / (a * (a - 1) * q₁.1 ^ 2) + |q₃.2| ^ 2 / (2 * a * q₁.1) + v),
      fun q hq y ↦ freeEnergy_le_of_bounds ha hv hp₁ (hmin hq) (hmax hq) (hM hq) y⟩

/-- Coercivity `E(y, p, μ) → -∞` as `|y| → ∞` when `1 < a`, `0 ≤ v`, `0 < p`. -/
theorem tendsto_freeEnergy_cocompact {a v p : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (μ : ℝ) : Tendsto (fun y ↦ freeEnergy a v y p μ) (cocompact ℝ) atBot := by
  let c : ℝ := (a - 1) / (4 * a * p)
  have hc : 0 < c := div_pos (sub_pos.mpr ha) (by positivity)
  have hsq : Tendsto (fun y : ℝ ↦ y ^ 2) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_sup.mpr ⟨((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_neg_atBot_atTop).congr fun x ↦ by simp, tendsto_pow_atTop (by norm_num : 2 ≠ 0)⟩
  exact tendsto_atBot_mono (fun y ↦ freeEnergy_le_of_bounds ha hv hp le_rfl le_rfl le_rfl y)
    ((hsq.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)).atBot_add tendsto_const_nhds)

/-- Existence of a global maximum of `y ↦ freeEnergy a v y p μ` when `1 < a`, `0 ≤ v`, `0 < p`. -/
theorem exists_isMaxOn_freeEnergy {a v p : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (hp : 0 < p) (μ : ℝ) :
    ∃ y : ℝ, IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y := by
  have hcont : Continuous (fun t ↦ freeEnergy a v t p μ) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_freeEnergy hv (mul_pos (lt_trans zero_lt_one ha) hp).le t μ).continuousAt
  obtain ⟨y, hy⟩ := hcont.exists_forall_ge (tendsto_freeEnergy_cocompact ha hv hp μ)
  exact ⟨y, fun t _ ↦ hy t⟩

/-- First-order criticality `E₁(y, p, μ) = 0` at any global maximum of `freeEnergy`. -/
theorem freeEnergyDeriv₁_eq_zero_of_isMaxOn {a v p : ℝ} (hv : 0 ≤ v) (hap : 0 ≤ a * p)
    {y μ : ℝ} (hy : IsMaxOn (fun t ↦ freeEnergy a v t p μ) Set.univ y) :
    freeEnergyDeriv₁ a v y p μ = 0 :=
  (hy.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero (hasDerivAt_freeEnergy hv hap y μ)

/-- Existence of a critical point solving `E₁(y, p, μ) = 0` for `1 < a`, `0 ≤ v`, `0 < p`. -/
theorem exists_freeEnergyDeriv₁_eq_zero {a v p : ℝ} (ha : 1 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (μ : ℝ) : ∃ y : ℝ, freeEnergyDeriv₁ a v y p μ = 0 := by
  obtain ⟨y, hy⟩ := exists_isMaxOn_freeEnergy ha hv hp μ
  exact ⟨y, freeEnergyDeriv₁_eq_zero_of_isMaxOn hv (mul_pos (lt_trans zero_lt_one ha) hp).le hy⟩

/-- Strict positivity of any critical point solving `E₁(y, p, μ) = 0` for `0 < a, 0 < v, 0 < p`. -/
theorem pos_of_freeEnergyDeriv₁_eq_zero {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p)
    {y μ : ℝ} (hy : freeEnergyDeriv₁ a v y p μ = 0) : 0 < y := by
  rw [freeEnergyDeriv₁_def] at hy
  have hZ := pos_singleCellZ ha hv.le hp y μ
  have hZ₁ := pos_singleCellZ₁ ha hv hp y μ
  have hyp : y / p = singleCellZ₁ a v y p μ / singleCellZ a v y p μ := by linarith
  exact (div_pos_iff_of_pos_right hp).mp (hyp ▸ div_pos hZ₁ hZ)

/-! ### 6. Single-cell Gibbs law and infinite-product thermodynamic phase -/

/-- Single-cell occupation probability measure `Q_{y, p, μ}` on `ℕ`. -/
@[expose]
def singleCellGibbs (a v y p μ : ℝ) : Measure ℕ :=
  Measure.sum fun n : ℕ ↦
    ENNReal.ofReal (v ^ n / (n.factorial : ℝ) *
      Real.exp ((y + μ) * n - (a * p / 2) * (n : ℝ) ^ 2) / singleCellZ a v y p μ) •
        Measure.dirac n

/-- Unfolding formula for `singleCellGibbs`. -/
theorem singleCellGibbs_def (a v y p μ : ℝ) :
    singleCellGibbs a v y p μ = Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (v ^ n / (n.factorial : ℝ) *
        Real.exp ((y + μ) * n - (a * p / 2) * (n : ℝ) ^ 2) / singleCellZ a v y p μ) •
          Measure.dirac n := rfl

/-- Infinite-product Gibbs phase `⨂_{ℓ=1}^∞ Q_{y, p, μ}` on `ℕ → ℕ`. -/
@[expose]
def prodCellGibbs (a v y p μ : ℝ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ ↦ singleCellGibbs a v y p μ

/-- Unfolding formula for `prodCellGibbs`. -/
theorem prodCellGibbs_def (a v y p μ : ℝ) :
    prodCellGibbs a v y p μ = Measure.infinitePi fun _ ↦ singleCellGibbs a v y p μ := rfl

/-- Exact singleton mass of `singleCellGibbs` at occupation number `n`. -/
theorem singleCellGibbs_apply_singleton (a v y p μ : ℝ) (n : ℕ) :
    singleCellGibbs a v y p μ {n} = ENNReal.ofReal (v ^ n / (n.factorial : ℝ) *
      Real.exp ((y + μ) * n - (a * p / 2) * (n : ℝ) ^ 2) / singleCellZ a v y p μ) := by
  rw [singleCellGibbs_def]; exact Measure.sum_smul_dirac_singleton

/-- Exact real singleton mass formula for `singleCellGibbs`. -/
theorem singleCellGibbs_real_singleton {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (y μ : ℝ) (n : ℕ) :
    (singleCellGibbs a v y p μ).real {n} = v ^ n / (singleCellZ a v y p μ * n.factorial) *
      Real.exp ((y + μ) * n - (a * p / 2) * (n : ℝ) ^ 2) := by
  have hZ := pos_singleCellZ ha hv hp y μ
  rw [measureReal_def, singleCellGibbs_apply_singleton, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- `singleCellGibbs` is a probability measure for `0 < a`, `0 ≤ v`, `0 < p`. -/
theorem isProbabilityMeasure_singleCellGibbs {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (y μ : ℝ) : IsProbabilityMeasure (singleCellGibbs a v y p μ) := by
  refine ⟨?_⟩
  rw [singleCellGibbs_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  have hZ := pos_singleCellZ ha hv hp y μ
  have hsum : Summable fun n : ℕ ↦ v ^ n / (n.factorial : ℝ) *
      Real.exp ((y + μ) * n - (a * p / 2) * (n : ℝ) ^ 2) / singleCellZ a v y p μ := by
    simpa [cellTerm] using
      (summable_cellMomentSum 0 (mul_pos ha hp).le (y + μ) (v := v)).div_const _
  have htsum : (∑' n : ℕ, v ^ n / (n.factorial : ℝ) *
      Real.exp ((y + μ) * n - (a * p / 2) * (n : ℝ) ^ 2)) = singleCellZ a v y p μ := by
    rw [singleCellZ_def, cellMomentSum_def]; simp
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum, tsum_div_const, htsum,
    div_self hZ.ne', ENNReal.ofReal_one]

/-- `prodCellGibbs` is a probability measure for `0 < a`, `0 ≤ v`, `0 < p`. -/
theorem isProbabilityMeasure_prodCellGibbs {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (y μ : ℝ) : IsProbabilityMeasure (prodCellGibbs a v y p μ) := by
  have := isProbabilityMeasure_singleCellGibbs ha hv hp y μ
  rw [prodCellGibbs_def]; infer_instance

/-- Expected cell occupation number under `singleCellGibbs` equals `K₁ / K`. -/
theorem tsum_nat_mul_singleCellGibbs_eq {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hp : 0 < p)
    (y μ : ℝ) :
    ∑' n : ℕ, (n : ℝ) * (singleCellGibbs a v y p μ).real {n} =
      singleCellZ₁ a v y p μ / singleCellZ a v y p μ := by
  calc ∑' n : ℕ, (n : ℝ) * (singleCellGibbs a v y p μ).real {n}
      = ∑' n : ℕ, ((n : ℝ) ^ 1 * v ^ n / (n.factorial : ℝ) *
          Real.exp ((y + μ) * n - (a * p / 2) * (n : ℝ) ^ 2)) / singleCellZ a v y p μ :=
        tsum_congr fun n ↦ by rw [singleCellGibbs_real_singleton ha hv hp]; ring
    _ = singleCellZ₁ a v y p μ / singleCellZ a v y p μ := by
        rw [tsum_div_const, ← cellMomentSum_def 1, ← singleCellZ₁_def]

/-- At any critical point `E₁(y, p, μ) = 0`, expected cell occupation equals `y / p`. -/
theorem tsum_nat_mul_singleCellGibbs_eq_div {a v p : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hp : 0 < p)
    {y μ : ℝ} (hy : freeEnergyDeriv₁ a v y p μ = 0) :
    ∑' n : ℕ, (n : ℝ) * (singleCellGibbs a v y p μ).real {n} = y / p := by
  rw [tsum_nat_mul_singleCellGibbs_eq ha hv hp y μ]; rw [freeEnergyDeriv₁_def] at hy; linarith

/-- Strict injectivity of `y ↦ singleCellGibbs a v y p μ` for `0 < a`, `0 < v`, `0 < p`. -/
theorem injOn_singleCellGibbs {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (μ : ℝ) :
    Set.InjOn (fun y ↦ singleCellGibbs a v y p μ) Set.univ := by
  intro y₁ _ y₂ _ heq; dsimp only at heq
  have h0 : (singleCellGibbs a v y₁ p μ).real {0} = (singleCellGibbs a v y₂ p μ).real {0} := by
    rw [heq]
  have h1 : (singleCellGibbs a v y₁ p μ).real {1} = (singleCellGibbs a v y₂ p μ).real {1} := by
    rw [heq]
  rw [singleCellGibbs_real_singleton ha hv.le hp,
    singleCellGibbs_real_singleton ha hv.le hp] at h0 h1
  have hZ : singleCellZ a v y₁ p μ = singleCellZ a v y₂ p μ :=
    inv_inj.mp (by simpa using h0)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at h1
  rw [hZ] at h1
  have hZ₂ := (pos_singleCellZ ha hv.le hp y₂ μ).ne'
  have hexp : Real.exp ((y₁ + μ) - (a * p / 2)) = Real.exp ((y₂ + μ) - (a * p / 2)) :=
    mul_left_cancel₀ (div_ne_zero hv.ne' hZ₂) (by simpa using h1)
  linarith [Real.exp_injective hexp]

/-- Strict injectivity of `y ↦ singleCellGibbs a v y p μ` on critical points `E₁ = 0`. -/
theorem injOn_singleCellGibbs_crit {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (μ : ℝ) :
    Set.InjOn (fun y ↦ singleCellGibbs a v y p μ) {y | freeEnergyDeriv₁ a v y p μ = 0} :=
  (injOn_singleCellGibbs ha hv hp μ).mono (Set.subset_univ _)

/-- Strict injectivity of `y ↦ prodCellGibbs a v y p μ` for `0 < a`, `0 < v`, `0 < p`. -/
theorem injOn_prodCellGibbs {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (μ : ℝ) :
    Set.InjOn (fun y ↦ prodCellGibbs a v y p μ) Set.univ := by
  intro y₁ _ y₂ _ heq; dsimp only at heq
  have h1 := isProbabilityMeasure_singleCellGibbs ha hv.le hp y₁ μ
  have h2 := isProbabilityMeasure_singleCellGibbs ha hv.le hp y₂ μ
  have hmap : (prodCellGibbs a v y₁ p μ).map (fun ω : ℕ → ℕ ↦ ω 0) =
      (prodCellGibbs a v y₂ p μ).map (fun ω : ℕ → ℕ ↦ ω 0) := by rw [heq]
  rw [prodCellGibbs_def, prodCellGibbs_def, Measure.infinitePi_map_eval,
    Measure.infinitePi_map_eval] at hmap
  exact injOn_singleCellGibbs ha hv hp μ trivial trivial hmap

/-- Strict injectivity of `y ↦ prodCellGibbs a v y p μ` on critical points `E₁ = 0`. -/
theorem injOn_prodCellGibbs_crit {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p) (μ : ℝ) :
    Set.InjOn (fun y ↦ prodCellGibbs a v y p μ) {y | freeEnergyDeriv₁ a v y p μ = 0} :=
  (injOn_prodCellGibbs ha hv hp μ).mono (Set.subset_univ _)


end Papers.arxiv_1610_01845
