module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Approximating
   permanents and hafnians", arXiv:1601.07518 (Discrete Analysis, 2017:2, DOI 10.19086/da.1244),
   https://arxiv.org/abs/1601.07518. Original paper copyright (c) 2017 Alexander Barvinok,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.ContinuousOn
public import PaperLib.LinearAlgebra.Permanent.Hafnian
public import PaperLib.LinearAlgebra.Permanent.Multidimensional
public import Papers.arxiv_1601_07518.InterpPolys
public import Papers.arxiv_1601_07518.LogBranches
public import Papers.arxiv_1601_07518.ZeroFreeDisk
public import Papers.arxiv_1601_07518.ZeroFreeL1

import PaperLib.Analysis.Complex.LogTaylorSleeve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1601_07518.CumulantPolys

/-!
# Logarithm Branches and Polynomial Approximations on Zero-Free Disks and $\ell^1$ Regions

This module establishes the canonical continuous and real-valued logarithm branches of matrix
permanents, symmetric matrix hafnians, and multidimensional tensor permanents on their zero-free
$\ell^\infty$-disk and $\ell^1$ regions, together with Barvinok's quasi-polynomial degree
approximations by truncated multivariate cumulant Taylor polynomials, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1601_07518.etaDisk_le_half`, `Papers.arxiv_1601_07518.etaL1_le_half`:
  uniform upper bounds $\eta_d(\theta) \le 1 / 2$ and $\eta^{\ell^1}_d \le 1 / 2$ for $d \ge 2$.
* **Disk permanent logarithm branch**: `exp_logPerm_of_dist_one_le_half`,
  `logPerm_real_of_dist_one_le_half`, `continuousOn_logPerm_disk`, `logPerm_unique_disk`.
* **Disk symmetric hafnian logarithm branch**: `exp_logHaf_of_dist_one_le_half`,
  `logHaf_real_of_dist_one_le_half`, `continuousOn_logHaf_disk`, `logHaf_unique_disk`.
* **Disk tensor permanent logarithm branch**: `exp_logMultiperm_of_dist_one_le`,
  `logMultiperm_real_of_dist_one_le`, `continuousOn_logMultiperm_disk`,
  `logMultiperm_unique_disk`.
* **Matrix row/column $\ell^1$ logarithm branch**: `exp_logPerm_of_row_col_l1`,
  `logPerm_real_of_row_col_l1`, `continuousOn_logPerm_l1`, `logPerm_unique_l1`.
* **Tensor slice $\ell^1$ logarithm branch**: `exp_logMultiperm_of_slice_l1`,
  `logMultiperm_real_of_slice_l1`, `continuousOn_logMultiperm_l1`,
  `logMultiperm_unique_l1`.
* **Polynomial approximation theorems**: `logPerm_approx_of_dist_one_le`,
  `logHaf_approx_of_dist_one_le`, `logMultiperm_approx_of_dist_one_le`,
  `logPerm_approx_of_row_col_l1`, `logMultiperm_approx_of_slice_l1`.

## Source correspondence

Corresponds to `barvinok.tex` (`arXiv:1601.07518`, Discrete Analysis, 2017:2, DOI 10.19086/da.1244):
* Sections 1.1, 2.1, 3.1 (logarithm branch selection on zero-free convex regions):
  domain branch theorems `exp_log*`, `log*_real`, `continuousOn_log*`, `log*_unique`.
* Theorem 1.4 and Section 7.2: `logPerm_approx_of_dist_one_le`.
* Theorem 2.4 and Section 7.3: `logHaf_approx_of_dist_one_le`.
* Theorem 3.2 and Section 7.4: `logMultiperm_approx_of_dist_one_le`.
* Theorems 1.6 and 3.6, and Section 7.5:
  `logPerm_approx_of_row_col_l1`, `logMultiperm_approx_of_slice_l1`.
-/

@[expose] public section

namespace Papers.arxiv_1601_07518

open Filter MeasureTheory Metric Set Topology
open scoped Nat

/-! ### 1. Radius Upper Bounds, Segment Perturbations, and `n = 1` Segment Log Bound -/

section Helpers

/-- For every dimension `d ≥ 2` and angle `θ > 0` with `(d - 1) * θ < 2 * π / 3`, the tensor
disk threshold satisfies `etaDisk d θ ≤ 1 / 2`. -/
theorem etaDisk_le_half {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ((d : ℝ) - 1) * θ < 2 * Real.pi / 3) : etaDisk d θ ≤ (1 / 2 : ℝ) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hθ_le : θ ≤ ((d : ℝ) - 1) * θ := le_mul_of_one_le_left hθ0.le hd1
  have hcos_le : Real.cos (((d : ℝ) - 1) * θ / 2) ≤ Real.cos (θ / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by linarith)
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  rw [etaDisk_def]
  calc
    Real.sin (θ / 2) * Real.cos (((d : ℝ) - 1) * θ / 2)
        ≤ Real.sin (θ / 2) * Real.cos (θ / 2) := mul_le_mul_of_nonneg_left hcos_le hsin_nn
    _ = Real.sin θ / 2 := by
        have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
          simpa [two_mul] using Real.sin_two_mul (θ / 2)
        linarith
    _ ≤ 1 / 2 := by linarith [Real.sin_le_one θ]

/-- For every dimension `d ≥ 2`, the slice $\ell^1$ threshold satisfies `etaL1 d ≤ 1 / 2`. -/
theorem etaL1_le_half {d : ℕ} (hd : 2 ≤ d) : etaL1 d ≤ (1 / 2 : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hα_pos : 0 < alphaBarvinok := alphaBarvinok_pos
  have hα_le : alphaBarvinok ≤ 1 := by linarith [alphaBarvinok_bounds.2]
  have hpow_α : alphaBarvinok ^ (d - 1) ≤ 1 := pow_le_one₀ hα_pos.le hα_le
  have hpow_d : ((d : ℝ) - 1) ^ (d - 1) ≤ (d : ℝ) ^ (d - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
  have hden_split : (d : ℝ) ^ d = (d : ℝ) ^ (d - 1) * (d : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [etaL1_def, hden_split]
  calc
    alphaBarvinok ^ (d - 1) * ((d : ℝ) - 1) ^ (d - 1) / ((d : ℝ) ^ (d - 1) * (d : ℝ))
        ≤ 1 * (d : ℝ) ^ (d - 1) / ((d : ℝ) ^ (d - 1) * (d : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hpow_α hpow_d (pow_nonneg (by linarith) _) zero_le_one
    _ = 1 / (d : ℝ) := by
        have hne : (d : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ hd_pos.ne'
        field_simp [hne]
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2

private lemma one_sub_segment_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (i j : Fin n) :
    1 - (allOnesMatrix n + z • (A - allOnesMatrix n)) i j = z * (1 - A i j) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    allOnesMatrix_apply]
  ring

private lemma isSymm_segment_matrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm)
    (z : ℂ) : (allOnesMatrix n + z • (A - allOnesMatrix n)).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, allOnesMatrix_apply, hA.apply]

private lemma one_sub_segment_tensor {d n : ℕ} (A : Hypermatrix d (Fin n) ℂ) (z : ℂ)
    (idx : Fin d → Fin n) :
    1 - (Hypermatrix.allOnesTensor (R := ℂ) d (Fin n) +
      z • (A - Hypermatrix.allOnesTensor (R := ℂ) d (Fin n))) idx = z * (1 - A idx) := by
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Hypermatrix.allOnesTensor_apply]
  ring

private lemma perm_segment_ne_zero_of_disk {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {η β : ℝ}
    (hA : ∀ i j, ‖1 - A i j‖ ≤ η) (hβη : β * η ≤ (1 / 2 : ℝ)) {z : ℂ} (hz : ‖z‖ ≤ β) :
    (allOnesMatrix n + z • (A - allOnesMatrix n)).permanent ≠ 0 := by
  refine permanent_ne_zero_of_dist_one_le_half _ fun i j ↦ ?_
  rw [one_sub_segment_matrix, norm_mul]
  exact (mul_le_mul hz (hA i j) (norm_nonneg _) ((norm_nonneg z).trans hz)).trans hβη

private lemma haf_segment_ne_zero_of_disk {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    {η β : ℝ} (hAsym : A.IsSymm) (hA : ∀ i j, ‖1 - A i j‖ ≤ η) (hβη : β * η ≤ (1 / 2 : ℝ))
    {z : ℂ} (hz : ‖z‖ ≤ β) :
    (allOnesMatrix (2 * n) + z • (A - allOnesMatrix (2 * n))).hafnian ≠ 0 := by
  refine hafnian_ne_zero_of_dist_one_le_half _ (isSymm_segment_matrix hAsym z) fun i j ↦ ?_
  rw [one_sub_segment_matrix, norm_mul]
  exact (mul_le_mul hz (hA i j) (norm_nonneg _) ((norm_nonneg z).trans hz)).trans hβη

private lemma multiperm_segment_ne_zero_of_disk {d n : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ((d : ℝ) - 1) * θ < 2 * Real.pi / 3) {A : Hypermatrix d (Fin n) ℂ} {η β : ℝ}
    (hA : ∀ idx, ‖1 - A idx‖ ≤ η) (hβη : β * η ≤ etaDisk d θ) {z : ℂ} (hz : ‖z‖ ≤ β) :
    (Hypermatrix.allOnesTensor (R := ℂ) d (Fin n) +
      z • (A - Hypermatrix.allOnesTensor (R := ℂ) d (Fin n))).permanent ≠ 0 := by
  refine multiperm_ne_zero_of_dist_one_le hd hθ0 hθ _ fun idx ↦ ?_
  rw [one_sub_segment_tensor, norm_mul]
  exact (mul_le_mul hz (hA idx) (norm_nonneg _) ((norm_nonneg z).trans hz)).trans hβη

private lemma perm_segment_ne_zero_of_l1 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {η β : ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, ‖1 - A i j‖ ≤ η * (n : ℝ))
    (hcol : ∀ j : Fin n, ∑ i : Fin n, ‖1 - A i j‖ ≤ η * (n : ℝ))
    (hβη : β * η ≤ alphaBarvinok / 4) {z : ℂ} (hz : ‖z‖ ≤ β) :
    (allOnesMatrix n + z • (A - allOnesMatrix n)).permanent ≠ 0 := by
  have hβ0 : 0 ≤ β := (norm_nonneg z).trans hz
  refine permanent_ne_zero_of_row_col_l1 _ (fun i ↦ ?_) (fun j ↦ ?_)
  · simp_rw [one_sub_segment_matrix, norm_mul, ← Finset.mul_sum]
    calc
      ‖z‖ * ∑ j : Fin n, ‖1 - A i j‖ ≤ β * (η * (n : ℝ)) :=
        mul_le_mul hz (hrow i) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hβ0
      _ = (β * η) * (n : ℝ) := by ring
      _ ≤ (alphaBarvinok / 4) * (n : ℝ) := mul_le_mul_of_nonneg_right hβη (Nat.cast_nonneg _)
      _ = alphaBarvinok * (n : ℝ) / 4 := by ring
  · simp_rw [one_sub_segment_matrix, norm_mul, ← Finset.mul_sum]
    calc
      ‖z‖ * ∑ i : Fin n, ‖1 - A i j‖ ≤ β * (η * (n : ℝ)) :=
        mul_le_mul hz (hcol j) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hβ0
      _ = (β * η) * (n : ℝ) := by ring
      _ ≤ (alphaBarvinok / 4) * (n : ℝ) := mul_le_mul_of_nonneg_right hβη (Nat.cast_nonneg _)
      _ = alphaBarvinok * (n : ℝ) / 4 := by ring

private lemma multiperm_segment_ne_zero_of_l1 {d n : ℕ} (hd : 2 ≤ d) {A : Hypermatrix d (Fin n) ℂ}
    {η β : ℝ}
    (hA : ∀ (k : Fin d) (c : Fin n),
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - A idx‖ ≤
        η * (n : ℝ) ^ (d - 1))
    (hβη : β * η ≤ etaL1 d) {z : ℂ} (hz : ‖z‖ ≤ β) :
    (Hypermatrix.allOnesTensor (R := ℂ) d (Fin n) +
      z • (A - Hypermatrix.allOnesTensor (R := ℂ) d (Fin n))).permanent ≠ 0 := by
  have hβ0 : 0 ≤ β := (norm_nonneg z).trans hz
  refine multiperm_ne_zero_of_slice_l1 hd _ fun k c ↦ ?_
  simp_rw [one_sub_segment_tensor, norm_mul, ← Finset.mul_sum]
  calc
    ‖z‖ * ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - A idx‖
        ≤ β * (η * (n : ℝ) ^ (d - 1)) :=
      mul_le_mul hz (hA k c) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hβ0
    _ = (β * η) * (n : ℝ) ^ (d - 1) := by ring
    _ ≤ etaL1 d * (n : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_right hβη (by positivity)

private lemma norm_polySegmentLog_linear_le {a : ℂ} (ha : ‖1 - a‖ ≤ (1 / 2 : ℝ)) :
    ‖polySegmentLog (Polynomial.C 1 + Polynomial.C (a - 1) * Polynomial.X)‖ ≤ Real.log 2 := by
  let g : Polynomial ℂ := Polynomial.C 1 + Polynomial.C (a - 1) * Polynomial.X
  have hg0 : g.eval 0 = 1 := by simp [g]
  have hder : ∀ t : ℝ, g.derivative.eval (t : ℂ) = a - 1 := fun t ↦ by simp [g]
  have hval : ∀ t : ℝ, g.eval (t : ℂ) = 1 + (a - 1) * (t : ℂ) := fun t ↦ by simp [g]
  have hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t / 2 ≤ ‖g.eval (t : ℂ)‖ := fun t ht ↦ by
    have heq : g.eval (t : ℂ) = 1 - (1 - a) * (t : ℂ) := by rw [hval t]; ring
    have hnorm : ‖(1 - a) * (t : ℂ)‖ ≤ t / 2 := by
      rw [norm_mul, Complex.norm_of_nonneg ht.1]
      nlinarith [ht.1]
    have hrev := norm_sub_norm_le (1 : ℂ) ((1 - a) * (t : ℂ))
    rw [← heq, norm_one] at hrev
    linarith
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g.eval (t : ℂ) ≠ 0 := fun t ht h0 ↦ by
    have := hlow t ht
    rw [h0, norm_zero] at this
    linarith [ht.2]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖g.derivative.eval (t : ℂ) / g.eval (t : ℂ)‖ ≤ (1 / 2 : ℝ) / (1 - t / 2) := fun t ht ↦ by
    rw [norm_div, hder t, norm_sub_rev]
    exact div_le_div₀ (by norm_num) ha (by linarith [ht.2]) (hlow t ht)
  have hf_cont : ContinuousOn (fun t : ℝ ↦ ‖g.derivative.eval (t : ℂ) / g.eval (t : ℂ)‖)
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (ContinuousOn.div
      (g.derivative.continuous.comp Complex.continuous_ofReal).continuousOn
      (g.continuous.comp Complex.continuous_ofReal).continuousOn hne).norm
  have hg_cont : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) / (1 - t / 2)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div continuousOn_const
      (continuous_const.sub (continuous_id.div_const 2)).continuousOn
      fun t ht ↦ by linarith [ht.2]
  have hint_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s / 2)) ((1 / 2 : ℝ) / (1 - t / 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / 2) (-1 / 2) t := by
      have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const 2)
      simpa only [zero_sub, neg_div] using hsub
    have h2 : 1 - t / 2 ≠ 0 := by linarith [ht.2]
    have h3 := (h1.log h2).neg
    convert h3 using 1
    ring
  have hint_val : ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) / (1 - t / 2) = Real.log 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hint_deriv hg_cont.intervalIntegrable]
    have hlog_half : Real.log (1 - (1 : ℝ) / 2) = -Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hlog_half]
    simp
  rw [polySegmentLog_def, hg0, Complex.log_one, zero_add]
  calc
    ‖∫ t in (0 : ℝ)..1, g.derivative.eval (t : ℂ) / g.eval (t : ℂ)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖g.derivative.eval (t : ℂ) / g.eval (t : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) / (1 - t / 2) :=
          intervalIntegral.integral_mono_on zero_le_one
            hf_cont.intervalIntegrable hg_cont.intervalIntegrable hpt
    _ = Real.log 2 := hint_val

end Helpers

/-! ### 2. Canonical Logarithm Branches on Zero-Free Disks and $\ell^1$ Regions -/

section DomainBranches

/-- On the matrix disk `‖1 - Z i j‖ ≤ 1 / 2`, `Complex.exp (logPerm Z) = Z.permanent`. -/
theorem exp_logPerm_of_dist_one_le_half {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)) :
    Complex.exp (logPerm Z) = Z.permanent :=
  exp_logPerm_of_segment fun t ht ↦ perm_segment_ne_zero_of_disk (η := 1 / 2) (β := 1) hZ
    (by norm_num) (by rw [Complex.norm_of_nonneg ht.1]; exact ht.2)

/-- For a real `n × n` matrix `Z` in the disk `‖1 - Z i j‖ ≤ 1 / 2`, `Z.permanent` is positive
real and `logPerm Z = Real.log Z.permanent.re`. -/
theorem logPerm_real_of_dist_one_le_half {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZre : ∀ i j, (Z i j).im = 0) (hZ : ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)) :
    0 < Z.permanent.re ∧ Z.permanent.im = 0 ∧ logPerm Z = (Real.log Z.permanent.re : ℂ) :=
  logPerm_real_of_segment hZre fun t ht ↦ perm_segment_ne_zero_of_disk (η := 1 / 2) (β := 1) hZ
    (by norm_num) (by rw [Complex.norm_of_nonneg ht.1]; exact ht.2)

/-- `logPerm` is continuous on `{Z : Matrix (Fin n) (Fin n) ℂ | ∀ i j, ‖1 - Z i j‖ ≤ 1 / 2}`. -/
theorem continuousOn_logPerm_disk (n : ℕ) :
    ContinuousOn logPerm
      {Z : Matrix (Fin n) (Fin n) ℂ | ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)} := by
  refine continuousOn_logPerm (fun Z hZ t ht i j ↦ ?_)
    (fun Z hZ ↦ permanent_ne_zero_of_dist_one_le_half Z hZ)
  rw [one_sub_segment_matrix, norm_mul, Complex.norm_of_nonneg ht.1]
  calc
    t * ‖1 - Z i j‖ ≤ 1 * (1 / 2 : ℝ) := mul_le_mul ht.2 (hZ i j) (norm_nonneg _) zero_le_one
    _ = 1 / 2 := one_mul _

/-- `logPerm` is the unique continuous logarithm of `Matrix.permanent` on the disk
`‖1 - Z i j‖ ≤ 1 / 2` normalized by `L (allOnesMatrix n) = Real.log n!`. -/
theorem logPerm_unique_disk {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hL_cont : ContinuousOn L {Z : Matrix (Fin n) (Fin n) ℂ | ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)})
    (hL_exp : ∀ Z, (∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)) → Complex.exp (L Z) = Z.permanent)
    (hL_J : L (allOnesMatrix n) = (Real.log n.factorial : ℂ)) :
    Set.EqOn L logPerm {Z : Matrix (Fin n) (Fin n) ℂ | ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)} := by
  refine logPerm_unique (fun Z hZ t ht i j ↦ ?_)
    (fun Z hZ ↦ permanent_ne_zero_of_dist_one_le_half Z hZ) hL_cont (fun Z hZ ↦ hL_exp Z hZ) hL_J
  rw [one_sub_segment_matrix, norm_mul, Complex.norm_of_nonneg ht.1]
  calc
    t * ‖1 - Z i j‖ ≤ 1 * (1 / 2 : ℝ) := mul_le_mul ht.2 (hZ i j) (norm_nonneg _) zero_le_one
    _ = 1 / 2 := one_mul _

/-- On the symmetric hafnian disk `‖1 - Z i j‖ ≤ 1 / 2`, `Complex.exp (logHaf Z) = Z.hafnian`. -/
theorem exp_logHaf_of_dist_one_le_half {n : ℕ} {Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hZsym : Z.IsSymm) (hZ : ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)) :
    Complex.exp (logHaf Z) = Z.hafnian :=
  exp_logHaf_of_segment fun t ht ↦ haf_segment_ne_zero_of_disk (η := 1 / 2) (β := 1) hZsym hZ
    (by norm_num) (by rw [Complex.norm_of_nonneg ht.1]; exact ht.2)

/-- For a real `2n × 2n` symmetric matrix `Z` in `‖1 - Z i j‖ ≤ 1 / 2`, `Z.hafnian` is positive
real and `logHaf Z = Real.log Z.hafnian.re`. -/
theorem logHaf_real_of_dist_one_le_half {n : ℕ} {Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hZsym : Z.IsSymm) (hZre : ∀ i j, (Z i j).im = 0)
    (hZ : ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)) :
    0 < Z.hafnian.re ∧ Z.hafnian.im = 0 ∧ logHaf Z = (Real.log Z.hafnian.re : ℂ) :=
  logHaf_real_of_segment hZre fun t ht ↦ haf_segment_ne_zero_of_disk (η := 1 / 2) (β := 1) hZsym hZ
    (by norm_num) (by rw [Complex.norm_of_nonneg ht.1]; exact ht.2)

/-- `logHaf` is continuous on the symmetric matrix disk `‖1 - Z i j‖ ≤ 1 / 2`. -/
theorem continuousOn_logHaf_disk (n : ℕ) :
    ContinuousOn logHaf
      {Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ | Z.IsSymm ∧ ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)} := by
  refine continuousOn_logHaf (fun Z hZ t ht ↦ ?_)
    (fun Z hZ ↦ hafnian_ne_zero_of_dist_one_le_half Z hZ.1 hZ.2)
  refine ⟨isSymm_segment_matrix hZ.1 (t : ℂ), fun i j ↦ ?_⟩
  rw [one_sub_segment_matrix, norm_mul, Complex.norm_of_nonneg ht.1]
  calc
    t * ‖1 - Z i j‖ ≤ 1 * (1 / 2 : ℝ) := mul_le_mul ht.2 (hZ.2 i j) (norm_nonneg _) zero_le_one
    _ = 1 / 2 := one_mul _

/-- `logHaf` is the unique continuous logarithm of `Matrix.hafnian` on the symmetric matrix disk
`‖1 - Z i j‖ ≤ 1 / 2` normalized by `L (allOnesMatrix (2 * n)) = Real.log ((2 * n - 1)‼)`. -/
theorem logHaf_unique_disk {n : ℕ} {L : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ → ℂ}
    (hL_cont : ContinuousOn L
      {Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ | Z.IsSymm ∧ ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)})
    (hL_exp : ∀ Z, Z.IsSymm → (∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)) →
      Complex.exp (L Z) = Z.hafnian)
    (hL_J : L (allOnesMatrix (2 * n)) = (Real.log ((2 * n - 1)‼ : ℕ) : ℂ)) :
    Set.EqOn L logHaf
      {Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ | Z.IsSymm ∧ ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)} := by
  refine logHaf_unique
    (S := {Z : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ |
      Z.IsSymm ∧ ∀ i j, ‖1 - Z i j‖ ≤ (1 / 2 : ℝ)})
    (fun Z hZ t ht ↦ ?_)
    (fun Z hZ ↦ hafnian_ne_zero_of_dist_one_le_half Z hZ.1 hZ.2)
    hL_cont (fun Z hZ ↦ hL_exp Z hZ.1 hZ.2) hL_J
  refine ⟨isSymm_segment_matrix hZ.1 (t : ℂ), fun i j ↦ ?_⟩
  rw [one_sub_segment_matrix, norm_mul, Complex.norm_of_nonneg ht.1]
  calc
    t * ‖1 - Z i j‖ ≤ 1 * (1 / 2 : ℝ) := mul_le_mul ht.2 (hZ.2 i j) (norm_nonneg _) zero_le_one
    _ = 1 / 2 := one_mul _

/-- On the tensor disk `‖1 - Z idx‖ ≤ etaDisk d θ`,
`Complex.exp (logMultiperm Z) = Z.permanent`. -/
theorem exp_logMultiperm_of_dist_one_le {d n : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ((d : ℝ) - 1) * θ < 2 * Real.pi / 3) {Z : Hypermatrix d (Fin n) ℂ}
    (hZ : ∀ idx, ‖1 - Z idx‖ ≤ etaDisk d θ) :
    Complex.exp (logMultiperm Z) = Z.permanent :=
  exp_logMultiperm_of_segment fun t ht ↦ multiperm_segment_ne_zero_of_disk hd hθ0 hθ hZ
    (by rw [one_mul]) (by rw [Complex.norm_of_nonneg ht.1]; exact ht.2)

/-- For a real `d`-dimensional hypermatrix `Z` (`d ≥ 2`) in `‖1 - Z idx‖ ≤ etaDisk d θ`,
`Z.permanent` is positive real and `logMultiperm Z = Real.log Z.permanent.re`. -/
theorem logMultiperm_real_of_dist_one_le {d n : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ((d : ℝ) - 1) * θ < 2 * Real.pi / 3) {Z : Hypermatrix d (Fin n) ℂ}
    (hZre : ∀ idx, (Z idx).im = 0) (hZ : ∀ idx, ‖1 - Z idx‖ ≤ etaDisk d θ) :
    0 < Z.permanent.re ∧ Z.permanent.im = 0 ∧
      logMultiperm Z = (Real.log Z.permanent.re : ℂ) :=
  logMultiperm_real_of_segment (by omega : 1 ≤ d) hZre fun t ht ↦
    multiperm_segment_ne_zero_of_disk hd hθ0 hθ hZ
      (by rw [one_mul]) (by rw [Complex.norm_of_nonneg ht.1]; exact ht.2)

/-- `logMultiperm` is continuous on the hypermatrix disk
`{Z : Hypermatrix d (Fin n) ℂ | ∀ idx, ‖1 - Z idx‖ ≤ etaDisk d θ}`. -/
theorem continuousOn_logMultiperm_disk {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ((d : ℝ) - 1) * θ < 2 * Real.pi / 3) (n : ℕ) :
    ContinuousOn logMultiperm
      {Z : Hypermatrix d (Fin n) ℂ | ∀ idx, ‖1 - Z idx‖ ≤ etaDisk d θ} := by
  refine continuousOn_logMultiperm (by omega : 1 ≤ d) (fun Z hZ t ht idx ↦ ?_)
    (fun Z hZ ↦ multiperm_ne_zero_of_dist_one_le hd hθ0 hθ Z hZ)
  rw [one_sub_segment_tensor, norm_mul, Complex.norm_of_nonneg ht.1]
  calc
    t * ‖1 - Z idx‖ ≤ 1 * etaDisk d θ := mul_le_mul ht.2 (hZ idx) (norm_nonneg _) zero_le_one
    _ = etaDisk d θ := one_mul _

/-- `logMultiperm` is the unique continuous logarithm of `Hypermatrix.permanent` on the disk
`‖1 - Z idx‖ ≤ etaDisk d θ` normalized by
`L (Hypermatrix.allOnesTensor d (Fin n)) = Real.log ((n!) ^ (d - 1))`. -/
theorem logMultiperm_unique_disk {d n : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ((d : ℝ) - 1) * θ < 2 * Real.pi / 3) {L : Hypermatrix d (Fin n) ℂ → ℂ}
    (hL_cont : ContinuousOn L {Z : Hypermatrix d (Fin n) ℂ | ∀ idx, ‖1 - Z idx‖ ≤ etaDisk d θ})
    (hL_exp : ∀ Z, (∀ idx, ‖1 - Z idx‖ ≤ etaDisk d θ) →
      Complex.exp (L Z) = Z.permanent)
    (hL_J : L (Hypermatrix.allOnesTensor d (Fin n)) =
      (Real.log ((n.factorial : ℝ) ^ (d - 1)) : ℂ)) :
    Set.EqOn L logMultiperm {Z : Hypermatrix d (Fin n) ℂ | ∀ idx, ‖1 - Z idx‖ ≤ etaDisk d θ} := by
  refine logMultiperm_unique (by omega : 1 ≤ d) (fun Z hZ t ht idx ↦ ?_)
    (fun Z hZ ↦ multiperm_ne_zero_of_dist_one_le hd hθ0 hθ Z hZ)
    hL_cont (fun Z hZ ↦ hL_exp Z hZ) hL_J
  rw [one_sub_segment_tensor, norm_mul, Complex.norm_of_nonneg ht.1]
  calc
    t * ‖1 - Z idx‖ ≤ 1 * etaDisk d θ := mul_le_mul ht.2 (hZ idx) (norm_nonneg _) zero_le_one
    _ = etaDisk d θ := one_mul _

/-- On the matrix row/column $\ell^1$ region, `Complex.exp (logPerm Z) = Z.permanent`. -/
theorem exp_logPerm_of_row_col_l1 {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4) :
    Complex.exp (logPerm Z) = Z.permanent :=
  exp_logPerm_of_segment fun t ht ↦ perm_segment_ne_zero_of_l1
    (η := alphaBarvinok / 4) (β := 1)
    (fun i ↦ (hrow i).trans_eq (by ring)) (fun j ↦ (hcol j).trans_eq (by ring))
    (by rw [one_mul]) (by rw [Complex.norm_of_nonneg ht.1]; exact ht.2)

/-- For a real `n × n` matrix `Z` in the row/column $\ell^1$ region, `Z.permanent` is positive
real and `logPerm Z = Real.log Z.permanent.re`. -/
theorem logPerm_real_of_row_col_l1 {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZre : ∀ i j, (Z i j).im = 0)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4) :
    0 < Z.permanent.re ∧ Z.permanent.im = 0 ∧ logPerm Z = (Real.log Z.permanent.re : ℂ) :=
  logPerm_real_of_segment hZre fun t ht ↦ perm_segment_ne_zero_of_l1
    (η := alphaBarvinok / 4) (β := 1)
    (fun i ↦ (hrow i).trans_eq (by ring)) (fun j ↦ (hcol j).trans_eq (by ring))
    (by rw [one_mul]) (by rw [Complex.norm_of_nonneg ht.1]; exact ht.2)

/-- `logPerm` is continuous on the matrix row/column $\ell^1$ zero-free region. -/
theorem continuousOn_logPerm_l1 (n : ℕ) :
    ContinuousOn logPerm
      {Z : Matrix (Fin n) (Fin n) ℂ |
        (∀ i : Fin n, ∑ j : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4) ∧
        (∀ j : Fin n, ∑ i : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4)} := by
  refine continuousOn_logPerm (fun Z hZ t ht ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩)
    (fun Z hZ ↦ permanent_ne_zero_of_row_col_l1 Z hZ.1 hZ.2)
  · simp_rw [one_sub_segment_matrix, norm_mul, Complex.norm_of_nonneg ht.1, ← Finset.mul_sum]
    calc
      t * ∑ j : Fin n, ‖1 - Z i j‖ ≤ 1 * (alphaBarvinok * (n : ℝ) / 4) :=
        mul_le_mul ht.2 (hZ.1 i) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
      _ = alphaBarvinok * (n : ℝ) / 4 := one_mul _
  · simp_rw [one_sub_segment_matrix, norm_mul, Complex.norm_of_nonneg ht.1, ← Finset.mul_sum]
    calc
      t * ∑ i : Fin n, ‖1 - Z i j‖ ≤ 1 * (alphaBarvinok * (n : ℝ) / 4) :=
        mul_le_mul ht.2 (hZ.2 j) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
      _ = alphaBarvinok * (n : ℝ) / 4 := one_mul _

/-- `logPerm` is the unique continuous logarithm of `Matrix.permanent` on the row/column $\ell^1$
region normalized by `L (allOnesMatrix n) = Real.log n!`. -/
theorem logPerm_unique_l1 {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hL_cont : ContinuousOn L
      {Z : Matrix (Fin n) (Fin n) ℂ |
        (∀ i : Fin n, ∑ j : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4) ∧
        (∀ j : Fin n, ∑ i : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4)})
    (hL_exp : ∀ Z,
      (∀ i : Fin n, ∑ j : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4) →
      (∀ j : Fin n, ∑ i : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4) →
      Complex.exp (L Z) = Z.permanent)
    (hL_J : L (allOnesMatrix n) = (Real.log n.factorial : ℂ)) :
    Set.EqOn L logPerm
      {Z : Matrix (Fin n) (Fin n) ℂ |
        (∀ i : Fin n, ∑ j : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4) ∧
        (∀ j : Fin n, ∑ i : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4)} := by
  refine logPerm_unique
    (S := {Z : Matrix (Fin n) (Fin n) ℂ |
      (∀ i : Fin n, ∑ j : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4) ∧
      (∀ j : Fin n, ∑ i : Fin n, ‖1 - Z i j‖ ≤ alphaBarvinok * (n : ℝ) / 4)})
    (fun Z hZ t ht ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩)
    (fun Z hZ ↦ permanent_ne_zero_of_row_col_l1 Z hZ.1 hZ.2)
    hL_cont (fun Z hZ ↦ hL_exp Z hZ.1 hZ.2) hL_J
  · simp_rw [one_sub_segment_matrix, norm_mul, Complex.norm_of_nonneg ht.1, ← Finset.mul_sum]
    calc
      t * ∑ j : Fin n, ‖1 - Z i j‖ ≤ 1 * (alphaBarvinok * (n : ℝ) / 4) :=
        mul_le_mul ht.2 (hZ.1 i) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
      _ = alphaBarvinok * (n : ℝ) / 4 := one_mul _
  · simp_rw [one_sub_segment_matrix, norm_mul, Complex.norm_of_nonneg ht.1, ← Finset.mul_sum]
    calc
      t * ∑ i : Fin n, ‖1 - Z i j‖ ≤ 1 * (alphaBarvinok * (n : ℝ) / 4) :=
        mul_le_mul ht.2 (hZ.2 j) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
      _ = alphaBarvinok * (n : ℝ) / 4 := one_mul _

/-- On the tensor slice $\ell^1$ region (`d ≥ 2`),
`Complex.exp (logMultiperm Z) = Z.permanent`. -/
theorem exp_logMultiperm_of_slice_l1 {d n : ℕ} (hd : 2 ≤ d) {Z : Hypermatrix d (Fin n) ℂ}
    (hZ : ∀ (k : Fin d) (c : Fin n),
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - Z idx‖ ≤
        etaL1 d * (n : ℝ) ^ (d - 1)) :
    Complex.exp (logMultiperm Z) = Z.permanent :=
  exp_logMultiperm_of_segment fun t ht ↦ multiperm_segment_ne_zero_of_l1 hd hZ
    (by rw [one_mul]) (by rw [Complex.norm_of_nonneg ht.1]; exact ht.2)

/-- For a real `d`-dimensional hypermatrix `Z` (`d ≥ 2`) in the slice $\ell^1$ region,
`Z.permanent` is positive real and `logMultiperm Z = Real.log Z.permanent.re`. -/
theorem logMultiperm_real_of_slice_l1 {d n : ℕ} (hd : 2 ≤ d) {Z : Hypermatrix d (Fin n) ℂ}
    (hZre : ∀ idx, (Z idx).im = 0)
    (hZ : ∀ (k : Fin d) (c : Fin n),
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - Z idx‖ ≤
        etaL1 d * (n : ℝ) ^ (d - 1)) :
    0 < Z.permanent.re ∧ Z.permanent.im = 0 ∧
      logMultiperm Z = (Real.log Z.permanent.re : ℂ) :=
  logMultiperm_real_of_segment (by omega : 1 ≤ d) hZre fun t ht ↦
    multiperm_segment_ne_zero_of_l1 hd hZ
      (by rw [one_mul]) (by rw [Complex.norm_of_nonneg ht.1]; exact ht.2)

/-- `logMultiperm` is continuous on the tensor slice $\ell^1$ zero-free region (`d ≥ 2`). -/
theorem continuousOn_logMultiperm_l1 {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ContinuousOn logMultiperm
      {Z : Hypermatrix d (Fin n) ℂ |
        ∀ (k : Fin d) (c : Fin n),
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - Z idx‖ ≤
            etaL1 d * (n : ℝ) ^ (d - 1)} := by
  refine continuousOn_logMultiperm (by omega : 1 ≤ d) (fun Z hZ t ht k c ↦ ?_)
    (fun Z hZ ↦ multiperm_ne_zero_of_slice_l1 hd Z hZ)
  simp_rw [one_sub_segment_tensor, norm_mul, Complex.norm_of_nonneg ht.1, ← Finset.mul_sum]
  calc
    t * ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - Z idx‖
        ≤ 1 * (etaL1 d * (n : ℝ) ^ (d - 1)) :=
      mul_le_mul ht.2 (hZ k c) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
    _ = etaL1 d * (n : ℝ) ^ (d - 1) := one_mul _

/-- `logMultiperm` is the unique continuous logarithm of `Hypermatrix.permanent` on the slice
$\ell^1$ region (`d ≥ 2`) normalized by
`L (Hypermatrix.allOnesTensor d (Fin n)) = Real.log ((n!) ^ (d - 1))`. -/
theorem logMultiperm_unique_l1 {d n : ℕ} (hd : 2 ≤ d) {L : Hypermatrix d (Fin n) ℂ → ℂ}
    (hL_cont : ContinuousOn L
      {Z : Hypermatrix d (Fin n) ℂ |
        ∀ (k : Fin d) (c : Fin n),
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - Z idx‖ ≤
            etaL1 d * (n : ℝ) ^ (d - 1)})
    (hL_exp : ∀ Z,
      (∀ (k : Fin d) (c : Fin n),
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - Z idx‖ ≤
          etaL1 d * (n : ℝ) ^ (d - 1)) →
      Complex.exp (L Z) = Z.permanent)
    (hL_J : L (Hypermatrix.allOnesTensor d (Fin n)) =
      (Real.log ((n.factorial : ℝ) ^ (d - 1)) : ℂ)) :
    Set.EqOn L logMultiperm
      {Z : Hypermatrix d (Fin n) ℂ |
        ∀ (k : Fin d) (c : Fin n),
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - Z idx‖ ≤
            etaL1 d * (n : ℝ) ^ (d - 1)} := by
  refine logMultiperm_unique (by omega : 1 ≤ d)
    (S := {Z : Hypermatrix d (Fin n) ℂ |
      ∀ (k : Fin d) (c : Fin n),
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - Z idx‖ ≤
          etaL1 d * (n : ℝ) ^ (d - 1)})
    (fun Z hZ t ht k c ↦ ?_)
    (fun Z hZ ↦ multiperm_ne_zero_of_slice_l1 hd Z hZ) hL_cont (fun Z hZ ↦ hL_exp Z hZ) hL_J
  simp_rw [one_sub_segment_tensor, norm_mul, Complex.norm_of_nonneg ht.1, ← Finset.mul_sum]
  calc
    t * ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - Z idx‖
        ≤ 1 * (etaL1 d * (n : ℝ) ^ (d - 1)) :=
      mul_le_mul ht.2 (hZ k c) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
    _ = etaL1 d * (n : ℝ) ^ (d - 1) := one_mul _

end DomainBranches

/-! ### 3. Degree-Logarithmic Polynomial Approximations on Zero-Free Disks and $\ell^1$ Regions -/

section Approximations

private lemma exists_taylor_degree_of_radius {η η_max : ℝ} (hη0 : 0 ≤ η) (hη : η < η_max) :
    ∃ γ > 0, ∃ β > 1, β * η ≤ η_max ∧
      ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ε < 1 → (2 ≤ n ∨ ε < (7 / 10 : ℝ)) →
        ∃ m : ℕ, (m : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
          (n : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) ≤ ε := by
  have hη_max_pos : 0 < η_max := lt_of_le_of_lt hη0 hη
  let η' : ℝ := max η (η_max / 2)
  have hη'_pos : 0 < η' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hη'_lt : η' < η_max := max_lt hη (by linarith)
  have hη_le : η ≤ η' := le_max_left _ _
  let β : ℝ := η_max / η'
  have hβ : 1 < β := (one_lt_div hη'_pos).mpr hη'_lt
  have hβη : β * η ≤ η_max := by
    calc
      β * η ≤ β * η' := mul_le_mul_of_nonneg_left hη_le (by positivity)
      _ = η_max := div_mul_cancel₀ η_max hη'_pos.ne'
  obtain ⟨γ₀, hγ₀, hdeg⟩ := Real.exists_nat_le_gamma_log_sub_log hβ
  have hlog710_neg : Real.log (7 / 10 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hneg_log710_pos : 0 < -Real.log (7 / 10 : ℝ) := neg_pos.mpr hlog710_neg
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := max 1 (Real.log 2 / (-Real.log (7 / 10 : ℝ)))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  refine ⟨c * γ₀, mul_pos hc0 hγ₀, β, hβ, hβη, fun n hn ε hε0 hε1 hcase ↦ ?_⟩
  rcases Nat.lt_or_ge n 2 with hn_lt2 | hn2
  · have hn1 : n = 1 := by omega
    have hε710 : ε < (7 / 10 : ℝ) := by
      rcases hcase with h2 | h7
      · omega
      · exact h7
    let ε' : ℝ := min ε (1 / 2 : ℝ)
    have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
    have hε'half : ε' ≤ 1 / 2 := min_le_right _ _
    have hε'1 : ε' < 1 := hε'half.trans_lt (by norm_num)
    have hε'ε : ε' ≤ ε := min_le_left _ _
    obtain ⟨m, hm_deg, hm_err⟩ := hdeg hn hε'0 hε'1 (Or.inr hε'half)
    refine ⟨m, ?_, hm_err.trans hε'ε⟩
    have hlog_cmp : Real.log n - Real.log ε' ≤ c * (Real.log n - Real.log ε) := by
      subst hn1
      rw [Nat.cast_one, Real.log_one, zero_sub, zero_sub]
      rcases le_total ε (1 / 2 : ℝ) with hle | hge
      · have hε'_eq : ε' = ε := min_eq_left hle
        rw [hε'_eq]
        exact le_mul_of_one_le_left (neg_nonneg.mpr (Real.log_neg hε0 hε1).le) hc1
      · have hε'_eq : ε' = 1 / 2 := min_eq_right hge
        rw [hε'_eq, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
        have hratio : Real.log 2 ≤ c * (-Real.log (7 / 10 : ℝ)) := by
          have := le_max_right (1 : ℝ) (Real.log 2 / (-Real.log (7 / 10 : ℝ)))
          exact (div_le_iff₀ hneg_log710_pos).mp this
        have hlogε_lt : -Real.log (7 / 10 : ℝ) ≤ -Real.log ε :=
          neg_le_neg (Real.log_le_log hε0 hε710.le)
        exact hratio.trans (mul_le_mul_of_nonneg_left hlogε_lt hc0.le)
    calc
      (m : ℝ) ≤ γ₀ * (Real.log n - Real.log ε') := hm_deg
      _ ≤ γ₀ * (c * (Real.log n - Real.log ε)) := mul_le_mul_of_nonneg_left hlog_cmp hγ₀.le
      _ = (c * γ₀) * (Real.log n - Real.log ε) := by ring
  · obtain ⟨m, hm_deg, hm_err⟩ := hdeg hn hε0 hε1 (Or.inl hn2)
    have hlog_nn : 0 ≤ Real.log n - Real.log ε := by
      have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      have h2 : Real.log ε < 0 := Real.log_neg hε0 hε1
      linarith
    refine ⟨m, ?_, hm_err⟩
    calc
      (m : ℝ) ≤ γ₀ * (Real.log n - Real.log ε) := hm_deg
      _ ≤ c * (γ₀ * (Real.log n - Real.log ε)) := le_mul_of_one_le_left (by positivity) hc1
      _ = (c * γ₀) * (Real.log n - Real.log ε) := by ring

private lemma approx_from_segment {Obj : ℕ → Type*} {Var : ℕ → Type*}
    (logFn : ∀ {n : ℕ}, Obj n → ℂ)
    (taylorPoly : ∀ n : ℕ, ℕ → MvPolynomial (Var n) ℂ)
    (assign : ∀ {n : ℕ}, Obj n → Var n → ℂ)
    (Pred : ∀ {n : ℕ}, Obj n → Prop)
    {η η_max : ℝ} (hη0 : 0 ≤ η) (hη : η < η_max)
    (hdeg_poly : ∀ n m, (taylorPoly n m).totalDegree ≤ m)
    (htriv_bound : ∀ A : Obj 1, Pred A → ‖logFn A‖ ≤ Real.log 2)
    (htaylor : ∀ (n m : ℕ) {β : ℝ}, 1 < β → β * η ≤ η_max → ∀ A : Obj n, Pred A →
      ‖logFn A - MvPolynomial.eval (assign A) (taylorPoly n m)‖ ≤
        (n : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1))) :
    ∃ γ > 0, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Var n) ℂ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
        ∀ A : Obj n, Pred A → ‖logFn A - MvPolynomial.eval (assign A) p‖ ≤ ε := by
  obtain ⟨γ, hγ, β, hβ, hβη, hdeg⟩ := exists_taylor_degree_of_radius hη0 hη
  refine ⟨γ, hγ, fun n hn ε hε0 hε1 ↦ ?_⟩
  by_cases htriv : n = 1 ∧ (7 / 10 : ℝ) ≤ ε
  · obtain ⟨rfl, hε7⟩ := htriv
    refine ⟨0, ?_, fun A hA ↦ ?_⟩
    · rw [MvPolynomial.totalDegree_zero, Nat.cast_zero, Nat.cast_one, Real.log_one, zero_sub]
      exact mul_nonneg hγ.le (neg_nonneg.mpr (Real.log_neg hε0 hε1).le)
    · rw [map_zero, sub_zero]
      exact (htriv_bound A hA).trans (Real.log_two_lt_d9.le.trans (by norm_num; linarith))
  · have hcase : 2 ≤ n ∨ ε < (7 / 10 : ℝ) := by
      rcases Nat.lt_or_ge n 2 with hn_lt2 | hn2
      · exact Or.inr (lt_of_not_ge fun hle ↦ htriv ⟨by omega, hle⟩)
      · exact Or.inl hn2
    obtain ⟨m, hm_deg, hm_err⟩ := hdeg n hn ε hε0 hε1 hcase
    refine ⟨taylorPoly n m, (Nat.cast_le.mpr (hdeg_poly n m)).trans hm_deg, fun A hA ↦ ?_⟩
    exact (htaylor n m hβ hβη A hA).trans hm_err

private lemma perm_taylor_approx_of_ball {n m : ℕ} {β : ℝ} (hβ : 1 < β)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hg₀ : ∀ z : ℂ, ‖z‖ ≤ β → (permInterpPoly A).eval z ≠ 0) :
    ‖logPerm A - MvPolynomial.eval (fun q : Fin n × Fin n ↦ A q.1 q.2)
        (permTaylorMvPoly n m)‖ ≤
      (n : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by
  obtain ⟨f, hf, hfg, hf0, hbound⟩ := exists_log_poly_taylor_bound (permInterpPoly A) hβ hg₀
  have hf0' : f 0 = (Real.log n.factorial : ℂ) := by
    rw [hf0, permInterpPoly_eval_zero, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg _)]
  have hlog : logPerm A = f 1 := logPerm_eq_of_differentiableOn_ball A hβ hf hfg hf0'
  have heval : MvPolynomial.eval (fun q : Fin n × Fin n ↦ A q.1 q.2) (permTaylorMvPoly n m) =
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) :=
    eval_permTaylorMvPoly A Metric.isOpen_ball (Metric.mem_ball_self (by linarith)) hf hfg hf0'
  have hden : 0 < (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by
    have : 0 < β - 1 := sub_pos.mpr hβ
    positivity
  have hdeg : ((permInterpPoly A).natDegree : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast natDegree_permInterpPoly_le A
  rw [hlog, heval]
  exact (hbound m).trans (div_le_div_of_nonneg_right hdeg hden.le)

private lemma haf_taylor_approx_of_ball {n m : ℕ} {β : ℝ} (hβ : 1 < β)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (hg₀ : ∀ z : ℂ, ‖z‖ ≤ β → (hafInterpPoly A).eval z ≠ 0) :
    ‖logHaf A - MvPolynomial.eval (fun q : Fin (2 * n) × Fin (2 * n) ↦ A q.1 q.2)
        (hafTaylorMvPoly n m)‖ ≤
      (n : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by
  obtain ⟨f, hf, hfg, hf0, hbound⟩ := exists_log_poly_taylor_bound (hafInterpPoly A) hβ hg₀
  have hf0' : f 0 = (Real.log ((2 * n - 1)‼ : ℕ) : ℂ) := by
    rw [hf0, hafInterpPoly_eval_zero, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg _)]
  have hlog : logHaf A = f 1 := logHaf_eq_of_differentiableOn_ball A hβ hf hfg hf0'
  have heval :
      MvPolynomial.eval (fun q : Fin (2 * n) × Fin (2 * n) ↦ A q.1 q.2) (hafTaylorMvPoly n m) =
        ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) :=
    eval_hafTaylorMvPoly A Metric.isOpen_ball (Metric.mem_ball_self (by linarith)) hf hfg hf0'
  have hden : 0 < (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by
    have : 0 < β - 1 := sub_pos.mpr hβ
    positivity
  have hdeg : ((hafInterpPoly A).natDegree : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast natDegree_hafInterpPoly_le A
  rw [hlog, heval]
  exact (hbound m).trans (div_le_div_of_nonneg_right hdeg hden.le)

private lemma multiperm_taylor_approx_of_ball {d n m : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 1 < β)
    (A : Hypermatrix d (Fin n) ℂ)
    (hg₀ : ∀ z : ℂ, ‖z‖ ≤ β → (multipermInterpPoly A).eval z ≠ 0) :
    ‖logMultiperm A - MvPolynomial.eval A (multipermTaylorMvPoly d n m)‖ ≤
      (n : ℝ) / (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by
  obtain ⟨f, hf, hfg, hf0, hbound⟩ := exists_log_poly_taylor_bound (multipermInterpPoly A) hβ hg₀
  have hf0' : f 0 = (Real.log ((n.factorial : ℝ) ^ (d - 1)) : ℂ) := by
    have hcast : ((n.factorial : ℂ) ^ (d - 1)) = (((n.factorial : ℝ) ^ (d - 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hf0, multipermInterpPoly_eval_zero hd, hcast, ← Complex.ofReal_log (by positivity)]
  have hlog : logMultiperm A = f 1 := logMultiperm_eq_of_differentiableOn_ball hd A hβ hf hfg hf0'
  have heval : MvPolynomial.eval A (multipermTaylorMvPoly d n m) =
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) :=
    eval_multipermTaylorMvPoly hd A Metric.isOpen_ball (Metric.mem_ball_self (by linarith)) hf hfg
      hf0'
  have hden : 0 < (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by
    have : 0 < β - 1 := sub_pos.mpr hβ
    positivity
  have hdeg : ((multipermInterpPoly A).natDegree : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast natDegree_multipermInterpPoly_le A
  rw [hlog, heval]
  exact (hbound m).trans (div_le_div_of_nonneg_right hdeg hden.le)

/-- **Polynomial approximation of `ln per A` on the $\ell^\infty$ disk `|1 - a_{ij}| ≤ η < 1/2`.**
For every `0 ≤ η < 1 / 2`, there exists `γ > 0` such that for all `n ≥ 1` and `0 < ε < 1`, some
multivariate polynomial `p` of total degree at most `γ * (Real.log n - Real.log ε)` approximates
`logPerm A` within `ε` uniformly over `n × n` complex matrices `A` satisfying
`‖1 - A i j‖ ≤ η`. -/
theorem logPerm_approx_of_dist_one_le {η : ℝ} (hη0 : 0 ≤ η) (hη : η < (1 / 2 : ℝ)) :
    ∃ γ > 0, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
        ∀ A : Matrix (Fin n) (Fin n) ℂ, (∀ i j, ‖1 - A i j‖ ≤ η) →
          ‖logPerm A - MvPolynomial.eval (fun q : Fin n × Fin n ↦ A q.1 q.2) p‖ ≤ ε :=
  approx_from_segment (Obj := fun n ↦ Matrix (Fin n) (Fin n) ℂ) (Var := fun n ↦ Fin n × Fin n)
    (@logPerm) permTaylorMvPoly (fun A q ↦ A q.1 q.2) (fun A ↦ ∀ i j, ‖1 - A i j‖ ≤ η) hη0 hη
    totalDegree_permTaylorMvPoly_le
    (fun A hA ↦ by
      rw [logPerm_def, permInterpPoly_def, Matrix.permanent_unique]
      exact norm_polySegmentLog_linear_le ((hA 0 0).trans hη.le))
    (fun n m _ hβ hβη A hA ↦ perm_taylor_approx_of_ball hβ A fun z hz ↦ by
      rw [permInterpPoly_eval]
      exact perm_segment_ne_zero_of_disk hA hβη hz)

/-- **Polynomial approximation of `ln haf A` on the $\ell^\infty$ disk `|1 - a_{ij}| ≤ η < 1/2`.**
For every `0 ≤ η < 1 / 2`, there exists `γ > 0` such that for all `n ≥ 1` and `0 < ε < 1`, some
multivariate polynomial `p` of total degree at most `γ * (Real.log n - Real.log ε)` approximates
`logHaf A` within `ε` uniformly over `2n × 2n` symmetric complex matrices `A` satisfying
`‖1 - A i j‖ ≤ η`. -/
theorem logHaf_approx_of_dist_one_le {η : ℝ} (hη0 : 0 ≤ η) (hη : η < (1 / 2 : ℝ)) :
    ∃ γ > 0, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℂ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
        ∀ A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ,
          A.IsSymm → (∀ i j, ‖1 - A i j‖ ≤ η) →
          ‖logHaf A - MvPolynomial.eval (fun q : Fin (2 * n) × Fin (2 * n) ↦ A q.1 q.2) p‖ ≤ ε := by
  obtain ⟨γ, hγ, h⟩ := approx_from_segment
    (Obj := fun n ↦ Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (Var := fun n ↦ Fin (2 * n) × Fin (2 * n))
    (@logHaf) hafTaylorMvPoly (fun A q ↦ A q.1 q.2)
    (fun A ↦ A.IsSymm ∧ ∀ i j, ‖1 - A i j‖ ≤ η) hη0 hη totalDegree_hafTaylorMvPoly_le
    (fun A hA ↦ by
      rw [logHaf_def, hafInterpPoly_def, Matrix.hafnian_fin_two _ (by ext i j; simp [hA.1.apply])]
      exact norm_polySegmentLog_linear_le ((hA.2 0 1).trans hη.le))
    (fun n m _ hβ hβη A hA ↦ haf_taylor_approx_of_ball hβ A fun z hz ↦ by
      rw [hafInterpPoly_eval]
      exact haf_segment_ne_zero_of_disk hA.1 hA.2 hβη hz)
  refine ⟨γ, hγ, fun n hn ε hε0 hε1 ↦ ?_⟩
  obtain ⟨p, hp_deg, hp_err⟩ := h n hn ε hε0 hε1
  exact ⟨p, hp_deg, fun A hAsym hA ↦ hp_err A ⟨hAsym, hA⟩⟩

/-- **Polynomial approximation of `ln PER A` on the $\ell^\infty$ disk
`|1 - a_{i_1...i_d}| ≤ η < etaDisk d θ`.**
For `d ≥ 2`, `0 < θ` with `(d - 1) * θ < 2 * π / 3`, and `0 ≤ η < etaDisk d θ`, there exists
`γ > 0` such that for all `n ≥ 1` and `0 < ε < 1`, some multivariate polynomial `p` of total degree
at most `γ * (Real.log n - Real.log ε)` approximates `logMultiperm A` within `ε` uniformly over
hypermatrices `A` satisfying `‖1 - A idx‖ ≤ η`. -/
theorem logMultiperm_approx_of_dist_one_le {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ((d : ℝ) - 1) * θ < 2 * Real.pi / 3) {η : ℝ} (hη0 : 0 ≤ η) (hη : η < etaDisk d θ) :
    ∃ γ > 0, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin d → Fin n) ℂ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
        ∀ A : Hypermatrix d (Fin n) ℂ, (∀ idx, ‖1 - A idx‖ ≤ η) →
          ‖logMultiperm A - MvPolynomial.eval A p‖ ≤ ε :=
  approx_from_segment (Obj := fun n ↦ Hypermatrix d (Fin n) ℂ) (Var := fun n ↦ Fin d → Fin n)
    (@logMultiperm d) (multipermTaylorMvPoly d) (fun A ↦ A) (fun A ↦ ∀ idx, ‖1 - A idx‖ ≤ η)
    hη0 hη (totalDegree_multipermTaylorMvPoly_le d)
    (fun A hA ↦ by
      rw [logMultiperm_def, multipermInterpPoly_def, Hypermatrix.permanent_fin_one]
      exact norm_polySegmentLog_linear_le ((hA (fun _ ↦ 0)).trans
        (hη.le.trans (etaDisk_le_half hd hθ0 hθ))))
    (fun n m _ hβ hβη A hA ↦ multiperm_taylor_approx_of_ball (by omega) hβ A fun z hz ↦ by
      rw [multipermInterpPoly_eval]
      exact multiperm_segment_ne_zero_of_disk hd hθ0 hθ hA hβη hz)

/-- **Polynomial approximation of `ln per A` on the row/column $\ell^1$ region.**
For every `0 ≤ η < alphaBarvinok / 4`, there exists `γ > 0` such that for all `n ≥ 1` and
`0 < ε < 1`, some multivariate polynomial `p` of total degree at most
`γ * (Real.log n - Real.log ε)` approximates `logPerm A` within `ε` uniformly over `n × n`
complex matrices `A` whose rows and columns lie within $\ell^1$-distance `η * n` of the all-ones
vector. -/
theorem logPerm_approx_of_row_col_l1 {η : ℝ} (hη0 : 0 ≤ η) (hη : η < alphaBarvinok / 4) :
    ∃ γ > 0, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
        ∀ A : Matrix (Fin n) (Fin n) ℂ,
          (∀ i : Fin n, ∑ j : Fin n, ‖1 - A i j‖ ≤ η * (n : ℝ)) →
          (∀ j : Fin n, ∑ i : Fin n, ‖1 - A i j‖ ≤ η * (n : ℝ)) →
          ‖logPerm A - MvPolynomial.eval (fun q : Fin n × Fin n ↦ A q.1 q.2) p‖ ≤ ε := by
  obtain ⟨γ, hγ, h⟩ := approx_from_segment
    (Obj := fun n ↦ Matrix (Fin n) (Fin n) ℂ) (Var := fun n ↦ Fin n × Fin n)
    (@logPerm) permTaylorMvPoly (fun A q ↦ A q.1 q.2)
    (fun {n} A ↦
      (∀ i : Fin n, ∑ j : Fin n, ‖1 - A i j‖ ≤ η * (n : ℝ)) ∧
      (∀ j : Fin n, ∑ i : Fin n, ‖1 - A i j‖ ≤ η * (n : ℝ)))
    hη0 hη totalDegree_permTaylorMvPoly_le
    (fun A hA ↦ by
      rw [logPerm_def, permInterpPoly_def, Matrix.permanent_unique]
      have h00 : ‖1 - A 0 0‖ ≤ η * ((1 : ℕ) : ℝ) := by simpa using hA.1 0
      rw [Nat.cast_one, mul_one] at h00
      have ha : ‖1 - A 0 0‖ ≤ (1 / 2 : ℝ) := by linarith [h00, hη, alphaBarvinok_bounds.2]
      exact norm_polySegmentLog_linear_le ha)
    (fun n m _ hβ hβη A hA ↦ perm_taylor_approx_of_ball hβ A fun z hz ↦ by
      rw [permInterpPoly_eval]
      exact perm_segment_ne_zero_of_l1 hA.1 hA.2 hβη hz)
  refine ⟨γ, hγ, fun n hn ε hε0 hε1 ↦ ?_⟩
  obtain ⟨p, hp_deg, hp_err⟩ := h n hn ε hε0 hε1
  exact ⟨p, hp_deg, fun A hrow hcol ↦ hp_err A ⟨hrow, hcol⟩⟩

/-- **Polynomial approximation of `ln PER A` on the tensor slice $\ell^1$ region.**
For every `d ≥ 2` and `0 ≤ η < etaL1 d`, there exists `γ > 0` such that for all `n ≥ 1` and
`0 < ε < 1`, some multivariate polynomial `p` of total degree at most
`γ * (Real.log n - Real.log ε)` approximates `logMultiperm A` within `ε` uniformly over
hypermatrices `A` whose slices lie within $\ell^1$-distance `η * n ^ (d - 1)` of the all-ones
slice. -/
theorem logMultiperm_approx_of_slice_l1 {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η < etaL1 d) :
    ∃ γ > 0, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ p : MvPolynomial (Fin d → Fin n) ℂ,
        (p.totalDegree : ℝ) ≤ γ * (Real.log n - Real.log ε) ∧
        ∀ A : Hypermatrix d (Fin n) ℂ,
          (∀ (k : Fin d) (c : Fin n),
            ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - A idx‖ ≤
              η * (n : ℝ) ^ (d - 1)) →
          ‖logMultiperm A - MvPolynomial.eval A p‖ ≤ ε :=
  approx_from_segment (Obj := fun n ↦ Hypermatrix d (Fin n) ℂ) (Var := fun n ↦ Fin d → Fin n)
    (@logMultiperm d) (multipermTaylorMvPoly d) (fun A ↦ A)
    (fun {n} A ↦ ∀ (k : Fin d) (c : Fin n),
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin d → Fin n ↦ idx k = c), ‖1 - A idx‖ ≤
        η * (n : ℝ) ^ (d - 1))
    hη0 hη (totalDegree_multipermTaylorMvPoly_le d)
    (fun A hA ↦ by
      rw [logMultiperm_def, multipermInterpPoly_def, Hypermatrix.permanent_fin_one]
      have hslice := hA ⟨0, by omega⟩ 0
      have hfilt : (Finset.univ.filter (fun idx : Fin d → Fin 1 ↦ idx ⟨0, by omega⟩ = 0)) =
          {fun _ ↦ 0} := by
        ext idx
        simp [Fin.eq_zero]
      rw [hfilt, Finset.sum_singleton, Nat.cast_one, one_pow, mul_one] at hslice
      exact norm_polySegmentLog_linear_le (hslice.trans (hη.le.trans (etaL1_le_half hd))))
    (fun n m _ hβ hβη A hA ↦ multiperm_taylor_approx_of_ball (by omega) hβ A fun z hz ↦ by
      rw [multipermInterpPoly_eval]
      exact multiperm_segment_ne_zero_of_l1 hd hA hβη hz)

end Approximations

end Papers.arxiv_1601_07518
