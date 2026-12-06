module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. El Hamyani, A. Ghanmi, and A. Intissar,
   "Generalized Zernike polynomials: Integral representation and Cauchy transform",
   arXiv:1605.00281 (v1), https://arxiv.org/abs/1605.00281 (2016). Original paper copyright (c)
   2016 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ComplexHermite
public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Integral Representation of Generalized Zernike Polynomials

Formalizes Dunkl's normalized disk polynomials and Section 3 of El Hamyani, Ghanmi, and Intissar,
*Generalized Zernike polynomials: Integral representation and Cauchy transform*
(`main.tex`, `arXiv:1605.00281v1`):

1. **Dunkl's normalized disk polynomials** `Complex.dunklDiskPoly`: defined by Dunkl's mixed
   monomial expansion, normalized at `1` whenever `(γ + 1)_{m+n} ≠ 0`, related to
   `Complex.zernikePoly` and `Complex.wunscheDiskPoly` via
   `Z_{m,n}^γ(z) = (γ + 1)_{m+n} * conj (R_{m,n}^{(γ)}(z))`, and represented for `z ≠ 0` by
   Gauss's hypergeometric series `₂F₁(-m, -n; -γ - m - n; ‖z‖⁻²)`.
2. **Polar Jacobi representation and `m > n` prefactor analysis**: proves the sharp all-`z`
   polar Jacobi identity `Complex.zernikePoly_eq_jacobiPoly_arg_all`, verifies agreement with the
   printed prefactor `(-1)^m (min m n)! (γ + m + 1)_n` when `m ≤ n`, and exhibits a concrete
   interior counterexample at `γ = 1, m = 2, n = 1, z = 1 / 2` where `Z_{2,1}^1(1 / 2) = -6` while
   the printed prefactor evaluates to `2`.
3. **Modified Blaschke unit-circle contour integral representation**: proves circle integrability
   `Complex.circleIntegrable_zernikeContourIntegrand`, the monomial Cauchy derivative formula
   `Complex.circleIntegral_pow_div_sub_pow`, the holomorphic Leibniz evaluation
   `Complex.zernikePoly_eq_iteratedDeriv_one_sub_mul_cpow`, and the unit-circle contour integral
   representation `Complex.zernikePoly_eq_circleIntegral` on the open unit disk.
4. **Origin contour residue and Gamma-ratio complex Hermite origin limit**: evaluates the contour
   integral at `z = 0` (`Complex.circleIntegral_pow_div_zero_sub_pow`,
   `Complex.zernikePoly_apply_zero_via_circleIntegral`), proves the Gamma-ratio asymptotic
   `Complex.tendsto_gamma_ratio_zernike_origin`, and establishes the Gamma-ratio origin rescaling
   limit of `Z_{m,n}^{ρ^2}(0)` to `Complex.complexHermitePoly m n 0`
   (`Complex.tendsto_zernikePoly_sq_zero_div_pow`; see
   `Complex.tendsto_zernikePoly_div_pow_complexHermitePoly` in
   `PaperLib.Analysis.OrthogonalPolynomials.Zernike.Rodrigues` for the general-`z` limit).

## Main declarations

* `Complex.dunklDiskPoly`, `Complex.dunklDiskPoly_def`, `Complex.dunklDiskPoly_zero_zero`,
  `Complex.conj_dunklDiskPoly`, `Complex.dunklDiskPoly_conj`, `Complex.continuous_dunklDiskPoly`,
  `Complex.dunklDiskPoly_eq_ordinaryHypergeometric_inv_norm_sq`,
  `Complex.dunklDiskPoly_eq_ordinaryHypergeometric_inv_norm_sq_of_gt_neg_one`,
  `Complex.zernikePoly_eq_ascPochhammer_mul_conj_dunklDiskPoly`,
  `Complex.zernikePoly_eq_ascPochhammer_mul_conj_dunklDiskPoly_of_gt_neg_one`,
  `Complex.dunklDiskPoly_eq_wunscheDiskPoly`,
  `Complex.dunklDiskPoly_eq_wunscheDiskPoly_of_gt_neg_one`,
  `Complex.dunklDiskPoly_one`, `Complex.dunklDiskPoly_one_of_gt_neg_one`.
* `Complex.zernikePoly_eq_jacobiPoly_arg_all`, `Complex.zernikePoly_eq_printed_jacobi_of_le`,
  `Complex.zernikePoly_one_two_one_half`, `Complex.printed_jacobi_one_two_one_half`,
  `Complex.zernikePoly_ne_printed_jacobi_two_one_half`,
  `Complex.not_forall_zernikePoly_eq_printed_jacobi`.
* `Complex.circleIntegrable_zernikeContourIntegrand`, `Complex.circleIntegral_pow_div_sub_pow`,
  `Complex.zernikePoly_eq_iteratedDeriv_one_sub_mul_cpow`, `Complex.zernikePoly_eq_circleIntegral`.
* `Complex.circleIntegral_pow_div_zero_sub_pow`,
  `Complex.zernikePoly_apply_zero_via_circleIntegral`,
  `Complex.tendsto_gamma_ratio_zernike_origin`,
  `Complex.zernikePoly_sq_zero_div_pow_eq_gamma_ratio`,
  `Complex.tendsto_zernikePoly_sq_zero_div_pow`.

## Source correspondence

* `main.tex` (`arXiv:1605.00281v1`):
  - Section 1 (`lines 88–90`) and Section 3, Eq. (5) (`lines 180–183`):
    `Complex.dunklDiskPoly` through `Complex.dunklDiskPoly_one_of_gt_neg_one`.
  - Section 3, Eq. (6) (`lines 187–190`):
    `Complex.zernikePoly_eq_jacobiPoly_arg_all` through
    `Complex.not_forall_zernikePoly_eq_printed_jacobi`.
  - Section 3, Theorem 3.1 (Eq. (7), `lines 193–220`):
    `Complex.circleIntegrable_zernikeContourIntegrand` through
    `Complex.zernikePoly_eq_circleIntegral`.
  - Section 3, Remark 3.2 (Eq. (8), `lines 223–242`):
    `Complex.circleIntegral_pow_div_zero_sub_pow` through
    `Complex.tendsto_zernikePoly_sq_zero_div_pow` (plus
    `Complex.tendsto_zernikePoly_div_pow_complexHermitePoly` in
    `PaperLib.Analysis.OrthogonalPolynomials.Zernike.Rodrigues`).

## Formalization notes

* In Section 3, Eq. (6) (`main.tex` lines 187–190, `arXiv:1605.00281v1`), the printed polar
  Jacobi formula writes the sign and Pochhammer prefactor as `(-1)^m (m ∧ n)! (γ + m + 1)_n`.
  This agrees with `Z_{m,n}^γ(z, \bar z)` whenever `m ≤ n`
  (`Complex.zernikePoly_eq_printed_jacobi_of_le`), whereas for `m > n` the symmetric prefactor is
  `(-1)^{m ∧ n} (m ∧ n)! (γ + (m ∧ n) + 1)_{m ∨ n}` (`Complex.zernikePoly_eq_jacobiPoly_arg_all`).
  At `γ = 1, m = 2, n = 1, z = 1 / 2`, `Z_{2,1}^1(1 / 2) = -6`
  (`Complex.zernikePoly_one_two_one_half`) whereas the printed right-hand side evaluates to `2`
  (`Complex.printed_jacobi_one_two_one_half`, `Complex.zernikePoly_ne_printed_jacobi_two_one_half`).
  See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1605_00281

noncomputable section

open Filter Finset Metric Polynomial
open scoped ContDiff Nat Real ComplexConjugate Topology

namespace Complex

open _root_.Complex

/-! ### 1. Private Pochhammer, Holomorphic Power, and Gamma Helpers -/

section Helpers

private lemma ascPochhammer_eval_pos_of_pos {n : ℕ} {a : ℝ} (ha : 0 < a) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_ne_zero_of_gt_neg_one {γ : ℝ} (hγ : -1 < γ) (n : ℕ) :
    (ascPochhammer ℝ n).eval (γ + 1) ≠ 0 :=
  (ascPochhammer_eval_pos_of_pos (by linarith)).ne'

private lemma ascPochhammer_eval_neg_shift_ne_zero {γ : ℝ} {m n : ℕ}
    (hγ : (ascPochhammer ℝ (m + n)).eval (γ + 1) ≠ 0) :
    (ascPochhammer ℝ (min m n)).eval (-γ - (m : ℝ) - (n : ℝ)) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  apply hγ
  rw [ascPochhammer_eval_eq_zero_iff]
  have hk_mn : k < m + n := lt_of_lt_of_le hk ((Nat.min_le_left m n).trans (Nat.le_add_right m n))
  refine ⟨m + n - 1 - k, by omega, ?_⟩
  have hk1 : k + 1 ≤ m + n := Nat.succ_le_of_lt hk_mn
  rw [show m + n - 1 - k = m + n - (k + 1) by omega, Nat.cast_sub hk1]
  push_cast; linarith

private lemma map_eval_ascPochhammer_real_complex (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ofReal_mul, ih]; push_cast; rfl

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma descFactorial_mul_sub_factorial {n j : ℕ} (hj : j ≤ n) :
    n.descFactorial j * (n - j)! = n ! := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjn : j < n := Nat.lt_of_succ_le hj
    rw [Nat.descFactorial_succ, Nat.sub_add_eq,
      show (n - j) * n.descFactorial j * (n - j - 1)! =
        n.descFactorial j * ((n - j) * (n - j - 1)!) by ring,
      Nat.mul_factorial_pred (Nat.sub_ne_zero_of_lt hjn)]
    exact ih hjn.le

private lemma one_sub_mul_mem_slitPlane {t z : ℂ} (ht : ‖t * conj z‖ < 1) :
    1 - t * conj z ∈ slitPlane := by
  rw [show 1 - t * conj z = 1 + -(t * conj z) by ring]
  exact mem_slitPlane_of_norm_lt_one (by simpa only [norm_neg] using ht)

private lemma analyticAt_one_sub_mul_cpow {z : ℂ} (s : ℂ) {t : ℂ} (ht : ‖t * conj z‖ < 1) :
    AnalyticAt ℂ (fun w : ℂ ↦ (1 - w * conj z) ^ s) t :=
  ((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).cpow analyticAt_const
    (one_sub_mul_mem_slitPlane ht))

private lemma iteratedDeriv_one_sub_mul_cpow {z : ℂ} (a : ℝ) (k : ℕ)
    {t : ℂ} (ht : ‖t * conj z‖ < 1) :
    iteratedDeriv k (fun w : ℂ ↦ (1 - w * conj z) ^ (a : ℂ)) t =
      (-1 : ℂ) ^ k * (((ascPochhammer ℝ k).eval (a - (k : ℝ) + 1) : ℝ) : ℂ) *
        conj z ^ k * (1 - t * conj z) ^ ((a - (k : ℝ) : ℝ) : ℂ) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hU : IsOpen {w : ℂ | ‖w * conj z‖ < 1} :=
      isOpen_lt (continuous_norm.comp (continuous_id.mul continuous_const)) continuous_const
    have heq : (iteratedDeriv k (fun w : ℂ ↦ (1 - w * conj z) ^ (a : ℂ))) =ᶠ[𝓝 t]
        fun w : ℂ ↦ (-1 : ℂ) ^ k * (((ascPochhammer ℝ k).eval (a - (k : ℝ) + 1) : ℝ) : ℂ) *
          conj z ^ k * (1 - w * conj z) ^ ((a - (k : ℝ) : ℝ) : ℂ) := by
      filter_upwards [hU.mem_nhds ht] with w hw using ih hw
    have hinner : HasDerivAt (fun w : ℂ ↦ 1 - w * conj z) (-conj z) t := by
      simpa using (hasDerivAt_const t (1 : ℂ)).fun_sub ((hasDerivAt_id t).mul_const (conj z))
    have hmul := (hinner.cpow_const (c := ((a - (k : ℝ) : ℝ) : ℂ))
      (one_sub_mul_mem_slitPlane ht)).const_mul
      ((-1 : ℂ) ^ k * (((ascPochhammer ℝ k).eval (a - (k : ℝ) + 1) : ℝ) : ℂ) * conj z ^ k)
    rw [iteratedDeriv_succ, heq.deriv_eq, hmul.deriv]
    have hpoch : (ascPochhammer ℝ (k + 1)).eval (a - ((k + 1 : ℕ) : ℝ) + 1) =
        (a - (k : ℝ)) * (ascPochhammer ℝ k).eval (a - (k : ℝ) + 1) := by
      rw [show a - ((k + 1 : ℕ) : ℝ) + 1 = a - (k : ℝ) by push_cast; ring,
        ← Nat.add_comm 1 k, Hypergeometric.ascPochhammer_eval_add 1 k (a - (k : ℝ))]
      simp
    rw [show (((a - (k : ℝ) : ℝ) : ℂ) - 1) = ((a - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
      hpoch, ofReal_mul, pow_succ (-1 : ℂ), pow_succ (conj z)]
    ring

private lemma gamma_add_nat_eq_ascPochhammer_mul_gamma {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Real.Gamma (s + k) = (ascPochhammer ℝ k).eval s * Real.Gamma s := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsm : s + (m : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hsm, ih, ascPochhammer_succ_eval]; ring

private lemma tendsto_ascPochhammer_sq_div_pow (k : ℕ) (a : ℝ) :
    Tendsto (fun ρ : ℝ ↦ (ascPochhammer ℝ k).eval (ρ ^ 2 + a) / ρ ^ (2 * k)) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hinv : Tendsto (fun ρ : ℝ ↦ (ρ ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hfac : Tendsto (fun ρ : ℝ ↦ 1 + (a + (k : ℝ)) * (ρ ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul (a + (k : ℝ)))
    have hprod := ih.mul hfac
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    have hρ_ne : ρ ≠ 0 := hρ.ne'
    rw [ascPochhammer_succ_eval, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    field_simp [hρ_ne]; ring

private lemma tendsto_sum_range {n : ℕ} {f : ℕ → ℝ → ℂ} {L : ℕ → ℂ}
    (h : ∀ j ∈ range n, Tendsto (f j) atTop (𝓝 (L j))) :
    Tendsto (fun ρ : ℝ ↦ ∑ j ∈ range n, f j ρ) atTop (𝓝 (∑ j ∈ range n, L j)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [sum_range_succ]
    exact (ih fun j hj ↦ h j (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)))).add
      (h k (mem_range.mpr (Nat.lt_succ_self k)))

end Helpers

/-! ### 2. Dunkl's Normalized Disk Polynomials -/

/-- Dunkl's normalized disk polynomial $R_{m,n}^{(\gamma)}(z)$, defined pole-freely on $\mathbb{C}$
at generic parameters by Dunkl's mixed monomial expansion in $z^{m - k} \bar z^{n - k}$ and
normalized so that $R_{m,n}^{(\gamma)}(1) = 1$ whenever $(\gamma + 1)_{m+n} \ne 0$. -/
noncomputable def dunklDiskPoly (γ : ℝ) (m n : ℕ) (z : ℂ) : ℂ :=
  (((ascPochhammer ℝ (m + n)).eval (γ + 1) /
    ((ascPochhammer ℝ m).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + 1)) : ℝ) : ℂ) *
  ∑ k ∈ range (min m n + 1),
    (((ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval (-(n : ℝ)) /
      ((ascPochhammer ℝ k).eval (-γ - (m : ℝ) - (n : ℝ)) * (k ! : ℝ)) : ℝ) : ℂ) *
    z ^ (m - k) * conj z ^ (n - k)

/-- Definitional expansion of `Complex.dunklDiskPoly`. -/
theorem dunklDiskPoly_def (γ : ℝ) (m n : ℕ) (z : ℂ) :
    dunklDiskPoly γ m n z =
      (((ascPochhammer ℝ (m + n)).eval (γ + 1) /
        ((ascPochhammer ℝ m).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + 1)) : ℝ) : ℂ) *
      ∑ k ∈ range (min m n + 1),
        (((ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval (-(n : ℝ)) /
          ((ascPochhammer ℝ k).eval (-γ - (m : ℝ) - (n : ℝ)) * (k ! : ℝ)) : ℝ) : ℂ) *
        z ^ (m - k) * conj z ^ (n - k) :=
  rfl

@[simp, grind =]
theorem dunklDiskPoly_zero_zero (γ : ℝ) (z : ℂ) : dunklDiskPoly γ 0 0 z = 1 := by
  simp [dunklDiskPoly_def]

@[simp]
theorem conj_dunklDiskPoly (γ : ℝ) (m n : ℕ) (z : ℂ) :
    conj (dunklDiskPoly γ m n z) = dunklDiskPoly γ n m z := by
  rw [dunklDiskPoly_def, dunklDiskPoly_def, map_mul, conj_ofReal, map_sum, Nat.add_comm m n,
    mul_comm ((ascPochhammer ℝ m).eval (γ + 1)) ((ascPochhammer ℝ n).eval (γ + 1)),
    Nat.min_comm m n]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, conj_ofReal, map_pow, conj_conj]
  rw [mul_comm ((ascPochhammer ℝ k).eval (-(m : ℝ))) ((ascPochhammer ℝ k).eval (-(n : ℝ))),
    show -γ - (m : ℝ) - (n : ℝ) = -γ - (n : ℝ) - (m : ℝ) by ring]
  ring

@[simp]
theorem dunklDiskPoly_conj (γ : ℝ) (m n : ℕ) (z : ℂ) :
    dunklDiskPoly γ m n (conj z) = dunklDiskPoly γ n m z := by
  rw [dunklDiskPoly_def, dunklDiskPoly_def, Nat.add_comm m n,
    mul_comm ((ascPochhammer ℝ m).eval (γ + 1)) ((ascPochhammer ℝ n).eval (γ + 1)),
    Nat.min_comm m n]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [conj_conj,
    mul_comm ((ascPochhammer ℝ k).eval (-(m : ℝ))) ((ascPochhammer ℝ k).eval (-(n : ℝ))),
    show -γ - (m : ℝ) - (n : ℝ) = -γ - (n : ℝ) - (m : ℝ) by ring]
  ring

/-- `Complex.dunklDiskPoly γ m n` is continuous on `ℂ`. -/
theorem continuous_dunklDiskPoly (γ : ℝ) (m n : ℕ) : Continuous (dunklDiskPoly γ m n) := by
  have hcd : ContDiff ℝ ∞ (dunklDiskPoly γ m n) := by
    rw [funext (dunklDiskPoly_def γ m n)]
    refine contDiff_const.mul (ContDiff.sum fun k _ ↦ ?_)
    exact ((contDiff_const.mul (contDiff_id.pow (m - k))).mul
      (conjCLE.contDiff.pow (n - k)))
  exact hcd.continuous

/-- **Dunkl's `₂F₁` formula** for `Complex.dunklDiskPoly` when `(γ + 1)_{m+n} ≠ 0` and `z ≠ 0`:
`R_{m,n}^{(γ)}(z) = ((γ + 1)_{m+n} / ((γ + 1)_m (γ + 1)_n)) * z^m * (conj z)^n *
  ₂F₁(-m, -n; -γ - m - n; ‖z‖⁻²)`. -/
theorem dunklDiskPoly_eq_ordinaryHypergeometric_inv_norm_sq {γ : ℝ} {m n : ℕ}
    (hγ : (ascPochhammer ℝ (m + n)).eval (γ + 1) ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    dunklDiskPoly γ m n z =
      (((ascPochhammer ℝ (m + n)).eval (γ + 1) /
        ((ascPochhammer ℝ m).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + 1)) : ℝ) : ℂ) *
      z ^ m * conj z ^ n *
      ordinaryHypergeometric (-(m : ℂ)) (-(n : ℂ)) (-(γ : ℂ) - (m : ℂ) - (n : ℂ))
        (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
  have htsum : ordinaryHypergeometric (-(m : ℂ)) (-(n : ℂ)) (-(γ : ℂ) - (m : ℂ) - (n : ℂ))
        (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) =
      ∑ k ∈ range (min m n + 1),
        (k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (-(m : ℂ)) *
          (ascPochhammer ℂ k).eval (-(n : ℂ)) *
          ((ascPochhammer ℂ k).eval (-(γ : ℂ) - (m : ℂ) - (n : ℂ)))⁻¹ *
          (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ k := by
    rw [ordinaryHypergeometric_eq_tsum]; dsimp only
    rw [tsum_eq_sum (s := range (min m n + 1))]
    · exact sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul, mul_assoc]
    · intro k hk
      have hlt : min m n < k := by rw [mem_range, not_lt] at hk; exact hk
      rcases min_cases m n with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
        simp [hmin ▸ hlt, ascPochhammer_eval_neg_natCast_of_lt]
  have hsum_eq :
      ∑ k ∈ range (min m n + 1),
        (((ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval (-(n : ℝ)) /
          ((ascPochhammer ℝ k).eval (-γ - (m : ℝ) - (n : ℝ)) * (k ! : ℝ)) : ℝ) : ℂ) *
        z ^ (m - k) * conj z ^ (n - k) =
      z ^ m * conj z ^ n * ∑ k ∈ range (min m n + 1),
        (k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval (-(n : ℂ)) *
          ((ascPochhammer ℂ k).eval (-(γ : ℂ) - (m : ℂ) - (n : ℂ)))⁻¹ *
          (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_min : k ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkm : k ≤ m := hk_min.trans (Nat.min_le_left m n)
    have hkn : k ≤ n := hk_min.trans (Nat.min_le_right m n)
    have hnorm_ne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
    have hpow_z : z ^ m * conj z ^ n * (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ k =
        z ^ (m - k) * conj z ^ (n - k) := by
      have hm_split : z ^ m = z ^ (m - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hkm]
      have hn_split : conj z ^ n = conj z ^ (n - k) * conj z ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      have hzz : z ^ k * conj z ^ k = (((‖z‖ ^ 2 : ℝ) : ℂ)) ^ k := by
        rw [← mul_pow, mul_conj, normSq_eq_norm_sq]
      rw [hm_split, hn_split,
        show z ^ (m - k) * z ^ k * (conj z ^ (n - k) * conj z ^ k) =
          z ^ (m - k) * conj z ^ (n - k) * (z ^ k * conj z ^ k) by ring,
        hzz, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hnorm_ne), mul_one]
    have hpm : (ascPochhammer ℂ k).eval (-(m : ℂ)) =
        (((ascPochhammer ℝ k).eval (-(m : ℝ)) : ℝ) : ℂ) := by
      simpa using (map_eval_ascPochhammer_real_complex k (-(m : ℝ))).symm
    have hpn : (ascPochhammer ℂ k).eval (-(n : ℂ)) =
        (((ascPochhammer ℝ k).eval (-(n : ℝ)) : ℝ) : ℂ) := by
      simpa using (map_eval_ascPochhammer_real_complex k (-(n : ℝ))).symm
    have hpc : (ascPochhammer ℂ k).eval (-(γ : ℂ) - (m : ℂ) - (n : ℂ)) =
        (((ascPochhammer ℝ k).eval (-γ - (m : ℝ) - (n : ℝ)) : ℝ) : ℂ) := by
      simpa [ofReal_sub, ofReal_neg] using
        (map_eval_ascPochhammer_real_complex k (-γ - (m : ℝ) - (n : ℝ))).symm
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hden_ne : (((ascPochhammer ℝ k).eval (-γ - (m : ℝ) - (n : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Hypergeometric.ascPochhammer_eval_ne_zero_of_le hk_min
        (ascPochhammer_eval_neg_shift_ne_zero hγ))
    rw [hpm, hpn, hpc, mul_assoc _ (z ^ (m - k)), ← hpow_z]
    push_cast; field_simp [hk_ne, hden_ne]
  rw [dunklDiskPoly_def, hsum_eq, ← htsum]; ring

/-- **Dunkl's `₂F₁` formula** for `Complex.dunklDiskPoly` in the integrable weight regime `-1 < γ`
for `z ≠ 0`. -/
theorem dunklDiskPoly_eq_ordinaryHypergeometric_inv_norm_sq_of_gt_neg_one
    {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    dunklDiskPoly γ m n z =
      (((ascPochhammer ℝ (m + n)).eval (γ + 1) /
        ((ascPochhammer ℝ m).eval (γ + 1) * (ascPochhammer ℝ n).eval (γ + 1)) : ℝ) : ℂ) *
      z ^ m * conj z ^ n *
      ordinaryHypergeometric (-(m : ℂ)) (-(n : ℂ)) (-(γ : ℂ) - (m : ℂ) - (n : ℂ))
        (((‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) :=
  dunklDiskPoly_eq_ordinaryHypergeometric_inv_norm_sq
    (ascPochhammer_eval_ne_zero_of_gt_neg_one hγ (m + n)) hz

/-- Relation $\mathcal{Z}_{m,n}^\gamma(z) = (\gamma + 1)_{m+n} \overline{R_{m,n}^{(\gamma)}(z)}$
connecting `Complex.zernikePoly` and `Complex.dunklDiskPoly` whenever `(γ + 1)_{m+n} ≠ 0`. -/
theorem zernikePoly_eq_ascPochhammer_mul_conj_dunklDiskPoly {γ : ℝ} {m n : ℕ}
    (hγ : (ascPochhammer ℝ (m + n)).eval (γ + 1) ≠ 0) (z : ℂ) :
    zernikePoly γ m n z =
      (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) * conj (dunklDiskPoly γ m n z) := by
  have hne : ∀ {w : ℂ}, w ≠ 0 →
      zernikePoly γ m n w =
        (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) * conj (dunklDiskPoly γ m n w) := by
    intro w hw
    have hγm := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (Nat.le_add_right m n) hγ
    have hγn := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (Nat.le_add_left n m) hγ
    have hγ_nm : (ascPochhammer ℝ (n + m)).eval (γ + 1) ≠ 0 := by rwa [Nat.add_comm]
    rw [conj_dunklDiskPoly,
      zernikePoly_eq_ordinaryHypergeometric_inv_norm_sq hγm hγn
        (ascPochhammer_eval_neg_shift_ne_zero hγ) hw,
      dunklDiskPoly_eq_ordinaryHypergeometric_inv_norm_sq hγ_nm hw,
      Nat.add_comm n m, ordinaryHypergeometric_symm (-(n : ℂ)) (-(m : ℂ)),
      show -(γ : ℂ) - (n : ℂ) - (m : ℂ) = -(γ : ℂ) - (m : ℂ) - (n : ℂ) by ring]
    push_cast; ring
  by_cases hz : z ≠ 0
  · exact hne hz
  · push Not at hz; subst hz
    have hu_ne : ∀ k : ℕ, ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ 0 := fun k ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact ofReal_ne_zero.mpr (inv_ne_zero hk_pos.ne')
    have hu_lim : Tendsto (fun k : ℕ ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, ofReal_zero] using (continuous_ofReal.tendsto 0).comp hreal
    have hL := ((continuous_zernikePoly γ m n).tendsto 0).comp hu_lim
    have hR : Tendsto (fun k : ℕ ↦
        (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) *
          conj (dunklDiskPoly γ m n ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)))
        atTop (𝓝 ((((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) *
          conj (dunklDiskPoly γ m n 0))) :=
      tendsto_const_nhds.mul
        (((continuous_conj.comp (continuous_dunklDiskPoly γ m n)).tendsto 0).comp hu_lim)
    exact tendsto_nhds_unique hL (hR.congr fun k ↦ (hne (hu_ne k)).symm)

/-- Relation $\mathcal{Z}_{m,n}^\gamma(z) = (\gamma + 1)_{m+n} \overline{R_{m,n}^{(\gamma)}(z)}$
in the integrable weight regime `-1 < γ`. -/
theorem zernikePoly_eq_ascPochhammer_mul_conj_dunklDiskPoly_of_gt_neg_one
    {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) (z : ℂ) :
    zernikePoly γ m n z =
      (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) * conj (dunklDiskPoly γ m n z) :=
  zernikePoly_eq_ascPochhammer_mul_conj_dunklDiskPoly
    (ascPochhammer_eval_ne_zero_of_gt_neg_one hγ (m + n)) z

/-- Equality `R_{m,n}^{(γ)}(z) = P_{m,n}^γ(z)` between Dunkl's and Wünsche's normalized disk
polynomials whenever `(γ + 1)_{m+n} ≠ 0`. -/
theorem dunklDiskPoly_eq_wunscheDiskPoly {γ : ℝ} {m n : ℕ}
    (hγ : (ascPochhammer ℝ (m + n)).eval (γ + 1) ≠ 0) (z : ℂ) :
    dunklDiskPoly γ m n z = wunscheDiskPoly γ m n z := by
  have hne : (((ascPochhammer ℝ (m + n)).eval (γ + 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ
  rw [wunscheDiskPoly_def, zernikePoly_eq_ascPochhammer_mul_conj_dunklDiskPoly hγ z,
    map_mul, conj_ofReal, conj_conj, mul_div_cancel_left₀ _ hne]

/-- Equality `R_{m,n}^{(γ)}(z) = P_{m,n}^γ(z)` between Dunkl's and Wünsche's normalized disk
polynomials in the integrable weight regime `-1 < γ`. -/
theorem dunklDiskPoly_eq_wunscheDiskPoly_of_gt_neg_one {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) (z : ℂ) :
    dunklDiskPoly γ m n z = wunscheDiskPoly γ m n z :=
  dunklDiskPoly_eq_wunscheDiskPoly (ascPochhammer_eval_ne_zero_of_gt_neg_one hγ (m + n)) z

/-- Dunkl's boundary normalization `R_{m,n}^{(γ)}(1) = 1` whenever `(γ + 1)_{m+n} ≠ 0`. -/
theorem dunklDiskPoly_one {γ : ℝ} {m n : ℕ}
    (hγ : (ascPochhammer ℝ (m + n)).eval (γ + 1) ≠ 0) :
    dunklDiskPoly γ m n 1 = 1 := by
  rw [dunklDiskPoly_eq_wunscheDiskPoly hγ 1, wunscheDiskPoly_one hγ]

/-- Dunkl's boundary normalization `R_{m,n}^{(γ)}(1) = 1` for `-1 < γ`. -/
theorem dunklDiskPoly_one_of_gt_neg_one {γ : ℝ} (hγ : -1 < γ) (m n : ℕ) :
    dunklDiskPoly γ m n 1 = 1 :=
  dunklDiskPoly_one (ascPochhammer_eval_ne_zero_of_gt_neg_one hγ (m + n))

/-! ### 3. Polar Jacobi Identity (All `z`) and `m > n` Discrepancy Counterexample -/

/-- **Sharp all-`z` polar Jacobi polynomial representation** of `Complex.zernikePoly`, valid
globally for all `γ : ℝ`, `m, n : ℕ`, and `z : ℂ` (including `z = 0`):
`Z_{m,n}^γ(z) = (-1)^{min m n} (min m n)! (γ + min m n + 1)_{max m n} ‖z‖^{max m n - min m n}
  e^{i (n - m) arg z} P_{min m n}^{(max m n - min m n, γ)}(1 - 2 ‖z‖²)`. -/
theorem zernikePoly_eq_jacobiPoly_arg_all (γ : ℝ) (m n : ℕ) (z : ℂ) :
    zernikePoly γ m n z =
      (-1 : ℂ) ^ (min m n) * ((min m n)! : ℂ) *
        (((ascPochhammer ℝ (max m n)).eval (γ + (min m n : ℝ) + 1) : ℝ) : ℂ) *
        ((‖z‖ ^ (max m n - min m n) : ℝ) : ℂ) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (Complex.arg z : ℂ) * Complex.I) *
        (((Polynomial.jacobiPoly ℝ ((max m n - min m n : ℕ) : ℝ) γ (min m n)).eval
          (1 - 2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  by_cases hz : z ≠ 0
  · exact zernikePoly_eq_jacobiPoly_arg γ m n hz
  · push Not at hz; subst hz
    rw [zernikePoly_apply_zero]
    split_ifs with hmn
    · subst hmn
      simp only [min_self, max_self, tsub_self, pow_zero, ofReal_one, mul_one, sub_self,
        Int.cast_zero, zero_mul, Complex.exp_zero, norm_zero, Nat.cast_zero]
      rw [show (1 - 2 * (0 : ℝ) ^ 2 : ℝ) = 1 by norm_num, Polynomial.eval_one_jacobiPoly,
        zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, ofReal_one, mul_one]
      ring
    · simp [norm_zero, zero_pow (show max m n - min m n ≠ 0 by omega)]

/-- For `m ≤ n`, the printed polar Jacobi prefactor `(-1)^m (min m n)! (γ + m + 1)_n` agrees with
`Complex.zernikePoly γ m n z` for all `γ : ℝ` and `z : ℂ`. -/
theorem zernikePoly_eq_printed_jacobi_of_le (γ : ℝ) {m n : ℕ} (hmn : m ≤ n) (z : ℂ) :
    zernikePoly γ m n z =
      (-1 : ℂ) ^ m * ((min m n)! : ℂ) *
        (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) *
        ((‖z‖ ^ (max m n - min m n) : ℝ) : ℂ) *
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (Complex.arg z : ℂ) * Complex.I) *
        (((Polynomial.jacobiPoly ℝ ((max m n - min m n : ℕ) : ℝ) γ (min m n)).eval
          (1 - 2 * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [zernikePoly_eq_jacobiPoly_arg_all, min_eq_left hmn, max_eq_right hmn,
    min_eq_left (Nat.cast_le.mpr hmn)]

/-- Concrete evaluation `Z_{2,1}^1(1 / 2) = -6` at non-degenerate interior parameters `γ = 1 > -1`,
`m = 2 > n = 1`, and `z = 1 / 2 ∈ D \ {0}`. -/
theorem zernikePoly_one_two_one_half : zernikePoly 1 2 1 (1 / 2 : ℂ) = -6 := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hconj : conj (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
  rw [zernikePoly_eq_jacobiPoly_of_ge 1 (by omega : 1 ≤ 2) (1 / 2 : ℂ), hnorm, hconj,
    Polynomial.jacobiPoly_one]
  simp only [Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
    ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, one_mul, eval_add, eval_mul, eval_C,
    eval_X]
  norm_num

/-- At `γ = 1, m = 2, n = 1, z = 1 / 2`, the literal printed polar Jacobi right-hand side with
prefactor `(-1)^m (min m n)! (γ + m + 1)_n` evaluates to `2`. -/
theorem printed_jacobi_one_two_one_half :
    (-1 : ℂ) ^ (2 : ℕ) * ((min 2 1)! : ℂ) *
      (((ascPochhammer ℝ 1).eval ((1 : ℝ) + ((2 : ℕ) : ℝ) + 1) : ℝ) : ℂ) *
      ((‖(1 / 2 : ℂ)‖ ^ (max 2 1 - min 2 1) : ℝ) : ℂ) *
      Complex.exp (((((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) : ℤ) : ℂ) *
        (Complex.arg (1 / 2 : ℂ) : ℂ) * Complex.I) *
      (((Polynomial.jacobiPoly ℝ ((max 2 1 - min 2 1 : ℕ) : ℝ) 1 (min 2 1)).eval
        (1 - 2 * ‖(1 / 2 : ℂ)‖ ^ 2) : ℝ) : ℂ) = 2 := by
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have harg : Complex.arg (1 / 2 : ℂ) = 0 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    exact Complex.arg_ofReal_of_nonneg (by norm_num)
  rw [hnorm, harg, show min 2 1 = 1 by omega, show max 2 1 = 2 by omega,
    show (2 - 1 : ℕ) = 1 by omega, Polynomial.jacobiPoly_one]
  simp only [Nat.factorial_one, Nat.cast_one, ascPochhammer_one, eval_X, pow_one, ofReal_zero,
    mul_zero, zero_mul, Complex.exp_zero, mul_one, eval_add, eval_mul, eval_C]
  norm_num

/-- Explicit inequality showing that `Z_{2,1}^1(1 / 2) = -6` differs from the literal printed
polar Jacobi expression `2` when `m = 2 > n = 1`. -/
theorem zernikePoly_ne_printed_jacobi_two_one_half :
    zernikePoly 1 2 1 (1 / 2 : ℂ) ≠
      (-1 : ℂ) ^ (2 : ℕ) * ((min 2 1)! : ℂ) *
        (((ascPochhammer ℝ 1).eval ((1 : ℝ) + ((2 : ℕ) : ℝ) + 1) : ℝ) : ℂ) *
        ((‖(1 / 2 : ℂ)‖ ^ (max 2 1 - min 2 1) : ℝ) : ℂ) *
        Complex.exp (((((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) : ℤ) : ℂ) *
          (Complex.arg (1 / 2 : ℂ) : ℂ) * Complex.I) *
        (((Polynomial.jacobiPoly ℝ ((max 2 1 - min 2 1 : ℕ) : ℝ) 1 (min 2 1)).eval
          (1 - 2 * ‖(1 / 2 : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
  rw [zernikePoly_one_two_one_half, printed_jacobi_one_two_one_half]; norm_num

/-- The polar Jacobi formula with unsymmetrized prefactor `(-1)^m (min m n)! (γ + m + 1)_n` does
not hold universally even on non-degenerate parameters `-1 < γ` and nonzero points `z` in the open
unit disk. -/
theorem not_forall_zernikePoly_eq_printed_jacobi :
    ¬ ∀ (γ : ℝ) (m n : ℕ) (z : ℂ),
      -1 < γ → z ∈ Metric.ball (0 : ℂ) 1 → z ≠ 0 →
        zernikePoly γ m n z =
          (-1 : ℂ) ^ m * ((min m n)! : ℂ) *
            (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) *
            ((‖z‖ ^ (max m n - min m n) : ℝ) : ℂ) *
            Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (Complex.arg z : ℂ) * Complex.I) *
            (((Polynomial.jacobiPoly ℝ ((max m n - min m n : ℕ) : ℝ) γ (min m n)).eval
              (1 - 2 * ‖z‖ ^ 2) : ℝ) : ℂ) := fun h ↦
  zernikePoly_ne_printed_jacobi_two_one_half
    (h 1 2 1 (1 / 2 : ℂ) (by norm_num) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)
      (by norm_num))

/-! ### 4. Modified Blaschke Unit-Circle Contour Integral Representation -/

/-- Circle integrability on the unit circle `|t| = 1` of the modified Blaschke Zernike contour
integrand `t ↦ t^n (1 - t * conj z)^{γ + m} / (z - t)^{m + 1}` for every `z` in the open unit disk.
-/
theorem circleIntegrable_zernikeContourIntegrand (γ : ℝ) (m n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    CircleIntegrable
      (fun t : ℂ ↦
        t ^ n * (1 - t * conj z) ^ ((γ + (m : ℝ) : ℝ) : ℂ) / (z - t) ^ (m + 1)) 0 1 := by
  have hz_lt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  refine ContinuousOn.circleIntegrable (by simp) fun t ht ↦ ?_
  have ht_norm : ‖t‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using ht
  have htz_lt : ‖t * conj z‖ < 1 := by rwa [norm_mul, norm_conj, ht_norm, one_mul]
  have hnum : ContinuousAt (fun w : ℂ ↦
      w ^ n * (1 - w * conj z) ^ ((γ + (m : ℝ) : ℝ) : ℂ)) t :=
    (continuousAt_id.pow n).mul
      (analyticAt_one_sub_mul_cpow ((γ + (m : ℝ) : ℝ) : ℂ) htz_lt).continuousAt
  have hden_ne : (z - t) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (sub_ne_zero.mpr fun hzt ↦
    lt_irrefl (1 : ℝ) (by rwa [hzt, ht_norm] at hz_lt))
  exact (hnum.div ((continuousAt_const.sub continuousAt_id).pow (m + 1)) hden_ne).continuousWithinAt

/-- Cauchy's integral formula for the `m`-th complex derivative of the monomial `w ↦ w^{j + n}` at
any point `z` in the open unit disk. -/
theorem circleIntegral_pow_div_sub_pow (m j n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((m ! : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (∮ t in C(0, 1), t ^ (j + n) / (t - z) ^ (m + 1)) =
      iteratedDeriv m (fun w : ℂ ↦ w ^ (j + n)) z := by
  have hdiff : DifferentiableOn ℂ (fun t : ℂ ↦ t ^ (j + n)) (closedBall 0 1) :=
    (differentiable_id.pow (j + n)).differentiableOn
  have hcauchy := hdiff.circleIntegral_one_div_sub_pow_smul m hz
  have hrew : (∮ t in C(0, 1), t ^ (j + n) / (t - z) ^ (m + 1)) =
      ∮ t in C(0, 1), (1 / (t - z) ^ (m + 1)) • t ^ (j + n) := by
    refine circleIntegral.integral_congr (by norm_num) fun t _ ↦ ?_
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [hrew, hcauchy, smul_eq_mul]
  field_simp [hpi, hm]

/-- Holomorphic `m`-th derivative representation of `Complex.zernikePoly` on the open unit disk:
`Z_{m,n}^γ(z) = (-1)^m (γ + m + 1)_n (1 - ‖z‖²)^{-γ} ∂_t^m|_{t=z} (t^n (1 - t * conj z)^{γ + m})`.
-/
theorem zernikePoly_eq_iteratedDeriv_one_sub_mul_cpow (γ : ℝ) (m n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    zernikePoly γ m n z =
      (-1 : ℂ) ^ m * (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) *
        (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) *
        iteratedDeriv m (fun t : ℂ ↦ t ^ n * (1 - t * conj z) ^ ((γ + (m : ℝ) : ℝ) : ℂ)) z := by
  have hz_lt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  have hzz_lt : ‖z * conj z‖ < 1 := by rw [norm_mul, norm_conj]; nlinarith [norm_nonneg z]
  have h1_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hf_cd : ContDiffAt ℂ m (fun t : ℂ ↦ t ^ n) z := (contDiff_id.pow n).contDiffAt
  have hg_cd : ContDiffAt ℂ m
      (fun t : ℂ ↦ (1 - t * conj z) ^ ((γ + (m : ℝ) : ℝ) : ℂ)) z :=
    ((analyticAt_one_sub_mul_cpow ((γ + (m : ℝ) : ℝ) : ℂ) hzz_lt).contDiffAt).of_le le_top
  rw [iteratedDeriv_fun_mul hf_cd hg_cd, mul_sum]
  have hsplit_sum :
      ∑ j ∈ range (m + 1),
        (-1 : ℂ) ^ m * (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) *
          (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) *
          ((m.choose j : ℂ) * iteratedDeriv j (fun t : ℂ ↦ t ^ n) z *
            iteratedDeriv (m - j)
              (fun t : ℂ ↦ (1 - t * conj z) ^ ((γ + (m : ℝ) : ℝ) : ℂ)) z) =
      ∑ j ∈ range (min m n + 1),
        (-1 : ℂ) ^ m * (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) *
          (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) *
          ((m.choose j : ℂ) * iteratedDeriv j (fun t : ℂ ↦ t ^ n) z *
            iteratedDeriv (m - j)
              (fun t : ℂ ↦ (1 - t * conj z) ^ ((γ + (m : ℝ) : ℝ) : ℂ)) z) := by
    symm
    refine sum_subset (fun j hj ↦ mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj)
      (Nat.succ_le_succ (Nat.min_le_left m n)))) fun j hj hj_not ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hnj : n < j := by rw [mem_range, not_lt] at hj_not; omega
    simp [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hnj]
  rw [hsplit_sum, zernikePoly_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_min : j ≤ min m n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjm : j ≤ m := hj_min.trans (Nat.min_le_left m n)
  have hjn : j ≤ n := hj_min.trans (Nat.min_le_right m n)
  rw [iteratedDeriv_pow, iteratedDeriv_one_sub_mul_cpow (γ + (m : ℝ)) (m - j) hzz_lt,
    show γ + (m : ℝ) - ((m - j : ℕ) : ℝ) + 1 = γ + 1 + (j : ℝ) by rw [Nat.cast_sub hjm]; ring,
    show γ + (m : ℝ) - ((m - j : ℕ) : ℝ) = γ + (j : ℝ) by rw [Nat.cast_sub hjm]; ring,
    show (1 - z * conj z : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by
      rw [mul_conj, normSq_eq_norm_sq, ofReal_sub, ofReal_one],
    ← ofReal_cpow h1_pos.le]
  have hrpow_mul : (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) *
      (((1 - ‖z‖ ^ 2) ^ (γ + (j : ℝ)) : ℝ) : ℂ) = (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.rpow_add h1_pos, show -γ + (γ + (j : ℝ)) = (j : ℝ) by ring,
      Real.rpow_natCast]
  have hpoch_prod : (((ascPochhammer ℝ (m - j)).eval (γ + 1 + (j : ℝ)) : ℝ) : ℂ) *
      (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) =
      (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) : ℝ) : ℂ) := by
    have hadd := Hypergeometric.ascPochhammer_eval_add (m - j) n (γ + 1 + (j : ℝ))
    rw [show m - j + n = m + n - j by omega,
      show γ + 1 + (j : ℝ) + ((m - j : ℕ) : ℝ) = γ + (m : ℝ) + 1 by
        rw [Nat.cast_sub hjm]; ring] at hadd
    exact_mod_cast hadd.symm
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - j) = (-1 : ℂ) ^ j := by
    rw [← pow_add, show m + (m - j) = j + 2 * (m - j) by omega, pow_add, pow_mul]; norm_num
  have hcomb : (m.choose j : ℂ) * (n.descFactorial j : ℂ) =
      (m ! : ℂ) * (n ! : ℂ) / ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ)) := by
    have hm_eq : (m.choose j : ℂ) * (j ! : ℂ) * ((m - j)! : ℂ) = (m ! : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hn_eq : (n.descFactorial j : ℂ) * ((n - j)! : ℂ) = (n ! : ℂ) := by
      exact_mod_cast descFactorial_mul_sub_factorial hjn
    have hden : (j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
        (Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero))
        (Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero)
    rw [eq_div_iff hden, ← hm_eq, ← hn_eq]; ring
  calc (m ! : ℂ) * (n ! : ℂ) *
        (((-1 : ℂ) ^ j * (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) : ℝ) : ℂ) /
          ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ))) *
          (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) * conj z ^ (m - j) * z ^ (n - j))
      = ((-1 : ℂ) ^ j) *
          (((m ! : ℂ) * (n ! : ℂ) / ((j ! : ℂ) * ((m - j)! : ℂ) * ((n - j)! : ℂ)))) *
          (((ascPochhammer ℝ (m + n - j)).eval (γ + 1 + (j : ℝ)) : ℝ) : ℂ) *
          (((1 - ‖z‖ ^ 2) ^ j : ℝ) : ℂ) * conj z ^ (m - j) * z ^ (n - j) := by ring
    _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - j)) * ((m.choose j : ℂ) * (n.descFactorial j : ℂ)) *
          ((((ascPochhammer ℝ (m - j)).eval (γ + 1 + (j : ℝ)) : ℝ) : ℂ) *
            (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ)) *
          ((((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) * (((1 - ‖z‖ ^ 2) ^ (γ + (j : ℝ)) : ℝ) : ℂ)) *
          conj z ^ (m - j) * z ^ (n - j) := by rw [← hsign, ← hcomb, ← hpoch_prod, ← hrpow_mul]
    _ = _ := by ring

/-- **Unit-circle contour integral representation of `Complex.zernikePoly`**: for all `γ : ℝ`,
`m, n : ℕ`, and `z` in the open unit disk `‖z‖ < 1`,
`Z_{m,n}^γ(z) = (-(γ + m + 1)_n m! / (2 π i)) * (1 - ‖z‖²)^{-γ} *
  ∮_{|t|=1} t^n (1 - t * conj z)^{γ + m} / (z - t)^{m + 1} dt`. -/
theorem zernikePoly_eq_circleIntegral (γ : ℝ) (m n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    zernikePoly γ m n z =
      (-((((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) * (m ! : ℂ)) /
        (2 * (Real.pi : ℂ) * Complex.I)) *
      (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) *
      ∮ t in C(0, 1), t ^ n * (1 - t * conj z) ^ ((γ + (m : ℝ) : ℝ) : ℂ) / (z - t) ^ (m + 1) := by
  let F : ℂ → ℂ := fun t ↦ t ^ n * (1 - t * conj z) ^ ((γ + (m : ℝ) : ℝ) : ℂ)
  have hz_lt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  have hF_diff : DifferentiableOn ℂ F (closedBall 0 1) := fun t ht ↦ by
    have ht_le : ‖t‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using ht
    have htz_lt : ‖t * conj z‖ < 1 := by
      rw [norm_mul, norm_conj]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht_le (norm_nonneg z)) (by linarith)
    exact ((differentiableAt_id.pow n).mul
      (analyticAt_one_sub_mul_cpow ((γ + (m : ℝ) : ℝ) : ℂ) htz_lt).differentiableAt)
        |>.differentiableWithinAt
  have hcauchy := hF_diff.circleIntegral_one_div_sub_pow_smul m hz
  have hint_rew : (∮ t in C(0, 1), F t / (z - t) ^ (m + 1)) =
      (-1 : ℂ) ^ (m + 1) * ∮ t in C(0, 1), (1 / (t - z) ^ (m + 1)) • F t := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr (by norm_num) fun t _ ↦ ?_
    have hsub : (z - t) ^ (m + 1) = (-1 : ℂ) ^ (m + 1) * (t - z) ^ (m + 1) := by
      rw [← mul_pow]; congr 1; ring
    have hsign_inv : ((-1 : ℂ) ^ (m + 1))⁻¹ = (-1 : ℂ) ^ (m + 1) :=
      inv_eq_of_mul_eq_one_right (neg_one_pow_mul_self (m + 1))
    rw [hsub, smul_eq_mul, div_eq_mul_inv (F t), mul_inv, hsign_inv, one_div]; ring
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [zernikePoly_eq_iteratedDeriv_one_sub_mul_cpow γ m n hz]
  change (-1 : ℂ) ^ m * (((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) *
      (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) * iteratedDeriv m F z =
    (-((((ascPochhammer ℝ n).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) * (m ! : ℂ)) /
      (2 * (Real.pi : ℂ) * Complex.I)) *
      (((1 - ‖z‖ ^ 2) ^ (-γ) : ℝ) : ℂ) * ∮ t in C(0, 1), F t / (z - t) ^ (m + 1)
  rw [hint_rew, hcauchy, smul_eq_mul,
    show (-1 : ℂ) ^ m = -((-1 : ℂ) ^ (m + 1)) by rw [pow_succ]; ring]
  field_simp [hpi, hm]

/-! ### 5. Origin Contour Evaluation and Rescaled Complex Hermite Asymptotics -/

/-- Direct residue evaluation of the monomial contour integral `∮_{|t|=1} t^n / (0 - t)^{m + 1} dt`
on the unit circle. -/
theorem circleIntegral_pow_div_zero_sub_pow (m n : ℕ) :
    (∮ t in C(0, 1), t ^ n / (0 - t) ^ (m + 1)) =
      if m = n then (-1 : ℂ) ^ (m + 1) * (2 * (Real.pi : ℂ) * Complex.I) else 0 := by
  have hcongr : (∮ t in C(0, 1), t ^ n / (0 - t) ^ (m + 1)) =
      (-1 : ℂ) ^ (m + 1) * ∮ t in C(0, 1), (t - 0) ^ ((n : ℤ) - (m : ℤ) - 1) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr (by norm_num) fun t ht ↦ ?_
    have ht_ne : t ≠ 0 := fun h0 ↦ by
      have : ‖t‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using ht
      simp [h0] at this
    have hsign_inv : ((-1 : ℂ) ^ (m + 1))⁻¹ = (-1 : ℂ) ^ (m + 1) :=
      inv_eq_of_mul_eq_one_right (neg_one_pow_mul_self (m + 1))
    rw [show (0 - t) ^ (m + 1) = (-1 : ℂ) ^ (m + 1) * t ^ (m + 1) by
        rw [zero_sub, ← neg_one_mul, mul_pow],
      sub_zero, div_eq_mul_inv (t ^ n), mul_inv, hsign_inv,
      show t ^ n * ((-1 : ℂ) ^ (m + 1) * (t ^ (m + 1))⁻¹) =
        (-1 : ℂ) ^ (m + 1) * (t ^ n / t ^ (m + 1)) by ring]
    congr 1
    rw [← zpow_natCast t n, ← zpow_natCast t (m + 1), ← zpow_sub₀ ht_ne]
    congr 1; push_cast; ring
  rw [hcongr]
  split_ifs with hmn
  · subst hmn
    rw [show (m : ℤ) - (m : ℤ) - 1 = -1 by ring]
    simp only [zpow_neg_one, circleIntegral.integral_sub_center_inv 0 one_ne_zero]
  · rw [circleIntegral.integral_sub_zpow_of_ne (by omega : (n : ℤ) - (m : ℤ) - 1 ≠ -1) 0 0 1,
      mul_zero]

/-- Recovery of the origin value `Z_{m,n}^γ(0) = (-1)^m (γ + m + 1)_m m! δ_{m,n}` directly from
the unit-circle contour integral representation at `z = 0`. -/
theorem zernikePoly_apply_zero_via_circleIntegral (γ : ℝ) (m n : ℕ) :
    zernikePoly γ m n 0 =
      if m = n then
        (-1 : ℂ) ^ m * (((ascPochhammer ℝ m).eval (γ + (m : ℝ) + 1) : ℝ) : ℂ) * (m ! : ℂ)
      else 0 := by
  rw [zernikePoly_eq_circleIntegral γ m n (mem_ball_self zero_lt_one)]
  simp only [map_zero, mul_zero, sub_zero, one_cpow, mul_one, norm_zero, zero_pow two_ne_zero,
    Real.one_rpow, ofReal_one, circleIntegral_pow_div_zero_sub_pow]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  split_ifs with hmn
  · subst hmn; rw [pow_succ (-1 : ℂ)]; field_simp [hpi]
  · simp

/-- Asymptotic limit `lim_{ρ → +∞} Γ(ρ² + 2m + 1) / (ρ^{2m} Γ(ρ² + m + 1)) = 1` governing the
origin rescaling of generalized Zernike polynomials. -/
theorem tendsto_gamma_ratio_zernike_origin (m : ℕ) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        Real.Gamma (ρ ^ 2 + 2 * (m : ℝ) + 1) /
          (ρ ^ (2 * m) * Real.Gamma (ρ ^ 2 + (m : ℝ) + 1)))
      Filter.atTop (nhds 1) := by
  refine (tendsto_ascPochhammer_sq_div_pow m ((m : ℝ) + 1)).congr fun ρ ↦ ?_
  have hs : 0 < ρ ^ 2 + (m : ℝ) + 1 := by nlinarith [sq_nonneg ρ, Nat.cast_nonneg (α := ℝ) m]
  have hG_ne : Real.Gamma (ρ ^ 2 + (m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  rw [show ρ ^ 2 + 2 * (m : ℝ) + 1 = (ρ ^ 2 + (m : ℝ) + 1) + (m : ℝ) by ring,
    gamma_add_nat_eq_ascPochhammer_mul_gamma hs m,
    show ρ ^ 2 + ((m : ℝ) + 1) = ρ ^ 2 + (m : ℝ) + 1 by ring]
  field_simp [hG_ne]

/-- Exact Gamma-ratio identity for the rescaled origin value `Z_{m,n}^{ρ²}(0) / ρ^{m + n}` when
`0 < ρ`. -/
theorem zernikePoly_sq_zero_div_pow_eq_gamma_ratio {ρ : ℝ} (hρ : 0 < ρ) (m n : ℕ) :
    zernikePoly (ρ ^ 2) m n 0 / (ρ : ℂ) ^ (m + n) =
      if m = n then
        (-1 : ℂ) ^ m * (m ! : ℂ) *
          ((Real.Gamma (ρ ^ 2 + 2 * (m : ℝ) + 1) /
            (ρ ^ (2 * m) * Real.Gamma (ρ ^ 2 + (m : ℝ) + 1)) : ℝ) : ℂ)
      else 0 := by
  rw [zernikePoly_apply_zero_via_circleIntegral]
  split_ifs with hmn
  · subst hmn
    have hs : 0 < ρ ^ 2 + (m : ℝ) + 1 := by nlinarith [sq_nonneg ρ, Nat.cast_nonneg (α := ℝ) m]
    have hG_ne : Real.Gamma (ρ ^ 2 + (m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
    have hρ_ne : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
    have hgam : Real.Gamma (ρ ^ 2 + 2 * (m : ℝ) + 1) /
        (ρ ^ (2 * m) * Real.Gamma (ρ ^ 2 + (m : ℝ) + 1)) =
        (ascPochhammer ℝ m).eval (ρ ^ 2 + (m : ℝ) + 1) / ρ ^ (2 * m) := by
      rw [show ρ ^ 2 + 2 * (m : ℝ) + 1 = (ρ ^ 2 + (m : ℝ) + 1) + (m : ℝ) by ring,
        gamma_add_nat_eq_ascPochhammer_mul_gamma hs m]
      field_simp [hG_ne]
    rw [hgam, ofReal_div, ofReal_pow, show m + m = 2 * m by omega]
    field_simp [pow_ne_zero (2 * m) hρ_ne]
  · simp

/-- Rescaled origin limit `lim_{ρ → +∞} Z_{m,n}^{ρ²}(0) / ρ^{m + n} = H_{m,n}(0)` recovering the
Kronecker-delta origin value of Itô's complex Hermite polynomials via the Gamma ratio. -/
theorem tendsto_zernikePoly_sq_zero_div_pow (m n : ℕ) :
    Filter.Tendsto (fun ρ : ℝ ↦ zernikePoly (ρ ^ 2) m n 0 / (ρ : ℂ) ^ (m + n))
      Filter.atTop (nhds (complexHermitePoly m n 0)) := by
  rw [complexHermitePoly_apply_zero]
  have hlim_one : Tendsto (fun ρ : ℝ ↦
      ((Real.Gamma (ρ ^ 2 + 2 * (m : ℝ) + 1) /
        (ρ ^ (2 * m) * Real.Gamma (ρ ^ 2 + (m : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ofReal_one] using
      (continuous_ofReal.tendsto 1).comp (tendsto_gamma_ratio_zernike_origin m)
  split_ifs with hmn
  · subst hmn
    have hmul := (tendsto_const_nhds (x := (-1 : ℂ) ^ m * (m ! : ℂ))).mul hlim_one
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [zernikePoly_sq_zero_div_pow_eq_gamma_ratio hρ m m]; simp only [↓reduceIte]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [zernikePoly_sq_zero_div_pow_eq_gamma_ratio hρ m n]; simp only [hmn, ↓reduceIte]

end Complex

end

end Papers.arxiv_1605_00281
