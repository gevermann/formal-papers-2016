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

public import Papers.arxiv_1605_00281.MagneticLaplacian

/-!
# Hyperbolic Magnetic Bound-State Wavefunctions and Generalized Zernike Generation

Formalizes the bound-state wavefunctions, generalized Zernike bridge, sharp $L^2(\mu_h)$ threshold,
Pochhammer resonance witness, exact $L^2(\mu_h)$ norms, and mutual orthogonality of Section 2 of
El Hamyani, Ghanmi, and Intissar, *Generalized Zernike polynomials: Integral representation and
Cauchy transform* (`main.tex`, `arXiv:1605.00281v1`):

1. **Bound-state wavefunctions and generalized Zernike generation**:
   `Complex.magneticEigenfunction`, `Complex.magneticLaplacian_magneticEigenfunction`,
   `Complex.magneticLoweringOp_magneticEigenfunction_succ`,
   `Complex.magneticEigenfunction_eq_half_rodrigues`,
   `Complex.zernikePoly_eq_magneticEigenfunction`,
   `Complex.magneticEigenfunction_eq_zernikePoly_of_ascPochhammer_ne_zero`, and
   `Complex.magneticEigenfunction_eq_zernikePoly`.
2. **Sharp $L^2(\mu_h)$ threshold, resonance witness, exact norms, and orthogonality**:
   `Complex.memLp_magneticEigenfunction` (making explicit the standing discrete-spectrum condition
   `m < ν - 1 / 2` from Section 2),
   `Complex.memLp_magneticEigenfunction_iff_of_ascPochhammer_ne_zero` (showing `m < ν - 1 / 2` is
   necessary and sufficient whenever `(2(ν - m))_{m+n} ≠ 0`),
   `Complex.magneticEigenfunction_one_one_one` and `Complex.memLp_magneticEigenfunction_one_one_one`
   (exhibiting the Pochhammer resonance `(ν, m, n) = (1, 1, 1)` where `ψ_{1,1}^1(z) = -(1 - ‖z‖²)`
   lies in $L^2(\mu_h)$ despite `m ≥ ν - 1 / 2`), `Complex.magneticEigenfunctionNormSq`,
   `Complex.magneticEigenfunctionNormSq_pos`, `Complex.magneticEigenfunctionNormSq_succ_left`,
   `Complex.integral_magneticEigenfunction_mul_conj`,
   `Complex.integral_magneticEigenfunction_mul_conj_all`, and
   `Complex.integral_norm_magneticEigenfunction_sq`.

Smooth $L^2(\mu_h)$ eigenspaces, spectral threshold vanishing, weighted Bergman unitary
equivalence, and the complete orthonormal `HilbertBasis` are proved in
`Papers.arxiv_1605_00281.MagneticEigenspace`.

## Main declarations

* `Complex.magneticEigenfunction`, `Complex.magneticEigenfunction_def`,
  `Complex.magneticEigenfunction_zero_left`, `Complex.magneticEigenfunction_succ_left`,
  `Complex.contDiffOn_magneticEigenfunction`, `Complex.magneticLaplacian_magneticEigenfunction`,
  `Complex.magneticLoweringOp_magneticEigenfunction_succ`,
  `Complex.magneticEigenfunction_eq_half_rodrigues`,
  `Complex.zernikePoly_eq_magneticEigenfunction`,
  `Complex.magneticEigenfunction_eq_zernikePoly_of_ascPochhammer_ne_zero`,
  `Complex.magneticEigenfunction_eq_zernikePoly`.
* `Complex.memLp_magneticEigenfunction`,
  `Complex.memLp_magneticEigenfunction_iff_of_ascPochhammer_ne_zero`,
  `Complex.magneticEigenfunction_one_one_one`, `Complex.memLp_magneticEigenfunction_one_one_one`,
  `Complex.magneticEigenfunctionNormSq`, `Complex.magneticEigenfunctionNormSq_def`,
  `Complex.magneticEigenfunctionNormSq_zero_zero`, `Complex.magneticEigenfunctionNormSq_pos`,
  `Complex.magneticEigenfunctionNormSq_succ_left`,
  `Complex.integral_magneticEigenfunction_mul_conj`,
  `Complex.integral_magneticEigenfunction_mul_conj_all`,
  `Complex.integral_norm_magneticEigenfunction_sq`.

## Source correspondence

* `main.tex` (`arXiv:1605.00281v1`), Section 2 (Eq. (3), `lines 130–164`).
-/

@[expose] public section

namespace Papers.arxiv_1605_00281

noncomputable section

open Filter Finset Function MeasureTheory Metric Polynomial Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace Nat Real

namespace Complex

open _root_.Complex

section Helpers

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma ascPochhammer_eval_pos_of_pos {n : ℕ} {a : ℝ} (ha : 0 < a) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma not_integrableOn_two_mul_r_mul_inv_one_sub_sq {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hr₁ : r₀ < 1) : ¬ IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2)⁻¹) (Ioo r₀ 1) volume := by
  intro hint
  have hr₀_sq : r₀ ^ 2 < 1 := by nlinarith
  set M : ℝ := (∫ r in Ioo r₀ 1, 2 * r * (1 - r ^ 2)⁻¹) - Real.log (1 - r₀ ^ 2)
  set s : ℝ := max ((r₀ ^ 2 + 1) / 2) (1 - Real.exp (-M) / 2)
  have hexp_pos : 0 < Real.exp (-M) := Real.exp_pos (-M)
  have hs_gt : r₀ ^ 2 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs_lt : s < 1 := max_lt (by linarith) (by linarith)
  have hs_pos : 0 < s := lt_of_le_of_lt (sq_nonneg r₀) hs_gt
  set R : ℝ := Real.sqrt s
  have hR_gt : r₀ < R := by rw [← Real.sqrt_sq hr₀]; exact Real.sqrt_lt_sqrt (sq_nonneg r₀) hs_gt
  have hR_lt : R < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hs_pos.le hs_lt
  have hmono : ∫ r in Ioo r₀ R, 2 * r * (1 - r ^ 2)⁻¹ ≤ ∫ r in Ioo r₀ 1, 2 * r * (1 - r ^ 2)⁻¹ :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
      mul_nonneg (by linarith [hr.1]) (inv_nonneg.mpr (by nlinarith [hr.1, hr.2])))
      (Eventually.of_forall (Ioo_subset_Ioo_right hR_lt.le))
  have hderiv : ∀ x ∈ uIcc r₀ R, HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t ^ 2))
      (2 * x * (1 - x ^ 2)⁻¹) x := fun x hx ↦ by
    rw [uIcc_of_le hR_gt.le] at hx
    exact (((hasDerivAt_pow 2 x).const_sub (1 : ℝ)).log
      (by nlinarith [hx.1, hx.2, hR_lt] : 0 < 1 - x ^ 2).ne').neg.congr_deriv (by ring)
  have hcont : ContinuousOn (fun x : ℝ ↦ 2 * x * (1 - x ^ 2)⁻¹) (uIcc r₀ R) := by
    rw [uIcc_of_le hR_gt.le]
    exact (continuous_const.mul continuous_id).continuousOn.mul
      ((continuous_const.sub (continuous_pow 2)).continuousOn.inv₀
        fun x hx ↦ (by nlinarith [hx.1, hx.2, hR_lt] : 0 < 1 - x ^ 2).ne')
  have hftc : ∫ r in Ioo r₀ R, 2 * r * (1 - r ^ 2)⁻¹ =
      Real.log (1 - r₀ ^ 2) - Real.log (1 - s) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_gt.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      Real.sq_sqrt hs_pos.le]; ring
  have hlog_lt : Real.log (1 - s) < -M := by
    rw [← Real.log_exp (-M)]
    exact Real.log_lt_log (by linarith)
      (by linarith [le_max_right ((r₀ ^ 2 + 1) / 2) (1 - Real.exp (-M) / 2)])
  linarith [hmono, hftc]

end Helpers

/-! ### 1. Bound-State Wavefunctions and Generalized Zernike Generation -/

section WavefunctionsAndZernikeBridge

/-- The `(m, n)`-th hyperbolic magnetic bound-state wavefunction
$\psi_{m,n}^\nu(z) = \nabla_m^\nu (w \mapsto w^n (1 - |w|^2)^{\nu - m})(z)$. -/
noncomputable def magneticEigenfunction (ν : ℝ) (m n : ℕ) (z : ℂ) : ℂ :=
  iteratedMagneticRaisingOp ν m (fun w ↦ w ^ n * (((1 - ‖w‖ ^ 2) ^ (ν - (m : ℝ)) : ℝ) : ℂ)) z

/-- Definitional expansion of `Complex.magneticEigenfunction`. -/
theorem magneticEigenfunction_def (ν : ℝ) (m n : ℕ) (z : ℂ) :
    magneticEigenfunction ν m n z = iteratedMagneticRaisingOp ν m
      (fun w ↦ w ^ n * (((1 - ‖w‖ ^ 2) ^ (ν - (m : ℝ)) : ℝ) : ℂ)) z := rfl

/-- Base-case (`m = 0`) evaluation of `Complex.magneticEigenfunction`. -/
@[simp, grind =]
theorem magneticEigenfunction_zero_left (ν : ℝ) (n : ℕ) (z : ℂ) :
    magneticEigenfunction ν 0 n z = z ^ n * (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ) := by
  simp [magneticEigenfunction_def]

/-- Raising ladder recursion $\psi_{m + 1, n}^\nu = \nabla_{\nu - 1} \psi_{m, n}^{\nu - 1}$. -/
theorem magneticEigenfunction_succ_left (ν : ℝ) (m n : ℕ) :
    magneticEigenfunction ν (m + 1) n =
      magneticRaisingOp (ν - 1) (magneticEigenfunction (ν - 1) m n) := by
  ext z; rw [magneticEigenfunction_def, iteratedMagneticRaisingOp_succ,
    show ν - ((m + 1 : ℕ) : ℝ) = (ν - 1) - (m : ℝ) by push_cast; ring]; rfl

/-- `Complex.magneticEigenfunction ν m n` is smooth (`C^∞`) on `Metric.ball (0 : ℂ) 1`. -/
theorem contDiffOn_magneticEigenfunction (ν : ℝ) (m n : ℕ) :
    ContDiffOn ℝ ∞ (magneticEigenfunction ν m n) (ball (0 : ℂ) 1) :=
  contDiffOn_iteratedMagneticRaisingOp ν m
    ((contDiff_id.pow n).contDiffOn.mul (contDiffOn_one_sub_norm_sq_rpow _))

/-- Twisted Laplacian eigenvalue identity for `w ↦ g w * (1 - |w|^2)^α` with `g` holomorphic on
`ball (0 : ℂ) 1`. -/
lemma magneticLaplacian_holomorphic_mul_rpow (α : ℝ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    magneticLaplacian α (fun w ↦ g w * (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ)) z =
      (α : ℂ) * (g z * (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ)) := by
  have hF_c2 : ContDiffOn ℝ 2 (fun w ↦ g w * (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ)) (ball (0 : ℂ) 1) :=
    (((hg.contDiffOn isOpen_ball).restrict_scalars ℝ).mul
      (contDiffOn_one_sub_norm_sq_rpow α)).of_le (by simp)
  have hlow : magneticLoweringOp (α - 1) (fun w ↦ g w * (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ)) =ᶠ[𝓝 z]
      0 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hg_at := hg.differentiableAt (isOpen_ball.mem_nhds hw)
    rw [magneticLoweringOp_apply,
      planarWirtingerDerivBar_fun_mul (hg_at.restrictScalars ℝ)
        ((contDiffAt_one_sub_norm_sq_rpow α hw).differentiableAt (by simp)),
      planarWirtingerDerivBar_of_differentiableAt hg_at,
      planarWirtingerDerivBar_one_sub_norm_sq_rpow α hw]
    have hrp : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (((1 - ‖w‖ ^ 2) ^ (α - 1) : ℝ) : ℂ) =
        (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ) := by
      rw [← ofReal_mul, mul_comm, ← Real.rpow_add_one (one_sub_norm_sq_pos hw).ne', sub_add_cancel]
    simp only [Pi.zero_apply, zero_mul, zero_add, sub_add_cancel]
    calc ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (g w * (-((α : ℝ) : ℂ) * w *
          (((1 - ‖w‖ ^ 2) ^ (α - 1) : ℝ) : ℂ))) +
        (α : ℂ) * w * (g w * (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ))
        = -(α : ℂ) * w * g w *
            (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (((1 - ‖w‖ ^ 2) ^ (α - 1) : ℝ) : ℂ)) +
          (α : ℂ) * w * g w * (((1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ) := by ring
      _ = 0 := by rw [hrp]; ring
  rw [magneticLaplacian_eq_raising_lowering α hF_c2 hz, magneticRaisingOp_congr_nhds hlow]; simp

/-- **Eigenvalue equation for `Complex.magneticEigenfunction`**: on `Metric.ball (0 : ℂ) 1`,
$\mathfrak{L}_\nu \psi_{m, n}^\nu = \lambda_{\nu, m} \psi_{m, n}^\nu$. -/
theorem magneticLaplacian_magneticEigenfunction (ν : ℝ) (m n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    magneticLaplacian ν (magneticEigenfunction ν m n) z =
      (magneticEigenvalue ν m : ℂ) * magneticEigenfunction ν m n z :=
  magneticLaplacian_iteratedMagneticRaisingOp_of_eigenfunction ν m
    ((contDiff_id.pow n).contDiffOn.mul (contDiffOn_one_sub_norm_sq_rpow _))
    (fun _ hw ↦ magneticLaplacian_holomorphic_mul_rpow (ν - (m : ℝ)) (differentiableOn_pow n) hw) hz

/-- **Lowering ladder action on `Complex.magneticEigenfunction`**: on `Metric.ball (0 : ℂ) 1`,
$\nabla_{\nu - 1}^* \psi_{m + 1, n}^\nu = (m + 1)(2\nu - m - 2) \psi_{m, n}^{\nu - 1}$. -/
theorem magneticLoweringOp_magneticEigenfunction_succ (ν : ℝ) (m n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    magneticLoweringOp (ν - 1) (magneticEigenfunction ν (m + 1) n) z =
      ((((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) : ℝ) : ℂ) *
        magneticEigenfunction (ν - 1) m n z := by
  have hdarb := magneticLaplacian_eq_lowering_raising (ν - 1)
    ((contDiffOn_magneticEigenfunction (ν - 1) m n).of_le (by simp)) hz
  rw [magneticLaplacian_magneticEigenfunction (ν - 1) m n hz] at hdarb
  rw [magneticEigenfunction_succ_left, ← magneticEigenvalue_add_self, ofReal_add]
  linear_combination -hdarb

/-- **Wirtinger half-Rodrigues formula** for `Complex.magneticEigenfunction` on `ball (0 : ℂ) 1`:
$\psi_{m, n}^\nu(z) = (-1)^m (1 - |z|^2)^{1 - \nu + m}
\partial_z^m (w \mapsto w^n (1 - |w|^2)^{2\nu - m - 1})(z)$. -/
theorem magneticEigenfunction_eq_half_rodrigues (ν : ℝ) (m n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    magneticEigenfunction ν m n z =
      (-1 : ℂ) ^ m * (((1 - ‖z‖ ^ 2) ^ (1 - ν + (m : ℝ)) : ℝ) : ℂ) *
        (planarWirtingerDeriv^[m]
          (fun w ↦ w ^ n * (((1 - ‖w‖ ^ 2) ^ (2 * ν - (m : ℝ) - 1) : ℝ) : ℂ))) z :=
  iteratedMagneticRaisingOp_mul_one_sub_norm_sq_rpow ν m (contDiff_id.pow n).contDiffOn hz

/-- **Magnetic generation of generalized Zernike polynomials** on `Metric.ball (0 : ℂ) 1`:
for $\gamma = 2(\nu - m) - 1$,
$\mathcal{Z}_{m, n}^\gamma(z) = (2\nu - m)_n (1 - |z|^2)^{-\nu + m} \psi_{m, n}^\nu(z)$. -/
theorem zernikePoly_eq_magneticEigenfunction (ν : ℝ) (m n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    zernikePoly (2 * (ν - (m : ℝ)) - 1) m n z =
      (((ascPochhammer ℝ n).eval (2 * ν - (m : ℝ)) : ℝ) : ℂ) *
        (((1 - ‖z‖ ^ 2) ^ (-ν + (m : ℝ)) : ℝ) : ℂ) * magneticEigenfunction ν m n z := by
  rw [zernikePoly_eq_half_rodrigues_left (2 * (ν - (m : ℝ)) - 1) m n hz,
    magneticEigenfunction_eq_half_rodrigues ν m n hz,
    show 2 * (ν - (m : ℝ)) - 1 + (m : ℝ) + 1 = 2 * ν - (m : ℝ) by ring,
    show 2 * (ν - (m : ℝ)) - 1 + (m : ℝ) = 2 * ν - (m : ℝ) - 1 by ring]
  have hrp : (((1 - ‖z‖ ^ 2) ^ (-ν + (m : ℝ)) : ℝ) : ℂ) *
      (((1 - ‖z‖ ^ 2) ^ (1 - ν + (m : ℝ)) : ℝ) : ℂ) =
      (((1 - ‖z‖ ^ 2) ^ (-(2 * (ν - (m : ℝ)) - 1)) : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.rpow_add (one_sub_norm_sq_pos hz),
      show -ν + (m : ℝ) + (1 - ν + (m : ℝ)) = -(2 * (ν - (m : ℝ)) - 1) by ring]
  linear_combination -((-1 : ℂ) ^ m * (((ascPochhammer ℝ n).eval (2 * ν - (m : ℝ)) : ℝ) : ℂ) *
    (planarWirtingerDeriv^[m]
      (fun w ↦ w ^ n * (((1 - ‖w‖ ^ 2) ^ (2 * ν - (m : ℝ) - 1) : ℝ) : ℂ))) z) * hrp

/-- Representation of `Complex.magneticEigenfunction` via `Complex.zernikePoly` on `ball (0 : ℂ) 1`
under nonvanishing of `(2 * ν - m)_n`. -/
theorem magneticEigenfunction_eq_zernikePoly_of_ascPochhammer_ne_zero {ν : ℝ} {m n : ℕ}
    (hp : (ascPochhammer ℝ n).eval (2 * ν - (m : ℝ)) ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    magneticEigenfunction ν m n z =
      ((((ascPochhammer ℝ n).eval (2 * ν - (m : ℝ)))⁻¹ : ℝ) : ℂ) *
        (((1 - ‖z‖ ^ 2) ^ (ν - (m : ℝ)) : ℝ) : ℂ) *
        zernikePoly (2 * (ν - (m : ℝ)) - 1) m n z := by
  have hp_c : (((ascPochhammer ℝ n).eval (2 * ν - (m : ℝ)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp
  have hrp : (((1 - ‖z‖ ^ 2) ^ (ν - (m : ℝ)) : ℝ) : ℂ) *
      (((1 - ‖z‖ ^ 2) ^ (-ν + (m : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.rpow_add (one_sub_norm_sq_pos hz),
      show ν - (m : ℝ) + (-ν + (m : ℝ)) = 0 by ring, Real.rpow_zero, ofReal_one]
  rw [zernikePoly_eq_magneticEigenfunction ν m n hz, ofReal_inv]
  field_simp [hp_c]
  linear_combination -(magneticEigenfunction ν m n z) * hrp

/-- Explicit representation of `Complex.magneticEigenfunction` in terms of `Complex.zernikePoly`
on `Metric.ball (0 : ℂ) 1` in the discrete-spectrum regime `(m : ℝ) < ν - 1 / 2`. -/
theorem magneticEigenfunction_eq_zernikePoly {ν : ℝ} {m : ℕ} (hm : (m : ℝ) < ν - 1 / 2)
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    magneticEigenfunction ν m n z =
      ((((ascPochhammer ℝ n).eval (2 * ν - (m : ℝ)))⁻¹ : ℝ) : ℂ) *
        (((1 - ‖z‖ ^ 2) ^ (ν - (m : ℝ)) : ℝ) : ℂ) *
        zernikePoly (2 * (ν - (m : ℝ)) - 1) m n z :=
  magneticEigenfunction_eq_zernikePoly_of_ascPochhammer_ne_zero
    (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne' hz

end WavefunctionsAndZernikeBridge

/-! ### 2. Sharp $L^2(\mu_h)$ Threshold, Resonance Witness, Exact Norms, and Orthogonality -/

section SquareIntegrabilityAndOrthogonality

/-- Every `Complex.magneticEigenfunction ν m n` with `(m : ℝ) < ν - 1 / 2` belongs to
`L²(hyperbolicDiskMeasure)`. -/
theorem memLp_magneticEigenfunction {ν : ℝ} {m : ℕ} (hm : (m : ℝ) < ν - 1 / 2) (n : ℕ) :
    MemLp (magneticEigenfunction ν m n) 2 hyperbolicDiskMeasure := by
  set α : ℝ := 2 * (ν - (m : ℝ)) - 2
  set γ : ℝ := 2 * (ν - (m : ℝ)) - 1
  have hz_mem := memLp_zernikeDiskMeasure_of_continuousOn_closedBall (by linarith : -1 < α)
    (continuous_zernikePoly γ m n).continuousOn 2
  have hz_int := (memLp_two_iff_integrable_sq_norm hz_mem.aestronglyMeasurable).mp hz_mem
  rw [zernikeDiskMeasure_eq_smul_weightedDiskAreaMeasure,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top,
    integrable_weightedDiskAreaMeasure_iff] at hz_int
  rw [memLp_two_hyperbolicDiskMeasure_iff (contDiffOn_magneticEigenfunction ν m n).continuousOn]
  have hp_pos := ascPochhammer_eval_pos_of_pos (n := n)
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < 2 * ν - (m : ℝ))
  refine (hz_int.const_mul (((ascPochhammer ℝ n).eval (2 * ν - (m : ℝ)))⁻¹ ^ 2)).congr
    (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  have hpos := one_sub_norm_sq_pos hz
  dsimp only [smul_eq_mul]
  rw [magneticEigenfunction_eq_zernikePoly hm n hz, norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (inv_pos.mpr hp_pos).le, norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow, mul_pow,
    ← Real.rpow_natCast ((1 - ‖z‖ ^ 2) ^ (ν - (m : ℝ))) 2, ← Real.rpow_mul hpos.le]
  have hrp : (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) * (1 - ‖z‖ ^ 2) ^ ((ν - (m : ℝ)) * (2 : ℕ)) =
      (1 - ‖z‖ ^ 2) ^ α := by
    rw [← Real.rpow_add hpos]; congr 1; dsimp only [α]; push_cast; ring
  linear_combination -((((ascPochhammer ℝ n).eval (2 * ν - (m : ℝ)))⁻¹) ^ 2 *
    ‖zernikePoly γ m n z‖ ^ 2) * hrp

/-- **Sharp non-resonant $L^2(\mu_h)$ membership criterion**: whenever
`(ascPochhammer ℝ (m + n)).eval (2 * (ν - m)) ≠ 0`, `Complex.magneticEigenfunction ν m n` belongs to
`L²(hyperbolicDiskMeasure)` if and only if `(m : ℝ) < ν - 1 / 2`. -/
theorem memLp_magneticEigenfunction_iff_of_ascPochhammer_ne_zero {ν : ℝ} {m n : ℕ}
    (hpoch : (ascPochhammer ℝ (m + n)).eval (2 * (ν - (m : ℝ))) ≠ 0) :
    MemLp (magneticEigenfunction ν m n) 2 hyperbolicDiskMeasure ↔ (m : ℝ) < ν - 1 / 2 := by
  refine ⟨fun hmem ↦ ?_, fun hm ↦ memLp_magneticEigenfunction hm n⟩
  by_contra hm_not
  have hle : ν - 1 / 2 ≤ (m : ℝ) := le_of_not_gt hm_not
  set α : ℝ := 2 * (ν - (m : ℝ)) - 2
  set γ : ℝ := 2 * (ν - (m : ℝ)) - 1
  have hsq_int := (memLp_two_hyperbolicDiskMeasure_iff
    (contDiffOn_magneticEigenfunction ν m n).continuousOn).mp hmem
  have hdisk_z : Integrable (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖zernikePoly γ m n z‖ ^ 2)
      diskAreaMeasure := by
    refine (hsq_int.const_mul (((ascPochhammer ℝ n).eval (2 * ν - (m : ℝ))) ^ 2)).congr
      (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    have hpos := one_sub_norm_sq_pos hz
    dsimp only
    rw [zernikePoly_eq_magneticEigenfunction ν m n hz, norm_mul, norm_mul, norm_real,
      Real.norm_eq_abs, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow,
      mul_pow, sq_abs, ← Real.rpow_natCast ((1 - ‖z‖ ^ 2) ^ (-ν + (m : ℝ))) 2,
      ← Real.rpow_mul hpos.le]
    have hrp : (1 - ‖z‖ ^ 2) ^ α * (1 - ‖z‖ ^ 2) ^ ((-ν + (m : ℝ)) * (2 : ℕ)) =
        (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hpos]; congr 1; dsimp only [α]; push_cast; ring
    linear_combination (((ascPochhammer ℝ n).eval (2 * ν - (m : ℝ))) ^ 2 *
      ‖magneticEigenfunction ν m n z‖ ^ 2) * hrp.symm
  set c : ℝ := ((ascPochhammer ℝ (m + n)).eval (2 * (ν - (m : ℝ)))) ^ 2 / 2
  have hc_pos : 0 < c := div_pos (sq_pos_of_ne_zero hpoch) two_pos
  have hcont_r : Continuous (fun r : ℝ ↦ ‖zernikePoly γ m n (r : ℂ)‖ ^ 2) :=
    ((continuous_zernikePoly γ m n).comp continuous_ofReal).norm.pow 2
  have heval_one : ‖zernikePoly γ m n ((1 : ℝ) : ℂ)‖ ^ 2 = 2 * c := by
    rw [ofReal_one, zernikePoly_of_norm_eq_one γ m n norm_one, map_one, one_pow, one_pow,
      mul_one, mul_one, norm_real, Real.norm_eq_abs, sq_abs,
      show γ + 1 = 2 * (ν - (m : ℝ)) by dsimp [γ]; ring]
    dsimp only [c]; ring
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hcont_r.continuousAt (x := (1 : ℝ))) c hc_pos
  set r₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr₀_lt : r₀ < 1 := max_lt (by norm_num) (by linarith)
  have hrad_sub := (integrableOn_radial_circleAverage hdisk_z).mono_set
    (Ioo_subset_Ioo_left hr₀_pos.le)
  refine not_integrableOn_two_mul_r_mul_inv_one_sub_sq hr₀_pos.le hr₀_lt ?_
  refine Integrable.mono' (hrad_sub.const_mul c⁻¹)
    (((continuous_const.mul continuous_id).measurable.mul
      ((continuous_const.sub (continuous_pow 2)).measurable.inv)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r ⟨hr_lo, hr_hi⟩ ↦ ?_)
  have hr_pos : 0 < r := hr₀_pos.trans hr_lo
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
  have havg : Real.circleAverage (fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖zernikePoly γ m n z‖ ^ 2) 0 r =
      (1 - r ^ 2) ^ α * ‖zernikePoly γ m n (r : ℂ)‖ ^ 2 := by
    rw [Real.circleAverage_def]
    have hpt : ∀ θ : ℝ, (1 - ‖circleMap 0 r θ‖ ^ 2) ^ α *
        ‖zernikePoly γ m n (circleMap 0 r θ)‖ ^ 2 =
        (1 - r ^ 2) ^ α * ‖zernikePoly γ m n (r : ℂ)‖ ^ 2 := fun θ ↦ by
      have hcm : circleMap 0 r θ = Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ) := by
        rw [circleMap_zero, mul_comm]
      have hnorm_cm : ‖circleMap 0 r θ‖ = r := by
        rw [hcm, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real,
          Real.norm_of_nonneg hr_pos.le]
      rw [hnorm_cm, hcm, zernikePoly_mul_exp_I, norm_mul,
        show ‖Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 by
          simpa [mul_assoc] using norm_exp_ofReal_mul_I ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ),
        one_mul]
    simp_rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.two_pi_pos.ne']
  have hc_le : c ≤ ‖zernikePoly γ m n (r : ℂ)‖ ^ 2 := by
    have hdist : dist r (1 : ℝ) < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
    have hd := hδ hdist
    rw [Real.dist_eq, heval_one] at hd; linarith [(abs_lt.mp hd).1]
  have hrpow_le : (1 - r ^ 2)⁻¹ ≤ (1 - r ^ 2) ^ α := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge h1r_pos (by nlinarith) (by dsimp [α]; linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr h1r_pos.le)), havg,
    show 2 * r * (1 - r ^ 2)⁻¹ = c⁻¹ * (2 * r * ((1 - r ^ 2)⁻¹ * c)) by field_simp [hc_pos.ne']]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul hrpow_le hc_le hc_pos.le (Real.rpow_nonneg h1r_pos.le _)) (by positivity))
    (inv_pos.mpr hc_pos).le

/-- Explicit evaluation at the Pochhammer resonance `(ν, m, n) = (1, 1, 1)`:
`magneticEigenfunction 1 1 1 z = -((1 - ‖z‖ ^ 2 : ℝ) : ℂ)` for all `z ∈ ℂ`. -/
theorem magneticEigenfunction_one_one_one (z : ℂ) :
    magneticEigenfunction 1 1 1 z = -((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, magneticEigenfunction_succ_left 1 0 1, sub_self,
    funext (magneticEigenfunction_zero_left 0 1)]
  simp [Real.rpow_zero]

/-- **Resonance witness**: at `(ν, m, n) = (1, 1, 1)`, where `(2(ν - m))_{m + n} = 0` and
`(m : ℝ) = 1 ≥ ν - 1 / 2`, `magneticEigenfunction 1 1 1` nevertheless belongs to
`L²(hyperbolicDiskMeasure)`. -/
theorem memLp_magneticEigenfunction_one_one_one :
    MemLp (magneticEigenfunction 1 1 1) 2 hyperbolicDiskMeasure := by
  rw [memLp_two_hyperbolicDiskMeasure_iff (contDiffOn_magneticEigenfunction 1 1 1).continuousOn]
  refine (integrable_const (1 : ℝ)).congr (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  have hpos := one_sub_norm_sq_pos hz
  dsimp only; rw [magneticEigenfunction_one_one_one, norm_neg, norm_real,
    Real.norm_of_nonneg hpos.le, ← Real.rpow_natCast (1 - ‖z‖ ^ 2) 2, ← Real.rpow_add hpos]
  norm_num

/-- Exact squared $L^2(\mu_h)$ norm of `Complex.magneticEigenfunction ν m n`:
$\|\psi_{m, n}^\nu\|_{L^2(\mu_h)}^2 =
\frac{\pi}{2\nu - 2m - 1}\, m!\, n!\, \frac{(2\nu - 2m)_m}{(2\nu - 2m)_n}$. -/
noncomputable def magneticEigenfunctionNormSq (ν : ℝ) (m n : ℕ) : ℝ :=
  Real.pi / (2 * ν - 2 * (m : ℝ) - 1) * (m ! : ℝ) * (n ! : ℝ) *
    (ascPochhammer ℝ m).eval (2 * ν - 2 * (m : ℝ)) /
    (ascPochhammer ℝ n).eval (2 * ν - 2 * (m : ℝ))

/-- Definitional expansion of `Complex.magneticEigenfunctionNormSq`. -/
theorem magneticEigenfunctionNormSq_def (ν : ℝ) (m n : ℕ) :
    magneticEigenfunctionNormSq ν m n =
      Real.pi / (2 * ν - 2 * (m : ℝ) - 1) * (m ! : ℝ) * (n ! : ℝ) *
        (ascPochhammer ℝ m).eval (2 * ν - 2 * (m : ℝ)) /
        (ascPochhammer ℝ n).eval (2 * ν - 2 * (m : ℝ)) := rfl

/-- Ground-state (`m = 0, n = 0`) squared norm $\|\psi_{0,0}^\nu\|^2 = \pi / (2\nu - 1)$. -/
@[simp, grind =]
theorem magneticEigenfunctionNormSq_zero_zero (ν : ℝ) :
    magneticEigenfunctionNormSq ν 0 0 = Real.pi / (2 * ν - 1) := by
  simp [magneticEigenfunctionNormSq_def]

/-- Strict positivity of `Complex.magneticEigenfunctionNormSq ν m n` when `(m : ℝ) < ν - 1 / 2`. -/
theorem magneticEigenfunctionNormSq_pos {ν : ℝ} {m : ℕ} (hm : (m : ℝ) < ν - 1 / 2) (n : ℕ) :
    0 < magneticEigenfunctionNormSq ν m n := by
  rw [magneticEigenfunctionNormSq_def]
  exact div_pos (mul_pos (mul_pos (mul_pos (div_pos Real.pi_pos (by linarith))
    (Nat.cast_pos.mpr m.factorial_pos)) (Nat.cast_pos.mpr n.factorial_pos))
    (ascPochhammer_eval_pos_of_pos (by linarith)))
    (ascPochhammer_eval_pos_of_pos (by linarith))

/-- Ladder shift identity for `Complex.magneticEigenfunctionNormSq`:
$\|\psi_{m + 1, n}^\nu\|^2 = (m + 1)(2\nu - m - 2)\,\|\psi_{m, n}^{\nu - 1}\|^2$. -/
theorem magneticEigenfunctionNormSq_succ_left (ν : ℝ) (m n : ℕ) :
    magneticEigenfunctionNormSq ν (m + 1) n =
      (((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2)) * magneticEigenfunctionNormSq (ν - 1) m n := by
  rw [magneticEigenfunctionNormSq_def, magneticEigenfunctionNormSq_def, Nat.factorial_succ,
    ascPochhammer_succ_eval,
    show 2 * ν - 2 * ((m + 1 : ℕ) : ℝ) - 1 = 2 * (ν - 1) - 2 * (m : ℝ) - 1 by push_cast; ring,
    show 2 * ν - 2 * ((m + 1 : ℕ) : ℝ) = 2 * (ν - 1) - 2 * (m : ℝ) by push_cast; ring,
    show 2 * (ν - 1) - 2 * (m : ℝ) + (m : ℝ) = 2 * ν - (m : ℝ) - 2 by ring]
  push_cast; ring

/-- Orthogonality and exact squared $L^2(\mu_h)$ norms of `Complex.magneticEigenfunction ν m n` at
fixed `m` with `(m : ℝ) < ν - 1 / 2`. -/
theorem integral_magneticEigenfunction_mul_conj {ν : ℝ} {m : ℕ} (hm : (m : ℝ) < ν - 1 / 2)
    (n n' : ℕ) :
    ∫ z, magneticEigenfunction ν m n z * conj (magneticEigenfunction ν m n' z)
        ∂hyperbolicDiskMeasure =
      if n = n' then (magneticEigenfunctionNormSq ν m n : ℂ) else 0 := by
  induction m generalizing ν with
  | zero =>
    set α : ℝ := 2 * ν - 2
    have hα : -1 < α := by dsimp only [α]; linarith
    have hp1 := ascPochhammer_eval_pos_of_pos (n := n) (by linarith : 0 < 2 * ν - 1)
    have hp2 := ascPochhammer_eval_pos_of_pos (n := n') (by linarith : 0 < 2 * ν - 1)
    have hset : ∫ z, magneticEigenfunction ν 0 n z * conj (magneticEigenfunction ν 0 n' z)
          ∂hyperbolicDiskMeasure =
        ((((ascPochhammer ℝ n).eval (2 * ν - 1))⁻¹ *
            ((ascPochhammer ℝ n').eval (2 * ν - 1))⁻¹ : ℝ) : ℂ) *
          ∫ z, zernikePoly α 0 n z * conj (zernikePoly α 0 n' z) ∂zernikeDiskMeasure α := by
      rw [integral_hyperbolicDiskMeasure_eq, integral_zernikeDiskMeasure_eq, ← integral_const_mul]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
      have hpos := one_sub_norm_sq_pos hz
      rw [magneticEigenfunction_zero_left, magneticEigenfunction_zero_left, zernikePoly_zero_left,
        zernikePoly_zero_left, show α + 1 = 2 * ν - 1 by dsimp [α]; ring, Complex.real_smul,
        Complex.real_smul]
      simp only [map_mul, conj_ofReal, ofReal_mul, ofReal_inv]
      have hrp : (((1 - ‖z‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ) *
          (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ) * (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ) =
          (((1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) := by
        rw [← ofReal_mul, ← ofReal_mul, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
        congr 2; dsimp only [α]; ring
      field_simp [ofReal_ne_zero.mpr hp1.ne', ofReal_ne_zero.mpr hp2.ne']
      linear_combination (z ^ n * conj (z ^ n')) * hrp
    rw [hset, integral_zernikePoly_mul_conj hα 0 n 0 n']
    by_cases hnn : n = n'
    · subst hnn
      simp only [true_and, ↓reduceIte, ← ofReal_mul]; congr 1
      have hpoch_shift : ∀ k : ℕ,
          (ascPochhammer ℝ k).eval (2 * ν - 1) * (2 * ν - 1 + (k : ℝ)) =
            (2 * ν - 1) * (ascPochhammer ℝ k).eval (2 * ν) := fun k ↦ by
        induction k with
        | zero => simp
        | succ j ihj =>
          rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.cast_succ]
          calc (ascPochhammer ℝ j).eval (2 * ν - 1) * (2 * ν - 1 + (j : ℝ)) *
                (2 * ν - 1 + ((j : ℝ) + 1))
              = ((2 * ν - 1) * (ascPochhammer ℝ j).eval (2 * ν)) * (2 * ν + (j : ℝ)) := by
                  rw [ihj]; ring
            _ = (2 * ν - 1) * ((ascPochhammer ℝ j).eval (2 * ν) * (2 * ν + (j : ℝ))) := by ring
      rw [zernikeNormSq_def, magneticEigenfunctionNormSq_def]
      simp only [Nat.cast_zero, add_zero, mul_zero, sub_zero, Nat.factorial_zero, Nat.cast_one,
        ascPochhammer_zero, Polynomial.eval_one, mul_one]
      have h1 : 2 * ν - 1 ≠ 0 := by linarith
      have h3 : 2 * ν - 1 + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h4 : (ascPochhammer ℝ n).eval (2 * ν) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (by linarith)).ne'
      rw [show α + (n : ℝ) + 1 = 2 * ν - 1 + (n : ℝ) by dsimp [α]; ring,
        show α + 1 = 2 * ν - 1 by dsimp [α]; ring]
      field_simp [hp1.ne', h1, h3, h4]
      exact (hpoch_shift n).symm
    · simp [hnn]
  | succ m ih =>
    have hm' : (m : ℝ) < (ν - 1) - 1 / 2 := by push_cast at hm; linarith
    have hlow_ae :
        magneticLoweringOp (ν - 1) (magneticEigenfunction ν (m + 1) n') =ᵐ[hyperbolicDiskMeasure]
          fun z ↦ ((((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) : ℝ) : ℂ) *
            magneticEigenfunction (ν - 1) m n' z :=
      ae_mem_ball_hyperbolicDiskMeasure.mono fun _ hz ↦
        magneticLoweringOp_magneticEigenfunction_succ ν m n' hz
    have hlv_mem : MemLp (magneticLoweringOp (ν - 1) (magneticEigenfunction ν (m + 1) n')) 2
        hyperbolicDiskMeasure :=
      ((memLp_magneticEigenfunction hm' n').const_smul
        ((((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) : ℝ) : ℂ)).ae_eq hlow_ae.symm
    have hadj := integral_magneticRaisingOp_mul_conj_eq_of_memLp (ν - 1)
      ((contDiffOn_magneticEigenfunction (ν - 1) m n).of_le (by simp))
      ((contDiffOn_magneticEigenfunction ν (m + 1) n').of_le (by simp))
      (memLp_magneticEigenfunction hm' n) (memLp_magneticEigenfunction hm n')
      (by rw [← magneticEigenfunction_succ_left]; exact memLp_magneticEigenfunction hm n) hlv_mem
    conv_lhs => rw [magneticEigenfunction_succ_left]
    rw [hadj, show ∫ z, magneticEigenfunction (ν - 1) m n z *
          conj (magneticLoweringOp (ν - 1) (magneticEigenfunction ν (m + 1) n') z)
          ∂hyperbolicDiskMeasure =
        ((((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) : ℝ) : ℂ) *
          ∫ z, magneticEigenfunction (ν - 1) m n z *
            conj (magneticEigenfunction (ν - 1) m n' z) ∂hyperbolicDiskMeasure by
      rw [← integral_const_mul]
      exact integral_congr_ae (hlow_ae.mono fun _ hz ↦ by
        dsimp only; rw [hz, map_mul, conj_ofReal]; ring),
      ih hm']
    split_ifs with hnn
    · subst hnn; rw [← ofReal_mul, magneticEigenfunctionNormSq_succ_left]
    · simp

/-- **Full mutual orthogonality and squared norms** of `Complex.magneticEigenfunction` across all
discrete levels `(m, n)` and `(m', n')` with `m, m' < ν - 1 / 2`. -/
theorem integral_magneticEigenfunction_mul_conj_all {ν : ℝ} {m m' : ℕ}
    (hm : (m : ℝ) < ν - 1 / 2) (hm' : (m' : ℝ) < ν - 1 / 2) (n n' : ℕ) :
    ∫ z, magneticEigenfunction ν m n z * conj (magneticEigenfunction ν m' n' z)
        ∂hyperbolicDiskMeasure =
      if m = m' ∧ n = n' then (magneticEigenfunctionNormSq ν m n : ℂ) else 0 := by
  by_cases hmm : m = m'
  · subst hmm; simpa only [true_and] using integral_magneticEigenfunction_mul_conj hm n n'
  · simp only [hmm, false_and, ↓reduceIte]
    have hu2 := memLp_magneticEigenfunction hm n
    have hv2 := memLp_magneticEigenfunction hm' n'
    have hLu_ae : magneticLaplacian ν (magneticEigenfunction ν m n) =ᵐ[hyperbolicDiskMeasure]
        fun z ↦ (magneticEigenvalue ν m : ℂ) * magneticEigenfunction ν m n z :=
      ae_mem_ball_hyperbolicDiskMeasure.mono fun _ hz ↦
        magneticLaplacian_magneticEigenfunction ν m n hz
    have hLv_ae : magneticLaplacian ν (magneticEigenfunction ν m' n') =ᵐ[hyperbolicDiskMeasure]
        fun z ↦ (magneticEigenvalue ν m' : ℂ) * magneticEigenfunction ν m' n' z :=
      ae_mem_ball_hyperbolicDiskMeasure.mono fun _ hz ↦
        magneticLaplacian_magneticEigenfunction ν m' n' hz
    have hsymm := integral_magneticLaplacian_mul_conj_eq_of_memLp ν
      ((contDiffOn_magneticEigenfunction ν m n).of_le (by simp))
      ((contDiffOn_magneticEigenfunction ν m' n').of_le (by simp)) hu2 hv2
      ((hu2.const_smul (magneticEigenvalue ν m : ℂ)).ae_eq hLu_ae.symm)
      ((hv2.const_smul (magneticEigenvalue ν m' : ℂ)).ae_eq hLv_ae.symm)
    rw [show ∫ z, magneticLaplacian ν (magneticEigenfunction ν m n) z *
          conj (magneticEigenfunction ν m' n' z) ∂hyperbolicDiskMeasure =
        (magneticEigenvalue ν m : ℂ) * ∫ z, magneticEigenfunction ν m n z *
          conj (magneticEigenfunction ν m' n' z) ∂hyperbolicDiskMeasure by
      rw [← integral_const_mul]
      exact integral_congr_ae (hLu_ae.mono fun _ hz ↦ by dsimp only; rw [hz, mul_assoc]),
      show ∫ z, magneticEigenfunction ν m n z *
          conj (magneticLaplacian ν (magneticEigenfunction ν m' n') z) ∂hyperbolicDiskMeasure =
        (magneticEigenvalue ν m' : ℂ) * ∫ z, magneticEigenfunction ν m n z *
          conj (magneticEigenfunction ν m' n' z) ∂hyperbolicDiskMeasure by
      rw [← integral_const_mul]
      exact integral_congr_ae (hLv_ae.mono fun _ hz ↦ by
        dsimp only; rw [hz, map_mul, conj_ofReal]; ring)] at hsymm
    have hdiff : ((magneticEigenvalue ν m - magneticEigenvalue ν m' : ℝ) : ℂ) *
        ∫ z, magneticEigenfunction ν m n z *
          conj (magneticEigenfunction ν m' n' z) ∂hyperbolicDiskMeasure = 0 := by
      rw [ofReal_sub, sub_mul, hsymm, sub_self]
    have hne : magneticEigenvalue ν m ≠ magneticEigenvalue ν m' := by
      rcases lt_or_gt_of_ne hmm with hlt | hgt
      · exact (magneticEigenvalue_strictMono hlt hm').ne
      · exact (magneticEigenvalue_strictMono hgt hm).ne'
    exact (mul_eq_zero.mp hdiff).resolve_left (ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))

/-- Real squared $L^2(\mu_h)$ norm integral of `Complex.magneticEigenfunction ν m n` for
`(m : ℝ) < ν - 1 / 2`. -/
theorem integral_norm_magneticEigenfunction_sq {ν : ℝ} {m : ℕ} (hm : (m : ℝ) < ν - 1 / 2)
    (n : ℕ) :
    ∫ z, ‖magneticEigenfunction ν m n z‖ ^ 2 ∂hyperbolicDiskMeasure =
      magneticEigenfunctionNormSq ν m n := by
  have hint : Integrable (fun z ↦ magneticEigenfunction ν m n z *
      conj (magneticEigenfunction ν m n z)) hyperbolicDiskMeasure :=
    (memLp_magneticEigenfunction hm n).integrable_mul
      (memLp_conj_hyperbolicDiskMeasure (memLp_magneticEigenfunction hm n))
  have hre : ∫ z, ‖magneticEigenfunction ν m n z‖ ^ 2 ∂hyperbolicDiskMeasure =
      (∫ z, magneticEigenfunction ν m n z *
        conj (magneticEigenfunction ν m n z) ∂hyperbolicDiskMeasure).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [mul_conj, ofReal_re, normSq_eq_norm_sq]
  rw [hre, integral_magneticEigenfunction_mul_conj hm n n]; simp

end SquareIntegrabilityAndOrthogonality

end Complex

end

end Papers.arxiv_1605_00281
