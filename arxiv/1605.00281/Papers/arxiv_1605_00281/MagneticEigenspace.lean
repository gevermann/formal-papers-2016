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

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import Papers.arxiv_1605_00281.MagneticEigenfunction

import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity

/-!
# Smooth Magnetic $L^2(\mu_h)$ Eigenspaces, Spectral Threshold, and `HilbertBasis`

Formalizes the smooth $L^2(\mu_h)$ eigenspaces, spectral threshold, weighted Bergman unitary
equivalence, and complete orthonormal `HilbertBasis` of Section 2 of El Hamyani, Ghanmi, and
Intissar, *Generalized Zernike polynomials: Integral representation and Cauchy transform*
(`main.tex`, `arXiv:1605.00281v1`):

1. **Smooth $L^2(\mu_h)$ eigenspaces and ladder operators**:
   `Complex.magneticEigenspaceLp`, `Complex.magneticEigenspaceLp_zero_eq_bot_of_le`,
   `Complex.magneticLoweringEigenspaceLinearMap`, `Complex.magneticRaisingEigenspaceLinearMap`,
   `Complex.magneticEigenspaceLp_eq_bot_of_le_half`, `Complex.magneticEigenspaceLp_ne_bot_of_lt`,
   `Complex.magneticEigenspaceLp_eq_bot_or_exists_lt`, `Complex.setOf_magneticEigenvalue_ne_bot_eq`,
   and `Complex.exists_nontrivial_magneticEigenspaceLp_iff`.
2. **Weighted Bergman unitary equivalence and completeness**:
   `Complex.magneticRaisingEigenspaceEquiv`,
   `Complex.diskWeightedBergmanZeroEquivMagneticEigenspace`,
   `Complex.diskWeightedBergmanEquivMagneticEigenspace`,
   `Complex.completeSpace_magneticEigenspaceLp`,
   `Complex.isClosed_magneticEigenspaceLp`, and `Complex.instCompleteSpaceMagneticEigenspaceLp`.
3. **Complete orthonormal `HilbertBasis` and Parseval's identity**:
   `Complex.magneticEigenfunctionLp`, `Complex.orthonormalMagneticEigenfunctionLp`,
   `Complex.orthonormal_orthonormalMagneticEigenfunctionLp`,
   `Complex.dense_span_orthonormalMagneticEigenfunctionLp`,
   `Complex.orthogonal_span_range_orthonormalMagneticEigenfunctionLp_eq_bot`,
   `Complex.magneticEigenspaceHilbertBasis`,
   `Complex.hasSum_norm_inner_magneticEigenspaceHilbertBasis_sq`, and
   `Complex.magneticSectionTwo_nonvacuity_witness`.

## Main declarations

* `Complex.magneticEigenspaceLp`, `Complex.mem_magneticEigenspaceLp_iff`,
  `Complex.magneticEigenspaceLp_congr_eigenvalue`, `Complex.eigenspaceRep`,
  `Complex.magneticEigenspaceLp_zero_eq_bot_of_le`, `Complex.magneticLoweringEigenspaceLinearMap`,
  `Complex.magneticRaisingEigenspaceLinearMap`, `Complex.magneticEigenspaceLp_eq_bot_of_le_half`,
  `Complex.magneticEigenfunctionLp`, `Complex.orthonormalMagneticEigenfunctionLp`,
  `Complex.orthonormal_orthonormalMagneticEigenfunctionLp`,
  `Complex.magneticEigenspaceLp_ne_bot_of_lt`, `Complex.magneticEigenspaceLp_eq_bot_or_exists_lt`,
  `Complex.setOf_magneticEigenvalue_ne_bot_eq`,
  `Complex.exists_nontrivial_magneticEigenspaceLp_iff`, `Complex.magneticRaisingEigenspaceEquiv`,
  `Complex.diskWeightedBergmanZeroEquivMagneticEigenspace`, `Complex.diskWeightedBergmanCongr`,
  `Complex.diskWeightedBergmanEquivMagneticEigenspace`,
  `Complex.completeSpace_magneticEigenspaceLp`,
  `Complex.isClosed_magneticEigenspaceLp`, `Complex.instCompleteSpaceMagneticEigenspaceLp`,
  `Complex.dense_span_orthonormalMagneticEigenfunctionLp`,
  `Complex.orthogonal_span_range_orthonormalMagneticEigenfunctionLp_eq_bot`,
  `Complex.magneticEigenspaceHilbertBasis`, `Complex.coe_magneticEigenspaceHilbertBasis`,
  `Complex.hasSum_norm_inner_magneticEigenspaceHilbertBasis_sq`,
  `Complex.magneticSectionTwo_nonvacuity_witness`.

## Source correspondence

* `main.tex` (`arXiv:1605.00281v1`), Section 2 (Eq. (3), `lines 130–171`).
-/

@[expose] public section

namespace Papers.arxiv_1605_00281

noncomputable section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace Nat Real

namespace Complex

open _root_.Complex

section Helpers

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma eqOn_ball_of_ae_hyperbolicDiskMeasure {f₁ f₂ : ℂ → ℂ}
    (hf₁ : ContinuousOn f₁ (ball (0 : ℂ) 1)) (hf₂ : ContinuousOn f₂ (ball (0 : ℂ) 1))
    (hae : f₁ =ᵐ[hyperbolicDiskMeasure] f₂) : EqOn f₁ f₂ (ball (0 : ℂ) 1) :=
  Measure.eqOn_open_of_ae_eq (ae_hyperbolicDiskMeasure_iff.mp hae) isOpen_ball hf₁ hf₂

private lemma integral_norm_sq_eq_re_mul_conj {f : ℂ → ℂ} (hf : MemLp f 2 hyperbolicDiskMeasure) :
    ∫ z, ‖f z‖ ^ 2 ∂hyperbolicDiskMeasure =
      (∫ z, f z * conj (f z) ∂hyperbolicDiskMeasure).re := by
  have hint : Integrable (fun z ↦ f z * conj (f z)) hyperbolicDiskMeasure :=
    hf.integrable_mul (memLp_conj_hyperbolicDiskMeasure hf)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [mul_conj, ofReal_re, normSq_eq_norm_sq]

private lemma norm_toLp_sq_eq_integral {f : ℂ → ℂ} (hf : MemLp f 2 hyperbolicDiskMeasure) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂hyperbolicDiskMeasure := by
  have h1 : ‖hf.toLp f‖ ^ 2 = (⟪hf.toLp f, hf.toLp f⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1, MeasureTheory.L2.inner_def, integral_norm_sq_eq_re_mul_conj hf]; congr 1
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hz ↦ by
    dsimp only; rw [hz, RCLike.inner_apply, mul_comm])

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

/-! ### Smooth $L^2(\mu_h)$ Eigenspaces, Spectral Threshold, and `HilbertBasis` -/

section EigenspaceHilbertBasis

/-- The smooth $L^2(\mu_h)$-eigenspace $A_m^{2, \nu}(\mathbb{D})$ of `Complex.magneticLaplacian ν`
for eigenvalue `Complex.magneticEigenvalue ν m`, realized as a `ℂ`-submodule of
`MeasureTheory.Lp ℂ 2 hyperbolicDiskMeasure`. -/
def magneticEigenspaceLp (ν : ℝ) (m : ℕ) :
    Submodule ℂ (MeasureTheory.Lp ℂ 2 hyperbolicDiskMeasure) where
  carrier := {u | ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (ball (0 : ℂ) 1) ∧
    (u : ℂ → ℂ) =ᵐ[hyperbolicDiskMeasure] f ∧
    ∀ z ∈ ball (0 : ℂ) 1, magneticLaplacian ν f z = (magneticEigenvalue ν m : ℂ) * f z}
  zero_mem' := ⟨0, contDiffOn_const, Lp.coeFn_zero _ _ _, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro u₁ u₂ ⟨f₁, hf₁, hae₁, he₁⟩ ⟨f₂, hf₂, hae₂, he₂⟩
    exact ⟨fun z ↦ f₁ z + f₂ z, hf₁.add hf₂, (Lp.coeFn_add u₁ u₂).trans (hae₁.add hae₂),
      fun z hz ↦ by rw [magneticLaplacian_add ν (hf₁.of_le (by simp)) (hf₂.of_le (by simp)) hz,
        he₁ z hz, he₂ z hz, mul_add]⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hae, he⟩
    exact ⟨fun z ↦ c * f z, contDiffOn_const.mul hf,
      (Lp.coeFn_smul c u).trans (hae.mono fun _ hz ↦ by dsimp [Pi.smul_apply]; rw [hz]),
      fun z hz ↦ by dsimp only; rw [magneticLaplacian_const_mul, he z hz]; ring⟩

/-- Membership characterization for `Complex.magneticEigenspaceLp ν m`. -/
theorem mem_magneticEigenspaceLp_iff (ν : ℝ) (m : ℕ)
    (u : MeasureTheory.Lp ℂ 2 hyperbolicDiskMeasure) :
    u ∈ magneticEigenspaceLp ν m ↔ ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (ball (0 : ℂ) 1) ∧
      (u : ℂ → ℂ) =ᵐ[hyperbolicDiskMeasure] f ∧
      ∀ z ∈ ball (0 : ℂ) 1, magneticLaplacian ν f z = (magneticEigenvalue ν m : ℂ) * f z :=
  Iff.rfl

/-- `Complex.magneticEigenspaceLp ν m` depends on `m` only through `magneticEigenvalue ν m`. -/
theorem magneticEigenspaceLp_congr_eigenvalue {ν : ℝ} {m₁ m₂ : ℕ}
    (h : magneticEigenvalue ν m₁ = magneticEigenvalue ν m₂) :
    magneticEigenspaceLp ν m₁ = magneticEigenspaceLp ν m₂ := by
  ext u; simp only [mem_magneticEigenspaceLp_iff, h]

/-- Choice of smooth `C^∞` representative on `ball (0 : ℂ) 1` for `u : magneticEigenspaceLp ν m`. -/
noncomputable def eigenspaceRep {ν : ℝ} {m : ℕ} (u : magneticEigenspaceLp ν m) : ℂ → ℂ :=
  u.2.choose

/-- Smoothness (`ContDiffOn ℝ ∞`) of `eigenspaceRep u` on `ball (0 : ℂ) 1`. -/
lemma contDiffOn_eigenspaceRep {ν : ℝ} {m : ℕ} (u : magneticEigenspaceLp ν m) :
    ContDiffOn ℝ ∞ (eigenspaceRep u) (ball (0 : ℂ) 1) := u.2.choose_spec.1

/-- `hyperbolicDiskMeasure`-a.e. equality `(u.1 : ℂ → ℂ) =ᵐ eigenspaceRep u`. -/
lemma ae_eq_eigenspaceRep {ν : ℝ} {m : ℕ} (u : magneticEigenspaceLp ν m) :
    (u.1 : ℂ → ℂ) =ᵐ[hyperbolicDiskMeasure] eigenspaceRep u := u.2.choose_spec.2.1

/-- Pointwise eigenvalue equation for `eigenspaceRep u` on `ball (0 : ℂ) 1`. -/
lemma magneticLaplacian_eigenspaceRep {ν : ℝ} {m : ℕ} (u : magneticEigenspaceLp ν m) :
    ∀ z ∈ ball (0 : ℂ) 1,
      magneticLaplacian ν (eigenspaceRep u) z = (magneticEigenvalue ν m : ℂ) * eigenspaceRep u z :=
  u.2.choose_spec.2.2

/-- `MemLp` membership of `eigenspaceRep u` in `L²(hyperbolicDiskMeasure)`. -/
lemma memLp_eigenspaceRep {ν : ℝ} {m : ℕ} (u : magneticEigenspaceLp ν m) :
    MemLp (eigenspaceRep u) 2 hyperbolicDiskMeasure :=
  (Lp.memLp u.1).ae_eq (ae_eq_eigenspaceRep u)

/-- Continuous representatives agreeing `hyperbolicDiskMeasure`-a.e. with `u.1` agree with
`eigenspaceRep u` everywhere on `ball (0 : ℂ) 1`. -/
lemma eqOn_eigenspaceRep_of_ae {ν : ℝ} {m : ℕ} (u : magneticEigenspaceLp ν m) {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball (0 : ℂ) 1))
    (hae : (u.1 : ℂ → ℂ) =ᵐ[hyperbolicDiskMeasure] f) :
    EqOn (eigenspaceRep u) f (ball (0 : ℂ) 1) :=
  eqOn_ball_of_ae_hyperbolicDiskMeasure (contDiffOn_eigenspaceRep u).continuousOn hf
    ((ae_eq_eigenspaceRep u).symm.trans hae)

private lemma magneticLoweringOp_eigenspaceRep_zero (ν : ℝ) (u : magneticEigenspaceLp ν 0) :
    ∀ z ∈ ball (0 : ℂ) 1, magneticLoweringOp (ν - 1) (eigenspaceRep u) z = 0 := by
  set f := eigenspaceRep u
  have hf := contDiffOn_eigenspaceRep u
  have hf2 := memLp_eigenspaceRep u
  have hLf2 : MemLp (magneticLaplacian ν f) 2 hyperbolicDiskMeasure :=
    (hf2.const_smul (ν : ℂ)).ae_eq (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ by
      have h := magneticLaplacian_eigenspaceRep u z hz
      rw [magneticEigenvalue_zero] at h; exact h.symm)
  have hlow2 := memLp_magneticLoweringOp_of_memLp_magneticLaplacian ν (hf.of_le (by simp)) hf2 hLf2
  have hrl_zero : ∀ z ∈ ball (0 : ℂ) 1,
      magneticRaisingOp (ν - 1) (magneticLoweringOp (ν - 1) f) z = 0 := fun z hz ↦ by
    have hd := magneticLaplacian_eq_raising_lowering ν (hf.of_le (by simp)) hz
    have he := magneticLaplacian_eigenspaceRep u z hz
    rw [magneticEigenvalue_zero] at he; linear_combination he - hd
  have hrl2 : MemLp (magneticRaisingOp (ν - 1) (magneticLoweringOp (ν - 1) f)) 2
      hyperbolicDiskMeasure :=
    MemLp.zero.ae_eq (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ (hrl_zero z hz).symm)
  have hadj := integral_magneticRaisingOp_mul_conj_eq_of_memLp (ν - 1)
    (contDiffOn_magneticLoweringOp (ν - 1) hf (m := 1) (by simp))
    (hf.of_le (by simp)) hlow2 hf2 hrl2 hlow2
  have hint0 : ∫ z, magneticRaisingOp (ν - 1) (magneticLoweringOp (ν - 1) f) z * conj (f z)
      ∂hyperbolicDiskMeasure = 0 := by
    rw [← integral_zero (α := ℂ) (G := ℂ) (μ := hyperbolicDiskMeasure)]
    exact integral_congr_ae (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ by
      dsimp only; rw [hrl_zero z hz, zero_mul])
  rw [hint0] at hadj
  have hsq0 : ∫ z, ‖magneticLoweringOp (ν - 1) f z‖ ^ 2 ∂hyperbolicDiskMeasure = 0 := by
    rw [integral_norm_sq_eq_re_mul_conj hlow2, ← hadj, zero_re]
  have hae0 := (integral_eq_zero_iff_of_nonneg (Pi.le_def.mpr fun _ ↦ sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hlow2.aestronglyMeasurable).mp hlow2)).mp hsq0
  exact eqOn_ball_of_ae_hyperbolicDiskMeasure
    (contDiffOn_magneticLoweringOp (ν - 1) hf (m := 0) (by simp)).continuousOn continuousOn_const
    (hae0.mono fun _ hz ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

/-- Holomorphicity of `w ↦ (1 - ‖w‖ ^ 2) ^ (-ν) * eigenspaceRep u w` on `ball (0 : ℂ) 1` for
`u : magneticEigenspaceLp ν 0`. -/
lemma differentiableOn_rpow_neg_mul_eigenspaceRep_zero (ν : ℝ) (u : magneticEigenspaceLp ν 0) :
    DifferentiableOn ℂ (fun w ↦ (((1 - ‖w‖ ^ 2) ^ (-ν) : ℝ) : ℂ) * eigenspaceRep u w)
      (ball (0 : ℂ) 1) := by
  intro z hz; set f := eigenspaceRep u
  have hr_d := (contDiffAt_one_sub_norm_sq_rpow (-ν) hz).differentiableAt (by simp)
  have hf_d := ((contDiffOn_eigenspaceRep u).contDiffAt
    (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  refine ((differentiableAt_iff_planarWirtingerDerivBar_eq_zero
    (hr_d.fun_mul hf_d)).mpr ?_).differentiableWithinAt
  have hlow := magneticLoweringOp_eigenspaceRep_zero ν u z hz
  rw [magneticLoweringOp_apply, sub_add_cancel] at hlow
  have hdf : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDerivBar f z = -(ν : ℂ) * z * f z := by
    linear_combination hlow
  have hrp : (((1 - ‖z‖ ^ 2) ^ (-ν) : ℝ) : ℂ) =
      (((1 - ‖z‖ ^ 2) ^ (-ν - 1) : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.rpow_add_one (one_sub_norm_sq_pos hz).ne', sub_add_cancel]
  rw [planarWirtingerDerivBar_fun_mul hr_d hf_d,
    planarWirtingerDerivBar_one_sub_norm_sq_rpow (-ν) hz, hrp]
  have h1 : (((1 - ‖z‖ ^ 2) ^ (-ν - 1) : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
      planarWirtingerDerivBar f z =
      (((1 - ‖z‖ ^ 2) ^ (-ν - 1) : ℝ) : ℂ) * (-(ν : ℂ) * z * f z) := by rw [mul_assoc, hdf]
  have h2 : (-((-ν : ℝ) : ℂ) * z * (((1 - ‖z‖ ^ 2) ^ (-ν - 1) : ℝ) : ℂ)) * f z =
      (ν : ℂ) * (((1 - ‖z‖ ^ 2) ^ (-ν - 1) : ℝ) : ℂ) * z * f z := by push_cast; ring
  rw [h1, h2]; ring

/-- For `ν ≤ 1 / 2`, the lowest smooth $L^2(\mu_h)$-eigenspace `magneticEigenspaceLp ν 0` is `⊥`. -/
theorem magneticEigenspaceLp_zero_eq_bot_of_le {ν : ℝ} (hν : ν ≤ 1 / 2) :
    magneticEigenspaceLp ν 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu
  let u₀ : magneticEigenspaceLp ν 0 := ⟨u, hu⟩
  set f := eigenspaceRep u₀
  let h : ℂ → ℂ := fun w ↦ (((1 - ‖w‖ ^ 2) ^ (-ν) : ℝ) : ℂ) * f w
  have hh_holo : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    differentiableOn_rpow_neg_mul_eigenspaceRep_zero ν u₀
  have hf_zero : ∀ z ∈ ball (0 : ℂ) 1, f z = 0 := by
    intro z₀ hz₀; by_contra hfz₀
    have hhz₀ : h z₀ ≠ 0 := mul_ne_zero
      (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (one_sub_norm_sq_pos hz₀) (-ν)).ne') hfz₀
    set R₁ : ℝ := (1 + ‖z₀‖) / 2
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; linarith [norm_nonneg z₀]
    have hR₁_lt : R₁ < 1 := by dsimp only [R₁]; linarith
    set c : ℝ := Real.circleAverage (fun z ↦ ‖h z‖ ^ (2 : ℝ)) 0 R₁
    have hh_cont_R₁ : ContinuousOn (fun z ↦ ‖h z‖ ^ (2 : ℝ)) (closedBall (0 : ℂ) R₁) :=
      (hh_holo.continuousOn.mono (closedBall_subset_ball hR₁_lt)).norm.rpow_const
        fun _ _ ↦ Or.inr zero_le_two
    have hh_int_R₁ : IntegrableOn (fun z ↦ ‖h z‖ ^ (2 : ℝ)) (ball (0 : ℂ) R₁) volume :=
      (hh_cont_R₁.integrableOn_compact (isCompact_closedBall 0 R₁)).mono_set ball_subset_closedBall
    have hc_pos : 0 < c := by
      by_contra hc_not; have hc_le : c ≤ 0 := le_of_not_gt hc_not
      have havg0 : ∀ r ∈ Ioo (0 : ℝ) R₁,
          Real.circleAverage (fun z ↦ ‖h z‖ ^ (2 : ℝ)) 0 r = 0 := fun r ⟨hr0, hrR⟩ ↦
        le_antisymm ((DiskBergmanSpace.circleAverage_norm_rpow_mono (p := 2) hh_holo hr0.le
          hrR.le hR₁_lt).trans hc_le)
          (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      have hint0 : ∫ z in ball (0 : ℂ) R₁, ‖h z‖ ^ (2 : ℝ) = 0 := by
        rw [setIntegral_ball_eq_integral_circleAverage hh_int_R₁]
        exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by rw [havg0 r hr, smul_zero]
      have hae0 := (integral_eq_zero_iff_of_nonneg
        (Pi.le_def.mpr fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hh_int_R₁).mp hint0
      have heq0 : ‖h z₀‖ ^ (2 : ℝ) = 0 := Measure.eqOn_open_of_ae_eq hae0 isOpen_ball
        (hh_cont_R₁.mono ball_subset_closedBall) continuousOn_const
        (by rw [mem_ball_zero_iff]; dsimp [R₁]; linarith : z₀ ∈ ball (0 : ℂ) R₁)
      simp only [Real.rpow_two, sq_eq_zero_iff, norm_eq_zero] at heq0; exact hhz₀ heq0
    have hrad := (integrableOn_radial_circleAverage ((memLp_two_hyperbolicDiskMeasure_iff
      (contDiffOn_eigenspaceRep u₀).continuousOn).mp (memLp_eigenspaceRep u₀))).mono_set
      (Ioo_subset_Ioo_left hR₁_pos.le)
    refine not_integrableOn_two_mul_r_mul_inv_one_sub_sq hR₁_pos.le hR₁_lt ?_
    refine Integrable.mono' (hrad.const_mul c⁻¹)
      (((continuous_const.mul continuous_id).measurable.mul
        ((continuous_const.sub (continuous_pow 2)).measurable.inv)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r ⟨hr_lo, hr_hi⟩ ↦ ?_)
    have hr_pos : 0 < r := hR₁_pos.trans hr_lo
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
    have havg_eq : Real.circleAverage (fun z ↦ (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) * ‖f z‖ ^ 2) 0 r =
        (1 - r ^ 2) ^ (2 * ν - 2) * Real.circleAverage (fun z ↦ ‖h z‖ ^ (2 : ℝ)) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_smul]
      refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
      have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr_pos] using hw
      have hw_pos : 0 < 1 - ‖w‖ ^ 2 := by rw [hwn]; exact h1r_pos
      dsimp only [h, Pi.smul_apply]
      rw [smul_eq_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw_pos.le _),
        Real.rpow_two, mul_pow, ← Real.rpow_natCast ((1 - ‖w‖ ^ 2) ^ (-ν)) 2,
        ← Real.rpow_mul hw_pos.le, hwn, ← mul_assoc, ← Real.rpow_add h1r_pos]
      congr 2; push_cast; ring
    have hc_le := DiskBergmanSpace.circleAverage_norm_rpow_mono (p := 2) hh_holo hR₁_pos.le
      hr_lo.le hr_hi
    have hrpow_le : (1 - r ^ 2)⁻¹ ≤ (1 - r ^ 2) ^ (2 * ν - 2) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge h1r_pos (by nlinarith) (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr h1r_pos.le)), havg_eq,
      show 2 * r * (1 - r ^ 2)⁻¹ = c⁻¹ * (2 * r * ((1 - r ^ 2)⁻¹ * c)) by field_simp [hc_pos.ne']]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul hrpow_le hc_le hc_pos.le (Real.rpow_nonneg h1r_pos.le _)) (by positivity))
      (inv_pos.mpr hc_pos).le
  exact Lp.eq_zero_iff_ae_eq_zero.mpr ((ae_eq_eigenspaceRep u₀).trans
    (ae_mem_ball_hyperbolicDiskMeasure.mono hf_zero))

/-- `L²(hyperbolicDiskMeasure)` membership of `magneticLoweringOp (ν - 1) (eigenspaceRep v)`. -/
lemma memLp_lowering_eigenspaceRep (ν : ℝ) (m : ℕ) (v : magneticEigenspaceLp ν (m + 1)) :
    MemLp (magneticLoweringOp (ν - 1) (eigenspaceRep v)) 2 hyperbolicDiskMeasure :=
  memLp_magneticLoweringOp_of_memLp_magneticLaplacian ν
    ((contDiffOn_eigenspaceRep v).of_le (by simp)) (memLp_eigenspaceRep v)
    (((memLp_eigenspaceRep v).const_smul (magneticEigenvalue ν (m + 1) : ℂ)).ae_eq
      (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦
        (magneticLaplacian_eigenspaceRep v z hz).symm))

/-- `L²(hyperbolicDiskMeasure)` membership of `magneticRaisingOp (ν - 1) (eigenspaceRep u)`. -/
lemma memLp_raising_eigenspaceRep (ν : ℝ) (m : ℕ) (u : magneticEigenspaceLp (ν - 1) m) :
    MemLp (magneticRaisingOp (ν - 1) (eigenspaceRep u)) 2 hyperbolicDiskMeasure :=
  memLp_magneticRaisingOp_of_memLp_magneticLaplacian (ν - 1)
    ((contDiffOn_eigenspaceRep u).of_le (by simp)) (memLp_eigenspaceRep u)
    (((memLp_eigenspaceRep u).const_smul (magneticEigenvalue (ν - 1) m : ℂ)).ae_eq
      (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦
        (magneticLaplacian_eigenspaceRep u z hz).symm))

/-- Eigenspace membership of `magneticLoweringOp (ν - 1) (eigenspaceRep v)`. -/
lemma magneticLoweringEigenspaceLinearMap_mem {ν : ℝ} {m : ℕ}
    (v : magneticEigenspaceLp ν (m + 1)) :
    (memLp_lowering_eigenspaceRep ν m v).toLp (magneticLoweringOp (ν - 1) (eigenspaceRep v)) ∈
      magneticEigenspaceLp (ν - 1) m :=
  ⟨magneticLoweringOp (ν - 1) (eigenspaceRep v),
    contDiffOn_magneticLoweringOp (ν - 1) (contDiffOn_eigenspaceRep v) (by simp),
    (memLp_lowering_eigenspaceRep ν m v).coeFn_toLp, fun z hz ↦ by
      rw [magneticLaplacian_magneticLoweringOp ν ((contDiffOn_eigenspaceRep v).of_le (by simp)) hz]
      have hev : (fun w ↦ magneticLaplacian ν (eigenspaceRep v) w - ((2 * ν - 1 : ℝ) : ℂ) *
            eigenspaceRep v w) =ᶠ[𝓝 z]
          fun w ↦ (magneticEigenvalue (ν - 1) m : ℂ) * eigenspaceRep v w := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        rw [magneticLaplacian_eigenspaceRep v w hw, magneticEigenvalue_succ]; push_cast; ring
      rw [magneticLoweringOp_congr_nhds hev, magneticLoweringOp_const_mul]⟩

/-- Eigenspace membership of `magneticRaisingOp (ν - 1) (eigenspaceRep u)`. -/
lemma magneticRaisingEigenspaceLinearMap_mem {ν : ℝ} {m : ℕ}
    (u : magneticEigenspaceLp (ν - 1) m) :
    (memLp_raising_eigenspaceRep ν m u).toLp (magneticRaisingOp (ν - 1) (eigenspaceRep u)) ∈
      magneticEigenspaceLp ν (m + 1) :=
  ⟨magneticRaisingOp (ν - 1) (eigenspaceRep u),
    contDiffOn_magneticRaisingOp (ν - 1) (contDiffOn_eigenspaceRep u) (by simp),
    (memLp_raising_eigenspaceRep ν m u).coeFn_toLp, fun z hz ↦ by
      rw [magneticLaplacian_magneticRaisingOp ν ((contDiffOn_eigenspaceRep u).of_le (by simp)) hz]
      have hev : (fun w ↦ magneticLaplacian (ν - 1) (eigenspaceRep u) w + ((2 * ν - 1 : ℝ) : ℂ) *
            eigenspaceRep u w) =ᶠ[𝓝 z]
          fun w ↦ (magneticEigenvalue ν (m + 1) : ℂ) * eigenspaceRep u w := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        rw [magneticLaplacian_eigenspaceRep u w hw, magneticEigenvalue_succ]; push_cast; ring
      rw [magneticRaisingOp_congr_nhds hev, magneticRaisingOp_const_mul]⟩

/-- The complex-linear lowering operator mapping `magneticEigenspaceLp ν (m + 1)` into
`magneticEigenspaceLp (ν - 1) m` via `magneticLoweringOp (ν - 1)` on smooth representatives. -/
noncomputable def magneticLoweringEigenspaceLinearMap (ν : ℝ) (m : ℕ) :
    magneticEigenspaceLp ν (m + 1) →ₗ[ℂ] magneticEigenspaceLp (ν - 1) m where
  toFun v := ⟨(memLp_lowering_eigenspaceRep ν m v).toLp
    (magneticLoweringOp (ν - 1) (eigenspaceRep v)), magneticLoweringEigenspaceLinearMap_mem v⟩
  map_add' v₁ v₂ := by
    apply Subtype.ext; apply Lp.ext
    have heq := eqOn_eigenspaceRep_of_ae (v₁ + v₂)
      ((contDiffOn_eigenspaceRep v₁).add (contDiffOn_eigenspaceRep v₂)).continuousOn
      ((Lp.coeFn_add v₁.1 v₂.1).trans ((ae_eq_eigenspaceRep v₁).add (ae_eq_eigenspaceRep v₂)))
    filter_upwards [(memLp_lowering_eigenspaceRep ν m (v₁ + v₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_lowering_eigenspaceRep ν m v₁).toLp _)
        ((memLp_lowering_eigenspaceRep ν m v₂).toLp _),
      (memLp_lowering_eigenspaceRep ν m v₁).coeFn_toLp,
      (memLp_lowering_eigenspaceRep ν m v₂).coeFn_toLp,
      ae_mem_ball_hyperbolicDiskMeasure] with z h12 hadd h1 h2 hz
    rw [Submodule.coe_add, hadd, Pi.add_apply, h12, h1, h2,
      magneticLoweringOp_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq)]
    exact magneticLoweringOp_add (ν - 1)
      (((contDiffOn_eigenspaceRep v₁).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      (((contDiffOn_eigenspaceRep v₂).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
  map_smul' c v := by
    apply Subtype.ext; apply Lp.ext
    have heq := eqOn_eigenspaceRep_of_ae (c • v)
      (contDiffOn_const.mul (contDiffOn_eigenspaceRep v)).continuousOn
      ((Lp.coeFn_smul c v.1).trans ((ae_eq_eigenspaceRep v).mono fun _ hz ↦ by
        dsimp [Pi.smul_apply]; rw [hz]))
    filter_upwards [(memLp_lowering_eigenspaceRep ν m (c • v)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_lowering_eigenspaceRep ν m v).toLp _),
      (memLp_lowering_eigenspaceRep ν m v).coeFn_toLp,
      ae_mem_ball_hyperbolicDiskMeasure] with z hcv hsmul hv hz
    rw [RingHom.id_apply, Submodule.coe_smul_of_tower, hsmul, Pi.smul_apply, smul_eq_mul,
      hcv, hv, magneticLoweringOp_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq),
      magneticLoweringOp_const_mul]

/-- The complex-linear raising operator mapping `magneticEigenspaceLp (ν - 1) m` into
`magneticEigenspaceLp ν (m + 1)` via `magneticRaisingOp (ν - 1)` on smooth representatives. -/
noncomputable def magneticRaisingEigenspaceLinearMap (ν : ℝ) (m : ℕ) :
    magneticEigenspaceLp (ν - 1) m →ₗ[ℂ] magneticEigenspaceLp ν (m + 1) where
  toFun u := ⟨(memLp_raising_eigenspaceRep ν m u).toLp
    (magneticRaisingOp (ν - 1) (eigenspaceRep u)), magneticRaisingEigenspaceLinearMap_mem u⟩
  map_add' u₁ u₂ := by
    apply Subtype.ext; apply Lp.ext
    have heq := eqOn_eigenspaceRep_of_ae (u₁ + u₂)
      ((contDiffOn_eigenspaceRep u₁).add (contDiffOn_eigenspaceRep u₂)).continuousOn
      ((Lp.coeFn_add u₁.1 u₂.1).trans ((ae_eq_eigenspaceRep u₁).add (ae_eq_eigenspaceRep u₂)))
    filter_upwards [(memLp_raising_eigenspaceRep ν m (u₁ + u₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_raising_eigenspaceRep ν m u₁).toLp _)
        ((memLp_raising_eigenspaceRep ν m u₂).toLp _),
      (memLp_raising_eigenspaceRep ν m u₁).coeFn_toLp,
      (memLp_raising_eigenspaceRep ν m u₂).coeFn_toLp,
      ae_mem_ball_hyperbolicDiskMeasure] with z h12 hadd h1 h2 hz
    rw [Submodule.coe_add, hadd, Pi.add_apply, h12, h1, h2,
      magneticRaisingOp_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq)]
    exact magneticRaisingOp_add (ν - 1)
      (((contDiffOn_eigenspaceRep u₁).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      (((contDiffOn_eigenspaceRep u₂).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
  map_smul' c u := by
    apply Subtype.ext; apply Lp.ext
    have heq := eqOn_eigenspaceRep_of_ae (c • u)
      (contDiffOn_const.mul (contDiffOn_eigenspaceRep u)).continuousOn
      ((Lp.coeFn_smul c u.1).trans ((ae_eq_eigenspaceRep u).mono fun _ hz ↦ by
        dsimp [Pi.smul_apply]; rw [hz]))
    filter_upwards [(memLp_raising_eigenspaceRep ν m (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_raising_eigenspaceRep ν m u).toLp _),
      (memLp_raising_eigenspaceRep ν m u).coeFn_toLp,
      ae_mem_ball_hyperbolicDiskMeasure] with z hcu hsmul hu hz
    rw [RingHom.id_apply, Submodule.coe_smul_of_tower, hsmul, Pi.smul_apply, smul_eq_mul,
      hcu, hu, magneticRaisingOp_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq),
      magneticRaisingOp_const_mul]

private lemma coeFn_lowering_ae (ν : ℝ) (m : ℕ) (v : magneticEigenspaceLp ν (m + 1)) :
    ((magneticLoweringEigenspaceLinearMap ν m v).1 : ℂ → ℂ) =ᵐ[hyperbolicDiskMeasure]
      magneticLoweringOp (ν - 1) (eigenspaceRep v) :=
  (memLp_lowering_eigenspaceRep ν m v).coeFn_toLp

private lemma coeFn_raising_ae (ν : ℝ) (m : ℕ) (u : magneticEigenspaceLp (ν - 1) m) :
    ((magneticRaisingEigenspaceLinearMap ν m u).1 : ℂ → ℂ) =ᵐ[hyperbolicDiskMeasure]
      magneticRaisingOp (ν - 1) (eigenspaceRep u) :=
  (memLp_raising_eigenspaceRep ν m u).coeFn_toLp

private lemma magneticLowering_comp_magneticRaising (ν : ℝ) (m : ℕ)
    (u : magneticEigenspaceLp (ν - 1) m) :
    magneticLoweringEigenspaceLinearMap ν m (magneticRaisingEigenspaceLinearMap ν m u) =
      ((((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) : ℝ) : ℂ) • u := by
  apply Subtype.ext; apply Lp.ext
  let ru := magneticRaisingEigenspaceLinearMap ν m u
  have heq := eqOn_eigenspaceRep_of_ae ru
    (contDiffOn_magneticRaisingOp (ν - 1) (contDiffOn_eigenspaceRep u) (m := 0)
      (by simp)).continuousOn
    (coeFn_raising_ae ν m u)
  filter_upwards [coeFn_lowering_ae ν m ru,
    Lp.coeFn_smul ((((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) : ℝ) : ℂ) u.1,
    ae_eq_eigenspaceRep u, ae_mem_ball_hyperbolicDiskMeasure] with z hlow hsmul hu hz
  rw [hlow, Submodule.coe_smul_of_tower, hsmul, Pi.smul_apply, hu, smul_eq_mul,
    magneticLoweringOp_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq)]
  have hd := magneticLaplacian_eq_lowering_raising (ν - 1)
    ((contDiffOn_eigenspaceRep u).of_le (by simp)) hz
  rw [magneticLaplacian_eigenspaceRep u z hz] at hd
  rw [← magneticEigenvalue_add_self, ofReal_add]; linear_combination -hd

private lemma magneticRaising_comp_magneticLowering (ν : ℝ) (m : ℕ)
    (v : magneticEigenspaceLp ν (m + 1)) :
    magneticRaisingEigenspaceLinearMap ν m (magneticLoweringEigenspaceLinearMap ν m v) =
      ((((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) : ℝ) : ℂ) • v := by
  apply Subtype.ext; apply Lp.ext
  let lv := magneticLoweringEigenspaceLinearMap ν m v
  have heq := eqOn_eigenspaceRep_of_ae lv
    (contDiffOn_magneticLoweringOp (ν - 1) (contDiffOn_eigenspaceRep v) (m := 0)
      (by simp)).continuousOn
    (coeFn_lowering_ae ν m v)
  filter_upwards [coeFn_raising_ae ν m lv,
    Lp.coeFn_smul ((((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) : ℝ) : ℂ) v.1,
    ae_eq_eigenspaceRep v, ae_mem_ball_hyperbolicDiskMeasure] with z hrais hsmul hv hz
  rw [hrais, Submodule.coe_smul_of_tower, hsmul, Pi.smul_apply, hv, smul_eq_mul,
    magneticRaisingOp_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq)]
  have hd := magneticLaplacian_eq_raising_lowering ν
    ((contDiffOn_eigenspaceRep v).of_le (by simp)) hz
  rw [magneticLaplacian_eigenspaceRep v z hz] at hd
  rw [← magneticEigenvalue_succ_sub_self, ofReal_sub]; linear_combination -hd

private lemma norm_magneticRaisingEigenspaceLinearMap_sq (ν : ℝ) (m : ℕ)
    (u : magneticEigenspaceLp (ν - 1) m) :
    ‖magneticRaisingEigenspaceLinearMap ν m u‖ ^ 2 =
      (((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2)) * ‖u‖ ^ 2 := by
  set f := eigenspaceRep u
  have hf := contDiffOn_eigenspaceRep u
  have hf2 := memLp_eigenspaceRep u
  have hrf2 := memLp_raising_eigenspaceRep ν m u
  have hlrf_eq : ∀ z ∈ ball (0 : ℂ) 1,
      magneticLoweringOp (ν - 1) (magneticRaisingOp (ν - 1) f) z =
        ((((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) : ℝ) : ℂ) * f z := fun z hz ↦ by
    have hd := magneticLaplacian_eq_lowering_raising (ν - 1) (hf.of_le (by simp)) hz
    rw [magneticLaplacian_eigenspaceRep u z hz] at hd
    rw [← magneticEigenvalue_add_self, ofReal_add]; linear_combination -hd
  have hlrf2 : MemLp (magneticLoweringOp (ν - 1) (magneticRaisingOp (ν - 1) f)) 2
      hyperbolicDiskMeasure :=
    (hf2.const_smul ((((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) : ℝ) : ℂ)).ae_eq
      (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ (hlrf_eq z hz).symm)
  have hadj := integral_magneticRaisingOp_mul_conj_eq_of_memLp (ν - 1)
    (hf.of_le (by simp)) (contDiffOn_magneticRaisingOp (ν - 1) hf (m := 1) (by simp))
    hf2 hrf2 hrf2 hlrf2
  have hu_eq : u.1 = hf2.toLp f := Lp.ext ((ae_eq_eigenspaceRep u).trans hf2.coeFn_toLp.symm)
  have hru_eq : (magneticRaisingEigenspaceLinearMap ν m u).1 =
      hrf2.toLp (magneticRaisingOp (ν - 1) f) :=
    Lp.ext ((coeFn_raising_ae ν m u).trans hrf2.coeFn_toLp.symm)
  change ‖(magneticRaisingEigenspaceLinearMap ν m u).1‖ ^ 2 = _ * ‖u.1‖ ^ 2
  rw [hru_eq, hu_eq, norm_toLp_sq_eq_integral hrf2, norm_toLp_sq_eq_integral hf2,
    integral_norm_sq_eq_re_mul_conj hrf2, integral_norm_sq_eq_re_mul_conj hf2, hadj]
  have hcongr : ∫ z, f z * conj (magneticLoweringOp (ν - 1) (magneticRaisingOp (ν - 1) f) z)
        ∂hyperbolicDiskMeasure =
      ((((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) : ℝ) : ℂ) *
        ∫ z, f z * conj (f z) ∂hyperbolicDiskMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ by
      dsimp only; rw [hlrf_eq z hz, map_mul, conj_ofReal]; ring)
  rw [hcongr, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

/-- **Spectral threshold vanishing**: if `ν ≤ 1 / 2`, then `magneticEigenspaceLp ν m = ⊥` for
every `m : ℕ`. -/
theorem magneticEigenspaceLp_eq_bot_of_le_half {ν : ℝ} (hν : ν ≤ 1 / 2) (m : ℕ) :
    magneticEigenspaceLp ν m = ⊥ := by
  induction m generalizing ν with
  | zero => exact magneticEigenspaceLp_zero_eq_bot_of_le hν
  | succ m ih =>
    rw [Submodule.eq_bot_iff]; intro v hv
    let v' : magneticEigenspaceLp ν (m + 1) := ⟨v, hv⟩
    have hlv : magneticLoweringEigenspaceLinearMap ν m v' = 0 := Subtype.ext
      ((Submodule.eq_bot_iff _).mp (ih (by linarith : ν - 1 ≤ 1 / 2)) _
        (magneticLoweringEigenspaceLinearMap ν m v').2)
    have hrl := magneticRaising_comp_magneticLowering ν m v'
    rw [hlv, map_zero] at hrl
    exact congrArg Subtype.val ((smul_eq_zero.mp hrl.symm).resolve_left
      (ofReal_ne_zero.mpr (mul_ne_zero (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]))))

/-- The `n`-th magnetic bound state embedded in `Complex.magneticEigenspaceLp ν m` for
`(m : ℝ) < ν - 1 / 2`. -/
noncomputable def magneticEigenfunctionLp {ν : ℝ} {m : ℕ} (hm : (m : ℝ) < ν - 1 / 2) (n : ℕ) :
    magneticEigenspaceLp ν m :=
  ⟨(memLp_magneticEigenfunction hm n).toLp (magneticEigenfunction ν m n),
    ⟨magneticEigenfunction ν m n, contDiffOn_magneticEigenfunction ν m n,
      (memLp_magneticEigenfunction hm n).coeFn_toLp,
      fun _ hz ↦ magneticLaplacian_magneticEigenfunction ν m n hz⟩⟩

/-- The normalized `(m, n)`-th magnetic bound state in `Complex.magneticEigenspaceLp ν m` for
`(m : ℝ) < ν - 1 / 2`. -/
noncomputable def orthonormalMagneticEigenfunctionLp {ν : ℝ} {m : ℕ} (hm : (m : ℝ) < ν - 1 / 2)
    (n : ℕ) : magneticEigenspaceLp ν m :=
  (((Real.sqrt (magneticEigenfunctionNormSq ν m n))⁻¹ : ℝ) : ℂ) • magneticEigenfunctionLp hm n

/-- Orthonormality of `Complex.orthonormalMagneticEigenfunctionLp hm` in
`Complex.magneticEigenspaceLp ν m`. -/
theorem orthonormal_orthonormalMagneticEigenfunctionLp {ν : ℝ} {m : ℕ}
    (hm : (m : ℝ) < ν - 1 / 2) : Orthonormal ℂ (orthonormalMagneticEigenfunctionLp hm) := by
  rw [orthonormal_iff_ite]; intro n n'
  change ⟪(orthonormalMagneticEigenfunctionLp hm n).1,
    (orthonormalMagneticEigenfunctionLp hm n').1⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  have h1 := Lp.coeFn_smul (((Real.sqrt (magneticEigenfunctionNormSq ν m n))⁻¹ : ℝ) : ℂ)
    ((memLp_magneticEigenfunction hm n).toLp (magneticEigenfunction ν m n))
  have h2 := Lp.coeFn_smul (((Real.sqrt (magneticEigenfunctionNormSq ν m n'))⁻¹ : ℝ) : ℂ)
    ((memLp_magneticEigenfunction hm n').toLp (magneticEigenfunction ν m n'))
  have hcongr : ∫ z, ⟪(orthonormalMagneticEigenfunctionLp hm n).1 z,
        (orthonormalMagneticEigenfunctionLp hm n').1 z⟫_ℂ ∂hyperbolicDiskMeasure =
      (((Real.sqrt (magneticEigenfunctionNormSq ν m n))⁻¹ *
          (Real.sqrt (magneticEigenfunctionNormSq ν m n'))⁻¹ : ℝ) : ℂ) *
        ∫ z, magneticEigenfunction ν m n' z * conj (magneticEigenfunction ν m n z)
          ∂hyperbolicDiskMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2, (memLp_magneticEigenfunction hm n).coeFn_toLp,
      (memLp_magneticEigenfunction hm n').coeFn_toLp] with z hz1 hz2 hp1 hp2
    have h1' : (orthonormalMagneticEigenfunctionLp hm n).1 z =
        (((Real.sqrt (magneticEigenfunctionNormSq ν m n))⁻¹ : ℝ) : ℂ) *
          magneticEigenfunction ν m n z := by
      have hsm : (orthonormalMagneticEigenfunctionLp hm n).1 z =
          ((((Real.sqrt (magneticEigenfunctionNormSq ν m n))⁻¹ : ℝ) : ℂ) •
            ((memLp_magneticEigenfunction hm n).toLp (magneticEigenfunction ν m n))) z := rfl
      rw [hsm, hz1, Pi.smul_apply, hp1, smul_eq_mul]
    have h2' : (orthonormalMagneticEigenfunctionLp hm n').1 z =
        (((Real.sqrt (magneticEigenfunctionNormSq ν m n'))⁻¹ : ℝ) : ℂ) *
          magneticEigenfunction ν m n' z := by
      have hsm : (orthonormalMagneticEigenfunctionLp hm n').1 z =
          ((((Real.sqrt (magneticEigenfunctionNormSq ν m n'))⁻¹ : ℝ) : ℂ) •
            ((memLp_magneticEigenfunction hm n').toLp (magneticEigenfunction ν m n'))) z := rfl
      rw [hsm, hz2, Pi.smul_apply, hp2, smul_eq_mul]
    rw [h1', h2', RCLike.inner_apply, map_mul, conj_ofReal, ofReal_mul]; ring
  rw [hcongr, integral_magneticEigenfunction_mul_conj hm n' n]
  by_cases hnn : n = n'
  · subst hnn; have hpos := magneticEigenfunctionNormSq_pos hm n
    simp only [↓reduceIte, ← ofReal_mul]; congr 1
    calc (Real.sqrt (magneticEigenfunctionNormSq ν m n))⁻¹ *
          (Real.sqrt (magneticEigenfunctionNormSq ν m n))⁻¹ *
          magneticEigenfunctionNormSq ν m n
        = (Real.sqrt (magneticEigenfunctionNormSq ν m n) *
            Real.sqrt (magneticEigenfunctionNormSq ν m n))⁻¹ *
            magneticEigenfunctionNormSq ν m n := by rw [mul_inv]
      _ = 1 := by rw [Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simp [hnn, Ne.symm hnn]

/-- Every discrete eigenspace `magneticEigenspaceLp ν m` with `(m : ℝ) < ν - 1 / 2` is
nontrivial (`≠ ⊥`). -/
theorem magneticEigenspaceLp_ne_bot_of_lt {ν : ℝ} {m : ℕ} (hm : (m : ℝ) < ν - 1 / 2) :
    magneticEigenspaceLp ν m ≠ ⊥ := by
  intro hbot
  have hnorm : ‖(orthonormalMagneticEigenfunctionLp hm 0).1‖ = 1 :=
    (orthonormal_orthonormalMagneticEigenfunctionLp hm).1 0
  rw [(Submodule.eq_bot_iff _).mp hbot _ (orthonormalMagneticEigenfunctionLp hm 0).2,
    norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- **Resonance dichotomy for `Complex.magneticEigenspaceLp`**: for every `ν : ℝ` and `m : ℕ`,
either `magneticEigenspaceLp ν m = ⊥` or there exists a genuine discrete level `m' < ν - 1 / 2`
with the same eigenvalue `magneticEigenvalue ν m = magneticEigenvalue ν m'`. -/
theorem magneticEigenspaceLp_eq_bot_or_exists_lt (ν : ℝ) (m : ℕ) :
    magneticEigenspaceLp ν m = ⊥ ∨
      ∃ m' : ℕ, (m' : ℝ) < ν - 1 / 2 ∧ magneticEigenvalue ν m = magneticEigenvalue ν m' := by
  induction m generalizing ν with
  | zero =>
    rcases le_or_gt ν (1 / 2) with hle | hgt
    · exact Or.inl (magneticEigenspaceLp_zero_eq_bot_of_le hle)
    · exact Or.inr ⟨0, by simp; linarith, rfl⟩
  | succ m ih =>
    by_cases hbot : magneticEigenspaceLp ν (m + 1) = ⊥
    · exact Or.inl hbot
    obtain ⟨u, hu_mem, hu_ne⟩ := (Submodule.ne_bot_iff _).mp hbot
    let v : magneticEigenspaceLp ν (m + 1) := ⟨u, hu_mem⟩
    have hv_ne : v ≠ 0 := fun h ↦ hu_ne (congrArg Subtype.val h)
    by_cases hc : ((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) = 0
    · have heig : magneticEigenvalue ν (m + 1) = magneticEigenvalue ν 0 := by
        have hsub := magneticEigenvalue_succ_sub_self ν m
        rw [hc] at hsub; rw [magneticEigenvalue_zero]; linarith
      have hν_gt : 1 / 2 < ν := by
        by_contra hnot
        exact hbot ((magneticEigenspaceLp_congr_eigenvalue heig).trans
          (magneticEigenspaceLp_zero_eq_bot_of_le (le_of_not_gt hnot)))
      exact Or.inr ⟨0, by simp; linarith, heig⟩
    · have hlv_ne : magneticLoweringEigenspaceLinearMap ν m v ≠ 0 := fun h0 ↦ by
        have hrl := magneticRaising_comp_magneticLowering ν m v
        rw [h0, map_zero] at hrl
        exact hv_ne ((smul_eq_zero.mp hrl.symm).resolve_left (ofReal_ne_zero.mpr hc))
      have hne_bot : magneticEigenspaceLp (ν - 1) m ≠ ⊥ :=
        (Submodule.ne_bot_iff _).mpr ⟨_, (magneticLoweringEigenspaceLinearMap ν m v).2,
          fun h0 ↦ hlv_ne (Subtype.ext h0)⟩
      rcases (ih (ν - 1)).resolve_left hne_bot with ⟨m₀, hm₀, heig₀⟩
      exact Or.inr ⟨m₀ + 1, by push_cast; linarith,
        by rw [magneticEigenvalue_succ, magneticEigenvalue_succ, heig₀]⟩

/-- **Exact discrete $L^2(\mu_h)$ spectrum set**: the set of eigenvalues `magneticEigenvalue ν m`
with nontrivial smooth $L^2(\mu_h)$-eigenspace coincides with
`{magneticEigenvalue ν m | (m : ℕ) < ν - 1 / 2}`. -/
theorem setOf_magneticEigenvalue_ne_bot_eq (ν : ℝ) :
    {μ : ℝ | ∃ m : ℕ, μ = magneticEigenvalue ν m ∧ magneticEigenspaceLp ν m ≠ ⊥} =
      {μ : ℝ | ∃ m : ℕ, (m : ℝ) < ν - 1 / 2 ∧ μ = magneticEigenvalue ν m} := by
  ext μ; constructor
  · rintro ⟨m, rfl, hne⟩
    rcases (magneticEigenspaceLp_eq_bot_or_exists_lt ν m).resolve_left hne with ⟨m', hm', heig⟩
    exact ⟨m', hm', heig⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, rfl, magneticEigenspaceLp_ne_bot_of_lt hm⟩

/-- **Discrete $L^2(\mu_h)$ spectrum threshold**: `magneticLaplacian ν` admits a nontrivial smooth
$L^2(\mu_h)$-eigenspace at some level `m : ℕ` if and only if `1 / 2 < ν`. -/
theorem exists_nontrivial_magneticEigenspaceLp_iff {ν : ℝ} :
    (∃ m : ℕ, magneticEigenspaceLp ν m ≠ ⊥) ↔ 1 / 2 < ν :=
  ⟨fun ⟨m, hm⟩ ↦ lt_of_not_ge fun hle ↦ hm (magneticEigenspaceLp_eq_bot_of_le_half hle m),
    fun hν ↦ ⟨0, magneticEigenspaceLp_ne_bot_of_lt (by simp; linarith)⟩⟩

/-- Unitary raising equivalence between `magneticEigenspaceLp (ν - 1) m` and
`magneticEigenspaceLp ν (m + 1)` when `((m + 1 : ℕ) : ℝ) < ν - 1 / 2`. -/
noncomputable def magneticRaisingEigenspaceEquiv {ν : ℝ} {m : ℕ}
    (hm : ((m + 1 : ℕ) : ℝ) < ν - 1 / 2) :
    magneticEigenspaceLp (ν - 1) m ≃ₗᵢ[ℂ] magneticEigenspaceLp ν (m + 1) := by
  have hc_pos : 0 < ((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) :=
    mul_pos (by positivity) (by push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m])
  set s : ℝ := Real.sqrt (((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc_pos
  have hs_cancel : (((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ)) *
      ((((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← ofReal_mul]; congr 1
    have hs_sq : s * s = ((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) := Real.mul_self_sqrt hc_pos.le
    rw [← hs_sq]; field_simp [hs_pos.ne']
  refine
    { toFun := fun u ↦ ((s⁻¹ : ℝ) : ℂ) • magneticRaisingEigenspaceLinearMap ν m u
      invFun := fun v ↦ ((s⁻¹ : ℝ) : ℂ) • magneticLoweringEigenspaceLinearMap ν m v
      map_add' := fun u₁ u₂ ↦ by rw [map_add, smul_add]
      map_smul' := fun c u ↦ by rw [map_smul, smul_comm]; rfl
      left_inv := fun u ↦ by
        dsimp only
        rw [map_smul, magneticLowering_comp_magneticRaising, smul_smul, smul_smul, hs_cancel,
          one_smul]
      right_inv := fun v ↦ by
        dsimp only
        rw [map_smul, magneticRaising_comp_magneticLowering, smul_smul, smul_smul, hs_cancel,
          one_smul]
      norm_map' := fun u ↦ by
        have hsq : ‖((s⁻¹ : ℝ) : ℂ) • magneticRaisingEigenspaceLinearMap ν m u‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_pos.mpr hs_pos).le, mul_pow,
            norm_magneticRaisingEigenspaceLinearMap_sq, inv_pow, Real.sq_sqrt hc_pos.le,
            inv_mul_cancel_left₀ hc_pos.ne']
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- `L²(hyperbolicDiskMeasure)` membership of `z ↦ (√π)⁻¹ * g z * (1 - ‖z‖ ^ 2) ^ ν` for
`g : DiskWeightedBergmanSpace 2 (2 * ν - 2)`. -/
lemma memLp_bergmanZeroToMagnetic {ν : ℝ} (hν : 1 / 2 < ν)
    (g : DiskWeightedBergmanSpace 2 (2 * ν - 2)) :
    MemLp (fun z ↦ (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
      (g z * (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ))) 2 hyperbolicDiskMeasure := by
  let _ : Fact (-1 < 2 * ν - 2) := ⟨by linarith⟩
  have hg_int := integrable_weightedDiskAreaMeasure_iff.mp g.integrable_norm_rpow
  have hsm : ContDiffOn ℝ ∞ (fun z ↦ (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
      (g z * (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ))) (ball (0 : ℂ) 1) :=
    contDiffOn_const.mul
      (((g.differentiableOn.contDiffOn isOpen_ball).restrict_scalars ℝ).mul
        (contDiffOn_one_sub_norm_sq_rpow ν))
  rw [memLp_two_hyperbolicDiskMeasure_iff hsm.continuousOn]
  refine (hg_int.const_mul Real.pi⁻¹).congr (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  have hpos := one_sub_norm_sq_pos hz; dsimp only [smul_eq_mul]
  rw [norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).le, norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow, mul_pow, inv_pow,
    Real.sq_sqrt Real.pi_pos.le, Real.rpow_two, ← Real.rpow_natCast ((1 - ‖z‖ ^ 2) ^ ν) 2,
    ← Real.rpow_mul hpos.le]
  have hrp : (1 - ‖z‖ ^ 2) ^ (2 * ν - 2) =
      (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) * (1 - ‖z‖ ^ 2) ^ (ν * (2 : ℕ)) := by
    rw [← Real.rpow_add hpos]; congr 1; push_cast; ring
  rw [hrp]; ring

/-- `L²(weightedDiskAreaMeasure (2 * ν - 2))` membership of the de-weighted holomorphic
representative `w ↦ √π * (1 - ‖w‖ ^ 2) ^ (-ν) * eigenspaceRep u w`. -/
lemma memLp_magneticZeroToBergman {ν : ℝ} (u : magneticEigenspaceLp ν 0) :
    MemLp (fun w ↦ (Real.sqrt Real.pi : ℂ) *
        ((((1 - ‖w‖ ^ 2) ^ (-ν) : ℝ) : ℂ) * eigenspaceRep u w))
      (ENNReal.ofReal 2) (weightedDiskAreaMeasure (2 * ν - 2)) := by
  rw [ENNReal.ofReal_ofNat]
  have hholo : DifferentiableOn ℂ (fun w ↦ (Real.sqrt Real.pi : ℂ) *
      ((((1 - ‖w‖ ^ 2) ^ (-ν) : ℝ) : ℂ) * eigenspaceRep u w)) (ball (0 : ℂ) 1) :=
    (differentiableOn_const _).mul (differentiableOn_rpow_neg_mul_eigenspaceRep_zero ν u)
  rw [memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hholo.continuousOn),
    integrable_weightedDiskAreaMeasure_iff]
  have hf_int := (memLp_two_hyperbolicDiskMeasure_iff
    (contDiffOn_eigenspaceRep u).continuousOn).mp (memLp_eigenspaceRep u)
  refine (hf_int.const_mul Real.pi).congr (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  have hpos := one_sub_norm_sq_pos hz; dsimp only [smul_eq_mul]
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow, mul_pow,
    Real.sq_sqrt Real.pi_pos.le, ← Real.rpow_natCast ((1 - ‖z‖ ^ 2) ^ (-ν)) 2,
    ← Real.rpow_mul hpos.le]
  have hrp : (1 - ‖z‖ ^ 2) ^ (2 * ν - 2) * (1 - ‖z‖ ^ 2) ^ (-ν * (2 : ℕ)) =
      (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) := by rw [← Real.rpow_add hpos]; congr 1; push_cast; ring
  linear_combination -(Real.pi * ‖eigenspaceRep u z‖ ^ 2) * hrp

/-- Membership in `Complex.magneticEigenspaceLp ν 0` for the Bergman-to-eigenspace embedding. -/
lemma bergmanZeroToMagnetic_mem {ν : ℝ} (hν : 1 / 2 < ν)
    (g : DiskWeightedBergmanSpace 2 (2 * ν - 2)) :
    (memLp_bergmanZeroToMagnetic hν g).toLp (fun z ↦ (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
      (g z * (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ))) ∈ magneticEigenspaceLp ν 0 :=
  ⟨fun z ↦ (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (g z * (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ)),
    contDiffOn_const.mul (((g.differentiableOn.contDiffOn isOpen_ball).restrict_scalars ℝ).mul
      (contDiffOn_one_sub_norm_sq_rpow ν)),
    (memLp_bergmanZeroToMagnetic hν g).coeFn_toLp, fun z hz ↦ by
      rw [magneticLaplacian_const_mul,
        magneticLaplacian_holomorphic_mul_rpow ν g.differentiableOn hz,
        magneticEigenvalue_zero]; ring⟩

/-- Base-level (`m = 0`) unitary equivalence between `DiskWeightedBergmanSpace 2 (2 * ν - 2)` and
`Complex.magneticEigenspaceLp ν 0` for `1 / 2 < ν`. -/
noncomputable def diskWeightedBergmanZeroEquivMagneticEigenspace {ν : ℝ} (hν : 1 / 2 < ν) :
    DiskWeightedBergmanSpace 2 (2 * ν - 2) ≃ₗᵢ[ℂ] magneticEigenspaceLp ν 0 := by
  let _ : Fact (-1 < 2 * ν - 2) := ⟨by linarith⟩
  let F : DiskWeightedBergmanSpace 2 (2 * ν - 2) → ℂ → ℂ := fun g z ↦
    (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (g z * (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ))
  have hF_sm : ∀ g, ContDiffOn ℝ ∞ (F g) (ball (0 : ℂ) 1) := fun g ↦
    contDiffOn_const.mul (((g.differentiableOn.contDiffOn isOpen_ball).restrict_scalars ℝ).mul
      (contDiffOn_one_sub_norm_sq_rpow ν))
  refine
    { toFun := fun g ↦ ⟨(memLp_bergmanZeroToMagnetic hν g).toLp (F g),
        bergmanZeroToMagnetic_mem hν g⟩
      invFun := fun u ↦ DiskWeightedBergmanSpace.mkOfDifferentiableOn 2 (2 * ν - 2)
        (fun w ↦ (Real.sqrt Real.pi : ℂ) *
          ((((1 - ‖w‖ ^ 2) ^ (-ν) : ℝ) : ℂ) * eigenspaceRep u w))
        ((differentiableOn_const _).mul (differentiableOn_rpow_neg_mul_eigenspaceRep_zero ν u))
        (memLp_magneticZeroToBergman u)
      map_add' := fun g₁ g₂ ↦ by
        apply Subtype.ext; apply Lp.ext
        filter_upwards [(memLp_bergmanZeroToMagnetic hν (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_bergmanZeroToMagnetic hν g₁).toLp (F g₁))
            ((memLp_bergmanZeroToMagnetic hν g₂).toLp (F g₂)),
          (memLp_bergmanZeroToMagnetic hν g₁).coeFn_toLp,
          (memLp_bergmanZeroToMagnetic hν g₂).coeFn_toLp] with z h12 hadd h1 h2
        rw [Submodule.coe_add, hadd, Pi.add_apply, h12, h1, h2,
          DiskWeightedBergmanSpace.add_apply]; ring
      map_smul' := fun c g ↦ by
        apply Subtype.ext; apply Lp.ext
        filter_upwards [(memLp_bergmanZeroToMagnetic hν (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_bergmanZeroToMagnetic hν g).toLp (F g)),
          (memLp_bergmanZeroToMagnetic hν g).coeFn_toLp] with z hcg hsmul hg
        rw [RingHom.id_apply, Submodule.coe_smul_of_tower, hsmul, Pi.smul_apply, smul_eq_mul,
          hcg, hg, DiskWeightedBergmanSpace.smul_apply]; ring
      left_inv := fun g ↦ by
        ext z hz
        let ug : magneticEigenspaceLp ν 0 := ⟨(memLp_bergmanZeroToMagnetic hν g).toLp (F g),
          bergmanZeroToMagnetic_mem hν g⟩
        rw [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
          eqOn_eigenspaceRep_of_ae ug (hF_sm g).continuousOn
            (memLp_bergmanZeroToMagnetic hν g).coeFn_toLp hz]
        dsimp only [F]
        have hrp : (((1 - ‖z‖ ^ 2) ^ (-ν) : ℝ) : ℂ) * (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ) = 1 := by
          rw [← ofReal_mul, ← Real.rpow_add (one_sub_norm_sq_pos hz), neg_add_cancel,
            Real.rpow_zero, ofReal_one]
        have hpi : (Real.sqrt Real.pi : ℂ) * (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', ofReal_one]
        linear_combination (g z * (((1 - ‖z‖ ^ 2) ^ (-ν) : ℝ) : ℂ) *
          (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ)) * hpi + (g z) * hrp
      right_inv := fun u ↦ by
        apply Subtype.ext; apply Lp.ext
        let gu := DiskWeightedBergmanSpace.mkOfDifferentiableOn 2 (2 * ν - 2)
          (fun w ↦ (Real.sqrt Real.pi : ℂ) *
            ((((1 - ‖w‖ ^ 2) ^ (-ν) : ℝ) : ℂ) * eigenspaceRep u w))
          ((differentiableOn_const _).mul (differentiableOn_rpow_neg_mul_eigenspaceRep_zero ν u))
          (memLp_magneticZeroToBergman u)
        filter_upwards [(memLp_bergmanZeroToMagnetic hν gu).coeFn_toLp,
          ae_eq_eigenspaceRep u, ae_mem_ball_hyperbolicDiskMeasure] with z hgu hu hz
        rw [hgu, hu]; dsimp only [F, gu]
        rw [DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz]
        have hrp : (((1 - ‖z‖ ^ 2) ^ (-ν) : ℝ) : ℂ) * (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ) = 1 := by
          rw [← ofReal_mul, ← Real.rpow_add (one_sub_norm_sq_pos hz), neg_add_cancel,
            Real.rpow_zero, ofReal_one]
        have hpi : (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) = 1 := by
          rw [← ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne', ofReal_one]
        linear_combination (eigenspaceRep u z * (((1 - ‖z‖ ^ 2) ^ (-ν) : ℝ) : ℂ) *
          (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ)) * hpi + (eigenspaceRep u z) * hrp
      norm_map' := fun g ↦ by
        have hsq : ‖(memLp_bergmanZeroToMagnetic hν g).toLp (F g)‖ ^ 2 = ‖g‖ ^ 2 := by
          rw [norm_toLp_sq_eq_integral, integral_hyperbolicDiskMeasure_eq,
            ← Real.rpow_two ‖g‖, DiskWeightedBergmanSpace.norm_rpow_eq_setIntegral_ball,
            ← integral_const_mul]
          refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
          have hpos := one_sub_norm_sq_pos hz; dsimp only [F]
          rw [smul_eq_mul, norm_mul, norm_mul, norm_real,
            Real.norm_of_nonneg (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).le, norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow, mul_pow, inv_pow,
            Real.sq_sqrt Real.pi_pos.le, Real.rpow_two,
            ← Real.rpow_natCast ((1 - ‖z‖ ^ 2) ^ ν) 2, ← Real.rpow_mul hpos.le]
          have hrp : (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) * (1 - ‖z‖ ^ 2) ^ (ν * (2 : ℕ)) =
              (1 - ‖z‖ ^ 2) ^ (2 * ν - 2) := by
            rw [← Real.rpow_add hpos]; congr 1; push_cast; ring
          linear_combination (Real.pi⁻¹ * ‖g z‖ ^ 2) * hrp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma diskWeightedBergmanZeroEquiv_apply_of_mem {ν : ℝ} (hν : 1 / 2 < ν)
    (g : DiskWeightedBergmanSpace 2 (2 * ν - 2)) :
    ∀ᵐ z ∂hyperbolicDiskMeasure,
      ((diskWeightedBergmanZeroEquivMagneticEigenspace hν g).1 : ℂ → ℂ) z =
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) * (g z * (((1 - ‖z‖ ^ 2) ^ ν : ℝ) : ℂ)) :=
  (memLp_bergmanZeroToMagnetic hν g).coeFn_toLp

/-- Weight-equality congruence equivalence on `Complex.DiskWeightedBergmanSpace 2`. -/
noncomputable def diskWeightedBergmanCongr {α₁ α₂ : ℝ} (h : α₁ = α₂) :
    DiskWeightedBergmanSpace 2 α₁ ≃ₗᵢ[ℂ] DiskWeightedBergmanSpace 2 α₂ where
  toFun g := ⟨g, g.differentiableOn, h ▸ g.memLp, fun z hz ↦ g.eq_zero_of_notMem hz⟩
  invFun g := ⟨g, g.differentiableOn, h.symm ▸ g.memLp, fun z hz ↦ g.eq_zero_of_notMem hz⟩
  map_add' _ _ := by ext _ _; rfl
  map_smul' _ _ := by ext _ _; rfl
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext _ _; rfl
  norm_map' g := by
    have hpow : ‖(⟨g, g.differentiableOn, h ▸ g.memLp, fun z hz ↦ g.eq_zero_of_notMem hz⟩ :
        DiskWeightedBergmanSpace 2 α₂)‖ ^ (2 : ℝ) = ‖g‖ ^ (2 : ℝ) := by
      simp only [DiskWeightedBergmanSpace.norm_rpow_eq_setIntegral_ball,
        DiskWeightedBergmanSpace.coe_mk, h]
    exact (Real.rpow_left_injOn two_ne_zero (norm_nonneg _) (norm_nonneg _)) hpow

/-- **Unitary equivalence between weighted Bergman space and magnetic $L^2(\mu_h)$ eigenspace**:
for `(m : ℝ) < ν - 1 / 2`, `DiskWeightedBergmanSpace 2 (2 * (ν - m) - 2)` is `ℂ`-linearly
isometric to `magneticEigenspaceLp ν m`. -/
noncomputable def diskWeightedBergmanEquivMagneticEigenspace {ν : ℝ} {m : ℕ}
    (hm : (m : ℝ) < ν - 1 / 2) :
    DiskWeightedBergmanSpace 2 (2 * (ν - (m : ℝ)) - 2) ≃ₗᵢ[ℂ] magneticEigenspaceLp ν m :=
  match m with
  | 0 => (diskWeightedBergmanCongr (by simp)).trans
      (diskWeightedBergmanZeroEquivMagneticEigenspace (by simp at hm; linarith))
  | m + 1 => ((diskWeightedBergmanCongr (by push_cast; ring)).trans
      (diskWeightedBergmanEquivMagneticEigenspace (ν := ν - 1) (m := m)
        (by push_cast at hm; linarith))).trans (magneticRaisingEigenspaceEquiv hm)

/-- Completeness of `Complex.magneticEigenspaceLp ν m` for `(m : ℝ) < ν - 1 / 2`. -/
theorem completeSpace_magneticEigenspaceLp {ν : ℝ} {m : ℕ} (hm : (m : ℝ) < ν - 1 / 2) :
    CompleteSpace (magneticEigenspaceLp ν m) := by
  let _ : Fact (-1 < 2 * (ν - (m : ℝ)) - 2) := ⟨by linarith⟩
  let e := diskWeightedBergmanEquivMagneticEigenspace hm
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    (e.symm.isometry.uniformContinuous.comp_cauchySeq hu)
  refine ⟨e g, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hg ε hε] with n hn
  rwa [← e.symm.isometry.dist_eq, e.symm_apply_apply]

/-- Every smooth $L^2(\mu_h)$-eigenspace `Complex.magneticEigenspaceLp ν m` (`ν : ℝ`, `m : ℕ`) is a
closed linear subspace of `MeasureTheory.Lp ℂ 2 hyperbolicDiskMeasure`. -/
theorem isClosed_magneticEigenspaceLp (ν : ℝ) (m : ℕ) :
    IsClosed (magneticEigenspaceLp ν m : Set (MeasureTheory.Lp ℂ 2 hyperbolicDiskMeasure)) := by
  rcases magneticEigenspaceLp_eq_bot_or_exists_lt ν m with hbot | ⟨m', hm', heig⟩
  · convert isClosed_singleton (x := (0 : MeasureTheory.Lp ℂ 2 hyperbolicDiskMeasure))
    ext u; rw [SetLike.mem_coe, hbot, Submodule.mem_bot, mem_singleton_iff]
  · rw [magneticEigenspaceLp_congr_eigenvalue heig]
    let _ : CompleteSpace (magneticEigenspaceLp ν m') := completeSpace_magneticEigenspaceLp hm'
    have hc :=
      (magneticEigenspaceLp ν m').subtypeₗᵢ.isometry.isUniformInducing.isComplete_range.isClosed
    simpa [Submodule.coe_subtypeₗᵢ, Submodule.range_subtype] using hc

/-- Global `CompleteSpace` instance on `Complex.magneticEigenspaceLp ν m` for all `ν : ℝ, m : ℕ`. -/
instance instCompleteSpaceMagneticEigenspaceLp (ν : ℝ) (m : ℕ) :
    CompleteSpace (magneticEigenspaceLp ν m) :=
  (isClosed_magneticEigenspaceLp ν m).completeSpace_coe

private lemma exists_ne_zero_bergmanEquiv_monomial_eq_eigenfunctionLp {ν : ℝ} {m : ℕ}
    (hm : (m : ℝ) < ν - 1 / 2) (n : ℕ) :
    let _ : Fact (-1 < 2 * (ν - (m : ℝ)) - 2) := ⟨by linarith⟩
    ∃ c : ℂ, c ≠ 0 ∧ diskWeightedBergmanEquivMagneticEigenspace hm
      (DiskWeightedBergmanSpace.monomial 2 (2 * (ν - (m : ℝ)) - 2) n) =
        c • magneticEigenfunctionLp hm n := by
  induction m generalizing ν with
  | zero =>
    have hν : 1 / 2 < ν := by
      have hm0 : (0 : ℝ) < ν - 1 / 2 := by simpa using hm
      linarith
    let _ : Fact (-1 < 2 * (ν - ((0 : ℕ) : ℝ)) - 2) := ⟨by simp; linarith⟩
    let _ : Fact (-1 < 2 * ν - 2) := ⟨by linarith⟩
    refine ⟨(((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ),
      ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne'), ?_⟩
    rw [diskWeightedBergmanEquivMagneticEigenspace, LinearIsometryEquiv.trans_apply]
    have hmon : (diskWeightedBergmanCongr
          (by simp : 2 * (ν - ((0 : ℕ) : ℝ)) - 2 = 2 * ν - 2))
        (DiskWeightedBergmanSpace.monomial 2 (2 * (ν - ((0 : ℕ) : ℝ)) - 2) n) =
        DiskWeightedBergmanSpace.monomial 2 (2 * ν - 2) n := by
      ext z hz; simp only [diskWeightedBergmanCongr, LinearIsometryEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, DiskWeightedBergmanSpace.coe_mk,
        DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hz]
    rw [hmon]
    apply Subtype.ext; apply Lp.ext
    filter_upwards [diskWeightedBergmanZeroEquiv_apply_of_mem hν
        (DiskWeightedBergmanSpace.monomial 2 (2 * ν - 2) n),
      Lp.coeFn_smul (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ)
        ((memLp_magneticEigenfunction hm n).toLp (magneticEigenfunction ν 0 n)),
      (memLp_magneticEigenfunction hm n).coeFn_toLp,
      ae_mem_ball_hyperbolicDiskMeasure] with z h1 hsm h2 hz
    rw [h1, DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hz]
    have hcoe : ((((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) • magneticEigenfunctionLp hm n).1 =
        (((Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) • (magneticEigenfunctionLp hm n).1 := rfl
    have hlhs : (magneticEigenfunctionLp hm n).1 =
        (memLp_magneticEigenfunction hm n).toLp (magneticEigenfunction ν 0 n) := rfl
    rw [hcoe, hlhs, hsm, Pi.smul_apply, h2, smul_eq_mul, magneticEigenfunction_zero_left]
  | succ m ih =>
    have hm' : (m : ℝ) < (ν - 1) - 1 / 2 := by push_cast at hm; linarith
    let _ : Fact (-1 < 2 * (ν - ((m + 1 : ℕ) : ℝ)) - 2) := ⟨by linarith⟩
    let _ : Fact (-1 < 2 * ((ν - 1) - (m : ℝ)) - 2) := ⟨by linarith⟩
    obtain ⟨c₀, hc₀, hih⟩ := ih hm'
    set s : ℝ := Real.sqrt (((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2))
    have hc_pos : 0 < ((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) :=
      mul_pos (by positivity) (by push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) m])
    refine ⟨((s⁻¹ : ℝ) : ℂ) * c₀,
      mul_ne_zero (ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hc_pos).ne')) hc₀, ?_⟩
    rw [diskWeightedBergmanEquivMagneticEigenspace, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply]
    have hmon : diskWeightedBergmanCongr
        (by push_cast; ring : 2 * (ν - ((m + 1 : ℕ) : ℝ)) - 2 = 2 * ((ν - 1) - (m : ℝ)) - 2)
        (DiskWeightedBergmanSpace.monomial 2 (2 * (ν - ((m + 1 : ℕ) : ℝ)) - 2) n) =
        DiskWeightedBergmanSpace.monomial 2 (2 * ((ν - 1) - (m : ℝ)) - 2) n := by
      ext z hz; simp only [diskWeightedBergmanCongr, LinearIsometryEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, DiskWeightedBergmanSpace.coe_mk,
        DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hz]
    rw [hmon, hih, map_smul]
    have hrais : magneticRaisingEigenspaceLinearMap ν m (magneticEigenfunctionLp hm' n) =
        magneticEigenfunctionLp hm n := by
      apply Subtype.ext; apply Lp.ext
      have heq := eqOn_eigenspaceRep_of_ae (magneticEigenfunctionLp hm' n)
        (contDiffOn_magneticEigenfunction (ν - 1) m n).continuousOn
        (memLp_magneticEigenfunction hm' n).coeFn_toLp
      filter_upwards [coeFn_raising_ae ν m (magneticEigenfunctionLp hm' n),
        (memLp_magneticEigenfunction hm n).coeFn_toLp,
        ae_mem_ball_hyperbolicDiskMeasure] with z h1 h2 hz
      change ((magneticRaisingEigenspaceLinearMap ν m
          (magneticEigenfunctionLp hm' n)).1 : ℂ → ℂ) z =
        ((memLp_magneticEigenfunction hm n).toLp (magneticEigenfunction ν (m + 1) n)) z
      rw [h1, h2, magneticRaisingOp_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq),
        ← magneticEigenfunction_succ_left]
    change c₀ • (((s⁻¹ : ℝ) : ℂ) • magneticRaisingEigenspaceLinearMap ν m
      (magneticEigenfunctionLp hm' n)) = _
    rw [hrais, smul_smul, mul_comm]

/-- Density of the `ℂ`-linear span of `Complex.orthonormalMagneticEigenfunctionLp hm` in
`Complex.magneticEigenspaceLp ν m`. -/
theorem dense_span_orthonormalMagneticEigenfunctionLp {ν : ℝ} {m : ℕ}
    (hm : (m : ℝ) < ν - 1 / 2) :
    Dense (Submodule.span ℂ (Set.range (orthonormalMagneticEigenfunctionLp hm)) :
      Set (magneticEigenspaceLp ν m)) := by
  set α : ℝ := 2 * (ν - (m : ℝ)) - 2
  let _ : Fact (-1 < α) := ⟨by dsimp only [α]; linarith⟩
  let e := diskWeightedBergmanEquivMagneticEigenspace hm
  have hmap_le : (Submodule.span ℂ (Set.range (DiskWeightedBergmanSpace.monomial 2 α))).map
      e.toLinearEquiv.toLinearMap ≤
      Submodule.span ℂ (Set.range (orthonormalMagneticEigenfunctionLp hm)) := by
    refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨n, rfl⟩
    obtain ⟨c, _, hc⟩ := exists_ne_zero_bergmanEquiv_monomial_eq_eigenfunctionLp hm n
    have hpos := magneticEigenfunctionNormSq_pos hm n
    have hnorm_eq : magneticEigenfunctionLp hm n =
        (Real.sqrt (magneticEigenfunctionNormSq ν m n) : ℂ) •
          orthonormalMagneticEigenfunctionLp hm n := by
      dsimp only [orthonormalMagneticEigenfunctionLp]
      rw [smul_smul, ← ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', ofReal_one,
        one_smul]
    change e (DiskWeightedBergmanSpace.monomial 2 α n) ∈
      Submodule.span ℂ (Set.range (orthonormalMagneticEigenfunctionLp hm))
    rw [hc, hnorm_eq, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  exact (e.surjective.denseRange.dense_image e.continuous
    DiskWeightedBergmanSpace.dense_span_monomial).mono fun x hx ↦ by
      rcases hx with ⟨g, hg, rfl⟩; exact hmap_le (Submodule.mem_map_of_mem hg)

/-- Triviality of the orthogonal complement of `Complex.orthonormalMagneticEigenfunctionLp hm` in
`Complex.magneticEigenspaceLp ν m`. -/
theorem orthogonal_span_range_orthonormalMagneticEigenfunctionLp_eq_bot {ν : ℝ} {m : ℕ}
    (hm : (m : ℝ) < ν - 1 / 2) :
    (Submodule.span ℂ (Set.range (orthonormalMagneticEigenfunctionLp hm)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu
  exact inner_self_eq_zero.mp ((isClosed_eq (continuous_id.inner continuous_const)
    continuous_const).closure_subset_iff.mpr
    (fun v hv ↦ (Submodule.mem_orthogonal _ u).mp hu v hv)
    (dense_span_orthonormalMagneticEigenfunctionLp hm u))

/-- **Complete orthonormal `HilbertBasis` of `Complex.magneticEigenspaceLp ν m`** indexed by
`n : ℕ`, for every discrete level `(m : ℝ) < ν - 1 / 2`. -/
noncomputable def magneticEigenspaceHilbertBasis {ν : ℝ} {m : ℕ} (hm : (m : ℝ) < ν - 1 / 2) :
    HilbertBasis ℕ ℂ (magneticEigenspaceLp ν m) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_orthonormalMagneticEigenfunctionLp hm)
    (orthogonal_span_range_orthonormalMagneticEigenfunctionLp_eq_bot hm)

/-- Coercion of `Complex.magneticEigenspaceHilbertBasis hm` to
`Complex.orthonormalMagneticEigenfunctionLp hm`. -/
@[simp, grind =]
theorem coe_magneticEigenspaceHilbertBasis {ν : ℝ} {m : ℕ} (hm : (m : ℝ) < ν - 1 / 2) :
    ⇑(magneticEigenspaceHilbertBasis hm) = orthonormalMagneticEigenfunctionLp hm :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- **Parseval's identity** for `Complex.magneticEigenspaceHilbertBasis hm`: for every
`u : magneticEigenspaceLp ν m` (`(m : ℝ) < ν - 1 / 2`),
$\sum_{n = 0}^\infty |\langle \hat\psi_{m, n}^\nu, u \rangle|^2 = \|u\|^2$. -/
theorem hasSum_norm_inner_magneticEigenspaceHilbertBasis_sq {ν : ℝ} {m : ℕ}
    (hm : (m : ℝ) < ν - 1 / 2) (u : magneticEigenspaceLp ν m) :
    HasSum (fun n : ℕ ↦ ‖⟪magneticEigenspaceHilbertBasis hm n, u⟫_ℂ‖ ^ 2) (‖u‖ ^ 2) := by
  have h := reCLM.hasSum ((magneticEigenspaceHilbertBasis hm).hasSum_inner_mul_inner u u)
  rw [show reCLM ⟪u, u⟫_ℂ = ‖u‖ ^ 2 by rw [reCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast] at h
  exact h.congr_fun fun n ↦ by
    rw [reCLM_apply, ← inner_conj_symm u (magneticEigenspaceHilbertBasis hm n),
      mul_comm (conj _), mul_conj, ofReal_re, normSq_eq_norm_sq]

/-- Concrete interior non-vacuity witness at `(ν, m, n) = (7 / 2, 2, 1)` and
`z₀ = 1 / 3 + I / 4 ∈ ball (0 : ℂ) 1`. -/
theorem magneticSectionTwo_nonvacuity_witness :
    let z₀ : ℂ := (1 : ℂ) / 3 + Complex.I / 4
    z₀ ∈ ball (0 : ℂ) 1 ∧ (2 : ℝ) < (7 / 2 : ℝ) - 1 / 2 ∧
      magneticEigenvalue (7 / 2) 2 = 23 / 2 ∧
      MemLp (magneticEigenfunction (7 / 2) 2 1) 2 hyperbolicDiskMeasure ∧
      magneticEigenfunctionNormSq (7 / 2) 2 1 = 4 * Real.pi ∧
      0 < magneticEigenfunctionNormSq (7 / 2) 2 1 ∧
      zernikePoly 2 2 1 z₀ =
        5 * (((119 / 144 : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          magneticEigenfunction (7 / 2) 2 1 z₀ := by
  intro z₀
  have hz₀_sq : ‖z₀‖ ^ 2 = 25 / 144 := by
    rw [← normSq_eq_norm_sq, normSq_apply, show z₀.re = 1 / 3 by dsimp [z₀]; simp,
      show z₀.im = 1 / 4 by dsimp [z₀]; simp]; norm_num
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; nlinarith [norm_nonneg z₀, hz₀_sq]
  have hm : ((2 : ℕ) : ℝ) < (7 / 2 : ℝ) - 1 / 2 := by norm_num
  refine ⟨hz₀, by norm_num, by rw [magneticEigenvalue_def]; norm_num,
    memLp_magneticEigenfunction hm 1, ?_, magneticEigenfunctionNormSq_pos hm 1, ?_⟩
  · rw [magneticEigenfunctionNormSq_def]
    simp only [Nat.cast_ofNat, Nat.cast_one, Nat.factorial_two, Nat.factorial_one,
      ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one]; ring
  · have hbridge := zernikePoly_eq_magneticEigenfunction (7 / 2) 2 1 hz₀
    rw [show (2 : ℝ) * (7 / 2 - ((2 : ℕ) : ℝ)) - 1 = 2 by norm_num,
      show (2 : ℝ) * (7 / 2) - ((2 : ℕ) : ℝ) = 5 by norm_num,
      show -(7 / 2 : ℝ) + ((2 : ℕ) : ℝ) = -(3 / 2 : ℝ) by norm_num,
      hz₀_sq, show (1 : ℝ) - 25 / 144 = 119 / 144 by norm_num,
      ascPochhammer_one, Polynomial.eval_X, ofReal_ofNat] at hbridge
    exact hbridge

end EigenspaceHilbertBasis

end Complex

end

end Papers.arxiv_1605_00281
