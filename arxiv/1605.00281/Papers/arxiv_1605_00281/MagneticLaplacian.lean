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

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Orthogonality
public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Rodrigues

import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Hyperbolic Magnetic Laplacian, Ladder Operators, and Global $L^2(\mu_h)$ Adjointness

Formalizes the hyperbolic magnetic operator algebra of Section 2 of El Hamyani, Ghanmi, and
Intissar, *Generalized Zernike polynomials: Integral representation and Cauchy transform*
(`main.tex`, `arXiv:1605.00281v1`):

1. **Hyperbolic disk measure, vector potential `1`-form, and twisted Laplacian**:
   `Complex.hyperbolicDiskMeasure`, `Complex.hyperbolicPotentialForm` with its complex and Cartesian
   coordinate formulas, `Complex.magneticLaplacian`, and discrete eigenvalues
   `Complex.magneticEigenvalue` with shift identities and strict monotonicity below the threshold
   `ν - 1 / 2`.
2. **First-order ladder operators, Darboux factorizations, and intertwining**:
   `Complex.magneticRaisingOp` and `Complex.magneticLoweringOp`, regularity and linearity, formal
   hyperbolic $L^2$ adjointness `Complex.integral_magneticRaisingOp_mul_conj_eq`, both Darboux
   factorizations (`Complex.magneticLaplacian_eq_lowering_raising`,
   `Complex.magneticLaplacian_eq_raising_lowering`), formal symmetry of `Complex.magneticLaplacian`,
   raising/lowering intertwining relations, and the `m`-fold raising operator
   `Complex.iteratedMagneticRaisingOp`.
3. **Logarithmic hyperbolic cutoff and global $L^2(\mu_h)$ domain regularity**:
   global integration by parts `Complex.integral_magneticRaisingOp_mul_conj_eq_of_memLp` and global
   $L^2(\mu_h)$ graph-norm regularity
   (`Complex.memLp_magneticLoweringOp_of_memLp_magneticLaplacian`,
   `Complex.memLp_magneticRaisingOp_of_memLp_magneticLaplacian`) for $C^2$ functions `g` with both
   `g` and `magneticLaplacian ν g` in $L^2(\mu_h)$.

Bound-state wavefunctions, the generalized Zernike generation bridge, sharp $L^2(\mu_h)$ membership,
orthogonality, weighted Bergman unitary equivalence, and the eigenspace `HilbertBasis` are proved in
`Papers.arxiv_1605_00281.MagneticEigenfunction` and
`Papers.arxiv_1605_00281.MagneticEigenspace`.

## Main declarations

* `Complex.hyperbolicDiskMeasure`, `Complex.hyperbolicPotentialForm`,
  `Complex.I_mul_hyperbolicPotentialForm`, `Complex.I_mul_hyperbolicPotentialForm_eq_re_im`,
  `Complex.magneticLaplacian`, `Complex.magneticEigenvalue`,
  `Complex.magneticEigenvalue_succ`, `Complex.magneticEigenvalue_strictMono`,
  `Complex.nonempty_lt_sub_half_iff`.
* `Complex.magneticRaisingOp`, `Complex.magneticLoweringOp`,
  `Complex.contDiffOn_magneticRaisingOp`, `Complex.contDiffOn_magneticLoweringOp`,
  `Complex.contDiffOn_magneticLaplacian`, `Complex.integral_magneticRaisingOp_mul_conj_eq`,
  `Complex.magneticLaplacian_eq_lowering_raising`, `Complex.magneticLaplacian_eq_raising_lowering`,
  `Complex.integral_magneticLaplacian_mul_conj_eq`, `Complex.magneticRaisingOp_add`,
  `Complex.magneticRaisingOp_const_mul`, `Complex.magneticLoweringOp_add`,
  `Complex.magneticLoweringOp_const_mul`, `Complex.magneticLaplacian_add`,
  `Complex.magneticLaplacian_const_mul`, `Complex.magneticLaplacian_magneticRaisingOp`,
  `Complex.magneticLaplacian_magneticLoweringOp`, `Complex.iteratedMagneticRaisingOp`,
  `Complex.contDiffOn_iteratedMagneticRaisingOp`,
  `Complex.magneticLaplacian_iteratedMagneticRaisingOp`,
  `Complex.magneticLaplacian_iteratedMagneticRaisingOp_of_eigenfunction`,
  `Complex.iteratedMagneticRaisingOp_mul_one_sub_norm_sq_rpow`.
* `Complex.integral_magneticRaisingOp_mul_conj_eq_of_memLp`,
  `Complex.memLp_magneticLoweringOp_of_memLp_magneticLaplacian`,
  `Complex.memLp_magneticRaisingOp_of_memLp_magneticLaplacian`,
  `Complex.integral_magneticLaplacian_mul_conj_eq_of_memLp`.

## Source correspondence

* `main.tex` (`arXiv:1605.00281v1`), Section 2 (`lines 111–152`).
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

private lemma contDiff_norm_sq_real : ContDiff ℝ ∞ (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  have heq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z ↦ z.re * z.re + z.im * z.im := by
    ext z; rw [← normSq_eq_norm_sq, normSq_apply]
  rw [heq]; exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

private lemma contDiff_one_sub_norm_sq_complex {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) := by
  have heq : (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) =
      fun z ↦ ((1 - (z.re * z.re + z.im * z.im) : ℝ) : ℂ) := by
    ext z; rw [← normSq_eq_norm_sq, normSq_apply]
  rw [heq]; exact ofRealCLM.contDiff.comp (contDiff_const.sub
    ((reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)))

private lemma contDiff_norm_sq_complex {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  have heq : (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) =
      fun z ↦ ((z.re * z.re + z.im * z.im : ℝ) : ℂ) := by
    ext z; rw [← normSq_eq_norm_sq, normSq_apply]
  rw [heq]; exact ofRealCLM.contDiff.comp
    ((reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff))

private lemma hasDerivAt_one_sub_id (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
  simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)

private lemma planarWirtingerDeriv_one_sub_norm_sq (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z = -conj z := by
  simpa using planarWirtingerDeriv_ofReal_comp_norm_sq (hasDerivAt_one_sub_id (‖z‖ ^ 2))

private lemma planarWirtingerDerivBar_one_sub_norm_sq (z : ℂ) :
    planarWirtingerDerivBar (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z = -z := by
  simpa using planarWirtingerDerivBar_ofReal_comp_norm_sq (hasDerivAt_one_sub_id (‖z‖ ^ 2))

private lemma integral_planarWirtingerDeriv_eq_zero_of_hasCompactSupport {W : ℂ → ℂ}
    (hW : ContDiff ℝ 1 W) (hWc : HasCompactSupport W) : ∫ z : ℂ, planarWirtingerDeriv W z = 0 := by
  have h1 := TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hW hWc 1
  have hI := TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume) hW hWc I
  rw [funext (planarWirtingerDeriv_eq_fderiv W), integral_const_mul,
    integral_sub h1 (hI.const_mul I), integral_const_mul,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hW hWc 1,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hW hWc I]; simp

end Helpers

/-! ### 1. Hyperbolic Disk Measure, Magnetic Potential 1-Form, and Twisted Laplacian -/

section HyperbolicOperator

/-- The hyperbolic area measure $(1 - |z|^2)^{-2}\,\mathrm{d}x\,\mathrm{d}y$ on `ball (0 : ℂ) 1`. -/
noncomputable def hyperbolicDiskMeasure : Measure ℂ :=
  (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) 1)).withDensity
    (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-2 : ℝ)))

/-- Definitional expansion of `Complex.hyperbolicDiskMeasure`. -/
theorem hyperbolicDiskMeasure_def :
    hyperbolicDiskMeasure = (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) 1)).withDensity
      (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-2 : ℝ))) := rfl

/-- `Complex.hyperbolicDiskMeasure` coincides with `Complex.zernikeDiskMeasure (-2)`. -/
theorem hyperbolicDiskMeasure_eq_zernikeDiskMeasure :
    hyperbolicDiskMeasure = zernikeDiskMeasure (-2) := by
  rw [hyperbolicDiskMeasure_def, zernikeDiskMeasure_def]

/-- `Complex.hyperbolicDiskMeasure` is concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_mem_ball_hyperbolicDiskMeasure : ∀ᵐ z ∂hyperbolicDiskMeasure, z ∈ ball (0 : ℂ) 1 := by
  rw [hyperbolicDiskMeasure_eq_zernikeDiskMeasure]; exact ae_mem_ball_zernikeDiskMeasure (-2)

/-- Almost-everywhere equivalence between `Complex.hyperbolicDiskMeasure` and planar Lebesgue
measure restricted to `Metric.ball (0 : ℂ) 1`. -/
theorem ae_hyperbolicDiskMeasure_iff {p : ℂ → Prop} :
    (∀ᵐ z ∂hyperbolicDiskMeasure, p z) ↔
      ∀ᵐ z ∂MeasureTheory.volume.restrict (ball (0 : ℂ) 1), p z := by
  rw [hyperbolicDiskMeasure_eq_zernikeDiskMeasure]; exact ae_zernikeDiskMeasure_iff

/-- Bochner integration against `Complex.hyperbolicDiskMeasure` equals set integration on
`Metric.ball (0 : ℂ) 1` against `(1 - ‖z‖ ^ 2) ^ (-2 : ℝ)`. -/
theorem integral_hyperbolicDiskMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) : ∫ z, g z ∂hyperbolicDiskMeasure =
      ∫ z in Metric.ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) • g z := by
  rw [hyperbolicDiskMeasure_eq_zernikeDiskMeasure]; exact integral_zernikeDiskMeasure_eq (-2) g

/-- Any function continuous on `Metric.ball (0 : ℂ) 1` is `AEStronglyMeasurable` with respect to
`Complex.hyperbolicDiskMeasure`. -/
theorem aestronglyMeasurable_hyperbolicDiskMeasure_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) : AEStronglyMeasurable f hyperbolicDiskMeasure := by
  rw [hyperbolicDiskMeasure_eq_zernikeDiskMeasure]
  exact aestronglyMeasurable_zernikeDiskMeasure_of_continuousOn hf

/-- Complex conjugation preserves `MemLp _ 2 hyperbolicDiskMeasure`. -/
theorem memLp_conj_hyperbolicDiskMeasure {g : ℂ → ℂ}
    (hg : MemLp g 2 hyperbolicDiskMeasure) : MemLp (fun z ↦ conj (g z)) 2 hyperbolicDiskMeasure :=
  MemLp.of_le_mul hg (c := 1) (continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by rw [norm_conj, one_mul])

/-- `MemLp f 2 hyperbolicDiskMeasure` for a map continuous on `Metric.ball (0 : ℂ) 1` is
equivalent to `diskAreaMeasure`-integrability of `z ↦ (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) * ‖f z‖ ^ 2`. -/
theorem memLp_two_hyperbolicDiskMeasure_iff {f : ℂ → ℂ} (hf : ContinuousOn f (ball (0 : ℂ) 1)) :
    MemLp f 2 hyperbolicDiskMeasure ↔
      Integrable (fun z ↦ (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) * ‖f z‖ ^ 2) diskAreaMeasure := by
  rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_hyperbolicDiskMeasure_of_continuousOn
      hf),
    hyperbolicDiskMeasure_eq_zernikeDiskMeasure,
    integrable_zernikeDiskMeasure_iff_weightedDiskAreaMeasure,
    integrable_weightedDiskAreaMeasure_iff]
  rfl

/-- The hyperbolic magnetic potential differential `1`-form $\theta(z) =
(\partial - \bar\partial) \log(1 - |z|^2)$ evaluated at `z ∈ ℂ` on a tangent vector `v ∈ ℂ`. -/
noncomputable def hyperbolicPotentialForm (z v : ℂ) : ℂ :=
  planarWirtingerDeriv (fun w ↦ (Real.log (1 - ‖w‖ ^ 2) : ℂ)) z * v -
    planarWirtingerDerivBar (fun w ↦ (Real.log (1 - ‖w‖ ^ 2) : ℂ)) z * conj v

/-- Definitional expansion of `Complex.hyperbolicPotentialForm`. -/
theorem hyperbolicPotentialForm_def (z v : ℂ) : hyperbolicPotentialForm z v =
    planarWirtingerDeriv (fun w ↦ (Real.log (1 - ‖w‖ ^ 2) : ℂ)) z * v -
      planarWirtingerDerivBar (fun w ↦ (Real.log (1 - ‖w‖ ^ 2) : ℂ)) z * conj v := rfl

/-- Complex coordinate expression of the magnetic vector potential `1`-form on `ball 0 1`:
`i * ν * θ(z)(v) = (-i * ν * (conj z * v - z * conj v)) / (1 - ‖z‖ ^ 2)`. -/
theorem I_mul_hyperbolicPotentialForm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (ν : ℝ) (v : ℂ) :
    Complex.I * (ν : ℂ) * hyperbolicPotentialForm z v =
      (-Complex.I * (ν : ℂ) * (conj z * v - z * conj v)) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hpos := one_sub_norm_sq_pos hz
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-(1 - ‖z‖ ^ 2)⁻¹) (‖z‖ ^ 2) := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log hpos.ne').comp (‖z‖ ^ 2) (hasDerivAt_one_sub_id (‖z‖ ^ 2))
  rw [hyperbolicPotentialForm_def, planarWirtingerDeriv_ofReal_comp_norm_sq hlog,
    planarWirtingerDerivBar_ofReal_comp_norm_sq hlog, ofReal_neg, ofReal_inv]
  field_simp [ofReal_ne_zero.mpr hpos.ne']; ring

/-- Cartesian coordinate expression of the magnetic vector potential `1`-form on `ball 0 1`:
`i * ν * θ(z)(v) = (-2 * ν * (y * dx - x * dy)) / (1 - x ^ 2 - y ^ 2)`. -/
theorem I_mul_hyperbolicPotentialForm_eq_re_im {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (ν : ℝ) (v : ℂ) :
    Complex.I * (ν : ℂ) * hyperbolicPotentialForm z v =
      (((-2 * ν * (z.im * v.re - z.re * v.im)) / (1 - z.re ^ 2 - z.im ^ 2) : ℝ) : ℂ) := by
  rw [I_mul_hyperbolicPotentialForm hz ν v,
    show 1 - ‖z‖ ^ 2 = 1 - z.re ^ 2 - z.im ^ 2 by rw [← normSq_eq_norm_sq, normSq_apply]; ring,
    ofReal_div]
  congr 1; apply Complex.ext <;> simp; ring

/-- The hyperbolic magnetic (twisted) Laplacian
$\mathfrak{L}_\nu f(z) = -(1 - |z|^2)^2 \partial_z \partial_{\bar z} f(z)
- \nu (1 - |z|^2)(z \partial_z f(z) - \bar z \partial_{\bar z} f(z)) + \nu^2 |z|^2 f(z)$. -/
noncomputable def magneticLaplacian (ν : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(((1 - ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv (planarWirtingerDerivBar f) z -
    (ν : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
      (z * planarWirtingerDeriv f z - conj z * planarWirtingerDerivBar f z) +
    ((ν ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * f z

/-- Function-level definitional expansion of `Complex.magneticLaplacian`. -/
theorem magneticLaplacian_def (ν : ℝ) (f : ℂ → ℂ) : magneticLaplacian ν f = fun z ↦
    -(((1 - ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv (planarWirtingerDerivBar f) z -
      (ν : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
        (z * planarWirtingerDeriv f z - conj z * planarWirtingerDerivBar f z) +
      ((ν ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * f z := rfl

/-- Pointwise definitional expansion of `Complex.magneticLaplacian`. -/
theorem magneticLaplacian_apply (ν : ℝ) (f : ℂ → ℂ) (z : ℂ) : magneticLaplacian ν f z =
    -(((1 - ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv (planarWirtingerDerivBar f) z -
      (ν : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
        (z * planarWirtingerDeriv f z - conj z * planarWirtingerDerivBar f z) +
      ((ν ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * f z := rfl

/-- Evaluation of `Complex.magneticLaplacian ν` on the zero function. -/
@[simp, grind =]
theorem magneticLaplacian_zero (ν : ℝ) (z : ℂ) : magneticLaplacian ν 0 z = 0 := by
  have h0 : planarWirtingerDerivBar (0 : ℂ → ℂ) = 0 := funext fun w ↦ by
    change planarWirtingerDerivBar (fun _ ↦ (0 : ℂ)) w = 0
    exact planarWirtingerDerivBar_const 0 w
  simp [magneticLaplacian_apply, h0]

/-- Germ invariance of `Complex.magneticLaplacian` at `z ∈ ℂ`. -/
theorem magneticLaplacian_congr_nhds (ν : ℝ) {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    magneticLaplacian ν f₁ z = magneticLaplacian ν f₂ z := by
  simp only [magneticLaplacian_apply, h.planarWirtingerDerivBar_nhds.planarWirtingerDeriv,
    h.planarWirtingerDeriv, h.planarWirtingerDerivBar, h.self_of_nhds]

/-- The `m`-th discrete eigenvalue $\lambda_{\nu, m} = \nu(2m + 1) - m(m + 1)$ of
`Complex.magneticLaplacian`. -/
def magneticEigenvalue (ν : ℝ) (m : ℕ) : ℝ := ν * (2 * (m : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1)

/-- Definitional expansion of `Complex.magneticEigenvalue`. -/
theorem magneticEigenvalue_def (ν : ℝ) (m : ℕ) :
    magneticEigenvalue ν m = ν * (2 * (m : ℝ) + 1) - (m : ℝ) * ((m : ℝ) + 1) := rfl

/-- Lowest discrete eigenvalue $\lambda_{\nu, 0} = \nu$. -/
@[simp, grind =]
theorem magneticEigenvalue_zero (ν : ℝ) : magneticEigenvalue ν 0 = ν := by
  simp [magneticEigenvalue_def]

/-- Shift recursion $\lambda_{\nu, m + 1} = \lambda_{\nu - 1, m} + (2\nu - 1)$ for
`Complex.magneticEigenvalue`. -/
theorem magneticEigenvalue_succ (ν : ℝ) (m : ℕ) :
    magneticEigenvalue ν (m + 1) = magneticEigenvalue (ν - 1) m + (2 * ν - 1) := by
  rw [magneticEigenvalue_def, magneticEigenvalue_def]; push_cast; ring

/-- Darboux eigenvalue shift identity
$\lambda_{\nu - 1, m} + (\nu - 1) = (m + 1)(2\nu - m - 2)$. -/
theorem magneticEigenvalue_add_self (ν : ℝ) (m : ℕ) :
    magneticEigenvalue (ν - 1) m + (ν - 1) = ((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) := by
  rw [magneticEigenvalue_def]; ring

/-- Darboux eigenvalue difference identity
$\lambda_{\nu, m + 1} - \nu = (m + 1)(2\nu - m - 2)$. -/
theorem magneticEigenvalue_succ_sub_self (ν : ℝ) (m : ℕ) :
    magneticEigenvalue ν (m + 1) - ν = ((m : ℝ) + 1) * (2 * ν - (m : ℝ) - 2) := by
  rw [magneticEigenvalue_succ, ← magneticEigenvalue_add_self]; ring

/-- Strict monotonicity of `m ↦ magneticEigenvalue ν m` when `(m₂ : ℝ) < ν - 1 / 2`. -/
theorem magneticEigenvalue_strictMono {ν : ℝ} {m₁ m₂ : ℕ} (hm : m₁ < m₂)
    (hm₂ : (m₂ : ℝ) < ν - 1 / 2) : magneticEigenvalue ν m₁ < magneticEigenvalue ν m₂ := by
  have hm_le : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  have hdiff : magneticEigenvalue ν m₂ - magneticEigenvalue ν m₁ =
      ((m₂ : ℝ) - (m₁ : ℝ)) * (2 * ν - ((m₁ : ℝ) + (m₂ : ℝ) + 1)) := by
    rw [magneticEigenvalue_def, magneticEigenvalue_def]; ring
  nlinarith

/-- `Set.Nonempty {m : ℕ | (m : ℝ) < ν - 1 / 2}` holds if and only if `1 / 2 < ν`. -/
theorem nonempty_lt_sub_half_iff {ν : ℝ} : {m : ℕ | (m : ℝ) < ν - 1 / 2}.Nonempty ↔ 1 / 2 < ν :=
  ⟨fun ⟨m, hm⟩ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m, mem_ofPred.mp hm],
   fun hν ↦ ⟨0, by simp; linarith⟩⟩

end HyperbolicOperator

/-! ### 2. First-Order Ladder Operators, Formal Adjointness, Darboux, and Intertwining -/

section LadderOperators

/-- The first-order magnetic raising operator
$\nabla_\alpha f(z) = -(1 - |z|^2)\,\partial_z f(z) + \alpha \bar z f(z)$. -/
noncomputable def magneticRaisingOp (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv f z + (α : ℂ) * conj z * f z

/-- Function-level definitional expansion of `Complex.magneticRaisingOp`. -/
theorem magneticRaisingOp_def (α : ℝ) (f : ℂ → ℂ) : magneticRaisingOp α f =
    fun z ↦ -((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv f z + (α : ℂ) * conj z * f z := rfl

/-- Pointwise definitional expansion of `Complex.magneticRaisingOp`. -/
@[simp, grind =]
theorem magneticRaisingOp_apply (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : magneticRaisingOp α f z =
    -((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv f z + (α : ℂ) * conj z * f z := rfl

/-- The first-order magnetic lowering operator
$\nabla_\alpha^* f(z) = (1 - |z|^2)\,\partial_{\bar z} f(z) + (\alpha + 1) z f(z)$. -/
noncomputable def magneticLoweringOp (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDerivBar f z + ((α + 1 : ℝ) : ℂ) * z * f z

/-- Function-level definitional expansion of `Complex.magneticLoweringOp`. -/
theorem magneticLoweringOp_def (α : ℝ) (f : ℂ → ℂ) : magneticLoweringOp α f = fun z ↦
    ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDerivBar f z + ((α + 1 : ℝ) : ℂ) * z * f z := rfl

/-- Pointwise definitional expansion of `Complex.magneticLoweringOp`. -/
@[simp, grind =]
theorem magneticLoweringOp_apply (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : magneticLoweringOp α f z =
    ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDerivBar f z + ((α + 1 : ℝ) : ℂ) * z * f z := rfl

/-- Germ invariance of `Complex.magneticRaisingOp` at `z ∈ ℂ`. -/
theorem magneticRaisingOp_congr_nhds {α : ℝ} {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    magneticRaisingOp α f₁ z = magneticRaisingOp α f₂ z := by
  simp only [magneticRaisingOp_apply, h.planarWirtingerDeriv, h.self_of_nhds]

/-- Germ invariance of `Complex.magneticLoweringOp` at `z ∈ ℂ`. -/
theorem magneticLoweringOp_congr_nhds {α : ℝ} {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    magneticLoweringOp α f₁ z = magneticLoweringOp α f₂ z := by
  simp only [magneticLoweringOp_apply, h.planarWirtingerDerivBar, h.self_of_nhds]

/-- `C^n` regularity on `Metric.ball (0 : ℂ) 1` implies `C^m` regularity (`m + 1 ≤ n`) of
`Complex.magneticRaisingOp α f`. -/
theorem contDiffOn_magneticRaisingOp {m n : WithTop ℕ∞} (α : ℝ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ n f (ball (0 : ℂ) 1)) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (magneticRaisingOp α f) (ball (0 : ℂ) 1) :=
  (contDiff_one_sub_norm_sq_complex.neg.contDiffOn.mul
    (hf.planarWirtingerDeriv_of_isOpen isOpen_ball hmn)).add
    (((contDiff_const.mul conjCLE.contDiff).contDiffOn).mul (hf.of_le (le_trans le_self_add hmn)))

/-- `C^n` regularity on `Metric.ball (0 : ℂ) 1` implies `C^m` regularity (`m + 1 ≤ n`) of
`Complex.magneticLoweringOp α f`. -/
theorem contDiffOn_magneticLoweringOp {m n : WithTop ℕ∞} (α : ℝ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ n f (ball (0 : ℂ) 1)) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (magneticLoweringOp α f) (ball (0 : ℂ) 1) :=
  (contDiff_one_sub_norm_sq_complex.contDiffOn.mul
    (hf.planarWirtingerDerivBar_of_isOpen isOpen_ball hmn)).add
    (((contDiff_const.mul contDiff_id).contDiffOn).mul (hf.of_le (le_trans le_self_add hmn)))

/-- `C^n` regularity on `Metric.ball (0 : ℂ) 1` implies `C^m` regularity (`m + 2 ≤ n`) of
`Complex.magneticLaplacian ν f`. -/
theorem contDiffOn_magneticLaplacian {m n : WithTop ℕ∞} (ν : ℝ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ n f (ball (0 : ℂ) 1)) (hmn : m + 2 ≤ n) :
    ContDiffOn ℝ m (magneticLaplacian ν f) (ball (0 : ℂ) 1) := by
  have hm1 : (m + 1) + 1 ≤ n := by rwa [add_assoc, one_add_one_eq_two]
  have h12 : m + 1 ≤ m + 2 := by gcongr; norm_num
  have hmn1 : m + 1 ≤ n := le_trans h12 hmn
  have h1 : ContDiffOn ℝ m (fun z : ℂ ↦ -(((1 - ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ)) (ball (0 : ℂ) 1) := by
    simpa [ofReal_pow] using (contDiff_one_sub_norm_sq_complex.pow 2).neg.contDiffOn
  have h3 : ContDiffOn ℝ m (fun z : ℂ ↦ ((ν ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) (ball (0 : ℂ) 1) := by
    simpa [ofReal_mul] using (contDiff_const.mul contDiff_norm_sq_complex).contDiffOn
  exact ((h1.mul ((hf.planarWirtingerDerivBar_of_isOpen isOpen_ball hm1
      |>.planarWirtingerDeriv_of_isOpen isOpen_ball le_rfl))).sub
    ((contDiff_const.mul contDiff_one_sub_norm_sq_complex).contDiffOn.mul
      ((contDiffOn_id.mul (hf.planarWirtingerDeriv_of_isOpen isOpen_ball hmn1)).sub
        (conjCLE.contDiff.contDiffOn.mul
          (hf.planarWirtingerDerivBar_of_isOpen isOpen_ball hmn1))))).add
    (h3.mul (hf.of_le (le_trans le_self_add hmn1)))

private lemma hasCompactSupport_magneticRaisingOp (α : ℝ) {u : ℂ → ℂ}
    (hcu : HasCompactSupport u) (htsu : tsupport u ⊆ ball (0 : ℂ) 1) :
    HasCompactSupport (magneticRaisingOp α u) ∧
      tsupport (magneticRaisingOp α u) ⊆ ball (0 : ℂ) 1 := by
  have hsub : support (magneticRaisingOp α u) ⊆ tsupport u := fun z hz ↦ by
    by_contra hnot
    exact hz (by simpa [magneticRaisingOp_apply] using
      magneticRaisingOp_congr_nhds (α := α) (notMem_tsupport_iff_eventuallyEq.mp hnot))
  exact ⟨HasCompactSupport.of_support_subset_isCompact hcu hsub,
    (closure_minimal hsub (isClosed_tsupport u)).trans htsu⟩

private lemma hasCompactSupport_magneticLoweringOp (α : ℝ) {u : ℂ → ℂ}
    (hcu : HasCompactSupport u) (htsu : tsupport u ⊆ ball (0 : ℂ) 1) :
    HasCompactSupport (magneticLoweringOp α u) ∧
      tsupport (magneticLoweringOp α u) ⊆ ball (0 : ℂ) 1 := by
  have hsub : support (magneticLoweringOp α u) ⊆ tsupport u := fun z hz ↦ by
    by_contra hnot
    exact hz (by simpa [magneticLoweringOp_apply] using
      magneticLoweringOp_congr_nhds (α := α) (notMem_tsupport_iff_eventuallyEq.mp hnot))
  exact ⟨HasCompactSupport.of_support_subset_isCompact hcu hsub,
    (closure_minimal hsub (isClosed_tsupport u)).trans htsu⟩

private lemma integrable_mul_conj_of_supp {u v : ℂ → ℂ}
    (hu : ContinuousOn u (ball (0 : ℂ) 1)) (hv : ContinuousOn v (ball (0 : ℂ) 1))
    (hs : (HasCompactSupport u ∧ tsupport u ⊆ ball (0 : ℂ) 1) ∨
      (HasCompactSupport v ∧ tsupport v ⊆ ball (0 : ℂ) 1)) :
    Integrable (fun z ↦ u z * conj (v z)) hyperbolicDiskMeasure := by
  obtain ⟨K, hK_cpt, hK_sub, hK0⟩ : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ball (0 : ℂ) 1 ∧
      ∀ z ∉ K, u z * conj (v z) = 0 := by
    rcases hs with ⟨hc, hts⟩ | ⟨hc, hts⟩
    · exact ⟨tsupport u, hc, hts, fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]⟩
    · exact ⟨tsupport v, hc, hts, fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]⟩
  rw [hyperbolicDiskMeasure_eq_zernikeDiskMeasure,
    integrable_zernikeDiskMeasure_iff_weightedDiskAreaMeasure,
    integrable_weightedDiskAreaMeasure_iff, diskAreaMeasure_def]
  have hcont : ContinuousOn (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) • (u z * conj (v z)))
      (ball (0 : ℂ) 1) :=
    (reCLM.continuous.comp_continuousOn (contDiffOn_one_sub_norm_sq_rpow (-2)).continuousOn).smul
      (hu.mul (continuous_conj.comp_continuousOn hv))
  exact ((hcont.mono hK_sub |>.integrableOn_compact hK_cpt).of_forall_sdiff_eq_zero
    isOpen_ball.measurableSet fun z ⟨_, hzK⟩ ↦ by rw [hK0 z hzK, smul_zero]).smul_measure
    ENNReal.ofReal_ne_top

/-- Formal hyperbolic $L^2(\mathbb{D}, (1 - |z|^2)^{-2}\,\mathrm{d}x\,\mathrm{d}y)$ adjointness
between `Complex.magneticRaisingOp α` and `Complex.magneticLoweringOp α` for `C^1` maps `u, v` on
`Metric.ball (0 : ℂ) 1` when either `u` or `v` is compactly supported inside `ball 0 1`. -/
theorem integral_magneticRaisingOp_mul_conj_eq (α : ℝ) {u v : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u (ball (0 : ℂ) 1)) (hv : ContDiffOn ℝ 1 v (ball (0 : ℂ) 1))
    (hsupp : (HasCompactSupport u ∧ tsupport u ⊆ ball (0 : ℂ) 1) ∨
      (HasCompactSupport v ∧ tsupport v ⊆ ball (0 : ℂ) 1)) :
    ∫ z, magneticRaisingOp α u z * conj (v z) ∂hyperbolicDiskMeasure =
      ∫ z, u z * conj (magneticLoweringOp α v z) ∂hyperbolicDiskMeasure := by
  obtain ⟨K, hK_cpt, hK_sub, hK0⟩ : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ball (0 : ℂ) 1 ∧
      ∀ z ∉ K, u z * conj (v z) = 0 := by
    rcases hsupp with ⟨hc, hts⟩ | ⟨hc, hts⟩
    · exact ⟨tsupport u, hc, hts, fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]⟩
    · exact ⟨tsupport v, hc, hts, fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]⟩
  let W : ℂ → ℂ := fun z ↦ -(((1 - ‖z‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) * (u z * conj (v z))
  have hW0 : ∀ z ∉ K, W z = 0 := fun z hz ↦ by simp [W, hK0 z hz]
  have hW_cpt : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact hK_cpt
    fun z hz ↦ by by_contra hnot; exact hz (hW0 z hnot)
  have hW_c1 : ContDiff ℝ 1 W := contDiff_iff_contDiffAt.mpr fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact (((contDiffAt_one_sub_norm_sq_rpow (-1) hz).neg).of_le (by simp)).mul
        ((hu.contDiffAt (isOpen_ball.mem_nhds hz)).mul
          (conjCLE.contDiff.contDiffAt.comp z (hv.contDiffAt (isOpen_ball.mem_nhds hz))))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (hK_cpt.isClosed.isOpen_compl.mem_nhds fun m ↦ hz (hK_sub m)) hW0)
  have hW_deriv : ∀ z ∈ ball (0 : ℂ) 1, planarWirtingerDeriv W z = ((1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) •
      (magneticRaisingOp α u z * conj (v z) - u z * conj (magneticLoweringOp α v z)) := by
    intro z hz
    have hrw_d := ((contDiffAt_one_sub_norm_sq_rpow (-1) hz).neg).differentiableAt (by simp)
    have hu_d := (hu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hv_d := (hv.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hcv_d : DifferentiableAt ℝ (fun w ↦ conj (v w)) z := conjCLE.differentiableAt.comp z hv_d
    change planarWirtingerDeriv
        (fun w ↦ -(((1 - ‖w‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) * (u w * conj (v w))) z = _
    rw [planarWirtingerDeriv_fun_mul hrw_d (hu_d.fun_mul hcv_d), planarWirtingerDeriv_neg,
      planarWirtingerDeriv_one_sub_norm_sq_rpow (-1) hz, planarWirtingerDeriv_fun_mul hu_d hcv_d,
      planarWirtingerDeriv_conj_comp, show (-1 : ℝ) - 1 = (-2 : ℝ) by norm_num]
    have hrp : (((1 - ‖z‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) =
        (((1 - ‖z‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← ofReal_mul, ← Real.rpow_add_one (one_sub_norm_sq_pos hz).ne',
        show (-2 : ℝ) + 1 = -1 by norm_num]
    rw [hrp, Complex.real_smul, magneticRaisingOp_apply, magneticLoweringOp_apply]
    simp only [map_add, map_mul, conj_ofReal]; push_cast; ring
  have hint1 := integrable_mul_conj_of_supp
    (contDiffOn_magneticRaisingOp α hu (m := 0) (by simp)).continuousOn hv.continuousOn
    (hsupp.imp_left fun ⟨hc, hts⟩ ↦ hasCompactSupport_magneticRaisingOp α hc hts)
  have hint2 := integrable_mul_conj_of_supp hu.continuousOn
    (contDiffOn_magneticLoweringOp α hv (m := 0) (by simp)).continuousOn
    (hsupp.imp_right fun ⟨hc, hts⟩ ↦ hasCompactSupport_magneticLoweringOp α hc hts)
  have hdiff : ∫ z, (magneticRaisingOp α u z * conj (v z) -
      u z * conj (magneticLoweringOp α v z)) ∂hyperbolicDiskMeasure = 0 := by
    rw [integral_hyperbolicDiskMeasure_eq]
    refine (setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ (hW_deriv z hz).symm).trans
      ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        have hev : W =ᶠ[𝓝 z] 0 := eventually_of_mem
          (hK_cpt.isClosed.isOpen_compl.mem_nhds fun m ↦ hz (hK_sub m)) hW0
        simpa using hev.planarWirtingerDeriv,
      integral_planarWirtingerDeriv_eq_zero_of_hasCompactSupport hW_c1 hW_cpt]
  exact sub_eq_zero.mp ((integral_sub hint1 hint2).symm.trans hdiff)

/-- **First Darboux factorization** of `Complex.magneticLaplacian`: on `Metric.ball (0 : ℂ) 1`, for
any `C^2` map `f`, $\mathfrak{L}_\nu f = \nabla_\nu^* \nabla_\nu f - \nu f$. -/
theorem magneticLaplacian_eq_lowering_raising (ν : ℝ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    magneticLaplacian ν f z =
      magneticLoweringOp ν (magneticRaisingOp ν f) z - (ν : ℂ) * f z := by
  have hf_at : ContDiffAt ℝ 2 f z := hf.contDiffAt (isOpen_ball.mem_nhds hz)
  have hf_d := (hf_at.of_le one_le_two).differentiableAt one_ne_zero
  have hdf_d := (hf_at.planarWirtingerDeriv (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hrad_d := (contDiff_one_sub_norm_sq_complex (k := 1)).neg.differentiable one_ne_zero z
  have hcz_d : DifferentiableAt ℝ (fun w : ℂ ↦ (ν : ℂ) * conj w) z :=
    ((contDiff_const (n := 1)).mul conjCLE.contDiff).differentiable one_ne_zero z
  rw [magneticLoweringOp_apply, magneticRaisingOp_def]; dsimp only
  rw [planarWirtingerDerivBar_add (hrad_d.fun_mul hdf_d)
      (by simpa [mul_assoc] using hcz_d.fun_mul hf_d),
    planarWirtingerDerivBar_fun_mul hrad_d hdf_d, planarWirtingerDerivBar_neg,
    planarWirtingerDerivBar_one_sub_norm_sq,
    ← planarWirtingerDeriv_planarWirtingerDerivBar_apply_comm hf_at,
    show (fun w ↦ (ν : ℂ) * conj w * f w) = fun w ↦ ((ν : ℂ) * conj w) * f w from rfl,
    planarWirtingerDerivBar_fun_mul hcz_d hf_d, planarWirtingerDerivBar_const_mul,
    planarWirtingerDerivBar_conj, magneticLaplacian_apply]
  have hzz : z * conj z = (‖z‖ : ℂ) ^ 2 := by rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
  push_cast; linear_combination -(((ν : ℂ) ^ 2 + (ν : ℂ)) * f z) * hzz

/-- **Second Darboux factorization** of `Complex.magneticLaplacian`: on `Metric.ball (0 : ℂ) 1`,
for any `C^2` map `f`, $\mathfrak{L}_\nu f = \nabla_{\nu - 1} \nabla_{\nu - 1}^* f + \nu f$. -/
theorem magneticLaplacian_eq_raising_lowering (ν : ℝ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    magneticLaplacian ν f z =
      magneticRaisingOp (ν - 1) (magneticLoweringOp (ν - 1) f) z + (ν : ℂ) * f z := by
  have hf_at : ContDiffAt ℝ 2 f z := hf.contDiffAt (isOpen_ball.mem_nhds hz)
  have hf_d := (hf_at.of_le one_le_two).differentiableAt one_ne_zero
  have hdfbar_d :=
    (hf_at.planarWirtingerDerivBar (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hrad_d := (contDiff_one_sub_norm_sq_complex (k := 1)).differentiable one_ne_zero z
  have hw_d : DifferentiableAt ℝ (fun w : ℂ ↦ ((ν - 1 + 1 : ℝ) : ℂ) * w) z :=
    ((contDiff_const (n := 1)).mul contDiff_id).differentiable one_ne_zero z
  rw [magneticRaisingOp_apply, magneticLoweringOp_def]; dsimp only
  rw [planarWirtingerDeriv_add (hrad_d.fun_mul hdfbar_d)
      (by simpa [mul_assoc] using hw_d.fun_mul hf_d),
    planarWirtingerDeriv_fun_mul hrad_d hdfbar_d, planarWirtingerDeriv_one_sub_norm_sq,
    planarWirtingerDeriv_fun_mul hw_d hf_d, planarWirtingerDeriv_const_mul, planarWirtingerDeriv_id,
    magneticLaplacian_apply]
  have hzz : conj z * z = (‖z‖ : ℂ) ^ 2 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq]; push_cast; rfl
  push_cast; linear_combination -(((ν : ℂ) ^ 2 - (ν : ℂ)) * f z) * hzz

/-- Formal hyperbolic $L^2$ symmetry of `Complex.magneticLaplacian` for `C^2` maps `u, v` on
`Metric.ball (0 : ℂ) 1` when either `u` or `v` is compactly supported inside `ball 0 1`. -/
theorem integral_magneticLaplacian_mul_conj_eq (ν : ℝ) {u v : ℂ → ℂ}
    (hu : ContDiffOn ℝ 2 u (ball (0 : ℂ) 1)) (hv : ContDiffOn ℝ 2 v (ball (0 : ℂ) 1))
    (hsupp : (HasCompactSupport u ∧ tsupport u ⊆ ball (0 : ℂ) 1) ∨
      (HasCompactSupport v ∧ tsupport v ⊆ ball (0 : ℂ) 1)) :
    ∫ z, magneticLaplacian ν u z * conj (v z) ∂hyperbolicDiskMeasure =
      ∫ z, u z * conj (magneticLaplacian ν v z) ∂hyperbolicDiskMeasure := by
  have hru_c1 := contDiffOn_magneticRaisingOp ν hu (m := 1) (by norm_num)
  have hrv_c1 := contDiffOn_magneticRaisingOp ν hv (m := 1) (by norm_num)
  have hadj1 := integral_magneticRaisingOp_mul_conj_eq ν (hu.of_le one_le_two) hrv_c1
    (hsupp.imp_right fun ⟨hc, hts⟩ ↦ hasCompactSupport_magneticRaisingOp ν hc hts)
  have hadj2_conj := congrArg conj (integral_magneticRaisingOp_mul_conj_eq ν (hv.of_le one_le_two)
    hru_c1 (hsupp.symm.imp_right fun ⟨hc, hts⟩ ↦ hasCompactSupport_magneticRaisingOp ν hc hts))
  rw [← integral_conj, ← integral_conj] at hadj2_conj
  have hadj2 : ∫ z, magneticLoweringOp ν (magneticRaisingOp ν u) z * conj (v z)
        ∂hyperbolicDiskMeasure =
      ∫ z, magneticRaisingOp ν u z * conj (magneticRaisingOp ν v z) ∂hyperbolicDiskMeasure :=
    (integral_congr_ae (Eventually.of_forall fun z ↦ by simp [mul_comm])).trans
      (hadj2_conj.symm.trans (integral_congr_ae (Eventually.of_forall fun z ↦ by simp [mul_comm])))
  have hint_lu := integrable_mul_conj_of_supp
    (contDiffOn_magneticLoweringOp ν hru_c1 (m := 0) (by simp)).continuousOn hv.continuousOn
    (hsupp.imp_left fun ⟨hc, hts⟩ ↦
      let ⟨hc', hts'⟩ := hasCompactSupport_magneticRaisingOp ν hc hts
      hasCompactSupport_magneticLoweringOp ν hc' hts')
  have hint_lv := integrable_mul_conj_of_supp hu.continuousOn
    (contDiffOn_magneticLoweringOp ν hrv_c1 (m := 0) (by simp)).continuousOn
    (hsupp.imp_right fun ⟨hc, hts⟩ ↦
      let ⟨hc', hts'⟩ := hasCompactSupport_magneticRaisingOp ν hc hts
      hasCompactSupport_magneticLoweringOp ν hc' hts')
  have hint_uv := (integrable_mul_conj_of_supp hu.continuousOn hv.continuousOn hsupp).const_mul
    (ν : ℂ)
  have hLHS : ∫ z, magneticLaplacian ν u z * conj (v z) ∂hyperbolicDiskMeasure =
      (∫ z, magneticLoweringOp ν (magneticRaisingOp ν u) z * conj (v z) ∂hyperbolicDiskMeasure) -
        ∫ z, (ν : ℂ) * (u z * conj (v z)) ∂hyperbolicDiskMeasure := by
    rw [← integral_sub hint_lu hint_uv]
    refine integral_congr_ae (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ ?_)
    dsimp only; rw [magneticLaplacian_eq_lowering_raising ν hu hz]; ring
  have hRHS : ∫ z, u z * conj (magneticLaplacian ν v z) ∂hyperbolicDiskMeasure =
      (∫ z, u z * conj (magneticLoweringOp ν (magneticRaisingOp ν v) z) ∂hyperbolicDiskMeasure) -
        ∫ z, (ν : ℂ) * (u z * conj (v z)) ∂hyperbolicDiskMeasure := by
    rw [← integral_sub hint_lv hint_uv]
    refine integral_congr_ae (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ ?_)
    dsimp only; rw [magneticLaplacian_eq_lowering_raising ν hv hz, map_sub, map_mul, conj_ofReal]
    ring
  rw [hLHS, hRHS, hadj2, hadj1]

/-- Additivity of `Complex.magneticRaisingOp α` at an `ℝ`-differentiable point `z`. -/
theorem magneticRaisingOp_add (α : ℝ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    magneticRaisingOp α (fun w ↦ f w + g w) z =
      magneticRaisingOp α f z + magneticRaisingOp α g z := by
  simp only [magneticRaisingOp_apply, planarWirtingerDeriv_add hf hg]; ring

/-- Complex scalar homogeneity of `Complex.magneticRaisingOp α`. -/
theorem magneticRaisingOp_const_mul (α : ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    magneticRaisingOp α (fun w ↦ c * f w) z = c * magneticRaisingOp α f z := by
  simp only [magneticRaisingOp_apply, planarWirtingerDeriv_const_mul]; ring

/-- Additivity of `Complex.magneticLoweringOp α` at an `ℝ`-differentiable point `z`. -/
theorem magneticLoweringOp_add (α : ℝ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    magneticLoweringOp α (fun w ↦ f w + g w) z =
      magneticLoweringOp α f z + magneticLoweringOp α g z := by
  simp only [magneticLoweringOp_apply, planarWirtingerDerivBar_add hf hg]; ring

/-- Complex scalar homogeneity of `Complex.magneticLoweringOp α`. -/
theorem magneticLoweringOp_const_mul (α : ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    magneticLoweringOp α (fun w ↦ c * f w) z = c * magneticLoweringOp α f z := by
  simp only [magneticLoweringOp_apply, planarWirtingerDerivBar_const_mul]; ring

/-- Additivity of `Complex.magneticLaplacian ν` for `C^2` maps `f, g` on `Metric.ball (0 : ℂ) 1`. -/
theorem magneticLaplacian_add (ν : ℝ) {f g : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f (ball (0 : ℂ) 1)) (hg : ContDiffOn ℝ 2 g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    magneticLaplacian ν (fun w ↦ f w + g w) z =
      magneticLaplacian ν f z + magneticLaplacian ν g z := by
  have hev : magneticRaisingOp ν (fun w ↦ f w + g w) =ᶠ[𝓝 z]
      fun w ↦ magneticRaisingOp ν f w + magneticRaisingOp ν g w :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ magneticRaisingOp_add ν
      (((hf.of_le one_le_two).contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero)
      (((hg.of_le one_le_two).contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero)
  rw [magneticLaplacian_eq_lowering_raising ν (hf.add hg) hz, magneticLoweringOp_congr_nhds hev,
    magneticLoweringOp_add ν
      (((contDiffOn_magneticRaisingOp ν hf (m := 1) (by norm_num)).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero)
      (((contDiffOn_magneticRaisingOp ν hg (m := 1) (by norm_num)).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero),
    magneticLaplacian_eq_lowering_raising ν hf hz,
    magneticLaplacian_eq_lowering_raising ν hg hz]; ring

/-- Complex scalar homogeneity of `Complex.magneticLaplacian ν`. -/
theorem magneticLaplacian_const_mul (ν : ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    magneticLaplacian ν (fun w ↦ c * f w) z = c * magneticLaplacian ν f z := by
  rw [magneticLaplacian_apply, magneticLaplacian_apply,
    show planarWirtingerDerivBar (fun w ↦ c * f w) = fun w ↦ c * planarWirtingerDerivBar f w
      from funext (planarWirtingerDerivBar_const_mul c f),
    planarWirtingerDeriv_const_mul, planarWirtingerDeriv_const_mul]; ring

/-- **Raising intertwining relation** for `Complex.magneticLaplacian`: for `C^3` maps `f` on
`Metric.ball (0 : ℂ) 1` and `z ∈ ball 0 1`,
$\mathfrak{L}_\nu (\nabla_{\nu - 1} f)(z) =
\nabla_{\nu - 1} (\mathfrak{L}_{\nu - 1} f + (2\nu - 1) f)(z)$. -/
theorem magneticLaplacian_magneticRaisingOp (ν : ℝ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 3 f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    magneticLaplacian ν (magneticRaisingOp (ν - 1) f) z = magneticRaisingOp (ν - 1)
      (fun w ↦ magneticLaplacian (ν - 1) f w + ((2 * ν - 1 : ℝ) : ℂ) * f w) z := by
  rw [magneticLaplacian_eq_raising_lowering ν
    (contDiffOn_magneticRaisingOp (ν - 1) hf (by norm_num)) hz]
  have hev : magneticLoweringOp (ν - 1) (magneticRaisingOp (ν - 1) f) =ᶠ[𝓝 z]
      fun w ↦ magneticLaplacian (ν - 1) f w + ((ν - 1 : ℝ) : ℂ) * f w :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
      dsimp only; rw [magneticLaplacian_eq_lowering_raising (ν - 1) (hf.of_le (by norm_num)) hw]
      ring
  have hLf_d := ((contDiffOn_magneticLaplacian (ν - 1) hf (m := 1) (by norm_num)).contDiffAt
    (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  have hf_d := ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
    (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  rw [magneticRaisingOp_congr_nhds hev, magneticRaisingOp_add (ν - 1) hLf_d (hf_d.const_mul _),
    magneticRaisingOp_add (ν - 1) hLf_d (hf_d.const_mul _),
    magneticRaisingOp_const_mul, magneticRaisingOp_const_mul]; push_cast; ring

/-- **Lowering intertwining relation** for `Complex.magneticLaplacian`: for `C^3` maps `f` on
`Metric.ball (0 : ℂ) 1` and `z ∈ ball 0 1`,
$\mathfrak{L}_{\nu - 1} (\nabla_{\nu - 1}^* f)(z) =
\nabla_{\nu - 1}^* (\mathfrak{L}_\nu f - (2\nu - 1) f)(z)$. -/
theorem magneticLaplacian_magneticLoweringOp (ν : ℝ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 3 f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    magneticLaplacian (ν - 1) (magneticLoweringOp (ν - 1) f) z = magneticLoweringOp (ν - 1)
      (fun w ↦ magneticLaplacian ν f w - ((2 * ν - 1 : ℝ) : ℂ) * f w) z := by
  rw [magneticLaplacian_eq_lowering_raising (ν - 1)
    (contDiffOn_magneticLoweringOp (ν - 1) hf (by norm_num)) hz]
  have hev : magneticRaisingOp (ν - 1) (magneticLoweringOp (ν - 1) f) =ᶠ[𝓝 z]
      fun w ↦ magneticLaplacian ν f w + (-(ν : ℂ) * f w) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
      dsimp only; rw [magneticLaplacian_eq_raising_lowering ν (hf.of_le (by norm_num)) hw]; ring
  have hLf_d := ((contDiffOn_magneticLaplacian ν hf (m := 1) (by norm_num)).contDiffAt
    (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  have hf_d := ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt
    (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  rw [magneticLoweringOp_congr_nhds hev,
    show (fun w ↦ magneticLaplacian ν f w - ((2 * ν - 1 : ℝ) : ℂ) * f w) =
      fun w ↦ magneticLaplacian ν f w + (-((2 * ν - 1 : ℝ) : ℂ) * f w) from funext fun _ ↦ by ring,
    magneticLoweringOp_add (ν - 1) hLf_d (hf_d.const_mul _),
    magneticLoweringOp_add (ν - 1) hLf_d (hf_d.const_mul _),
    magneticLoweringOp_const_mul, magneticLoweringOp_const_mul]; push_cast; ring

/-- The `m`-fold shifted magnetic raising operator
$\nabla_m^\nu = \nabla_{\nu - 1} \circ \nabla_{\nu - 2} \circ \cdots \circ \nabla_{\nu - m}$. -/
noncomputable def iteratedMagneticRaisingOp (ν : ℝ) : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, f => f
  | m + 1, f => magneticRaisingOp (ν - 1) (iteratedMagneticRaisingOp (ν - 1) m f)

/-- Zero-step identity for `Complex.iteratedMagneticRaisingOp`. -/
@[simp, grind =]
theorem iteratedMagneticRaisingOp_zero (ν : ℝ) (f : ℂ → ℂ) : iteratedMagneticRaisingOp ν 0 f = f :=
  rfl

/-- Left-step recursion $\nabla_{m + 1}^\nu f = \nabla_{\nu - 1} (\nabla_m^{\nu - 1} f)$. -/
theorem iteratedMagneticRaisingOp_succ (ν : ℝ) (m : ℕ) (f : ℂ → ℂ) :
    iteratedMagneticRaisingOp ν (m + 1) f =
      magneticRaisingOp (ν - 1) (iteratedMagneticRaisingOp (ν - 1) m f) := rfl

/-- Right-step recursion $\nabla_{m + 1}^\nu f = \nabla_m^\nu (\nabla_{\nu - m - 1} f)$. -/
theorem iteratedMagneticRaisingOp_succ_right (ν : ℝ) (m : ℕ) (f : ℂ → ℂ) :
    iteratedMagneticRaisingOp ν (m + 1) f =
      iteratedMagneticRaisingOp ν m (magneticRaisingOp (ν - (m : ℝ) - 1) f) := by
  induction m generalizing ν with
  | zero => simp [iteratedMagneticRaisingOp_succ]
  | succ m ih =>
    rw [iteratedMagneticRaisingOp_succ, ih (ν - 1), ← iteratedMagneticRaisingOp_succ]
    congr 2; push_cast; ring

/-- Smoothness (`ContDiffOn ℝ ∞`) on `Metric.ball (0 : ℂ) 1` is preserved by
`Complex.iteratedMagneticRaisingOp ν m`. -/
theorem contDiffOn_iteratedMagneticRaisingOp (ν : ℝ) (m : ℕ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : ℂ) 1)) :
    ContDiffOn ℝ ∞ (iteratedMagneticRaisingOp ν m f) (ball (0 : ℂ) 1) := by
  induction m generalizing ν with
  | zero => exact hf
  | succ m ih => exact contDiffOn_magneticRaisingOp (ν - 1) (ih (ν - 1)) (by simp)

private lemma eqOn_iteratedMagneticRaisingOp (ν : ℝ) (m : ℕ) {f₁ f₂ : ℂ → ℂ}
    (h : EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    EqOn (iteratedMagneticRaisingOp ν m f₁) (iteratedMagneticRaisingOp ν m f₂)
      (ball (0 : ℂ) 1) := by
  induction m generalizing ν with
  | zero => exact h
  | succ m ih =>
    intro z hz
    exact magneticRaisingOp_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) (ih (ν - 1)))

private lemma iteratedMagneticRaisingOp_add_eqOn (ν : ℝ) (m : ℕ) {f g : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : ℂ) 1)) (hg : ContDiffOn ℝ ∞ g (ball (0 : ℂ) 1)) :
    EqOn (iteratedMagneticRaisingOp ν m (fun w ↦ f w + g w))
      (fun w ↦ iteratedMagneticRaisingOp ν m f w + iteratedMagneticRaisingOp ν m g w)
      (ball (0 : ℂ) 1) := by
  induction m generalizing ν with
  | zero => exact fun _ _ ↦ rfl
  | succ m ih =>
    intro z hz
    rw [iteratedMagneticRaisingOp_succ,
      magneticRaisingOp_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) (ih (ν - 1)))]
    exact magneticRaisingOp_add (ν - 1)
      (((contDiffOn_iteratedMagneticRaisingOp (ν - 1) m hf).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      (((contDiffOn_iteratedMagneticRaisingOp (ν - 1) m hg).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))

private lemma iteratedMagneticRaisingOp_const_mul (ν : ℝ) (m : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    iteratedMagneticRaisingOp ν m (fun w ↦ c * f w) =
      fun w ↦ c * iteratedMagneticRaisingOp ν m f w := by
  induction m generalizing ν with
  | zero => rfl
  | succ m ih =>
    ext z; rw [iteratedMagneticRaisingOp_succ, ih (ν - 1), magneticRaisingOp_const_mul]; rfl

/-- **Iterated magnetic intertwining identity**: for any `C^∞` map `f` on `Metric.ball (0 : ℂ) 1`
and `z ∈ ball 0 1`,
$\mathfrak{L}_\nu (\nabla_m^\nu f)(z) =
\nabla_m^\nu (\mathfrak{L}_{\nu - m} f + m (2\nu - m) f)(z)$. -/
theorem magneticLaplacian_iteratedMagneticRaisingOp (ν : ℝ) (m : ℕ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    magneticLaplacian ν (iteratedMagneticRaisingOp ν m f) z = iteratedMagneticRaisingOp ν m
      (fun w ↦ magneticLaplacian (ν - (m : ℝ)) f w +
        (((m : ℝ) * (2 * ν - (m : ℝ)) : ℝ) : ℂ) * f w) z := by
  induction m generalizing ν z with
  | zero => simp
  | succ m ih =>
    have hfm := contDiffOn_iteratedMagneticRaisingOp (ν - 1) m hf
    rw [iteratedMagneticRaisingOp_succ,
      magneticLaplacian_magneticRaisingOp ν (hfm.of_le (by simp)) hz]
    have hLf := contDiffOn_magneticLaplacian (ν - 1 - (m : ℝ)) hf (m := ∞) (by simp)
    have heq : EqOn
        (fun w ↦ magneticLaplacian (ν - 1) (iteratedMagneticRaisingOp (ν - 1) m f) w +
          ((2 * ν - 1 : ℝ) : ℂ) * iteratedMagneticRaisingOp (ν - 1) m f w)
        (iteratedMagneticRaisingOp (ν - 1) m
          (fun w ↦ magneticLaplacian (ν - ((m + 1 : ℕ) : ℝ)) f w +
            ((((m + 1 : ℕ) : ℝ) * (2 * ν - ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * f w))
        (ball (0 : ℂ) 1) := fun w hw ↦ by
      dsimp only; rw [ih (ν - 1) hw]
      have hlin := iteratedMagneticRaisingOp_add_eqOn (ν - 1) m
        (f := fun u ↦ magneticLaplacian (ν - 1 - (m : ℝ)) f u +
          (((m : ℝ) * (2 * (ν - 1) - (m : ℝ)) : ℝ) : ℂ) * f u)
        (g := fun u ↦ ((2 * ν - 1 : ℝ) : ℂ) * f u)
        (hLf.add (contDiffOn_const.mul hf)) (contDiffOn_const.mul hf) hw
      rw [iteratedMagneticRaisingOp_const_mul] at hlin; dsimp only at hlin; rw [← hlin]
      refine eqOn_iteratedMagneticRaisingOp (ν - 1) m (fun u _ ↦ ?_) hw
      rw [show ν - 1 - (m : ℝ) = ν - ((m + 1 : ℕ) : ℝ) by push_cast; ring]; push_cast; ring
    rw [magneticRaisingOp_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq),
      ← iteratedMagneticRaisingOp_succ]

/-- **Lowest-eigenvalue lifting**: if `f` is smooth on `Metric.ball (0 : ℂ) 1` and satisfies
$\mathfrak{L}_{\nu - m} f = (\nu - m) f$ on `ball 0 1`, then $\nabla_m^\nu f$ satisfies
$\mathfrak{L}_\nu (\nabla_m^\nu f) = \lambda_{\nu, m} \nabla_m^\nu f$ on `ball 0 1`. -/
theorem magneticLaplacian_iteratedMagneticRaisingOp_of_eigenfunction (ν : ℝ) (m : ℕ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (ball (0 : ℂ) 1))
    (heig : ∀ w ∈ ball (0 : ℂ) 1,
      magneticLaplacian (ν - (m : ℝ)) f w = ((ν - (m : ℝ) : ℝ) : ℂ) * f w)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    magneticLaplacian ν (iteratedMagneticRaisingOp ν m f) z =
      (magneticEigenvalue ν m : ℂ) * iteratedMagneticRaisingOp ν m f z := by
  rw [magneticLaplacian_iteratedMagneticRaisingOp ν m hf hz]
  have heq : EqOn
      (fun w ↦
        magneticLaplacian (ν - (m : ℝ)) f w + (((m : ℝ) * (2 * ν - (m : ℝ)) : ℝ) : ℂ) * f w)
      (fun w ↦ (magneticEigenvalue ν m : ℂ) * f w) (ball (0 : ℂ) 1) := fun w hw ↦ by
    dsimp only; rw [heig w hw, magneticEigenvalue_def]; push_cast; ring
  rw [eqOn_iteratedMagneticRaisingOp ν m heq hz, iteratedMagneticRaisingOp_const_mul]

private lemma iterate_planarWirtingerDeriv_one_sub_norm_sq_mul (m : ℕ) {H : ℂ → ℂ}
    (hH : ContDiffOn ℝ ∞ H (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (planarWirtingerDeriv^[m + 1] (fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * H w)) z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (planarWirtingerDeriv^[m + 1] H) z -
        ((m + 1 : ℕ) : ℂ) * conj z * (planarWirtingerDeriv^[m] H) z := by
  induction m generalizing z with
  | zero =>
    simp only [Function.iterate_one, Function.iterate_zero_apply, Nat.zero_add, Nat.cast_one]
    rw [planarWirtingerDeriv_fun_mul
        ((contDiff_one_sub_norm_sq_complex (k := 1)).differentiable one_ne_zero z)
        ((hH.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)),
      planarWirtingerDeriv_one_sub_norm_sq]; ring
  | succ m ih =>
    have hev : planarWirtingerDeriv^[m + 1] (fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * H w) =ᶠ[𝓝 z]
        fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (planarWirtingerDeriv^[m + 1] H) w +
          (-(((m + 1 : ℕ) : ℂ) * conj w) * (planarWirtingerDeriv^[m] H) w) :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by rw [ih hw]; ring
    have h1_d := (contDiff_one_sub_norm_sq_complex (k := 1)).differentiable one_ne_zero z
    have hHm1_d := ((hH.iterate_planarWirtingerDeriv_of_isOpen isOpen_ball (m + 1)).contDiffAt
      (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hHm_d := ((hH.iterate_planarWirtingerDeriv_of_isOpen isOpen_ball m).contDiffAt
      (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hcz_d : DifferentiableAt ℝ (fun w : ℂ ↦ -(((m + 1 : ℕ) : ℂ) * conj w)) z :=
      (((contDiff_const (n := 1)).mul conjCLE.contDiff).neg).differentiable one_ne_zero z
    rw [Function.iterate_succ_apply' planarWirtingerDeriv (m + 1), hev.planarWirtingerDeriv,
      planarWirtingerDeriv_add (h1_d.fun_mul hHm1_d) (hcz_d.fun_mul hHm_d),
      planarWirtingerDeriv_fun_mul h1_d hHm1_d, planarWirtingerDeriv_one_sub_norm_sq,
      planarWirtingerDeriv_fun_mul hcz_d hHm_d, planarWirtingerDeriv_neg,
      planarWirtingerDeriv_const_mul, planarWirtingerDeriv_conj,
      ← Function.iterate_succ_apply' planarWirtingerDeriv m,
      ← Function.iterate_succ_apply' planarWirtingerDeriv (m + 1)]
    push_cast; ring

private lemma magneticRaisingOp_rpow_mul_iterate_planarWirtingerDeriv (μ : ℝ) (m : ℕ) {H : ℂ → ℂ}
    (hH : ContDiffOn ℝ ∞ H (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    magneticRaisingOp (μ + (m : ℝ))
        (fun w ↦ (((1 - ‖w‖ ^ 2) ^ (1 - μ) : ℝ) : ℂ) * (planarWirtingerDeriv^[m] H) w) z =
      -(((1 - ‖z‖ ^ 2) ^ (1 - μ) : ℝ) : ℂ) *
        (planarWirtingerDeriv^[m + 1] (fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * H w)) z := by
  have hr_d := (contDiffAt_one_sub_norm_sq_rpow (1 - μ) hz).differentiableAt (by simp)
  have hHm_d := ((hH.iterate_planarWirtingerDeriv_of_isOpen isOpen_ball m).contDiffAt
    (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  rw [magneticRaisingOp_apply, planarWirtingerDeriv_fun_mul hr_d hHm_d,
    planarWirtingerDeriv_one_sub_norm_sq_rpow (1 - μ) hz,
    ← Function.iterate_succ_apply' planarWirtingerDeriv m,
    iterate_planarWirtingerDeriv_one_sub_norm_sq_mul m hH hz]
  have hrp : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (((1 - ‖z‖ ^ 2) ^ (1 - μ - 1) : ℝ) : ℂ) =
      (((1 - ‖z‖ ^ 2) ^ (1 - μ) : ℝ) : ℂ) := by
    rw [← ofReal_mul, mul_comm, ← Real.rpow_add_one (one_sub_norm_sq_pos hz).ne', sub_add_cancel]
  push_cast at hrp ⊢
  linear_combination ((1 - (μ : ℂ)) * conj z * (planarWirtingerDeriv^[m] H) z) * hrp

/-- **Iterated raising weight factorization** on `Metric.ball (0 : ℂ) 1`:
$\nabla_m^\nu (g \cdot (1 - |z|^2)^{\nu - m}) =
(-1)^m (1 - |z|^2)^{1 - \nu + m} \partial_z^m (g \cdot (1 - |z|^2)^{2\nu - m - 1})$. -/
theorem iteratedMagneticRaisingOp_mul_one_sub_norm_sq_rpow (ν : ℝ) (m : ℕ) {g : ℂ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedMagneticRaisingOp ν m
        (fun w ↦ g w * (((1 - ‖w‖ ^ 2) ^ (ν - (m : ℝ)) : ℝ) : ℂ)) z =
      (-1 : ℂ) ^ m * (((1 - ‖z‖ ^ 2) ^ (1 - ν + (m : ℝ)) : ℝ) : ℂ) *
        (planarWirtingerDeriv^[m]
          (fun w ↦ g w * (((1 - ‖w‖ ^ 2) ^ (2 * ν - (m : ℝ) - 1) : ℝ) : ℂ))) z := by
  induction m generalizing ν z with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, add_zero, iteratedMagneticRaisingOp_zero, pow_zero,
      one_mul, Function.iterate_zero_apply]
    rw [mul_left_comm (((1 - ‖z‖ ^ 2) ^ (1 - ν) : ℝ) : ℂ), ← ofReal_mul,
      ← Real.rpow_add (one_sub_norm_sq_pos hz), show 1 - ν + (2 * ν - 1) = ν by ring]
  | succ m ih =>
    let H : ℂ → ℂ := fun w ↦ g w * (((1 - ‖w‖ ^ 2) ^ (2 * (ν - 1) - (m : ℝ) - 1) : ℝ) : ℂ)
    have hH : ContDiffOn ℝ ∞ H (ball (0 : ℂ) 1) := hg.mul (contDiffOn_one_sub_norm_sq_rpow _)
    have hev_in : iteratedMagneticRaisingOp (ν - 1) m
        (fun w ↦ g w * (((1 - ‖w‖ ^ 2) ^ (ν - ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) =ᶠ[𝓝 z]
        fun w ↦ (-1 : ℂ) ^ m * ((((1 - ‖w‖ ^ 2) ^ (1 - (ν - (m : ℝ) - 1)) : ℝ) : ℂ) *
          (planarWirtingerDeriv^[m] H) w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [show ν - ((m + 1 : ℕ) : ℝ) = (ν - 1) - (m : ℝ) by push_cast; ring, ih (ν - 1) hw,
        show 1 - (ν - 1) + (m : ℝ) = 1 - (ν - (m : ℝ) - 1) by ring, mul_assoc]
    have hev_out : (fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * H w) =ᶠ[𝓝 z]
        fun w ↦ g w * (((1 - ‖w‖ ^ 2) ^ (2 * ν - ((m + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      dsimp only [H]; rw [mul_left_comm, ← ofReal_mul, mul_comm (1 - ‖w‖ ^ 2),
        ← Real.rpow_add_one (one_sub_norm_sq_pos hw).ne',
        show 2 * (ν - 1) - (m : ℝ) - 1 + 1 = 2 * ν - ((m + 1 : ℕ) : ℝ) - 1 by push_cast; ring]
    rw [iteratedMagneticRaisingOp_succ, magneticRaisingOp_congr_nhds hev_in,
      magneticRaisingOp_const_mul, show ν - 1 = (ν - (m : ℝ) - 1) + (m : ℝ) by ring,
      magneticRaisingOp_rpow_mul_iterate_planarWirtingerDeriv (ν - (m : ℝ) - 1) m hH hz,
      hev_out.iterate_planarWirtingerDeriv (m + 1), pow_succ,
      show 1 - (ν - (m : ℝ) - 1) = 1 - ν + ((m + 1 : ℕ) : ℝ) by push_cast; ring]; ring

end LadderOperators

/-! ### 3. Smooth Logarithmic Hyperbolic Cutoff and Global $L^2(\mu_h)$ Integration by Parts -/

section HyperbolicCutoff

private noncomputable def cutoffRadius (k : ℕ) : ℝ :=
  Real.sqrt (1 - Real.exp (-2 * ((k : ℝ) + 1)))

private lemma cutoffRadius_lt_one (k : ℕ) : cutoffRadius k < 1 := by
  have hexp_pos := Real.exp_pos (-2 * ((k : ℝ) + 1))
  have hexp_lt := Real.exp_lt_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k] :
    -2 * ((k : ℝ) + 1) < 0)
  rw [cutoffRadius]; conv_rhs => rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

private noncomputable def hyperbolicLogCutoffReal (k : ℕ) (z : ℂ) : ℝ :=
  (ball (0 : ℂ) 1).indicator
    (fun w ↦ Real.smoothTransition (2 + ((k : ℝ) + 1)⁻¹ * Real.log (1 - ‖w‖ ^ 2))) z

private noncomputable def hyperbolicLogCutoff (k : ℕ) (z : ℂ) : ℂ :=
  (hyperbolicLogCutoffReal k z : ℂ)

private lemma conj_hyperbolicLogCutoff (k : ℕ) (z : ℂ) :
    conj (hyperbolicLogCutoff k z) = hyperbolicLogCutoff k z := by simp [hyperbolicLogCutoff]

private lemma norm_hyperbolicLogCutoff_le_one (k : ℕ) (z : ℂ) : ‖hyperbolicLogCutoff k z‖ ≤ 1 := by
  rw [hyperbolicLogCutoff, norm_real, Real.norm_eq_abs, hyperbolicLogCutoffReal]
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem hz]; exact Real.smoothTransition.abs_le_one _
  · simp [indicator_of_notMem hz]

private lemma hyperbolicLogCutoff_eq_zero_of_notMem_closedBall (k : ℕ) {z : ℂ}
    (hz : z ∉ closedBall (0 : ℂ) (cutoffRadius k)) : hyperbolicLogCutoff k z = 0 := by
  rw [hyperbolicLogCutoff, ofReal_eq_zero, hyperbolicLogCutoffReal]
  by_cases hzb : z ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem hzb]
    have hexp_lt := Real.exp_lt_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      -2 * ((k : ℝ) + 1) < 0)
    have hgt : cutoffRadius k < ‖z‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hz)
    have hsq : 1 - Real.exp (-2 * ((k : ℝ) + 1)) < ‖z‖ ^ 2 := by
      have h1 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
      rwa [cutoffRadius, Real.sq_sqrt (by linarith)] at h1
    have hlog : Real.log (1 - ‖z‖ ^ 2) < -2 * ((k : ℝ) + 1) := by
      rw [← Real.log_exp (-2 * ((k : ℝ) + 1))]
      exact Real.log_lt_log (one_sub_norm_sq_pos hzb) (by linarith)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmul := mul_lt_mul_of_pos_left hlog (inv_pos.mpr hk_pos)
    rw [show ((k : ℝ) + 1)⁻¹ * (-2 * ((k : ℝ) + 1)) = -2 by field_simp [hk_pos.ne']] at hmul
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · exact indicator_of_notMem hzb _

private lemma hasCompactSupport_hyperbolicLogCutoff (k : ℕ) :
    HasCompactSupport (hyperbolicLogCutoff k) ∧
      tsupport (hyperbolicLogCutoff k) ⊆ ball (0 : ℂ) 1 := by
  have hsupp : support (hyperbolicLogCutoff k) ⊆ closedBall (0 : ℂ) (cutoffRadius k) := fun z hz ↦
    by by_contra hnot; exact hz (hyperbolicLogCutoff_eq_zero_of_notMem_closedBall k hnot)
  exact ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) _) hsupp,
    (closure_minimal hsupp isClosed_closedBall).trans
      (closedBall_subset_ball (cutoffRadius_lt_one k))⟩

private lemma contDiff_hyperbolicLogCutoff (k : ℕ) :
    ContDiff ℝ ∞ (hyperbolicLogCutoff k) := contDiff_iff_contDiffAt.mpr fun z ↦ by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · have hlog_at : ContDiffAt ℝ ∞ (fun w : ℂ ↦ Real.log (1 - ‖w‖ ^ 2)) z :=
      ((contDiff_const.sub contDiff_norm_sq_real).contDiffAt).log (one_sub_norm_sq_pos hz).ne'
    have hinner : ContDiffAt ℝ ∞
        (fun w : ℂ ↦ ofReal (Real.smoothTransition
          (2 + ((k : ℝ) + 1)⁻¹ * Real.log (1 - ‖w‖ ^ 2)))) z :=
      ofRealCLM.contDiff.contDiffAt.comp z (Real.smoothTransition.contDiff.contDiffAt.comp z
        (contDiffAt_const.add (contDiffAt_const.mul hlog_at)))
    refine hinner.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp [hyperbolicLogCutoff, hyperbolicLogCutoffReal, indicator_of_mem hw]
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (eventually_of_mem
      (isClosed_closedBall.isOpen_compl.mem_nhds fun m ↦
        hz (closedBall_subset_ball (cutoffRadius_lt_one k) m))
      fun w hw ↦ hyperbolicLogCutoff_eq_zero_of_notMem_closedBall k hw)

private lemma tendsto_hyperbolicLogCutoff {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun k : ℕ ↦ hyperbolicLogCutoff k z) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (-Real.log (1 - ‖z‖ ^ 2))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hge : -(k : ℝ) - 1 ≤ Real.log (1 - ‖z‖ ^ 2) := by
    linarith [show (N : ℝ) ≤ k from Nat.cast_le.mpr hk]
  have hmul := mul_le_mul_of_nonneg_left hge (inv_pos.mpr hk_pos).le
  rw [show ((k : ℝ) + 1)⁻¹ * (-(k : ℝ) - 1) = -1 by field_simp [hk_pos.ne']; ring] at hmul
  rw [hyperbolicLogCutoff, hyperbolicLogCutoffReal, indicator_of_mem hz,
    Real.smoothTransition.one_of_one_le (by linarith), ofReal_one]

private lemma tendsto_integral_hyperbolicLogCutoff_mul {F : ℂ → ℂ}
    (hF : Integrable F hyperbolicDiskMeasure) :
    Tendsto (fun k : ℕ ↦ ∫ z, hyperbolicLogCutoff k z * F z ∂hyperbolicDiskMeasure)
      atTop (𝓝 (∫ z, F z ∂hyperbolicDiskMeasure)) := by
  refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖F z‖) (fun k ↦ ?_) hF.norm
    (fun k ↦ Eventually.of_forall fun z ↦ ?_) ?_
  · exact (contDiff_hyperbolicLogCutoff k).continuous.aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_hyperbolicLogCutoff_le_one k z)
  · filter_upwards [ae_mem_ball_hyperbolicDiskMeasure] with z hz
    simpa only [one_mul] using (tendsto_hyperbolicLogCutoff hz).mul_const (F z)

private lemma exists_norm_wirtinger_hyperbolicLogCutoff_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (k : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      (1 - ‖z‖ ^ 2) * ‖planarWirtingerDeriv (hyperbolicLogCutoff k) z‖ ≤ L / ((k : ℝ) + 1) := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨L, hL0, fun k {z} hz ↦ ?_⟩
  have hpos := one_sub_norm_sq_pos hz
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let C : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 + ((k : ℝ) + 1)⁻¹ * Real.log (1 - t))
  let c : ℝ := deriv Real.smoothTransition (2 + ((k : ℝ) + 1)⁻¹ * Real.log (1 - ‖z‖ ^ 2)) *
    (-((k : ℝ) + 1)⁻¹ * (1 - ‖z‖ ^ 2)⁻¹)
  have hCd : HasDerivAt C c (‖z‖ ^ 2) := by
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-(1 - ‖z‖ ^ 2)⁻¹) (‖z‖ ^ 2) := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log hpos.ne').comp (‖z‖ ^ 2) (hasDerivAt_one_sub_id (‖z‖ ^ 2))
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp
      (‖z‖ ^ 2) (by simpa [neg_mul, mul_neg] using (hlog.const_mul (((k : ℝ) + 1)⁻¹)).const_add 2)
  have hev : hyperbolicLogCutoff k =ᶠ[𝓝 z] fun w ↦ (C (‖w‖ ^ 2) : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp [hyperbolicLogCutoff, hyperbolicLogCutoffReal, indicator_of_mem hw, C]
  rw [hev.planarWirtingerDeriv, planarWirtingerDeriv_ofReal_comp_norm_sq hCd, norm_mul,
    norm_real, Real.norm_eq_abs, norm_conj]
  have hzn : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hderiv_le : |deriv Real.smoothTransition (2 + ((k : ℝ) + 1)⁻¹ * Real.log (1 - ‖z‖ ^ 2))| ≤
      L := by simpa [Real.norm_eq_abs] using hL _
  calc (1 - ‖z‖ ^ 2) * (|c| * ‖z‖)
      = |deriv Real.smoothTransition (2 + ((k : ℝ) + 1)⁻¹ * Real.log (1 - ‖z‖ ^ 2))| *
          ((k : ℝ) + 1)⁻¹ * ‖z‖ := by
        dsimp only [c]
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hk_pos),
          abs_of_pos (inv_pos.mpr hpos),
          show (1 - ‖z‖ ^ 2) * (|deriv Real.smoothTransition (2 + ((k : ℝ) + 1)⁻¹ *
              Real.log (1 - ‖z‖ ^ 2))| * (((k : ℝ) + 1)⁻¹ * (1 - ‖z‖ ^ 2)⁻¹) * ‖z‖) =
            |deriv Real.smoothTransition (2 + ((k : ℝ) + 1)⁻¹ * Real.log (1 - ‖z‖ ^ 2))| *
              ((k : ℝ) + 1)⁻¹ * ‖z‖ * ((1 - ‖z‖ ^ 2) * (1 - ‖z‖ ^ 2)⁻¹) by ring,
          mul_inv_cancel₀ hpos.ne', mul_one]
    _ ≤ L * ((k : ℝ) + 1)⁻¹ * 1 := by gcongr
    _ = L / ((k : ℝ) + 1) := by rw [mul_one, div_eq_mul_inv]

/-- Global hyperbolic $L^2(\mu_h)$ integration-by-parts identity between
`Complex.magneticRaisingOp α` and `Complex.magneticLoweringOp α` for `C^1` maps `u, v` on
`Metric.ball (0 : ℂ) 1` when `u`, `v`, `magneticRaisingOp α u`, and `magneticLoweringOp α v` all
lie in `MemLp _ 2 hyperbolicDiskMeasure`. -/
theorem integral_magneticRaisingOp_mul_conj_eq_of_memLp (α : ℝ) {u v : ℂ → ℂ}
    (hu : ContDiffOn ℝ 1 u (ball (0 : ℂ) 1)) (hv : ContDiffOn ℝ 1 v (ball (0 : ℂ) 1))
    (hu2 : MemLp u 2 hyperbolicDiskMeasure) (hv2 : MemLp v 2 hyperbolicDiskMeasure)
    (hru2 : MemLp (magneticRaisingOp α u) 2 hyperbolicDiskMeasure)
    (hlv2 : MemLp (magneticLoweringOp α v) 2 hyperbolicDiskMeasure) :
    ∫ z, magneticRaisingOp α u z * conj (v z) ∂hyperbolicDiskMeasure =
      ∫ z, u z * conj (magneticLoweringOp α v z) ∂hyperbolicDiskMeasure := by
  obtain ⟨L, _, hL⟩ := exists_norm_wirtinger_hyperbolicLogCutoff_le
  have hcv2 := memLp_conj_hyperbolicDiskMeasure hv2
  have hint_ruv : Integrable (fun z ↦ magneticRaisingOp α u z * conj (v z)) hyperbolicDiskMeasure :=
    hru2.integrable_mul hcv2
  have hint_ulv : Integrable (fun z ↦ u z * conj (magneticLoweringOp α v z))
      hyperbolicDiskMeasure := hu2.integrable_mul (memLp_conj_hyperbolicDiskMeasure hlv2)
  have hint_uv : Integrable (fun z ↦ ‖u z‖ * ‖v z‖) hyperbolicDiskMeasure :=
    hu2.norm.integrable_mul hv2.norm
  let u_k : ℕ → ℂ → ℂ := fun k z ↦ hyperbolicLogCutoff k z * u z
  have hadj_k : ∀ k : ℕ, ∫ z, magneticRaisingOp α (u_k k) z * conj (v z) ∂hyperbolicDiskMeasure =
      ∫ z, hyperbolicLogCutoff k z * (u z * conj (magneticLoweringOp α v z))
        ∂hyperbolicDiskMeasure := fun k ↦ by
    obtain ⟨hck, htsk⟩ := hasCompactSupport_hyperbolicLogCutoff k
    simpa only [u_k, mul_assoc] using integral_magneticRaisingOp_mul_conj_eq α
      (((contDiff_hyperbolicLogCutoff k).of_le (by simp)).contDiffOn.mul hu) hv
      (Or.inl ⟨hck.mul_right, tsupport_mul_subset_left.trans htsk⟩)
  have herr_pt : ∀ (k : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      ‖-((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv (hyperbolicLogCutoff k) z *
        u z * conj (v z)‖ ≤ (L / ((k : ℝ) + 1)) * (‖u z‖ * ‖v z‖) := fun k {z} hz ↦ by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_real,
      Real.norm_of_nonneg (one_sub_norm_sq_pos hz).le, norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hL k hz) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have herr_lim : Tendsto (fun k : ℕ ↦ ∫ z, -((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
      planarWirtingerDeriv (hyperbolicLogCutoff k) z * u z * conj (v z)
      ∂hyperbolicDiskMeasure) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k : ℕ ↦ (L / ((k : ℝ) + 1)) *
      ∫ z, ‖u z‖ * ‖v z‖ ∂hyperbolicDiskMeasure) (Eventually.of_forall fun k ↦
        (norm_integral_le_of_norm_le (hint_uv.const_mul _)
          (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ herr_pt k hz)).trans_eq
          (integral_const_mul _ _)) ?_
    have hinv : Tendsto (fun k : ℕ ↦ L / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul L
    simpa using hinv.mul_const (∫ z, ‖u z‖ * ‖v z‖ ∂hyperbolicDiskMeasure)
  have hLHS_lim : Tendsto
      (fun k : ℕ ↦ ∫ z, magneticRaisingOp α (u_k k) z * conj (v z) ∂hyperbolicDiskMeasure)
      atTop (𝓝 (∫ z, magneticRaisingOp α u z * conj (v z) ∂hyperbolicDiskMeasure)) := by
    have hadd := (tendsto_integral_hyperbolicLogCutoff_mul hint_ruv).add herr_lim
    rw [add_zero] at hadd
    refine hadd.congr fun k ↦ ?_
    have hint_m : Integrable
        (fun z ↦ hyperbolicLogCutoff k z * (magneticRaisingOp α u z * conj (v z)))
        hyperbolicDiskMeasure := Integrable.mono' hint_ruv.norm
      ((contDiff_hyperbolicLogCutoff k).continuous.aestronglyMeasurable.mul
        hint_ruv.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_hyperbolicLogCutoff_le_one k z))
    have hint_e : Integrable
        (fun z ↦ -((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv (hyperbolicLogCutoff k) z *
          u z * conj (v z)) hyperbolicDiskMeasure := Integrable.mono' (hint_uv.const_mul _)
      ((((contDiff_one_sub_norm_sq_complex (k := 0)).neg.continuous.aestronglyMeasurable.mul
        (measurable_planarWirtingerDeriv _).aestronglyMeasurable).mul
        hu2.aestronglyMeasurable).mul hcv2.aestronglyMeasurable)
      (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ herr_pt k hz)
    rw [← integral_add hint_m hint_e]
    refine integral_congr_ae (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ ?_)
    dsimp only [u_k]
    rw [magneticRaisingOp_apply α (fun w ↦ hyperbolicLogCutoff k w * u w),
      planarWirtingerDeriv_fun_mul ((contDiff_hyperbolicLogCutoff k).differentiable (by simp) z)
        ((hu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero),
      magneticRaisingOp_apply]; ring
  exact tendsto_nhds_unique hLHS_lim
    (by simpa only [hadj_k] using tendsto_integral_hyperbolicLogCutoff_mul hint_ulv)

/-- Global graph-norm regularity for `Complex.magneticLoweringOp`: if `g` is `C^2` on
`Metric.ball (0 : ℂ) 1` and both `g` and `magneticLaplacian ν g` belong to
`L²(hyperbolicDiskMeasure)`, then `magneticLoweringOp (ν - 1) g` belongs to
`L²(hyperbolicDiskMeasure)`. -/
theorem memLp_magneticLoweringOp_of_memLp_magneticLaplacian (ν : ℝ) {g : ℂ → ℂ}
    (hg : ContDiffOn ℝ 2 g (ball (0 : ℂ) 1)) (hg2 : MemLp g 2 hyperbolicDiskMeasure)
    (hL2 : MemLp (magneticLaplacian ν g) 2 hyperbolicDiskMeasure) :
    MemLp (magneticLoweringOp (ν - 1) g) 2 hyperbolicDiskMeasure := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_wirtinger_hyperbolicLogCutoff_le
  set ψ := magneticLoweringOp (ν - 1) g
  have hψ_c1 := contDiffOn_magneticLoweringOp (ν - 1) hg (m := 1) (by norm_num)
  have hψ_asm := aestronglyMeasurable_hyperbolicDiskMeasure_of_continuousOn hψ_c1.continuousOn
  have hg_sq_int : Integrable (fun z ↦ ‖g z‖ ^ 2) hyperbolicDiskMeasure :=
    (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).mp hg2
  have hrem_int : Integrable (fun z ↦ ‖magneticLaplacian ν g z - (ν : ℂ) * g z‖ * ‖g z‖)
      hyperbolicDiskMeasure := (hL2.sub (hg2.const_smul (ν : ℂ))).norm.integrable_mul hg2.norm
  set B : ℝ := 2 * (∫ z, ‖magneticLaplacian ν g z - (ν : ℂ) * g z‖ * ‖g z‖
      ∂hyperbolicDiskMeasure) + 4 * L ^ 2 * ∫ z, ‖g z‖ ^ 2 ∂hyperbolicDiskMeasure
  have hbound_k : ∀ k : ℕ,
      ∫⁻ z, ENNReal.ofReal (‖hyperbolicLogCutoff k z * ψ z‖ ^ 2) ∂hyperbolicDiskMeasure ≤
        ENNReal.ofReal B := fun k ↦ by
    obtain ⟨hck, htsk⟩ := hasCompactSupport_hyperbolicLogCutoff k
    let u : ℂ → ℂ := fun z ↦ hyperbolicLogCutoff k z ^ 2 * ψ z
    have hu_sub : support u ⊆ tsupport (hyperbolicLogCutoff k) := fun z hz ↦ by
      by_contra hnot; exact hz (by simp [u, image_eq_zero_of_notMem_tsupport hnot])
    have hadj := integral_magneticRaisingOp_mul_conj_eq (ν - 1)
      ((((contDiff_hyperbolicLogCutoff k).pow 2).of_le (by simp)).contDiffOn.mul hψ_c1)
      (hg.of_le one_le_two) (Or.inl ⟨HasCompactSupport.of_support_subset_isCompact hck hu_sub,
        (closure_minimal hu_sub (isClosed_tsupport _)).trans htsk⟩)
    have hgk_c : ContinuousOn (fun z ↦ hyperbolicLogCutoff k z * ψ z) (ball (0 : ℂ) 1) :=
      (contDiff_hyperbolicLogCutoff k).continuous.continuousOn.mul hψ_c1.continuousOn
    have hgk_int : Integrable (fun z ↦ ‖hyperbolicLogCutoff k z * ψ z‖ ^ 2)
        hyperbolicDiskMeasure := by
      have hint_c := integrable_mul_conj_of_supp hgk_c hgk_c
        (Or.inl ⟨hck.mul_right, tsupport_mul_subset_left.trans htsk⟩)
      refine (reCLM.integrable_comp hint_c).congr (Eventually.of_forall fun z ↦ ?_)
      dsimp only [Function.comp_apply, reCLM_apply]; rw [mul_conj, normSq_eq_norm_sq, ofReal_re]
    have hRHS_eq : ∫ z, u z * conj (ψ z) ∂hyperbolicDiskMeasure =
        ((∫ z, ‖hyperbolicLogCutoff k z * ψ z‖ ^ 2 ∂hyperbolicDiskMeasure : ℝ) : ℂ) := by
      rw [← ofRealCLM_apply, ← ofRealCLM.integral_comp_comm hgk_int]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [u, ofRealCLM_apply]
      rw [norm_mul, mul_pow, ofReal_mul, ← normSq_eq_norm_sq (hyperbolicLogCutoff k z),
        ← normSq_eq_norm_sq (ψ z), ← mul_conj (hyperbolicLogCutoff k z),
        ← mul_conj (ψ z), conj_hyperbolicLogCutoff, sq]; ring
    have hIk_le : ∫ z, ‖hyperbolicLogCutoff k z * ψ z‖ ^ 2 ∂hyperbolicDiskMeasure ≤
        (∫ z, ‖magneticLaplacian ν g z - (ν : ℂ) * g z‖ * ‖g z‖ ∂hyperbolicDiskMeasure) +
          2 * L ^ 2 * (∫ z, ‖g z‖ ^ 2 ∂hyperbolicDiskMeasure) +
          (1 / 2) * ∫ z, ‖hyperbolicLogCutoff k z * ψ z‖ ^ 2 ∂hyperbolicDiskMeasure := by
      conv_lhs => rw [show ∫ z, ‖hyperbolicLogCutoff k z * ψ z‖ ^ 2 ∂hyperbolicDiskMeasure =
          (∫ z, magneticRaisingOp (ν - 1) u z * conj (g z) ∂hyperbolicDiskMeasure).re by
        rw [hadj, hRHS_eq, ofReal_re]]
      have hdom : Integrable (fun z ↦ ‖magneticLaplacian ν g z - (ν : ℂ) * g z‖ * ‖g z‖ +
          2 * L ^ 2 * ‖g z‖ ^ 2 + (1 / 2) * ‖hyperbolicLogCutoff k z * ψ z‖ ^ 2)
          hyperbolicDiskMeasure :=
        (hrem_int.add (hg_sq_int.const_mul (2 * L ^ 2))).add (hgk_int.const_mul (1 / 2))
      refine (Complex.re_le_norm _).trans ((norm_integral_le_of_norm_le hdom ?_).trans_eq ?_)
      · filter_upwards [ae_mem_ball_hyperbolicDiskMeasure] with z hz
        have hck_d := (contDiff_hyperbolicLogCutoff k).differentiable (by simp) z
        have hψ_d := (hψ_c1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
        have heq_r : magneticRaisingOp (ν - 1) ψ z = magneticLaplacian ν g z - (ν : ℂ) * g z := by
          rw [magneticLaplacian_eq_raising_lowering ν hg hz]; ring
        have hprod : magneticRaisingOp (ν - 1) u z =
            hyperbolicLogCutoff k z ^ 2 * (magneticLaplacian ν g z - (ν : ℂ) * g z) -
              2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv (hyperbolicLogCutoff k) z *
                (hyperbolicLogCutoff k z * ψ z) := by
          dsimp only [u]
          rw [magneticRaisingOp_apply,
            planarWirtingerDeriv_fun_mul (hck_d.fun_pow 2) hψ_d,
            planarWirtingerDeriv_fun_pow hck_d 2,
            Nat.cast_ofNat, pow_one, ← heq_r, magneticRaisingOp_apply]; ring
        rw [hprod, sub_mul]
        have h1 : ‖hyperbolicLogCutoff k z ^ 2 * (magneticLaplacian ν g z - (ν : ℂ) * g z) *
            conj (g z)‖ ≤ ‖magneticLaplacian ν g z - (ν : ℂ) * g z‖ * ‖g z‖ := by
          rw [norm_mul, norm_mul, norm_pow, norm_conj, mul_assoc]
          exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (pow_le_one₀ (norm_nonneg _) (norm_hyperbolicLogCutoff_le_one k z))
        have hw_le : (1 - ‖z‖ ^ 2) *
            ‖planarWirtingerDeriv (hyperbolicLogCutoff k) z‖ ≤ L :=
          (hL k hz).trans (div_le_self hL0 (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        have hm := mul_le_mul_of_nonneg_right hw_le
          (mul_nonneg (norm_nonneg (hyperbolicLogCutoff k z * ψ z)) (norm_nonneg (g z)))
        have hw_mul : 2 * (1 - ‖z‖ ^ 2) *
            ‖planarWirtingerDeriv (hyperbolicLogCutoff k) z‖ *
            ‖hyperbolicLogCutoff k z * ψ z‖ * ‖g z‖ ≤
            2 * L * ‖g z‖ * ‖hyperbolicLogCutoff k z * ψ z‖ := by
          linarith [show 2 * (1 - ‖z‖ ^ 2) *
                ‖planarWirtingerDeriv (hyperbolicLogCutoff k) z‖ *
                ‖hyperbolicLogCutoff k z * ψ z‖ * ‖g z‖ =
              2 * ((1 - ‖z‖ ^ 2) * ‖planarWirtingerDeriv (hyperbolicLogCutoff k) z‖ *
                (‖hyperbolicLogCutoff k z * ψ z‖ * ‖g z‖)) by ring,
            show 2 * L * ‖g z‖ * ‖hyperbolicLogCutoff k z * ψ z‖ =
              2 * (L * (‖hyperbolicLogCutoff k z * ψ z‖ * ‖g z‖)) by ring]
        have h2 : ‖2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * planarWirtingerDeriv (hyperbolicLogCutoff k) z *
            (hyperbolicLogCutoff k z * ψ z) * conj (g z)‖ ≤
            2 * L ^ 2 * ‖g z‖ ^ 2 + (1 / 2) * ‖hyperbolicLogCutoff k z * ψ z‖ ^ 2 := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ofNat, norm_real,
            Real.norm_of_nonneg (one_sub_norm_sq_pos hz).le, norm_conj]
          linarith [sq_nonneg (L * ‖g z‖ - (1 / 2) * ‖hyperbolicLogCutoff k z * ψ z‖)]
        exact (norm_sub_le _ _).trans (by linarith)
      · rw [integral_add (hrem_int.fun_add (hg_sq_int.const_mul (2 * L ^ 2)))
          (hgk_int.const_mul (1 / 2)), integral_add hrem_int (hg_sq_int.const_mul (2 * L ^ 2)),
          integral_const_mul, integral_const_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hgk_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [B]; linarith)
  have hfatou : ∫⁻ z, ENNReal.ofReal (‖ψ z‖ ^ 2) ∂hyperbolicDiskMeasure ≤ ENNReal.ofReal B := by
    refine (lintegral_mono_ae ?_).trans
      ((lintegral_liminf_le' fun k ↦
        ((((contDiff_hyperbolicLogCutoff k).continuous.aestronglyMeasurable.mul
          hψ_asm).norm.pow 2).aemeasurable.ennreal_ofReal)).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall (f := atTop) hbound_k)))
    filter_upwards [ae_mem_ball_hyperbolicDiskMeasure] with z hz
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (‖hyperbolicLogCutoff k z * ψ z‖ ^ 2))
        atTop (𝓝 (ENNReal.ofReal (‖ψ z‖ ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using (((tendsto_hyperbolicLogCutoff hz).mul_const (ψ z)).norm.pow 2))
    exact htend.liminf_eq.ge
  rw [memLp_two_iff_integrable_sq_norm hψ_asm]
  exact ⟨hψ_asm.norm.pow 2, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩

private lemma conj_magneticRaisingOp (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    conj (magneticRaisingOp α f z) = -magneticLoweringOp (-α - 1) (fun w ↦ conj (f w)) z := by
  rw [magneticRaisingOp_apply, magneticLoweringOp_apply, planarWirtingerDerivBar_conj_comp]
  simp only [map_add, map_mul, map_neg, conj_ofReal, conj_conj]; push_cast; ring

private lemma conj_magneticLaplacian (ν : ℝ) (f : ℂ → ℂ) {z : ℂ} (hz : ContDiffAt ℝ 2 f z) :
    conj (magneticLaplacian ν f z) = magneticLaplacian (-ν) (fun w ↦ conj (f w)) z := by
  have hcf : ContDiffAt ℝ 2 (fun w ↦ conj (f w)) z := conjCLE.contDiff.contDiffAt.comp z hz
  have hcomm : planarWirtingerDeriv (planarWirtingerDerivBar (fun w ↦ conj (f w))) z =
      conj (planarWirtingerDeriv (planarWirtingerDerivBar f) z) := by
    rw [planarWirtingerDeriv_planarWirtingerDerivBar_apply_comm hcf,
      show planarWirtingerDeriv (fun w ↦ conj (f w)) = fun w ↦ conj (planarWirtingerDerivBar f w)
        from funext (planarWirtingerDeriv_conj_comp f), planarWirtingerDerivBar_conj_comp]
  rw [magneticLaplacian_apply, magneticLaplacian_apply, hcomm,
    planarWirtingerDeriv_conj_comp, planarWirtingerDerivBar_conj_comp]
  simp only [map_add, map_sub, map_mul, map_neg, conj_ofReal, conj_conj]; push_cast; ring

/-- Global graph-norm regularity for `Complex.magneticRaisingOp`: if `g` is `C^2` on
`Metric.ball (0 : ℂ) 1` and both `g` and `magneticLaplacian ν g` belong to
`L²(hyperbolicDiskMeasure)`, then `magneticRaisingOp ν g` belongs to `L²(hyperbolicDiskMeasure)`. -/
theorem memLp_magneticRaisingOp_of_memLp_magneticLaplacian (ν : ℝ) {g : ℂ → ℂ}
    (hg : ContDiffOn ℝ 2 g (ball (0 : ℂ) 1)) (hg2 : MemLp g 2 hyperbolicDiskMeasure)
    (hL2 : MemLp (magneticLaplacian ν g) 2 hyperbolicDiskMeasure) :
    MemLp (magneticRaisingOp ν g) 2 hyperbolicDiskMeasure := by
  let gc : ℂ → ℂ := fun w ↦ conj (g w)
  have hgc : ContDiffOn ℝ 2 gc (ball (0 : ℂ) 1) := conjCLE.contDiff.comp_contDiffOn hg
  have hLc_congr : magneticLaplacian (-ν) gc =ᵐ[hyperbolicDiskMeasure]
      fun z ↦ conj (magneticLaplacian ν g z) :=
    ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦
      (conj_magneticLaplacian ν g (hg.contDiffAt (isOpen_ball.mem_nhds hz))).symm
  have hlow := memLp_magneticLoweringOp_of_memLp_magneticLaplacian (-ν) hgc
    (memLp_conj_hyperbolicDiskMeasure hg2)
    ((memLp_conj_hyperbolicDiskMeasure hL2).ae_eq hLc_congr.symm)
  have heq : ∀ z, magneticRaisingOp ν g z = -conj (magneticLoweringOp (-ν - 1) gc z) := fun z ↦ by
    dsimp only [gc]; rw [← map_neg, ← conj_magneticRaisingOp, conj_conj]
  refine MemLp.of_le_mul (memLp_conj_hyperbolicDiskMeasure hlow).neg (c := 1) ?_
    (Eventually.of_forall fun z ↦ by rw [heq z, one_mul]; rfl)
  rw [funext heq]
  exact (continuous_neg.comp continuous_conj).comp_aestronglyMeasurable hlow.aestronglyMeasurable

/-- Global hyperbolic $L^2(\mu_h)$ symmetry of `Complex.magneticLaplacian ν` for `C^2` maps `u, v`
on `Metric.ball (0 : ℂ) 1` when `u`, `v`, `magneticLaplacian ν u`, and `magneticLaplacian ν v` all
lie in `MemLp _ 2 hyperbolicDiskMeasure`. -/
theorem integral_magneticLaplacian_mul_conj_eq_of_memLp (ν : ℝ) {u v : ℂ → ℂ}
    (hu : ContDiffOn ℝ 2 u (ball (0 : ℂ) 1)) (hv : ContDiffOn ℝ 2 v (ball (0 : ℂ) 1))
    (hu2 : MemLp u 2 hyperbolicDiskMeasure) (hv2 : MemLp v 2 hyperbolicDiskMeasure)
    (hLu2 : MemLp (magneticLaplacian ν u) 2 hyperbolicDiskMeasure)
    (hLv2 : MemLp (magneticLaplacian ν v) 2 hyperbolicDiskMeasure) :
    ∫ z, magneticLaplacian ν u z * conj (v z) ∂hyperbolicDiskMeasure =
      ∫ z, u z * conj (magneticLaplacian ν v z) ∂hyperbolicDiskMeasure := by
  have hru_c1 := contDiffOn_magneticRaisingOp ν hu (m := 1) (by norm_num)
  have hrv_c1 := contDiffOn_magneticRaisingOp ν hv (m := 1) (by norm_num)
  have hru2 := memLp_magneticRaisingOp_of_memLp_magneticLaplacian ν hu hu2 hLu2
  have hrv2 := memLp_magneticRaisingOp_of_memLp_magneticLaplacian ν hv hv2 hLv2
  have hlru2 : MemLp (magneticLoweringOp ν (magneticRaisingOp ν u)) 2 hyperbolicDiskMeasure :=
    (hLu2.add (hu2.const_smul (ν : ℂ))).ae_eq
      (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ by
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [magneticLaplacian_eq_lowering_raising ν hu hz]; ring)
  have hlrv2 : MemLp (magneticLoweringOp ν (magneticRaisingOp ν v)) 2 hyperbolicDiskMeasure :=
    (hLv2.add (hv2.const_smul (ν : ℂ))).ae_eq
      (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ by
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [magneticLaplacian_eq_lowering_raising ν hv hz]; ring)
  have hadj1 := integral_magneticRaisingOp_mul_conj_eq_of_memLp ν (hu.of_le one_le_two) hrv_c1
    hu2 hrv2 hru2 hlrv2
  have hadj2_conj := congrArg conj (integral_magneticRaisingOp_mul_conj_eq_of_memLp ν
    (hv.of_le one_le_two) hru_c1 hv2 hru2 hrv2 hlru2)
  rw [← integral_conj, ← integral_conj] at hadj2_conj
  have hadj2 : ∫ z, magneticLoweringOp ν (magneticRaisingOp ν u) z * conj (v z)
        ∂hyperbolicDiskMeasure =
      ∫ z, magneticRaisingOp ν u z * conj (magneticRaisingOp ν v z) ∂hyperbolicDiskMeasure :=
    (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [mul_comm])).trans
      (hadj2_conj.symm.trans (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [mul_comm])))
  have hcv2 := memLp_conj_hyperbolicDiskMeasure hv2
  have hint_lu : Integrable (fun z ↦ magneticLoweringOp ν (magneticRaisingOp ν u) z * conj (v z))
      hyperbolicDiskMeasure := hlru2.integrable_mul hcv2
  have hint_lv : Integrable (fun z ↦ u z * conj (magneticLoweringOp ν (magneticRaisingOp ν v) z))
      hyperbolicDiskMeasure := hu2.integrable_mul (memLp_conj_hyperbolicDiskMeasure hlrv2)
  have hint_uv : Integrable (fun z ↦ (ν : ℂ) * (u z * conj (v z))) hyperbolicDiskMeasure :=
    (hu2.integrable_mul hcv2).const_mul (ν : ℂ)
  have hLHS : ∫ z, magneticLaplacian ν u z * conj (v z) ∂hyperbolicDiskMeasure =
      (∫ z, magneticLoweringOp ν (magneticRaisingOp ν u) z * conj (v z) ∂hyperbolicDiskMeasure) -
        ∫ z, (ν : ℂ) * (u z * conj (v z)) ∂hyperbolicDiskMeasure := by
    rw [← integral_sub hint_lu hint_uv]
    refine integral_congr_ae (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ ?_)
    dsimp only; rw [magneticLaplacian_eq_lowering_raising ν hu hz]; ring
  have hRHS : ∫ z, u z * conj (magneticLaplacian ν v z) ∂hyperbolicDiskMeasure =
      (∫ z, u z * conj (magneticLoweringOp ν (magneticRaisingOp ν v) z) ∂hyperbolicDiskMeasure) -
        ∫ z, (ν : ℂ) * (u z * conj (v z)) ∂hyperbolicDiskMeasure := by
    rw [← integral_sub hint_lv hint_uv]
    refine integral_congr_ae (ae_mem_ball_hyperbolicDiskMeasure.mono fun z hz ↦ ?_)
    dsimp only; rw [magneticLaplacian_eq_lowering_raising ν hv hz, map_sub, map_mul, conj_ofReal]
    ring
  rw [hLHS, hRHS, hadj2, hadj1]

end HyperbolicCutoff

end Complex

end

end Papers.arxiv_1605_00281
