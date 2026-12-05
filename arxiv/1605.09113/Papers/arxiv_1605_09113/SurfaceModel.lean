module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Feng Pang and Yuping Duan,
   "Primal-dual method to the minimized surface regularization for image restoration",
   arXiv:1605.09113v1 (Image_restoration_by_Pang_.tex), https://arxiv.org/abs/1605.09113v1.
   Original paper copyright (c) 2016 Zhi-Feng Pang and Yuping Duan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.SmoothedNorm
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Continuous Minimized-Surface Regularization and Euler–Lagrange Calculus

Section 1 of Zhi-Feng Pang and Yuping Duan, *"Primal-dual method to the minimized surface
regularization for image restoration"* (`arXiv:1605.09113v1`,
`Image_restoration_by_Pang_.tex`, lines 211–258):

1. **Linear degradation model and embedded image surface**:
   the linear degradation equation $f = K u + \eta$ (`Papers.arxiv_1605_09113.linearDegradedImage`),
   the embedded surface $\mathcal{U}(x_1, x_2) = (x_1, x_2, u(x_1, x_2)) \in \mathbb{R}^3$
   (`Papers.arxiv_1605_09113.surfaceEmbedding`), and the induced $2 \times 2$ first fundamental form
   matrix (`Papers.arxiv_1605_09113.surfaceMetricMatrix`) from Equation `(1)`:
   $$\begin{bmatrix} \alpha + u_{x_1}^2 & u_{x_1} u_{x_2} \\
     u_{x_1} u_{x_2} & \alpha + u_{x_2}^2 \end{bmatrix}.$$
2. **Metric determinant, positive definiteness, and minimized-surface area functional**:
   the exact determinant identity $g = \det G_\alpha(u_x, u_y) = \alpha(\alpha + u_x^2 + u_y^2)$
   (`Papers.arxiv_1605_09113.det_surfaceMetricMatrix`), positive definiteness of $G_\alpha$ for
   $\alpha > 0$ (`Papers.arxiv_1605_09113.surfaceMetricQuadraticForm_pos`), the area-element
   identity $\sqrt{g} = \sqrt{\alpha}\sqrt{\alpha + |\nabla u|^2}$
   (`Papers.arxiv_1605_09113.sqrt_det_surfaceMetricMatrix`), and the minimized-surface area
   functional $\mathcal{J}_\alpha(\nabla u) = \int_\Omega \sqrt{g}\,\mathrm{d}x =
   \sqrt{\alpha}\int_\Omega \sqrt{\alpha + |\nabla u|^2}\,\mathrm{d}x$
   (`Papers.arxiv_1605_09113.surfaceAreaFunctional`,
   `Papers.arxiv_1605_09113.surfaceAreaFunctional_eq_sqrt_mul_smoothedTVIntegral`, Equation `(2)`).
3. **Continuous Euler–Lagrange operator and first-variation stationarity**:
   the flux field $\mathbf{q}_\alpha(u) = \nabla u / \sqrt{|\nabla u|^2 + \alpha}$
   (`Papers.arxiv_1605_09113.surfaceFlux`), the continuous divergence operator
   $E_\alpha(u) = \mathrm{div}(\nabla u / \sqrt{|\nabla u|^2 + \alpha})$
   (`Papers.arxiv_1605_09113.continuousEulerLagrangeOp`, Equation `(3)`), vanishing on affine
   images, the mean-curvature relation $2 H = E_1(u)$ at $\alpha = 1$
   (`Papers.arxiv_1605_09113.two_mul_meanCurvatureGraph_eq_continuousEulerLagrangeOp_one`), and the
   exact first-variation identity
   $\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\big|_{\varepsilon = 0}
   \sqrt{\alpha + |\nabla(u + \varepsilon \varphi)|^2} =
   \frac{\langle \nabla u, \nabla \varphi \rangle}{\sqrt{\alpha + |\nabla u|^2}}$
   together with integration-by-parts stationarity
   (`Papers.arxiv_1605_09113.firstVariation_smoothedTVDensity_ibp`).
4. **Continuous variational restoration functional**:
   the smoothed-TV restoration objective
   $\mathcal{E}_{\alpha, \lambda}(u) = \frac{\lambda}{2}\|K u - f\|_{L^2(\Omega)}^2 +
   \int_\Omega \sqrt{\alpha + |\nabla u|^2}\,\mathrm{d}x$
   (`Papers.arxiv_1605_09113.continuousRestorationEnergy`, Equation `(4)`), its specialization at
   $\alpha = 0$ to the Rudin–Osher–Fatemi total-variation energy
   (`Papers.arxiv_1605_09113.continuousRestorationEnergy_zero_alpha`), and convexity in $u$.

## Main declarations

* `Papers.arxiv_1605_09113.Plane2D`, `Papers.arxiv_1605_09113.Space3D`,
  `Papers.arxiv_1605_09113.linearDegradedImage`, `Papers.arxiv_1605_09113.surfaceEmbedding`
* `Papers.arxiv_1605_09113.surfaceMetricMatrix`,
  `Papers.arxiv_1605_09113.surfaceMetricQuadraticForm`,
  `Papers.arxiv_1605_09113.surfaceMetricQuadraticForm_eq`,
  `Papers.arxiv_1605_09113.surfaceMetricQuadraticForm_pos`,
  `Papers.arxiv_1605_09113.det_surfaceMetricMatrix`,
  `Papers.arxiv_1605_09113.sqrt_det_surfaceMetricMatrix`,
  `Papers.arxiv_1605_09113.sqrt_det_surfaceMetricMatrix_grad`
* `Papers.arxiv_1605_09113.spatialGrad`, `Papers.arxiv_1605_09113.smoothedTVDensity`,
  `Papers.arxiv_1605_09113.smoothedTVIntegral`, `Papers.arxiv_1605_09113.surfaceAreaFunctional`,
  `Papers.arxiv_1605_09113.surfaceAreaFunctional_eq_sqrt_mul_smoothedTVIntegral`
* `Papers.arxiv_1605_09113.surfaceFlux`, `Papers.arxiv_1605_09113.norm_surfaceFlux_lt_one`,
  `Papers.arxiv_1605_09113.continuousDiv`, `Papers.arxiv_1605_09113.continuousEulerLagrangeOp`,
  `Papers.arxiv_1605_09113.continuousEulerLagrangeOp_affine_eq_zero`,
  `Papers.arxiv_1605_09113.meanCurvatureGraph`,
  `Papers.arxiv_1605_09113.two_mul_meanCurvatureGraph_eq_continuousEulerLagrangeOp_one`,
  `Papers.arxiv_1605_09113.hasDerivAt_smoothedTVDensity_perturbation`,
  `Papers.arxiv_1605_09113.firstVariation_smoothedTVDensity_ibp`
* `Papers.arxiv_1605_09113.continuousRestorationEnergy`,
  `Papers.arxiv_1605_09113.continuousRestorationEnergy_zero_alpha`,
  `Papers.arxiv_1605_09113.convex_continuousRestorationEnergy_pointwise`

## Source correspondence

* Display before `(1)` (`Image_restoration_by_Pang_.tex`, lines 213–222):
  `Papers.arxiv_1605_09113.linearDegradedImage`, `Papers.arxiv_1605_09113.surfaceEmbedding`.
* Equation `(1)` (lines 224–231):
  `Papers.arxiv_1605_09113.surfaceMetricMatrix`,
  `Papers.arxiv_1605_09113.surfaceMetricQuadraticForm`,
  `Papers.arxiv_1605_09113.surfaceMetricQuadraticForm_eq`,
  `Papers.arxiv_1605_09113.surfaceMetricQuadraticForm_pos`.
* Equation `(2)` (lines 231–235):
  `Papers.arxiv_1605_09113.det_surfaceMetricMatrix`,
  `Papers.arxiv_1605_09113.sqrt_det_surfaceMetricMatrix`,
  `Papers.arxiv_1605_09113.surfaceAreaFunctional`,
  `Papers.arxiv_1605_09113.surfaceAreaFunctional_eq_sqrt_mul_smoothedTVIntegral`.
* Equation `(3)` (lines 236–246):
  `Papers.arxiv_1605_09113.surfaceFlux`, `Papers.arxiv_1605_09113.continuousEulerLagrangeOp`,
  `Papers.arxiv_1605_09113.meanCurvatureGraph`,
  `Papers.arxiv_1605_09113.two_mul_meanCurvatureGraph_eq_continuousEulerLagrangeOp_one`,
  `Papers.arxiv_1605_09113.hasDerivAt_smoothedTVDensity_perturbation`,
  `Papers.arxiv_1605_09113.firstVariation_smoothedTVDensity_ibp`.
* Equation `(4)` (lines 248–253):
  `Papers.arxiv_1605_09113.continuousRestorationEnergy`,
  `Papers.arxiv_1605_09113.continuousRestorationEnergy_zero_alpha`,
  `Papers.arxiv_1605_09113.convex_continuousRestorationEnergy_pointwise`.

## Formalization notes

No mathematical discrepancies in Section 1 (note the minor typographical repetition
`d²s̃ = α d²x₁ + α d²x₁ + d²u` in inline prose on line 222, immediately clarified by matrix `(1)` on
lines 225–229, which has diagonal entries `α + u_{x₁}²` and `α + u_{x₂}²` corresponding to
`α dx₁² + α dx₂² + du²`).
-/

@[expose] public section

open MeasureTheory Optimization Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1605_09113

/-! ### 1. Linear Degradation Model, Embedded Image Surface, and Metric Tensor `(1)` -/

/-- The 2D Euclidean image plane $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Plane2D : Type := EuclideanSpace ℝ (Fin 2)

/-- The ambient 3D Euclidean space $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`). -/
abbrev Space3D : Type := EuclideanSpace ℝ (Fin 3)

/-- Construct a point $(x_1, x_2) \in \mathbb{R}^2$ in `Plane2D`. -/
noncomputable def planePoint (x₁ x₂ : ℝ) : Plane2D :=
  WithLp.toLp 2 ![x₁, x₂]

/-- Definitional formula for `Papers.arxiv_1605_09113.planePoint`. -/
theorem planePoint_def (x₁ x₂ : ℝ) :
    planePoint x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := rfl

@[simp, grind =]
theorem planePoint_zero (x₁ x₂ : ℝ) : (planePoint x₁ x₂).ofLp 0 = x₁ := rfl

@[simp, grind =]
theorem planePoint_one (x₁ x₂ : ℝ) : (planePoint x₁ x₂).ofLp 1 = x₂ := rfl

/-- Squared norm identity on `Plane2D`: $\|(x_1, x_2)\|_2^2 = x_1^2 + x_2^2$. -/
theorem norm_sq_planePoint (x₁ x₂ : ℝ) :
    ‖planePoint x₁ x₂‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [planePoint, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Inner product identity on `Plane2D`:
$\langle (a_1, a_2), (b_1, b_2) \rangle = a_1 b_1 + a_2 b_2$. -/
theorem inner_planePoint (a₁ a₂ b₁ b₂ : ℝ) :
    ⟪planePoint a₁ a₂, planePoint b₁ b₂⟫_ℝ = a₁ * b₁ + a₂ * b₂ := by
  rw [PiLp.inner_apply]
  simp [planePoint, Fin.sum_univ_two, mul_comm]

/-- Continuous linear degradation observation model $f = K u + \eta$ on a function space. -/
def linearDegradedImage {U : Type*} [Add U] (K : U → U) (u η : U) : U :=
  K u + η

/-- Definitional formula for `Papers.arxiv_1605_09113.linearDegradedImage`. -/
theorem linearDegradedImage_def {U : Type*} [Add U] (K : U → U) (u η : U) :
    linearDegradedImage K u η = K u + η := rfl

@[simp, grind =]
theorem linearDegradedImage_apply {U : Type*} [Add U] (K : U → U) (u η : U) :
    linearDegradedImage K u η = K u + η := rfl

/-- The embedded graph surface $\mathcal{U} : \mathbb{R}^2 \to \mathbb{R}^3$ sending
$x = (x_1, x_2)$ to $(x_1, x_2, u(x))$. -/
noncomputable def surfaceEmbedding (u : Plane2D → ℝ) (x : Plane2D) : Space3D :=
  WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, u x]

/-- Definitional formula for `Papers.arxiv_1605_09113.surfaceEmbedding`. -/
theorem surfaceEmbedding_def (u : Plane2D → ℝ) (x : Plane2D) :
    surfaceEmbedding u x = WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, u x] := rfl

@[simp, grind =]
theorem surfaceEmbedding_coord0 (u : Plane2D → ℝ) (x : Plane2D) :
    (surfaceEmbedding u x).ofLp 0 = x.ofLp 0 := rfl

@[simp, grind =]
theorem surfaceEmbedding_coord1 (u : Plane2D → ℝ) (x : Plane2D) :
    (surfaceEmbedding u x).ofLp 1 = x.ofLp 1 := rfl

@[simp, grind =]
theorem surfaceEmbedding_coord2 (u : Plane2D → ℝ) (x : Plane2D) :
    (surfaceEmbedding u x).ofLp 2 = u x := rfl

/-- The $2 \times 2$ induced surface metric matrix:
$$G_\alpha(p_1, p_2) = \begin{bmatrix} \alpha + p_1^2 & p_1 p_2 \\
  p_1 p_2 & \alpha + p_2^2 \end{bmatrix},$$
where $(p_1, p_2) = (u_{x_1}, u_{x_2})$ denotes the partial derivatives of $u$. -/
def surfaceMetricMatrix (α p₁ p₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => α + p₁ ^ 2
    | 0, 1 => p₁ * p₂
    | 1, 0 => p₁ * p₂
    | 1, 1 => α + p₂ ^ 2

/-- Definitional formula for `Papers.arxiv_1605_09113.surfaceMetricMatrix`. -/
theorem surfaceMetricMatrix_def (α p₁ p₂ : ℝ) :
    surfaceMetricMatrix α p₁ p₂ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => α + p₁ ^ 2
        | 0, 1 => p₁ * p₂
        | 1, 0 => p₁ * p₂
        | 1, 1 => α + p₂ ^ 2 := rfl

@[simp, grind =]
theorem surfaceMetricMatrix_zero_zero (α p₁ p₂ : ℝ) :
    surfaceMetricMatrix α p₁ p₂ 0 0 = α + p₁ ^ 2 := rfl

@[simp, grind =]
theorem surfaceMetricMatrix_zero_one (α p₁ p₂ : ℝ) :
    surfaceMetricMatrix α p₁ p₂ 0 1 = p₁ * p₂ := rfl

@[simp, grind =]
theorem surfaceMetricMatrix_one_zero (α p₁ p₂ : ℝ) :
    surfaceMetricMatrix α p₁ p₂ 1 0 = p₁ * p₂ := rfl

@[simp, grind =]
theorem surfaceMetricMatrix_one_one (α p₁ p₂ : ℝ) :
    surfaceMetricMatrix α p₁ p₂ 1 1 = α + p₂ ^ 2 := rfl

/-- `Papers.arxiv_1605_09113.surfaceMetricMatrix` is symmetric for all
$\alpha, p_1, p_2 \in \mathbb{R}$. -/
theorem isSymm_surfaceMetricMatrix (α p₁ p₂ : ℝ) :
    (surfaceMetricMatrix α p₁ p₂).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The quadratic line-element form $\mathrm{d}\tilde{s}^2 =
(\mathrm{d}x_1, \mathrm{d}x_2) G_\alpha(p_1, p_2) (\mathrm{d}x_1, \mathrm{d}x_2)^\top$ of the
induced surface metric. -/
def surfaceMetricQuadraticForm (α p₁ p₂ dx₁ dx₂ : ℝ) : ℝ :=
  dotProduct ![dx₁, dx₂] (surfaceMetricMatrix α p₁ p₂ *ᵥ ![dx₁, dx₂])

/-- Definitional formula for `Papers.arxiv_1605_09113.surfaceMetricQuadraticForm`. -/
theorem surfaceMetricQuadraticForm_def (α p₁ p₂ dx₁ dx₂ : ℝ) :
    surfaceMetricQuadraticForm α p₁ p₂ dx₁ dx₂ =
      dotProduct ![dx₁, dx₂] (surfaceMetricMatrix α p₁ p₂ *ᵥ ![dx₁, dx₂]) := rfl

/-- Exact identity between `surfaceMetricQuadraticForm` and the Riemannian metric
$\alpha\,\mathrm{d}x_1^2 + \alpha\,\mathrm{d}x_2^2 +
(p_1\,\mathrm{d}x_1 + p_2\,\mathrm{d}x_2)^2$. -/
theorem surfaceMetricQuadraticForm_eq (α p₁ p₂ dx₁ dx₂ : ℝ) :
    surfaceMetricQuadraticForm α p₁ p₂ dx₁ dx₂ =
      α * dx₁ ^ 2 + α * dx₂ ^ 2 + (p₁ * dx₁ + p₂ * dx₂) ^ 2 := by
  simp only [surfaceMetricQuadraticForm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, surfaceMetricMatrix_zero_zero,
    surfaceMetricMatrix_zero_one, surfaceMetricMatrix_one_zero, surfaceMetricMatrix_one_one]
  ring

/-- For $\alpha > 0$, the induced metric quadratic form is strictly positive on every nonzero
tangent vector $(\mathrm{d}x_1, \mathrm{d}x_2) \ne (0, 0)$. -/
theorem surfaceMetricQuadraticForm_pos {α : ℝ} (hα : 0 < α) (p₁ p₂ : ℝ)
    {dx₁ dx₂ : ℝ} (hdx : dx₁ ≠ 0 ∨ dx₂ ≠ 0) :
    0 < surfaceMetricQuadraticForm α p₁ p₂ dx₁ dx₂ := by
  rw [surfaceMetricQuadraticForm_eq]
  have hsq : 0 < dx₁ ^ 2 + dx₂ ^ 2 := by
    rcases hdx with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
  have hterm : 0 ≤ (p₁ * dx₁ + p₂ * dx₂) ^ 2 := sq_nonneg _
  nlinarith

/-! ### 2. Metric Determinant and Minimized-Surface Area Functional `(2)` -/

/-- Exact determinant formula $g = \det G_\alpha(p_1, p_2) = \alpha(\alpha + p_1^2 + p_2^2)$ for
the induced surface metric matrix. -/
theorem det_surfaceMetricMatrix (α p₁ p₂ : ℝ) :
    (surfaceMetricMatrix α p₁ p₂).det = α * (α + p₁ ^ 2 + p₂ ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [surfaceMetricMatrix_zero_zero, surfaceMetricMatrix_zero_one,
    surfaceMetricMatrix_one_zero, surfaceMetricMatrix_one_one]
  ring

/-- Pointwise area-element identity $\sqrt{\det G_\alpha(p_1, p_2)} =
\sqrt{\alpha}\sqrt{\alpha + p_1^2 + p_2^2}$ for $\alpha \ge 0$. -/
theorem sqrt_det_surfaceMetricMatrix {α : ℝ} (hα : 0 ≤ α) (p₁ p₂ : ℝ) :
    Real.sqrt (surfaceMetricMatrix α p₁ p₂).det =
      Real.sqrt α * Real.sqrt (α + (p₁ ^ 2 + p₂ ^ 2)) := by
  rw [det_surfaceMetricMatrix, ← add_assoc, Real.sqrt_mul hα]

/-- Pointwise area-element identity in terms of `Optimization.smoothedNorm` on `Plane2D`:
$\sqrt{\det G_\alpha(p_1, p_2)} = \sqrt{\alpha}\,\nu_\alpha(p_1, p_2)$ for $\alpha \ge 0$. -/
theorem sqrt_det_surfaceMetricMatrix_grad {α : ℝ} (hα : 0 ≤ α) (p₁ p₂ : ℝ) :
    Real.sqrt (surfaceMetricMatrix α p₁ p₂).det =
      Real.sqrt α * smoothedNorm α (planePoint p₁ p₂) := by
  rw [sqrt_det_surfaceMetricMatrix hα, smoothedNorm_apply, norm_sq_planePoint]

/-- Spatial gradient $\nabla u(x) = (\partial_{x_1} u(x), \partial_{x_2} u(x)) \in \mathbb{R}^2$
computed from the Fréchet derivative `fderiv ℝ u x` along the standard basis of `Plane2D`. -/
noncomputable def spatialGrad (u : Plane2D → ℝ) (x : Plane2D) : Plane2D :=
  planePoint (fderiv ℝ u x (planePoint 1 0)) (fderiv ℝ u x (planePoint 0 1))

/-- Definitional formula for `Papers.arxiv_1605_09113.spatialGrad`. -/
theorem spatialGrad_def (u : Plane2D → ℝ) (x : Plane2D) :
    spatialGrad u x =
      planePoint (fderiv ℝ u x (planePoint 1 0)) (fderiv ℝ u x (planePoint 0 1)) := rfl

@[simp, grind =]
theorem spatialGrad_coord0 (u : Plane2D → ℝ) (x : Plane2D) :
    (spatialGrad u x).ofLp 0 = fderiv ℝ u x (planePoint 1 0) := rfl

@[simp, grind =]
theorem spatialGrad_coord1 (u : Plane2D → ℝ) (x : Plane2D) :
    (spatialGrad u x).ofLp 1 = fderiv ℝ u x (planePoint 0 1) := rfl

/-- Pointwise smoothed total-variation density $\sqrt{\alpha + |\nabla u(x)|^2}$ on `Plane2D`. -/
noncomputable def smoothedTVDensity (α : ℝ) (u : Plane2D → ℝ) (x : Plane2D) : ℝ :=
  smoothedNorm α (spatialGrad u x)

/-- Definitional formula for `Papers.arxiv_1605_09113.smoothedTVDensity`. -/
theorem smoothedTVDensity_def (α : ℝ) (u : Plane2D → ℝ) (x : Plane2D) :
    smoothedTVDensity α u x = smoothedNorm α (spatialGrad u x) := rfl

@[simp, grind =]
theorem smoothedTVDensity_apply (α : ℝ) (u : Plane2D → ℝ) (x : Plane2D) :
    smoothedTVDensity α u x = Real.sqrt (α + ‖spatialGrad u x‖ ^ 2) := rfl

/-- Continuous smoothed total-variation integral
$\int_\Omega \sqrt{\alpha + |\nabla u(x)|^2}\,\mathrm{d}x$ over $\Omega \subseteq \mathbb{R}^2$
with respect to Lebesgue measure. -/
noncomputable def smoothedTVIntegral (Ω : Set Plane2D) (α : ℝ) (u : Plane2D → ℝ) : ℝ :=
  ∫ x in Ω, smoothedTVDensity α u x

/-- Definitional formula for `Papers.arxiv_1605_09113.smoothedTVIntegral`. -/
theorem smoothedTVIntegral_def (Ω : Set Plane2D) (α : ℝ) (u : Plane2D → ℝ) :
    smoothedTVIntegral Ω α u = ∫ x in Ω, smoothedTVDensity α u x := rfl

/-- Minimized-surface area functional
$\mathcal{J}_\alpha(\nabla u) := \int_\Omega \sqrt{g}\,\mathrm{d}x$, defined via the determinant
of `surfaceMetricMatrix`. -/
noncomputable def surfaceAreaFunctional (Ω : Set Plane2D) (α : ℝ) (u : Plane2D → ℝ) : ℝ :=
  ∫ x in Ω,
    Real.sqrt (surfaceMetricMatrix α ((spatialGrad u x).ofLp 0) ((spatialGrad u x).ofLp 1)).det

/-- Definitional formula for `Papers.arxiv_1605_09113.surfaceAreaFunctional`. -/
theorem surfaceAreaFunctional_def (Ω : Set Plane2D) (α : ℝ) (u : Plane2D → ℝ) :
    surfaceAreaFunctional Ω α u =
      ∫ x in Ω, Real.sqrt
        (surfaceMetricMatrix α ((spatialGrad u x).ofLp 0) ((spatialGrad u x).ofLp 1)).det := rfl

/-- **Minimized-surface area identity**: for $\alpha \ge 0$ and any domain
$\Omega \subseteq \mathbb{R}^2$,
$$\mathcal{J}_\alpha(\nabla u) = \int_\Omega \sqrt{g}\,\mathrm{d}x
  = \sqrt{\alpha} \int_\Omega \sqrt{\alpha + |\nabla u(x)|^2}\,\mathrm{d}x.$$ -/
theorem surfaceAreaFunctional_eq_sqrt_mul_smoothedTVIntegral (Ω : Set Plane2D) {α : ℝ}
    (hα : 0 ≤ α) (u : Plane2D → ℝ) :
    surfaceAreaFunctional Ω α u = Real.sqrt α * smoothedTVIntegral Ω α u := by
  rw [surfaceAreaFunctional_def, smoothedTVIntegral_def, ← integral_const_mul]
  congr 1
  ext x
  have hpt :
      planePoint ((spatialGrad u x).ofLp 0) ((spatialGrad u x).ofLp 1) = spatialGrad u x := by
    ext i
    fin_cases i <;> rfl
  rw [sqrt_det_surfaceMetricMatrix_grad hα, hpt, smoothedTVDensity_def]

/-! ### 3. Euler–Lagrange Operator `(3)`, Mean Curvature at `α = 1`, and First Variation -/

/-- The normalized surface-regularization flux vector field
$\mathbf{q}_\alpha(u)(x) = \frac{\nabla u(x)}{\sqrt{|\nabla u(x)|^2 + \alpha}} \in \mathbb{R}^2$
appearing inside $E_\alpha(u) = \mathrm{div}(\mathbf{q}_\alpha(u))$. -/
noncomputable def surfaceFlux (α : ℝ) (u : Plane2D → ℝ) (x : Plane2D) : Plane2D :=
  (Real.sqrt (‖spatialGrad u x‖ ^ 2 + α))⁻¹ • spatialGrad u x

/-- Definitional formula for `Papers.arxiv_1605_09113.surfaceFlux`. -/
theorem surfaceFlux_def (α : ℝ) (u : Plane2D → ℝ) (x : Plane2D) :
    surfaceFlux α u x = (Real.sqrt (‖spatialGrad u x‖ ^ 2 + α))⁻¹ • spatialGrad u x := rfl

@[simp, grind =]
theorem surfaceFlux_apply (α : ℝ) (u : Plane2D → ℝ) (x : Plane2D) :
    surfaceFlux α u x = (Real.sqrt (‖spatialGrad u x‖ ^ 2 + α))⁻¹ • spatialGrad u x := rfl

/-- For $\alpha > 0$, `surfaceFlux α u x` satisfies strict unit-ball containment
$\|\mathbf{q}_\alpha(u)(x)\|_2 < 1$. -/
theorem norm_surfaceFlux_lt_one {α : ℝ} (hα : 0 < α) (u : Plane2D → ℝ) (x : Plane2D) :
    ‖surfaceFlux α u x‖ < 1 := by
  rw [surfaceFlux_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hden_pos : 0 < Real.sqrt (‖spatialGrad u x‖ ^ 2 + α) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [inv_mul_eq_div, div_lt_one hden_pos]
  have hlt : ‖spatialGrad u x‖ ^ 2 < ‖spatialGrad u x‖ ^ 2 + α := by linarith
  calc ‖spatialGrad u x‖ = Real.sqrt (‖spatialGrad u x‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ < Real.sqrt (‖spatialGrad u x‖ ^ 2 + α) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt

/-- Spatial divergence $\mathrm{div}\,V(x) = \partial_{x_1} V_1(x) + \partial_{x_2} V_2(x)$ of a
vector field $V : \mathbb{R}^2 \to \mathbb{R}^2$. -/
noncomputable def continuousDiv (V : Plane2D → Plane2D) (x : Plane2D) : ℝ :=
  fderiv ℝ (fun y ↦ (V y).ofLp 0) x (planePoint 1 0) +
    fderiv ℝ (fun y ↦ (V y).ofLp 1) x (planePoint 0 1)

/-- Definitional formula for `Papers.arxiv_1605_09113.continuousDiv`. -/
theorem continuousDiv_def (V : Plane2D → Plane2D) (x : Plane2D) :
    continuousDiv V x =
      fderiv ℝ (fun y ↦ (V y).ofLp 0) x (planePoint 1 0) +
        fderiv ℝ (fun y ↦ (V y).ofLp 1) x (planePoint 0 1) := rfl

/-- The continuous minimized-surface Euler–Lagrange divergence operator:
$$E_\alpha(u)(x) := \mathrm{div}\left(\frac{\nabla u}{\sqrt{|\nabla u|^2 + \alpha}}\right)(x).$$ -/
noncomputable def continuousEulerLagrangeOp (α : ℝ) (u : Plane2D → ℝ) (x : Plane2D) : ℝ :=
  continuousDiv (surfaceFlux α u) x

/-- Definitional formula for `Papers.arxiv_1605_09113.continuousEulerLagrangeOp`. -/
theorem continuousEulerLagrangeOp_def (α : ℝ) (u : Plane2D → ℝ) (x : Plane2D) :
    continuousEulerLagrangeOp α u x = continuousDiv (surfaceFlux α u) x := rfl

/-- Every affine image $u(x) = \langle a, x \rangle + c$ solves the Euler–Lagrange equation
$E_\alpha(u) = 0$ identically on $\mathbb{R}^2$. -/
theorem continuousEulerLagrangeOp_affine_eq_zero (α : ℝ) (a : Plane2D) (c : ℝ) (x : Plane2D) :
    continuousEulerLagrangeOp α (fun y ↦ ⟪a, y⟫_ℝ + c) x = 0 := by
  have hfderiv : ∀ y : Plane2D,
      fderiv ℝ (fun z ↦ ⟪a, z⟫_ℝ + c) y = innerSL ℝ a := fun y ↦ by
    have h1 : HasFDerivAt (fun z : Plane2D ↦ ⟪a, z⟫_ℝ) (innerSL ℝ a) y :=
      (innerSL ℝ a).hasFDerivAt
    exact (h1.add_const c).fderiv
  have hgrad : ∀ y : Plane2D, spatialGrad (fun z ↦ ⟪a, z⟫_ℝ + c) y = a := fun y ↦ by
    have he0 : a = planePoint (a.ofLp 0) (a.ofLp 1) := by ext j; fin_cases j <;> rfl
    have hc0 : (spatialGrad (fun z ↦ ⟪a, z⟫_ℝ + c) y).ofLp 0 = a.ofLp 0 := by
      rw [spatialGrad_coord0, hfderiv y, innerSL_apply_apply]
      conv_lhs => rw [he0]
      rw [inner_planePoint]
      ring
    have hc1 : (spatialGrad (fun z ↦ ⟪a, z⟫_ℝ + c) y).ofLp 1 = a.ofLp 1 := by
      rw [spatialGrad_coord1, hfderiv y, innerSL_apply_apply]
      conv_lhs => rw [he0]
      rw [inner_planePoint]
      ring
    ext i
    fin_cases i
    · exact hc0
    · exact hc1
  have hflux_const : surfaceFlux α (fun z ↦ ⟪a, z⟫_ℝ + c) =
      fun _ ↦ (Real.sqrt (‖a‖ ^ 2 + α))⁻¹ • a := by
    ext y i
    simp [hgrad y]
  rw [continuousEulerLagrangeOp_def, continuousDiv_def, hflux_const]
  simp

/-- Classical mean curvature
$H(u)(x) = \frac{1}{2}\,\mathrm{div}\!\left(\frac{\nabla u}{\sqrt{1 + |\nabla u|^2}}\right)(x)$
of the graph $(x_1, x_2, u(x_1, x_2)) \subset \mathbb{R}^3$. -/
noncomputable def meanCurvatureGraph (u : Plane2D → ℝ) (x : Plane2D) : ℝ :=
  (1 / 2 : ℝ) * continuousDiv (surfaceFlux 1 u) x

/-- Definitional formula for `Papers.arxiv_1605_09113.meanCurvatureGraph`. -/
theorem meanCurvatureGraph_def (u : Plane2D → ℝ) (x : Plane2D) :
    meanCurvatureGraph u x = (1 / 2 : ℝ) * continuousDiv (surfaceFlux 1 u) x := rfl

/-- At $\alpha = 1$, $2 H(u) = E_1(u)$, so $E_1(u) = 0$ if and only if the embedded graph surface
has zero mean curvature. -/
theorem two_mul_meanCurvatureGraph_eq_continuousEulerLagrangeOp_one (u : Plane2D → ℝ)
    (x : Plane2D) :
    2 * meanCurvatureGraph u x = continuousEulerLagrangeOp 1 u x := by
  rw [meanCurvatureGraph_def, continuousEulerLagrangeOp_def]
  ring

/-- Zero mean curvature equivalence at $\alpha = 1$: $H(u)(x) = 0 \iff E_1(u)(x) = 0$. -/
theorem meanCurvatureGraph_eq_zero_iff (u : Plane2D → ℝ) (x : Plane2D) :
    meanCurvatureGraph u x = 0 ↔ continuousEulerLagrangeOp 1 u x = 0 := by
  rw [← two_mul_meanCurvatureGraph_eq_continuousEulerLagrangeOp_one]
  simp

/-- Pointwise directional derivative of the smoothed surface integrand along a perturbation
$g + \varepsilon w$ ($\alpha > 0$):
$$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon = 0}
  \sqrt{\alpha + \|g + \varepsilon w\|_2^2}
  = \left\langle \frac{g}{\sqrt{\|g\|_2^2 + \alpha}},\, w \right\rangle.$$ -/
theorem hasDerivAt_smoothedNorm_perturbation {α : ℝ} (hα : 0 < α) (g w : Plane2D) :
    HasDerivAt (fun ε : ℝ ↦ smoothedNorm α (g + ε • w))
      ⟪(Real.sqrt (‖g‖ ^ 2 + α))⁻¹ • g, w⟫_ℝ 0 := by
  have hlin : HasDerivAt (fun ε : ℝ ↦ g + ε • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add g
  have hfderiv : HasFDerivAt (smoothedNorm α)
      (innerSL ℝ ((Real.sqrt (α + ‖g + (0 : ℝ) • w‖ ^ 2))⁻¹ • (g + (0 : ℝ) • w)))
      (g + (0 : ℝ) • w) :=
    Optimization.hasFDerivAt_smoothedNorm (E := Plane2D) hα (g + (0 : ℝ) • w)
  have hcomp : HasDerivAt ((smoothedNorm α) ∘ (fun ε : ℝ ↦ g + ε • w))
      ((innerSL ℝ ((Real.sqrt (α + ‖g + (0 : ℝ) • w‖ ^ 2))⁻¹ • (g + (0 : ℝ) • w))) w) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hfderiv hlin
  have hval :
      (innerSL ℝ ((Real.sqrt (α + ‖g + (0 : ℝ) • w‖ ^ 2))⁻¹ • (g + (0 : ℝ) • w))) w =
        ⟪(Real.sqrt (‖g‖ ^ 2 + α))⁻¹ • g, w⟫_ℝ := by
    rw [innerSL_apply_apply]
    simp [add_comm α (‖g‖ ^ 2)]
  rw [hval] at hcomp
  exact hcomp

/-- Pointwise first-variation identity for `smoothedTVDensity` along $u + \varepsilon \varphi$ at
any point $x$ where $u$ and $\varphi$ are Fréchet differentiable and $\alpha > 0$. -/
theorem hasDerivAt_smoothedTVDensity_perturbation {α : ℝ} (hα : 0 < α) {u φ : Plane2D → ℝ}
    {x : Plane2D} (hu : DifferentiableAt ℝ u x) (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun ε : ℝ ↦ smoothedTVDensity α (fun y ↦ u y + ε * φ y) x)
      ⟪surfaceFlux α u x, spatialGrad φ x⟫_ℝ 0 := by
  have hgrad_add : ∀ ε : ℝ,
      spatialGrad (fun y ↦ u y + ε * φ y) x = spatialGrad u x + ε • spatialGrad φ x := fun ε ↦ by
    have hfd : fderiv ℝ (fun y ↦ u y + ε * φ y) x =
        fderiv ℝ u x + ε • fderiv ℝ φ x :=
      (hu.hasFDerivAt.add (hφ.hasFDerivAt.const_smul ε)).fderiv
    ext i
    fin_cases i <;> simp [spatialGrad, hfd, planePoint]
  have hfun : (fun ε : ℝ ↦ smoothedTVDensity α (fun y ↦ u y + ε * φ y) x) =
      (fun ε : ℝ ↦ smoothedNorm α (spatialGrad u x + ε • spatialGrad φ x)) := by
    ext ε
    rw [smoothedTVDensity_def, hgrad_add]
  rw [hfun, surfaceFlux_def]
  exact hasDerivAt_smoothedNorm_perturbation hα (spatialGrad u x) (spatialGrad φ x)

/-- Pointwise divergence product rule connecting the first-variation integrand
$\langle \mathbf{q}_\alpha(u), \nabla \varphi \rangle$ with the Euler–Lagrange operator
$E_\alpha(u) = \mathrm{div}(\mathbf{q}_\alpha(u))$:
$$\mathrm{div}(\varphi\,\mathbf{q}_\alpha(u))(x) =
  \langle \mathbf{q}_\alpha(u)(x), \nabla \varphi(x) \rangle + \varphi(x)\,E_\alpha(u)(x).$$ -/
theorem continuousDiv_smul_surfaceFlux {α : ℝ} {u φ : Plane2D → ℝ} {x : Plane2D}
    (hq₀ : DifferentiableAt ℝ (fun y ↦ (surfaceFlux α u y).ofLp 0) x)
    (hq₁ : DifferentiableAt ℝ (fun y ↦ (surfaceFlux α u y).ofLp 1) x)
    (hφ : DifferentiableAt ℝ φ x) :
    continuousDiv (fun y ↦ φ y • surfaceFlux α u y) x =
      ⟪surfaceFlux α u x, spatialGrad φ x⟫_ℝ + φ x * continuousEulerLagrangeOp α u x := by
  have hp0 : fderiv ℝ (fun y ↦ φ y * (surfaceFlux α u y).ofLp 0) x =
      φ x • fderiv ℝ (fun y ↦ (surfaceFlux α u y).ofLp 0) x +
        (surfaceFlux α u x).ofLp 0 • fderiv ℝ φ x :=
    (hφ.hasFDerivAt.mul hq₀.hasFDerivAt).fderiv
  have hp1 : fderiv ℝ (fun y ↦ φ y * (surfaceFlux α u y).ofLp 1) x =
      φ x • fderiv ℝ (fun y ↦ (surfaceFlux α u y).ofLp 1) x +
        (surfaceFlux α u x).ofLp 1 • fderiv ℝ φ x :=
    (hφ.hasFDerivAt.mul hq₁.hasFDerivAt).fderiv
  have hd0 : (fun y ↦ (φ y • surfaceFlux α u y).ofLp 0) =
      (fun y ↦ φ y * (surfaceFlux α u y).ofLp 0) := rfl
  have hd1 : (fun y ↦ (φ y • surfaceFlux α u y).ofLp 1) =
      (fun y ↦ φ y * (surfaceFlux α u y).ofLp 1) := rfl
  rw [continuousDiv_def, hd0, hd1, hp0, hp1, continuousEulerLagrangeOp_def, continuousDiv_def,
    PiLp.inner_apply]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, spatialGrad_coord0, spatialGrad_coord1, RCLike.inner_apply, conj_trivial]
  ring

/-- Integration-by-parts stationarity identity for the smoothed total-variation functional: on any
measurable domain $\Omega \subseteq \mathbb{R}^2$ where the boundary divergence integral
$\int_\Omega \mathrm{div}(\varphi\,\mathbf{q}_\alpha(u))\,\mathrm{d}x$ vanishes (e.g. for compactly
supported $\varphi$) and the integrands are integrable,
$$\int_\Omega \langle \mathbf{q}_\alpha(u)(x), \nabla \varphi(x) \rangle\,\mathrm{d}x =
  -\int_\Omega \varphi(x)\,E_\alpha(u)(x)\,\mathrm{d}x.$$ -/
theorem firstVariation_smoothedTVDensity_ibp {Ω : Set Plane2D} (hΩ : MeasurableSet Ω) {α : ℝ}
    {u φ : Plane2D → ℝ}
    (hq₀ : ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ (surfaceFlux α u y).ofLp 0) x)
    (hq₁ : ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ (surfaceFlux α u y).ofLp 1) x)
    (hφ : ∀ x ∈ Ω, DifferentiableAt ℝ φ x)
    (hint₁ : Integrable (fun x ↦ ⟪surfaceFlux α u x, spatialGrad φ x⟫_ℝ) (volume.restrict Ω))
    (hint₂ : Integrable (fun x ↦ φ x * continuousEulerLagrangeOp α u x) (volume.restrict Ω))
    (hbdry : ∫ x in Ω, continuousDiv (fun y ↦ φ y • surfaceFlux α u y) x = 0) :
    (∫ x in Ω, ⟪surfaceFlux α u x, spatialGrad φ x⟫_ℝ) =
      -∫ x in Ω, φ x * continuousEulerLagrangeOp α u x := by
  have hcongr : ∫ x in Ω, continuousDiv (fun y ↦ φ y • surfaceFlux α u y) x =
      ∫ x in Ω, (⟪surfaceFlux α u x, spatialGrad φ x⟫_ℝ +
        φ x * continuousEulerLagrangeOp α u x) :=
    setIntegral_congr_fun hΩ fun x hx ↦
      continuousDiv_smul_surfaceFlux (hq₀ x hx) (hq₁ x hx) (hφ x hx)
  rw [hcongr, integral_add hint₁ hint₂] at hbdry
  linarith

/-! ### 4. Continuous Variational Restoration Functional `(4)` -/

/-- Continuous minimized-surface image restoration functional:
$$\mathcal{E}_{\alpha, \lambda}(u) :=
  \frac{\lambda}{2} \int_\Omega (K u(x) - f(x))^2\,\mathrm{d}x
  + \int_\Omega \sqrt{\alpha + |\nabla u(x)|^2}\,\mathrm{d}x.$$ -/
noncomputable def continuousRestorationEnergy (Ω : Set Plane2D) (α lam : ℝ)
    (K : (Plane2D → ℝ) →ₗ[ℝ] (Plane2D → ℝ)) (f u : Plane2D → ℝ) : ℝ :=
  (lam / 2) * (∫ x in Ω, (K u x - f x) ^ 2) + smoothedTVIntegral Ω α u

/-- Definitional formula for `Papers.arxiv_1605_09113.continuousRestorationEnergy`. -/
theorem continuousRestorationEnergy_def (Ω : Set Plane2D) (α lam : ℝ)
    (K : (Plane2D → ℝ) →ₗ[ℝ] (Plane2D → ℝ)) (f u : Plane2D → ℝ) :
    continuousRestorationEnergy Ω α lam K f u =
      (lam / 2) * (∫ x in Ω, (K u x - f x) ^ 2) + smoothedTVIntegral Ω α u := rfl

/-- At $\alpha = 0$, the continuous minimized-surface restoration functional reduces to the
classical Rudin–Osher–Fatemi (ROF) isotropic total-variation model
$\frac{\lambda}{2}\int_\Omega (Ku - f)^2 + \int_\Omega |\nabla u|$. -/
theorem continuousRestorationEnergy_zero_alpha (Ω : Set Plane2D) (lam : ℝ)
    (K : (Plane2D → ℝ) →ₗ[ℝ] (Plane2D → ℝ)) (f u : Plane2D → ℝ) :
    continuousRestorationEnergy Ω 0 lam K f u =
      (lam / 2) * (∫ x in Ω, (K u x - f x) ^ 2) + ∫ x in Ω, ‖spatialGrad u x‖ := by
  rw [continuousRestorationEnergy_def, smoothedTVIntegral_def]
  congr 2
  ext x
  rw [smoothedTVDensity_def, smoothedNorm_zero_alpha]

/-- Pointwise convexity of the continuous restoration integrand
$\frac{\lambda}{2}(K u(x) - f(x))^2 + \sqrt{\alpha + |\nabla u(x)|^2}$ for $\alpha \ge 0$ and
$\lambda \ge 0$ at any point $x$ where $u_1, u_2$ are Fréchet differentiable. -/
theorem convex_continuousRestorationEnergy_pointwise {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (K : (Plane2D → ℝ) →ₗ[ℝ] (Plane2D → ℝ)) (f : Plane2D → ℝ)
    {u₁ u₂ : Plane2D → ℝ} {x : Plane2D}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (lam / 2) * (K (a • u₁ + b • u₂) x - f x) ^ 2 + smoothedTVDensity α (a • u₁ + b • u₂) x ≤
      a * ((lam / 2) * (K u₁ x - f x) ^ 2 + smoothedTVDensity α u₁ x) +
        b * ((lam / 2) * (K u₂ x - f x) ^ 2 + smoothedTVDensity α u₂ x) := by
  have hK : K (a • u₁ + b • u₂) x - f x = a * (K u₁ x - f x) + b * (K u₂ x - f x) := by
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination f x * hab
  have hsq : (K (a • u₁ + b • u₂) x - f x) ^ 2 ≤
      a * (K u₁ x - f x) ^ 2 + b * (K u₂ x - f x) ^ 2 := by
    rw [hK]
    have hdiff : a * (K u₁ x - f x) ^ 2 + b * (K u₂ x - f x) ^ 2 -
        (a * (K u₁ x - f x) + b * (K u₂ x - f x)) ^ 2 =
        a * b * ((K u₁ x - f x) - (K u₂ x - f x)) ^ 2 := by
      linear_combination (a * (K u₁ x - f x) ^ 2 + b * (K u₂ x - f x) ^ 2) * hab.symm
    nlinarith [sq_nonneg ((K u₁ x - f x) - (K u₂ x - f x)), mul_nonneg ha hb]
  have hgrad : spatialGrad (a • u₁ + b • u₂) x = a • spatialGrad u₁ x + b • spatialGrad u₂ x := by
    have hfd : fderiv ℝ (a • u₁ + b • u₂) x = a • fderiv ℝ u₁ x + b • fderiv ℝ u₂ x :=
      ((hu₁.hasFDerivAt.const_smul a).add (hu₂.hasFDerivAt.const_smul b)).fderiv
    ext i
    fin_cases i <;> simp [spatialGrad, hfd, planePoint]
  have htv : smoothedTVDensity α (a • u₁ + b • u₂) x ≤
      a * smoothedTVDensity α u₁ x + b * smoothedTVDensity α u₂ x := by
    rw [smoothedTVDensity_def, smoothedTVDensity_def, smoothedTVDensity_def, hgrad]
    exact (convexOn_smoothedNorm (E := Plane2D) hα).2 (mem_univ _) (mem_univ _) ha hb hab
  have hdata : (lam / 2) * (K (a • u₁ + b • u₂) x - f x) ^ 2 ≤
      (lam / 2) * (a * (K u₁ x - f x) ^ 2 + b * (K u₂ x - f x) ^ 2) :=
    mul_le_mul_of_nonneg_left hsq (by linarith)
  linarith

end Papers.arxiv_1605_09113
