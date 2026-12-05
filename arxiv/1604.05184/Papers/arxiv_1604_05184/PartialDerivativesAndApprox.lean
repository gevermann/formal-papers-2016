module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdon Atangana, "Derivative with two
   fractional orders: New door of investigation toward revolution in fractional calculus",
   arXiv:1604.05184, https://arxiv.org/abs/1604.05184. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1604_05184.Definitions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Partial Bi-Order Derivatives, Clairaut Symmetry, and Numerical Quadrature

Formalizes the partial and mixed bi-order fractional differential operators, Clairaut mixed-partial
symmetry, and the piecewise-linear numerical quadrature scheme from `arXiv:1604.05184`:

- First-order and mixed second-order partial derivatives (`partialDerivX`, `partialDerivT`,
  `partialMixedXT`, `partialMixedTX`), together with partial left-sided Caputo-type ($AC$) and
  Riemann–Liouville-type ($AR$) bi-order derivatives (`biOrderPartialCaputoX`,
  `biOrderPartialCaputoT`, `biOrderPartialRLX`, `biOrderPartialRLT`).
- Mixed two-variable $AC$ and $AR$ bi-order operators (`biOrderMixedCaputoXT`,
  `biOrderMixedCaputoTX`, `biOrderMixedRLXT`).
- Direct proof of Clairaut's theorem on the open rectangle $(0, x) \times (0, t)$ via Fubini's
  theorem and one-dimensional fundamental theorem of calculus
  (`partialMixedXT_eq_partialMixedTX_on`), yielding the mixed $AC$ symmetry
  `biOrderMixedCaputoXT_eq_biOrderMixedCaputoTX`.
- Uniform-grid piecewise-linear forward-difference quadrature (`gridPoint`, `biOrderCaputoApprox`),
  exactness on affine functions (`biOrderCaputoApprox_affine_eq`), and $O(\Delta t)$ convergence
  bounds (`abs_biOrderCaputo_sub_biOrderCaputoApprox_le`,
  `abs_biOrderCaputo_sub_biOrderCaputoApprox_le_gamma`).
- Formal counterexamples witnessing source discrepancies in Definitions 7 and 9 and Section 5.

## Main declarations

- `Papers.«arxiv-1604.05184».partialDerivX`, `Papers.«arxiv-1604.05184».partialDerivT`,
  `Papers.«arxiv-1604.05184».partialMixedXT`, `Papers.«arxiv-1604.05184».partialMixedTX`
- `Papers.«arxiv-1604.05184».biOrderPartialCaputoX`,
  `Papers.«arxiv-1604.05184».biOrderPartialCaputoT`,
  `Papers.«arxiv-1604.05184».biOrderPartialRLX`,
  `Papers.«arxiv-1604.05184».biOrderPartialRLT`
- `Papers.«arxiv-1604.05184».biOrderMixedCaputoXT`,
  `Papers.«arxiv-1604.05184».biOrderMixedCaputoTX`,
  `Papers.«arxiv-1604.05184».biOrderMixedRLXT`,
  `Papers.«arxiv-1604.05184».biOrderMixedRLXT_mul`
- `Papers.«arxiv-1604.05184».partialMixedXT_eq_partialMixedTX_on`,
  `Papers.«arxiv-1604.05184».biOrderMixedCaputoXT_eq_biOrderMixedCaputoTX`
- `Papers.«arxiv-1604.05184».gridPoint`, `Papers.«arxiv-1604.05184».paperDelta`,
  `Papers.«arxiv-1604.05184».paperApprox`, `Papers.«arxiv-1604.05184».paperApproxInDomain`,
  `Papers.«arxiv-1604.05184».biOrderCaputoApprox`
- `Papers.«arxiv-1604.05184».biOrderCaputoApprox_affine_eq`,
  `Papers.«arxiv-1604.05184».abs_biOrderCaputo_sub_biOrderCaputoApprox_le`,
  `Papers.«arxiv-1604.05184».abs_biOrderCaputo_sub_biOrderCaputoApprox_le_gamma`,
  `Papers.«arxiv-1604.05184».abs_biOrderPartialCaputoX_sub_biOrderCaputoApprox_le`,
  `Papers.«arxiv-1604.05184».abs_biOrderPartialCaputoX_sub_biOrderCaputoApprox_le_gamma`
- `Papers.«arxiv-1604.05184».biOrderPartialCaputoX_linear_x_ne_zero`,
  `Papers.«arxiv-1604.05184».not_biOrderMixedRLXT_eq_paper_product`,
  `Papers.«arxiv-1604.05184».paperDelta_one_zero_neg`,
  `Papers.«arxiv-1604.05184».not_paperApproxInDomain_pos_id`,
  `Papers.«arxiv-1604.05184».paperApprox_last_term_out_of_domain`,
  `Papers.«arxiv-1604.05184».paperEq607_id_neg`

## Source correspondence

In `main.tex` (Sections 4 and 5):
- Definition 7 (lines 489–501, eq. (28)): `biOrderPartialCaputoX`, `biOrderPartialCaputoT`,
  `biOrderPartialCaputoX_linear_x_ne_zero`
- Definition 8 (lines 502–514, eq. (29)): `biOrderPartialRLX`, `biOrderPartialRLT`
- Definition 9 (lines 515–539, eqs. (30)–(31)): `biOrderMixedCaputoXT`, `biOrderMixedCaputoTX`,
  `biOrderMixedRLXT`, `biOrderMixedRLXT_mul`, `not_biOrderMixedRLXT_eq_paper_product`
- Theorem 3 (lines 540–590, eqs. (32)–(36)): `partialMixedXT_eq_partialMixedTX_on`,
  `biOrderMixedCaputoXT_eq_biOrderMixedCaputoTX`
- Section 5 (lines 592–648, eqs. (37)–(39) and lines 611–632): `gridPoint`, `paperDelta`,
  `paperApprox`, `paperApproxInDomain`, `biOrderCaputoApprox`, `biOrderCaputoApprox_affine_eq`,
  `abs_biOrderCaputo_sub_biOrderCaputoApprox_le`,
  `abs_biOrderCaputo_sub_biOrderCaputoApprox_le_gamma`,
  `abs_biOrderPartialCaputoX_sub_biOrderCaputoApprox_le`,
  `abs_biOrderPartialCaputoX_sub_biOrderCaputoApprox_le_gamma`, `paperDelta_one_zero_neg`,
  `not_paperApproxInDomain_pos_id`, `paperApprox_last_term_out_of_domain`,
  `paperEq607_id_neg`

## Formalization notes

- Definition 7 (eq. (28), line 498) writes $\partial f(\xi, t) / \partial t^n$ instead of
  $\partial f(\xi, t) / \partial \xi$ inside the $x$-partial $AC$ integral
  (`biOrderPartialCaputoX_linear_x_ne_zero`).
- Definition 9 (eq. (31), lines 530–539) writes ${}_0^{AR} D_{x,t}^{\alpha, \beta} f(x, t)$ with
  $\frac{\partial^2 f}{\partial x \partial t}$ multiplying the double integral instead of
  $\frac{\partial^2}{\partial x \partial t}$ acting on the double integral
  (`not_biOrderMixedRLXT_eq_paper_product`).
- Section 5 (eqs. (37)–(39) and lines 611–632) uses $\frac{f(t) - f(t + \Delta t)}{2 \Delta t}$
  (eq. (37), line 607) and $\frac{f^{i+1} - f^i}{2 \Delta t}$ (lines 611–632 and eq. (39);
  spurious factor $1/2$ and wrong sign), sums $i = 0$ to $n$ instead of $0$ to $n - 1$
  (`paperApprox_last_term_out_of_domain`), and defines $\delta_{n,i}$ in eq. (38) (lines 634–641)
  with reversed limits $(t_n - t_{i+1})^{1-\alpha} E_{\beta, 2-\alpha}(\dots) -
  (t_n - t_i)^{1-\alpha} E_{\beta, 2-\alpha}(\dots)$ using $(t_n - t_{i+1})^{\beta+\alpha}$
  in both terms and $E_{\beta, 2-\alpha}$ in place of the exact kernel antiderivative
  (`paperDelta_one_zero_neg`, `not_paperApproxInDomain_pos_id`, `paperEq607_id_neg`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_1604_05184

/-! ### Partial and Mixed Derivatives and Definitions of Two-Variable Bi-Order Operators -/

/-- First-order partial derivative of $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ with
respect to the first (spatial) variable $x$ at $(x, t)$. -/
noncomputable def partialDerivX (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun ξ ↦ f ξ t) x

/-- Definitional unfolding of `partialDerivX`. -/
lemma partialDerivX_def (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDerivX f x t = deriv (fun ξ ↦ f ξ t) x := rfl

/-- First-order partial derivative of $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ with
respect to the second (temporal) variable $t$ at $(x, t)$. -/
noncomputable def partialDerivT (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ ↦ f x τ) t

/-- Definitional unfolding of `partialDerivT`. -/
lemma partialDerivT_def (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialDerivT f x t = deriv (fun τ ↦ f x τ) t := rfl

/-- Mixed partial derivative $\partial_x (\partial_t f)(x, t)$. -/
noncomputable def partialMixedXT (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun ξ ↦ partialDerivT f ξ t) x

/-- Definitional unfolding of `partialMixedXT`. -/
lemma partialMixedXT_def (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialMixedXT f x t = deriv (fun ξ ↦ partialDerivT f ξ t) x := rfl

/-- Mixed partial derivative $\partial_t (\partial_x f)(x, t)$. -/
noncomputable def partialMixedTX (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ ↦ partialDerivX f x τ) t

/-- Definitional unfolding of `partialMixedTX`. -/
lemma partialMixedTX_def (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialMixedTX f x t = deriv (fun τ ↦ partialDerivX f x τ) t := rfl

/-- The spatial partial derivative vanishes on the zero function. -/
@[simp, grind =]
theorem partialDerivX_zero (x t : ℝ) : partialDerivX 0 x t = 0 := by
  rw [partialDerivX_def]
  simp

/-- The temporal partial derivative vanishes on the zero function. -/
@[simp, grind =]
theorem partialDerivT_zero (x t : ℝ) : partialDerivT 0 x t = 0 := by
  rw [partialDerivT_def]
  simp

/-- The mixed partial derivative $\partial_x \partial_t$ vanishes on the zero function. -/
@[simp, grind =]
theorem partialMixedXT_zero (x t : ℝ) : partialMixedXT 0 x t = 0 := by
  rw [partialMixedXT_def]
  simp

/-- The mixed partial derivative $\partial_t \partial_x$ vanishes on the zero function. -/
@[simp, grind =]
theorem partialMixedTX_zero (x t : ℝ) : partialMixedTX 0 x t = 0 := by
  rw [partialMixedTX_def]
  simp

/-- Left-sided Caputo-type ($AC$) partial bi-order fractional derivative in the spatial variable $x$
at $(x, t)$:
$$({}_0^{AC} D_x^{\alpha, \beta} f)(x, t) = \frac{A(\beta)}{1 - \beta} \frac{1}{\Gamma(1 - \alpha)}
\int_0^x \frac{\partial f(\xi, t)}{\partial \xi} k_{\alpha, \beta}(x - \xi)\,\mathrm{d}\xi.$$ -/
noncomputable def biOrderPartialCaputoX (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  biOrderCaputo A α β 0 (fun ξ ↦ f ξ t) x

/-- Definitional unfolding of `biOrderPartialCaputoX`. -/
lemma biOrderPartialCaputoX_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    biOrderPartialCaputoX A α β f x t = biOrderCaputo A α β 0 (fun ξ ↦ f ξ t) x := rfl

/-- Left-sided Caputo-type ($AC$) partial bi-order fractional derivative in the temporal variable
$t$ at $(x, t)$:
$$({}_0^{AC} D_t^{\alpha, \beta} f)(x, t) = \frac{A(\beta)}{1 - \beta} \frac{1}{\Gamma(1 - \alpha)}
\int_0^t \frac{\partial f(x, \tau)}{\partial \tau} k_{\alpha, \beta}(t - \tau)\,\mathrm{d}\tau.$$ -/
noncomputable def biOrderPartialCaputoT (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  biOrderCaputo A α β 0 (fun τ ↦ f x τ) t

/-- Definitional unfolding of `biOrderPartialCaputoT`. -/
lemma biOrderPartialCaputoT_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    biOrderPartialCaputoT A α β f x t = biOrderCaputo A α β 0 (fun τ ↦ f x τ) t := rfl

/-- The spatial partial $AC$ derivative vanishes on the zero function. -/
@[simp, grind =]
theorem biOrderPartialCaputoX_zero (A : ℝ → ℝ) (α β x t : ℝ) :
    biOrderPartialCaputoX A α β 0 x t = 0 := by
  rw [biOrderPartialCaputoX_def]
  exact biOrderCaputo_zero A α β 0 x

/-- The temporal partial $AC$ derivative vanishes on the zero function. -/
@[simp, grind =]
theorem biOrderPartialCaputoT_zero (A : ℝ → ℝ) (α β x t : ℝ) :
    biOrderPartialCaputoT A α β 0 x t = 0 := by
  rw [biOrderPartialCaputoT_def]
  exact biOrderCaputo_zero A α β 0 t

/-- Left-sided Riemann–Liouville-type ($AR$) partial bi-order fractional derivative in the spatial
variable $x$ at $(x, t)$:
$$({}_0^{AR} D_x^{\alpha, \beta} f)(x, t) = \frac{A(\beta)}{1 - \beta} \frac{1}{\Gamma(1 - \alpha)}
\frac{\partial}{\partial x} \int_0^x f(\xi, t) k_{\alpha, \beta}(x - \xi)\,\mathrm{d}\xi.$$ -/
noncomputable def biOrderPartialRLX (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  biOrderRL A α β 0 (fun ξ ↦ f ξ t) x

/-- Definitional unfolding of `biOrderPartialRLX`. -/
lemma biOrderPartialRLX_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    biOrderPartialRLX A α β f x t = biOrderRL A α β 0 (fun ξ ↦ f ξ t) x := rfl

/-- Left-sided Riemann–Liouville-type ($AR$) partial bi-order fractional derivative in the temporal
variable $t$ at $(x, t)$:
$$({}_0^{AR} D_t^{\alpha, \beta} f)(x, t) = \frac{A(\beta)}{1 - \beta} \frac{1}{\Gamma(1 - \alpha)}
\frac{\partial}{\partial t} \int_0^t f(x, \tau) k_{\alpha, \beta}(t - \tau)\,\mathrm{d}\tau.$$ -/
noncomputable def biOrderPartialRLT (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  biOrderRL A α β 0 (fun τ ↦ f x τ) t

/-- Definitional unfolding of `biOrderPartialRLT`. -/
lemma biOrderPartialRLT_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    biOrderPartialRLT A α β f x t = biOrderRL A α β 0 (fun τ ↦ f x τ) t := rfl

/-- The spatial partial $AR$ derivative vanishes on the zero function. -/
@[simp, grind =]
theorem biOrderPartialRLX_zero (A : ℝ → ℝ) (α β x t : ℝ) :
    biOrderPartialRLX A α β 0 x t = 0 := by
  rw [biOrderPartialRLX_def, biOrderRL_def]
  simp

/-- The temporal partial $AR$ derivative vanishes on the zero function. -/
@[simp, grind =]
theorem biOrderPartialRLT_zero (A : ℝ → ℝ) (α β x t : ℝ) :
    biOrderPartialRLT A α β 0 x t = 0 := by
  rw [biOrderPartialRLT_def, biOrderRL_def]
  simp

/-- Mixed Caputo-type ($AC$) bi-order fractional derivative in $(x, t)$ order:
$$({}_0^{AC} D_{x,t}^{\alpha, \beta} f)(x, t) = \frac{A(\beta)}{1 - \beta}
\frac{1}{\Gamma(1 - \alpha)} \int_0^x \int_0^t \frac{\partial^2 f(\xi, \tau)}{\partial \xi
\partial \tau} k_{\alpha, \beta}(x - \xi)
k_{\alpha, \beta}(t - \tau)\,\mathrm{d}\tau\,\mathrm{d}\xi.$$ -/
noncomputable def biOrderMixedCaputoXT (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  biOrderPrefactor A α β * ∫ ξ in Ioo 0 x, ∫ τ in Ioo 0 t,
    partialMixedXT f ξ τ * biOrderKernelBase α β (x - ξ) * biOrderKernelBase α β (t - τ)

/-- Definitional unfolding of `biOrderMixedCaputoXT`. -/
lemma biOrderMixedCaputoXT_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    biOrderMixedCaputoXT A α β f x t =
      biOrderPrefactor A α β * ∫ ξ in Ioo 0 x, ∫ τ in Ioo 0 t,
        partialMixedXT f ξ τ * biOrderKernelBase α β (x - ξ) * biOrderKernelBase α β (t - τ) :=
  rfl

/-- Mixed Caputo-type ($AC$) bi-order fractional derivative in $(t, x)$ order:
$$({}_0^{AC} D_{t,x}^{\alpha, \beta} f)(x, t) = \frac{A(\beta)}{1 - \beta}
\frac{1}{\Gamma(1 - \alpha)} \int_0^t \int_0^x \frac{\partial^2 f(\xi, \tau)}{\partial \tau
\partial \xi} k_{\alpha, \beta}(t - \tau)
k_{\alpha, \beta}(x - \xi)\,\mathrm{d}\xi\,\mathrm{d}\tau.$$ -/
noncomputable def biOrderMixedCaputoTX (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  biOrderPrefactor A α β * ∫ τ in Ioo 0 t, ∫ ξ in Ioo 0 x,
    partialMixedTX f ξ τ * biOrderKernelBase α β (t - τ) * biOrderKernelBase α β (x - ξ)

/-- Definitional unfolding of `biOrderMixedCaputoTX`. -/
lemma biOrderMixedCaputoTX_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    biOrderMixedCaputoTX A α β f x t =
      biOrderPrefactor A α β * ∫ τ in Ioo 0 t, ∫ ξ in Ioo 0 x,
        partialMixedTX f ξ τ * biOrderKernelBase α β (t - τ) * biOrderKernelBase α β (x - ξ) :=
  rfl

/-- Mixed Riemann–Liouville-type ($AR$) bi-order fractional derivative in $(x, t)$ order:
$$({}_0^{AR} D_{x,t}^{\alpha, \beta} f)(x, t) = \frac{A(\beta)}{1 - \beta}
\frac{1}{\Gamma(1 - \alpha)} \frac{\partial^2}{\partial x \partial t}
\int_0^x \int_0^t f(\xi, \tau) k_{\alpha, \beta}(x - \xi) k_{\alpha, \beta}(t - \tau)\,
\mathrm{d}\tau\,\mathrm{d}\xi.$$ -/
noncomputable def biOrderMixedRLXT (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  biOrderPrefactor A α β * deriv (fun y ↦ deriv (fun s ↦ ∫ ξ in Ioo 0 y, ∫ τ in Ioo 0 s,
    f ξ τ * biOrderKernelBase α β (y - ξ) * biOrderKernelBase α β (s - τ)) t) x

/-- Definitional unfolding of `biOrderMixedRLXT`. -/
lemma biOrderMixedRLXT_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    biOrderMixedRLXT A α β f x t =
      biOrderPrefactor A α β * deriv (fun y ↦ deriv (fun s ↦ ∫ ξ in Ioo 0 y, ∫ τ in Ioo 0 s,
        f ξ τ * biOrderKernelBase α β (y - ξ) * biOrderKernelBase α β (s - τ)) t) x :=
  rfl

/-- The mixed $AC$ derivative in $(x, t)$ order vanishes on the zero function. -/
@[simp, grind =]
theorem biOrderMixedCaputoXT_zero (A : ℝ → ℝ) (α β x t : ℝ) :
    biOrderMixedCaputoXT A α β 0 x t = 0 := by
  rw [biOrderMixedCaputoXT_def]
  simp

/-- The mixed $AC$ derivative in $(t, x)$ order vanishes on the zero function. -/
@[simp, grind =]
theorem biOrderMixedCaputoTX_zero (A : ℝ → ℝ) (α β x t : ℝ) :
    biOrderMixedCaputoTX A α β 0 x t = 0 := by
  rw [biOrderMixedCaputoTX_def]
  simp

/-- The mixed $AR$ derivative vanishes on the zero function. -/
@[simp, grind =]
theorem biOrderMixedRLXT_zero (A : ℝ → ℝ) (α β x t : ℝ) :
    biOrderMixedRLXT A α β 0 x t = 0 := by
  rw [biOrderMixedRLXT_def]
  simp

/-- For $x \le 0$, the mixed $AC$ derivative in $(x, t)$ order vanishes. -/
@[grind =]
theorem biOrderMixedCaputoXT_of_nonpos_left (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ)
    {x : ℝ} (hx : x ≤ 0) (t : ℝ) : biOrderMixedCaputoXT A α β f x t = 0 := by
  rw [biOrderMixedCaputoXT_def, Ioo_eq_empty_of_le hx, setIntegral_empty, mul_zero]

/-- For $t \le 0$, the mixed $AC$ derivative in $(x, t)$ order vanishes. -/
@[grind =]
theorem biOrderMixedCaputoXT_of_nonpos_right (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ)
    (x : ℝ) {t : ℝ} (ht : t ≤ 0) : biOrderMixedCaputoXT A α β f x t = 0 := by
  rw [biOrderMixedCaputoXT_def, Ioo_eq_empty_of_le ht]
  simp

/-- For $x \le 0$, the mixed $AC$ derivative in $(t, x)$ order vanishes. -/
@[grind =]
theorem biOrderMixedCaputoTX_of_nonpos_left (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ)
    {x : ℝ} (hx : x ≤ 0) (t : ℝ) : biOrderMixedCaputoTX A α β f x t = 0 := by
  rw [biOrderMixedCaputoTX_def, Ioo_eq_empty_of_le hx]
  simp

/-- For $t \le 0$, the mixed $AC$ derivative in $(t, x)$ order vanishes. -/
@[grind =]
theorem biOrderMixedCaputoTX_of_nonpos_right (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ → ℝ)
    (x : ℝ) {t : ℝ} (ht : t ≤ 0) : biOrderMixedCaputoTX A α β f x t = 0 := by
  rw [biOrderMixedCaputoTX_def, Ioo_eq_empty_of_le ht, setIntegral_empty, mul_zero]

private lemma biOrderPrefactor_ne_zero {A : ℝ → ℝ} {α β : ℝ}
    (hA : A β ≠ 0) (hα1 : α < 1) (hβ1 : β < 1) :
    biOrderPrefactor A α β ≠ 0 := by
  rw [biOrderPrefactor_def]
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  exact div_ne_zero (div_ne_zero hA h1β) hG

private lemma biOrderPrefactor_pos {A : ℝ → ℝ} {α β : ℝ}
    (hA : 0 < A β) (hα1 : α < 1) (hβ1 : β < 1) :
    0 < biOrderPrefactor A α β := by
  rw [biOrderPrefactor_def]
  exact div_pos (div_pos hA (sub_pos.mpr hβ1)) (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))

/-- Counterexample witness for the spatial $AC$ partial derivative: on $f(x, t) = x$ at $x = 1$,
`biOrderPartialCaputoX` is nonzero whenever $A(\beta) \ne 0$ and $\alpha, \beta \in (0, 1)$, whereas
replacing the integrand derivative $\partial f / \partial \xi$ by $\partial f / \partial t$ yields
$0$. -/
theorem biOrderPartialCaputoX_linear_x_ne_zero {A : ℝ → ℝ} {α β : ℝ}
    (hA : A β ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (t : ℝ) :
    biOrderPartialCaputoX A α β (fun x _ ↦ x) 1 t ≠ 0 ∧
      biOrderPrefactor A α β *
        ∫ ξ in Ioo 0 1, partialDerivT (fun x _ ↦ x) ξ t * biOrderKernelBase α β (1 - ξ) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [biOrderPartialCaputoX_def]
    change biOrderCaputo A α β 0 id 1 ≠ 0
    rw [biOrderCaputo_id_eq A hα0 hα1 hβ0 hβ1 zero_le_one, sub_zero]
    exact mul_ne_zero (biOrderPrefactor_ne_zero hA hα1 hβ1)
      (biOrderKernelAntideriv_pos hα0 hα1 hβ0 hβ1 zero_lt_one).ne'
  · have hzero : ∀ ξ : ℝ, partialDerivT (fun x _ ↦ x) ξ t = 0 := fun ξ ↦ by
      rw [partialDerivT_def]
      exact deriv_const t ξ
    simp [hzero]

private noncomputable def linKernelIntegral (α β y : ℝ) : ℝ :=
  ∫ ξ in Ioo 0 y, ξ * biOrderKernelBase α β (y - ξ)

private lemma integrableOn_id_mul_biOrderKernelBase_Ioo {α β y : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    IntegrableOn (fun u : ℝ ↦ u * biOrderKernelBase α β u) (Ioo 0 y) := by
  have hk := integrableOn_biOrderKernelBase_Ioo (α := α) (β := β) (T := y) hα1 hβ0 hβ1
  refine (hk.const_mul y).mono' ?_ ?_
  · exact ((continuousOn_id).mul ((continuousOn_biOrderKernelBase_Ioi hβ0).mono
      Ioo_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hk_nn : 0 ≤ biOrderKernelBase α β u := biOrderKernelBase_nonneg hβ0 hβ1 hu.1.le
    rw [Real.norm_of_nonneg (mul_nonneg hu.1.le hk_nn), mul_comm y]
    exact (mul_le_mul_of_nonneg_right hu.2.le hk_nn).trans_eq (mul_comm y _)

private lemma linKernelIntegral_eq {α β y : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 ≤ y) :
    linKernelIntegral α β y =
      y * (∫ u in (0 : ℝ)..y, biOrderKernelBase α β u) -
        ∫ u in (0 : ℝ)..y, u * biOrderKernelBase α β u := by
  dsimp only [linKernelIntegral]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy]
  have hsub_comp := intervalIntegral.integral_comp_sub_left (a := 0) (b := y)
    (fun u ↦ (y - u) * biOrderKernelBase α β u) y
  rw [sub_self, sub_zero] at hsub_comp
  have hsub : (∫ ξ in (0 : ℝ)..y, ξ * biOrderKernelBase α β (y - ξ)) =
      ∫ u in (0 : ℝ)..y, (y - u) * biOrderKernelBase α β u := by
    rw [← hsub_comp]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [sub_sub_cancel]
  rw [hsub]
  have h1 : IntervalIntegrable (fun u : ℝ ↦ y * biOrderKernelBase α β u) volume 0 y :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hy).mpr
      (integrableOn_biOrderKernelBase_Ioo hα1 hβ0 hβ1)).const_mul y
  have h2 : IntervalIntegrable (fun u : ℝ ↦ u * biOrderKernelBase α β u) volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hy).mpr
      (integrableOn_id_mul_biOrderKernelBase_Ioo hα1 hβ0 hβ1)
  have hcongr : (∫ u in (0 : ℝ)..y, (y - u) * biOrderKernelBase α β u) =
      ∫ u in (0 : ℝ)..y, (y * biOrderKernelBase α β u - u * biOrderKernelBase α β u) :=
    intervalIntegral.integral_congr fun u _ ↦ sub_mul y u _
  rw [hcongr, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]

private lemma hasDerivAt_linKernelIntegral {α β y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 < y) :
    HasDerivAt (linKernelIntegral α β) (biOrderKernelAntideriv α β y) y := by
  have hk_int : IntervalIntegrable (biOrderKernelBase α β) volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le).mpr
      (integrableOn_biOrderKernelBase_Ioo hα1 hβ0 hβ1)
  have huk_int : IntervalIntegrable (fun u : ℝ ↦ u * biOrderKernelBase α β u) volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le).mpr
      (integrableOn_id_mul_biOrderKernelBase_Ioo hα1 hβ0 hβ1)
  have hk_cont : ContinuousAt (biOrderKernelBase α β) y :=
    (continuousOn_biOrderKernelBase_Ioi hβ0).continuousAt (Ioi_mem_nhds hy)
  have huk_cont : ContinuousAt (fun u : ℝ ↦ u * biOrderKernelBase α β u) y :=
    continuousAt_id.mul hk_cont
  have hk_meas : StronglyMeasurableAtFilter (biOrderKernelBase α β) (𝓝 y) :=
    ⟨Ioi 0, Ioi_mem_nhds hy,
      (continuousOn_biOrderKernelBase_Ioi hβ0).aestronglyMeasurable measurableSet_Ioi⟩
  have huk_meas : StronglyMeasurableAtFilter (fun u : ℝ ↦ u * biOrderKernelBase α β u) (𝓝 y) :=
    ⟨Ioi 0, Ioi_mem_nhds hy,
      ((continuousOn_id).mul (continuousOn_biOrderKernelBase_Ioi hβ0)).aestronglyMeasurable
        measurableSet_Ioi⟩
  have hd1 := intervalIntegral.integral_hasDerivAt_right hk_int hk_meas hk_cont
  have hd2 := intervalIntegral.integral_hasDerivAt_right huk_int huk_meas huk_cont
  have hd_comb := ((hasDerivAt_id y).mul hd1).sub hd2
  dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq] at hd_comb
  have hval : 1 * (∫ u in (0 : ℝ)..y, biOrderKernelBase α β u) +
        y * biOrderKernelBase α β y - y * biOrderKernelBase α β y =
      biOrderKernelAntideriv α β y := by
    rw [one_mul, add_sub_cancel_right, intervalIntegral.integral_of_le hy.le,
      integral_Ioc_eq_integral_Ioo,
      integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 hy.le]
  rw [hval] at hd_comb
  refine hd_comb.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with u hu
  exact linKernelIntegral_eq hα1 hβ0 hβ1 (mem_Ioi.mp hu).le

private lemma doubleIntegral_mul_eq_linKernelIntegral (α β y s : ℝ) :
    (∫ ξ in Ioo 0 y, ∫ τ in Ioo 0 s,
      (ξ * τ) * biOrderKernelBase α β (y - ξ) * biOrderKernelBase α β (s - τ)) =
      linKernelIntegral α β y * linKernelIntegral α β s := by
  have hinner : ∀ ξ : ℝ, (∫ τ in Ioo 0 s,
      (ξ * τ) * biOrderKernelBase α β (y - ξ) * biOrderKernelBase α β (s - τ)) =
      (ξ * biOrderKernelBase α β (y - ξ)) * linKernelIntegral α β s := fun ξ ↦ by
    have hcongr : (∫ τ in Ioo 0 s,
        (ξ * τ) * biOrderKernelBase α β (y - ξ) * biOrderKernelBase α β (s - τ)) =
        ∫ τ in Ioo 0 s, (ξ * biOrderKernelBase α β (y - ξ)) *
          (τ * biOrderKernelBase α β (s - τ)) :=
      setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by ring
    rw [hcongr, integral_const_mul, linKernelIntegral]
  simp_rw [hinner, integral_mul_const, linKernelIntegral]

/-- Explicit evaluation of the mixed $AR$ derivative on $f(\xi, \tau) = \xi \tau$ for $x, t > 0$
and $\alpha, \beta \in (0, 1)$. -/
theorem biOrderMixedRLXT_mul (A : ℝ → ℝ) {α β x t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) (ht : 0 < t) :
    biOrderMixedRLXT A α β (fun ξ τ ↦ ξ * τ) x t =
      biOrderPrefactor A α β *
        (biOrderKernelAntideriv α β x * biOrderKernelAntideriv α β t) := by
  rw [biOrderMixedRLXT_def]
  congr 1
  have hinner : ∀ y : ℝ,
      deriv (fun s ↦ ∫ ξ in Ioo 0 y, ∫ τ in Ioo 0 s,
        (ξ * τ) * biOrderKernelBase α β (y - ξ) * biOrderKernelBase α β (s - τ)) t =
      linKernelIntegral α β y * biOrderKernelAntideriv α β t := fun y ↦ by
    have heq : (fun s ↦ ∫ ξ in Ioo 0 y, ∫ τ in Ioo 0 s,
          (ξ * τ) * biOrderKernelBase α β (y - ξ) * biOrderKernelBase α β (s - τ)) =
        fun s ↦ linKernelIntegral α β y * linKernelIntegral α β s :=
      funext (doubleIntegral_mul_eq_linKernelIntegral α β y)
    rw [heq]
    exact ((hasDerivAt_linKernelIntegral hα0 hα1 hβ0 hβ1 ht).const_mul _).deriv
  simp_rw [hinner]
  exact ((hasDerivAt_linKernelIntegral hα0 hα1 hβ0 hβ1 hx).mul_const _).deriv

/-- Counterexample witnessing that the mixed $AR$ derivative is not equal to multiplying
$\frac{\partial^2 f}{\partial x \partial t}$ by the double integral: on $f(\xi, \tau) = \xi \tau$ at
$(x, t) = (1, 1)$, whenever $A(\beta) \ne 0$ and $\alpha, \beta \in (0, 1)$, the two expressions
differ strictly. -/
theorem not_biOrderMixedRLXT_eq_paper_product {A : ℝ → ℝ} {α β : ℝ}
    (hA : A β ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    biOrderMixedRLXT A α β (fun ξ τ ↦ ξ * τ) 1 1 ≠
      biOrderPrefactor A α β * partialMixedXT (fun ξ τ ↦ ξ * τ) 1 1 *
        ∫ ξ in Ioo 0 1, ∫ τ in Ioo 0 1,
          (ξ * τ) * biOrderKernelBase α β (1 - ξ) * biOrderKernelBase α β (1 - τ) := by
  have hpm : partialMixedXT (fun ξ τ ↦ ξ * τ) 1 1 = 1 := by
    have hpt : ∀ ξ : ℝ, partialDerivT (fun u τ ↦ u * τ) ξ 1 = ξ := fun ξ ↦ by
      rw [partialDerivT_def]
      simp
    rw [partialMixedXT_def]
    simp_rw [hpt]
    simp
  rw [biOrderMixedRLXT_mul A hα0 hα1 hβ0 hβ1 zero_lt_one zero_lt_one, hpm, mul_one,
    doubleIntegral_mul_eq_linKernelIntegral]
  have hJ_nn : 0 ≤ linKernelIntegral α β 1 := by
    refine setIntegral_nonneg measurableSet_Ioo fun ξ hξ ↦ ?_
    exact mul_nonneg hξ.1.le (biOrderKernelBase_nonneg hβ0 hβ1 (sub_pos.mpr hξ.2).le)
  have hPhi_eq : biOrderKernelAntideriv α β 1 = ∫ ξ in Ioo 0 1, biOrderKernelBase α β (1 - ξ) := by
    rw [← integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 zero_le_one,
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (biOrderKernelBase α β) 1
    rw [sub_self, sub_zero] at hsub
    exact hsub.symm
  have hJ_lt : linKernelIntegral α β 1 < biOrderKernelAntideriv α β 1 := by
    rw [linKernelIntegral, hPhi_eq, ← sub_pos]
    have hk_int : IntegrableOn (fun ξ : ℝ ↦ biOrderKernelBase α β (1 - ξ)) (Ioo 0 1) :=
      integrableOn_biOrderKernelBase_sub_Ioo hα1 hβ0 hβ1
    have hJ_int : IntegrableOn (fun ξ : ℝ ↦ ξ * biOrderKernelBase α β (1 - ξ)) (Ioo 0 1) := by
      refine hk_int.mono' ?_ ?_
      · exact ((continuousOn_id).mul ((continuousOn_biOrderKernelBase_Ioi hβ0).comp
          (continuousOn_const.sub continuousOn_id)
          fun ξ (hξ : ξ ∈ Ioo 0 1) ↦ sub_pos.mpr hξ.2)).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
        have hk_nn := biOrderKernelBase_nonneg (α := α) hβ0 hβ1 (sub_pos.mpr hξ.2).le
        rw [Real.norm_of_nonneg (mul_nonneg hξ.1.le hk_nn)]
        exact mul_le_of_le_one_left hk_nn hξ.2.le
    change 0 < (∫ ξ in Ioo 0 1, biOrderKernelBase α β (1 - ξ)) -
      ∫ ξ in Ioo 0 1, ξ * biOrderKernelBase α β (1 - ξ)
    rw [← integral_sub hk_int hJ_int]
    change 0 < ∫ ξ in Ioo 0 1,
      ((fun u ↦ biOrderKernelBase α β (1 - u)) -
        (fun u ↦ u * biOrderKernelBase α β (1 - u))) ξ
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ (hk_int.sub hJ_int)]
    · have hvol : 0 < volume (Ioo (0 : ℝ) 1) := by
        rw [Real.volume_Ioo]; norm_num
      refine hvol.trans_le (measure_mono fun ξ hξ ↦ ⟨?_, hξ⟩)
      have hdiff_pos : 0 < biOrderKernelBase α β (1 - ξ) - ξ * biOrderKernelBase α β (1 - ξ) := by
        rw [← one_sub_mul]
        exact mul_pos (sub_pos.mpr hξ.2) (biOrderKernelBase_pos hβ0 hβ1 (sub_pos.mpr hξ.2))
      exact hdiff_pos.ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      rw [Pi.sub_apply, ← one_sub_mul]
      exact mul_nonneg (sub_pos.mpr hξ.2).le
        (biOrderKernelBase_nonneg hβ0 hβ1 (sub_pos.mpr hξ.2).le)
  have hsq_lt : linKernelIntegral α β 1 * linKernelIntegral α β 1 <
      biOrderKernelAntideriv α β 1 * biOrderKernelAntideriv α β 1 :=
    mul_lt_mul'' hJ_lt hJ_lt hJ_nn hJ_nn
  intro heq
  exact hsq_lt.ne' (mul_left_cancel₀ (biOrderPrefactor_ne_zero hA hα1 hβ1) heq)

/-! ### Clairaut's Theorem and Symmetry of the Mixed AC Derivative -/

private lemma continuousOn_intervalIntegral_of_continuousOn {F : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun τ ↦ ∫ u in a..b, F u τ) (Icc c d) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  by_cases hcd : c ≤ d
  · obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
    refine continuousOn_of_dominated (bound := fun _ ↦ max M 0) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · intro τ hτ
      have hcont_u : ContinuousOn (fun u ↦ F u τ) (Ioc a b) := by
        refine hF.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ?_
        exact ⟨Ioc_subset_Icc_self hu, hτ⟩
      exact hcont_u.aestronglyMeasurable measurableSet_Ioc
    · intro τ hτ
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (hM (u, τ) ⟨Ioc_subset_Icc_self hu, hτ⟩).trans (le_max_left M 0)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      refine hF.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ?_
      exact ⟨Ioc_subset_Icc_self hu, hτ⟩
  · push Not at hcd
    rw [Icc_eq_empty_of_lt hcd]
    exact continuousOn_empty _

private lemma rect_integral_mixedXT_eq_mixedTX {f : ℝ → ℝ → ℝ} {x t a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (ha0 : 0 < a) (hbx : b < x) (hc0 : 0 < c) (hdt : d < t)
    (hdiff : ∀ ξ ∈ Ioo 0 x, ∀ τ ∈ Ioo 0 t,
      DifferentiableAt ℝ (fun u ↦ f u τ) ξ ∧ DifferentiableAt ℝ (fun v ↦ f ξ v) τ ∧
        DifferentiableAt ℝ (fun u ↦ partialDerivT f u τ) ξ ∧
        DifferentiableAt ℝ (fun v ↦ partialDerivX f ξ v) τ)
    (hcontXT : ContinuousOn (Function.uncurry (partialMixedXT f)) (Icc 0 x ×ˢ Icc 0 t))
    (hcontTX : ContinuousOn (Function.uncurry (partialMixedTX f)) (Icc 0 x ×ˢ Icc 0 t)) :
    (∫ u in Ioo a b, ∫ τ in Ioo c d, partialMixedXT f u τ) =
      ∫ u in Ioo a b, ∫ τ in Ioo c d, partialMixedTX f u τ := by
  have hbox_sub : Icc a b ×ˢ Icc c d ⊆ Icc 0 x ×ˢ Icc 0 t := by
    intro p hp
    exact ⟨⟨ha0.le.trans hp.1.1, hp.1.2.trans hbx.le⟩,
      ⟨hc0.le.trans hp.2.1, hp.2.2.trans hdt.le⟩⟩
  have hboxXT : ContinuousOn (Function.uncurry (partialMixedXT f)) (Icc a b ×ˢ Icc c d) :=
    hcontXT.mono hbox_sub
  have hboxTX : ContinuousOn (Function.uncurry (partialMixedTX f)) (Icc a b ×ˢ Icc c d) :=
    hcontTX.mono hbox_sub
  have ha_mem : a ∈ Ioo 0 x := ⟨ha0, hab.trans_lt hbx⟩
  have hb_mem : b ∈ Ioo 0 x := ⟨ha0.trans_le hab, hbx⟩
  have hc_mem : c ∈ Ioo 0 t := ⟨hc0, hcd.trans_lt hdt⟩
  have hd_mem : d ∈ Ioo 0 t := ⟨hc0.trans_le hcd, hdt⟩
  let φ : ℝ → ℝ := fun τ ↦ f b τ - f a τ
  have hφ_deriv : ∀ τ ∈ uIcc c d,
      HasDerivAt φ (∫ u in a..b, partialMixedXT f u τ) τ := fun τ hτ ↦ by
    rw [uIcc_of_le hcd] at hτ
    have hτ_mem : τ ∈ Ioo 0 t := ⟨hc0.trans_le hτ.1, hτ.2.trans_lt hdt⟩
    have hd1 : HasDerivAt (fun v ↦ f b v) (partialDerivT f b τ) τ := by
      rw [partialDerivT_def]
      exact (hdiff b hb_mem τ hτ_mem).2.1.hasDerivAt
    have hd2 : HasDerivAt (fun v ↦ f a v) (partialDerivT f a τ) τ := by
      rw [partialDerivT_def]
      exact (hdiff a ha_mem τ hτ_mem).2.1.hasDerivAt
    have hftc_u : (∫ u in a..b, partialMixedXT f u τ) =
        partialDerivT f b τ - partialDerivT f a τ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ partialDerivT f u τ) (fun u hu ↦ ?_) ?_
      · rw [uIcc_of_le hab] at hu
        have hu_mem : u ∈ Ioo 0 x := ⟨ha0.trans_le hu.1, hu.2.trans_lt hbx⟩
        rw [partialMixedXT_def]
        exact (hdiff u hu_mem τ hτ_mem).2.2.1.hasDerivAt
      · exact (hboxXT.comp (continuousOn_id.prodMk continuousOn_const)
          fun u hu ↦ ⟨hu, hτ⟩).intervalIntegrable_of_Icc hab
    rw [hftc_u]
    exact hd1.sub hd2
  have hφ_int : IntervalIntegrable (fun τ ↦ ∫ u in a..b, partialMixedXT f u τ) volume c d :=
    (continuousOn_intervalIntegral_of_continuousOn hab hboxXT).intervalIntegrable_of_Icc hcd
  have hleft : (f b d - f a d) - (f b c - f a c) =
      ∫ τ in c..d, ∫ u in a..b, partialMixedXT f u τ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ_int).symm
  let ψ : ℝ → ℝ := fun u ↦ f u d - f u c
  have hψ_deriv : ∀ u ∈ uIcc a b,
      HasDerivAt ψ (∫ τ in c..d, partialMixedTX f u τ) u := fun u hu ↦ by
    rw [uIcc_of_le hab] at hu
    have hu_mem : u ∈ Ioo 0 x := ⟨ha0.trans_le hu.1, hu.2.trans_lt hbx⟩
    have hd1 : HasDerivAt (fun w ↦ f w d) (partialDerivX f u d) u := by
      rw [partialDerivX_def]
      exact (hdiff u hu_mem d hd_mem).1.hasDerivAt
    have hd2 : HasDerivAt (fun w ↦ f w c) (partialDerivX f u c) u := by
      rw [partialDerivX_def]
      exact (hdiff u hu_mem c hc_mem).1.hasDerivAt
    have hftc_τ : (∫ τ in c..d, partialMixedTX f u τ) =
        partialDerivX f u d - partialDerivX f u c := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ ↦ partialDerivX f u τ) (fun τ hτ ↦ ?_) ?_
      · rw [uIcc_of_le hcd] at hτ
        have hτ_mem : τ ∈ Ioo 0 t := ⟨hc0.trans_le hτ.1, hτ.2.trans_lt hdt⟩
        rw [partialMixedTX_def]
        exact (hdiff u hu_mem τ hτ_mem).2.2.2.hasDerivAt
      · exact (hboxTX.comp (continuousOn_const.prodMk continuousOn_id)
          fun τ hτ ↦ ⟨hu, hτ⟩).intervalIntegrable_of_Icc hcd
    rw [hftc_τ]
    exact hd1.sub hd2
  have hψ_int : IntervalIntegrable (fun u ↦ ∫ τ in c..d, partialMixedTX f u τ) volume a b := by
    have hswap_cont : ContinuousOn (fun u ↦ ∫ τ in c..d, partialMixedTX f u τ) (Icc a b) := by
      have hboxTX' : ContinuousOn (Function.uncurry (fun τ u ↦ partialMixedTX f u τ))
          (Icc c d ×ˢ Icc a b) := hboxTX.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
      exact continuousOn_intervalIntegral_of_continuousOn hcd hboxTX'
    exact hswap_cont.intervalIntegrable_of_Icc hab
  have hright : (f b d - f b c) - (f a d - f a c) =
      ∫ u in a..b, ∫ τ in c..d, partialMixedTX f u τ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hψ_int).symm
  have hrect_eq : (∫ τ in c..d, ∫ u in a..b, partialMixedXT f u τ) =
      ∫ u in a..b, ∫ τ in c..d, partialMixedTX f u τ := by
    rw [← hleft, ← hright]
    ring
  have hint_swap : (∫ τ in c..d, ∫ u in a..b, partialMixedXT f u τ) =
      ∫ u in a..b, ∫ τ in c..d, partialMixedXT f u τ := by
    refine (intervalIntegral_intervalIntegral_swap ?_).symm
    have hsub_uIoc : uIoc a b ×ˢ uIoc c d ⊆ Icc a b ×ˢ Icc c d := by
      rw [uIoc_of_le hab, uIoc_of_le hcd]
      exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    exact (hboxXT.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_uIoc
  rw [hint_swap] at hrect_eq
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    integral_Ioc_eq_integral_Ioo] at hrect_eq
  exact hrect_eq

/-- Clairaut's theorem on $(0, x) \times (0, t)$: if $f$ has both first-order and both mixed
second-order partial derivatives on $(0, x) \times (0, t)$ and both mixed partials are jointly
continuous on $[0, x] \times [0, t]$, then $\partial_x (\partial_t f) = \partial_t (\partial_x f)$
everywhere on $(0, x) \times (0, t)$. -/
theorem partialMixedXT_eq_partialMixedTX_on {f : ℝ → ℝ → ℝ} {x t : ℝ}
    (hdiff : ∀ ξ ∈ Ioo 0 x, ∀ τ ∈ Ioo 0 t,
      DifferentiableAt ℝ (fun u ↦ f u τ) ξ ∧ DifferentiableAt ℝ (fun v ↦ f ξ v) τ ∧
        DifferentiableAt ℝ (fun u ↦ partialDerivT f u τ) ξ ∧
        DifferentiableAt ℝ (fun v ↦ partialDerivX f ξ v) τ)
    (hcontXT : ContinuousOn (Function.uncurry (partialMixedXT f)) (Icc 0 x ×ˢ Icc 0 t))
    (hcontTX : ContinuousOn (Function.uncurry (partialMixedTX f)) (Icc 0 x ×ˢ Icc 0 t)) :
    ∀ ξ ∈ Ioo 0 x, ∀ τ ∈ Ioo 0 t, partialMixedXT f ξ τ = partialMixedTX f ξ τ := by
  intro ξ hξ τ hτ
  by_contra hne
  let g : ℝ → ℝ → ℝ := fun u v ↦ partialMixedXT f u v - partialMixedTX f u v
  have hcont_g : ContinuousOn (Function.uncurry g) (Icc 0 x ×ˢ Icc 0 t) := hcontXT.sub hcontTX
  have hsign : ∀ (s : ℝ → ℝ → ℝ),
      ContinuousOn (Function.uncurry s) (Icc 0 x ×ˢ Icc 0 t) →
      (∀ a b c d, a ≤ b → c ≤ d → 0 < a → b < x → 0 < c → d < t →
        (∫ u in Ioo a b, ∫ v in Ioo c d, s u v) = 0) →
      ¬ 0 < s ξ τ := by
    intro s hs_cont_on hzero hs_pos
    have hs_nhds_mem : Icc 0 x ×ˢ Icc 0 t ∈ 𝓝 (ξ, τ) :=
      Filter.mem_of_superset
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (⟨hξ, hτ⟩ : (ξ, τ) ∈ Ioo 0 x ×ˢ Ioo 0 t))
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hs_cont : ContinuousAt (Function.uncurry s) (ξ, τ) :=
      hs_cont_on.continuousAt hs_nhds_mem
    have hs_nhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (ξ, τ), 0 < s p.1 p.2 :=
      hs_cont.eventually (Ioi_mem_nhds hs_pos)
    rw [nhds_prod_eq, eventually_prod_iff] at hs_nhds
    obtain ⟨U, hU, V, hV, hUV⟩ := hs_nhds
    have hU_mem : {u | U u} ∈ 𝓝 ξ := hU
    have hV_mem : {v | V v} ∈ 𝓝 τ := hV
    obtain ⟨δ₁, hδ₁, hδ₁U⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU_mem
      (isOpen_Ioo.mem_nhds hξ))
    obtain ⟨δ₂, hδ₂, hδ₂V⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV_mem
      (isOpen_Ioo.mem_nhds hτ))
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := by positivity
    have hmem_box : ∀ u ∈ Icc (ξ - δ) (ξ + δ), U u ∧ u ∈ Ioo 0 x := fun u hu ↦ by
      refine hδ₁U (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_lt]
      have hle : δ < δ₁ := by dsimp only [δ]; linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂]
      constructor <;> linarith [hu.1, hu.2]
    have hmem_box₂ : ∀ v ∈ Icc (τ - δ) (τ + δ), V v ∧ v ∈ Ioo 0 t := fun v hv ↦ by
      refine hδ₂V (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_lt]
      have hle : δ < δ₂ := by dsimp only [δ]; linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂]
      constructor <;> linarith [hv.1, hv.2]
    have ha0 : 0 < ξ - δ := (hmem_box (ξ - δ) ⟨le_rfl, by linarith⟩).2.1
    have hbx : ξ + δ < x := (hmem_box (ξ + δ) ⟨by linarith, le_rfl⟩).2.2
    have hc0 : 0 < τ - δ := (hmem_box₂ (τ - δ) ⟨le_rfl, by linarith⟩).2.1
    have hdt : τ + δ < t := (hmem_box₂ (τ + δ) ⟨by linarith, le_rfl⟩).2.2
    have h0 := hzero (ξ - δ) (ξ + δ) (τ - δ) (τ + δ) (by linarith) (by linarith) ha0 hbx hc0 hdt
    have hbox_sub : Icc (ξ - δ) (ξ + δ) ×ˢ Icc (τ - δ) (τ + δ) ⊆ Icc 0 x ×ˢ Icc 0 t :=
      prod_mono (Icc_subset_Icc ha0.le hbx.le) (Icc_subset_Icc hc0.le hdt.le)
    have hint_prod : IntegrableOn (Function.uncurry s)
        (Ioo (ξ - δ) (ξ + δ) ×ˢ Ioo (τ - δ) (τ + δ)) :=
      ((hs_cont_on.mono hbox_sub).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self
          Ioo_subset_Icc_self)
    have hpos_int : 0 < ∫ u in Ioo (ξ - δ) (ξ + δ), ∫ v in Ioo (τ - δ) (τ + δ), s u v := by
      have hprod_eq : (∫ p in Ioo (ξ - δ) (ξ + δ) ×ˢ Ioo (τ - δ) (τ + δ), Function.uncurry s p) =
          ∫ u in Ioo (ξ - δ) (ξ + δ), ∫ v in Ioo (τ - δ) (τ + δ), s u v :=
        setIntegral_prod (Function.uncurry s) hint_prod
      rw [← hprod_eq, setIntegral_pos_iff_support_of_nonneg_ae _ hint_prod]
      · have hvol1 : 0 < volume (Ioo (ξ - δ) (ξ + δ)) := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
        have hvol2 : 0 < volume (Ioo (τ - δ) (τ + δ)) := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
        have hvol : 0 < (volume.prod volume) (Ioo (ξ - δ) (ξ + δ) ×ˢ Ioo (τ - δ) (τ + δ)) := by
          rw [Measure.prod_prod]
          exact ENNReal.mul_pos hvol1.ne' hvol2.ne'
        refine hvol.trans_le (measure_mono fun p hp ↦ ⟨?_, hp⟩)
        exact (hUV (hmem_box p.1 (Ioo_subset_Icc_self hp.1)).1
          (hmem_box₂ p.2 (Ioo_subset_Icc_self hp.2)).1).ne'
      · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
        exact (hUV (hmem_box p.1 (Ioo_subset_Icc_self hp.1)).1
          (hmem_box₂ p.2 (Ioo_subset_Icc_self hp.2)).1).le
    exact hpos_int.ne' h0
  have hrect_g : ∀ a b c d, a ≤ b → c ≤ d → 0 < a → b < x → 0 < c → d < t →
      (∫ u in Ioo a b, ∫ v in Ioo c d, g u v) = 0 := fun a b c d hab hcd ha0 hbx hc0 hdt ↦ by
    have hbox_sub : Icc a b ×ˢ Icc c d ⊆ Icc 0 x ×ˢ Icc 0 t :=
      prod_mono (Icc_subset_Icc ha0.le hbx.le) (Icc_subset_Icc hc0.le hdt.le)
    have hint1 : IntegrableOn (Function.uncurry (partialMixedXT f)) (Ioo a b ×ˢ Ioo c d) :=
      ((hcontXT.mono hbox_sub).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self
          Ioo_subset_Icc_self)
    have hint2 : IntegrableOn (Function.uncurry (partialMixedTX f)) (Ioo a b ×ˢ Ioo c d) :=
      ((hcontTX.mono hbox_sub).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self
          Ioo_subset_Icc_self)
    have hint_g : IntegrableOn (Function.uncurry g) (Ioo a b ×ˢ Ioo c d) := hint1.sub hint2
    have hprod_g : (∫ p in Ioo a b ×ˢ Ioo c d, Function.uncurry g p) =
        ∫ u in Ioo a b, ∫ v in Ioo c d, g u v :=
      setIntegral_prod (Function.uncurry g) hint_g
    have hprod1 : (∫ p in Ioo a b ×ˢ Ioo c d, Function.uncurry (partialMixedXT f) p) =
        ∫ u in Ioo a b, ∫ v in Ioo c d, partialMixedXT f u v :=
      setIntegral_prod (Function.uncurry (partialMixedXT f)) hint1
    have hprod2 : (∫ p in Ioo a b ×ˢ Ioo c d, Function.uncurry (partialMixedTX f) p) =
        ∫ u in Ioo a b, ∫ v in Ioo c d, partialMixedTX f u v :=
      setIntegral_prod (Function.uncurry (partialMixedTX f)) hint2
    have hsub_eq : (∫ p in Ioo a b ×ˢ Ioo c d, Function.uncurry g p) =
        (∫ p in Ioo a b ×ˢ Ioo c d, Function.uncurry (partialMixedXT f) p) -
          ∫ p in Ioo a b ×ˢ Ioo c d, Function.uncurry (partialMixedTX f) p :=
      integral_sub hint1 hint2
    rw [← hprod_g, hsub_eq, hprod1, hprod2,
      rect_integral_mixedXT_eq_mixedTX hab hcd ha0 hbx hc0 hdt hdiff hcontXT hcontTX, sub_self]
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
  · let ng : ℝ → ℝ → ℝ := fun u v ↦ -g u v
    have hneg_pos : 0 < ng ξ τ := neg_pos.mpr hlt
    exact hsign ng hcont_g.neg
      (fun a b c d hab hcd ha0 hbx hc0 hdt ↦ by
        simp [ng, integral_neg, hrect_g a b c d hab hcd ha0 hbx hc0 hdt]) hneg_pos
  · exact hsign g hcont_g hrect_g hgt

/-- Symmetry of the mixed Caputo-type ($AC$) bi-order derivative (Clairaut symmetry): for all
$x, t \ge 0$ and $\alpha < 1$, $0 < \beta < 1$, under the hypotheses of Clairaut's theorem,
$({}_0^{AC} D_{x,t}^{\alpha, \beta} f)(x, t) = ({}_0^{AC} D_{t,x}^{\alpha, \beta} f)(x, t)$. -/
theorem biOrderMixedCaputoXT_eq_biOrderMixedCaputoTX (A : ℝ → ℝ) {α β x t : ℝ}
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {f : ℝ → ℝ → ℝ}
    (hdiff : ∀ ξ ∈ Ioo 0 x, ∀ τ ∈ Ioo 0 t,
      DifferentiableAt ℝ (fun u ↦ f u τ) ξ ∧ DifferentiableAt ℝ (fun v ↦ f ξ v) τ ∧
        DifferentiableAt ℝ (fun u ↦ partialDerivT f u τ) ξ ∧
        DifferentiableAt ℝ (fun v ↦ partialDerivX f ξ v) τ)
    (hcontXT : ContinuousOn (Function.uncurry (partialMixedXT f)) (Icc 0 x ×ˢ Icc 0 t))
    (hcontTX : ContinuousOn (Function.uncurry (partialMixedTX f)) (Icc 0 x ×ˢ Icc 0 t)) :
    biOrderMixedCaputoXT A α β f x t = biOrderMixedCaputoTX A α β f x t := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [biOrderMixedCaputoXT_of_nonpos_left _ _ _ _ le_rfl,
      biOrderMixedCaputoTX_of_nonpos_left _ _ _ _ le_rfl]
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [biOrderMixedCaputoXT_of_nonpos_right _ _ _ _ _ le_rfl,
      biOrderMixedCaputoTX_of_nonpos_right _ _ _ _ _ le_rfl]
  rw [biOrderMixedCaputoXT_def, biOrderMixedCaputoTX_def]
  congr 1
  have hclair := partialMixedXT_eq_partialMixedTX_on hdiff hcontXT hcontTX
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcontXT
  let μ := volume.restrict (Ioo 0 x)
  let ν := volume.restrict (Ioo 0 t)
  have hint_prod : Integrable (Function.uncurry fun ξ τ ↦
      partialMixedXT f ξ τ * biOrderKernelBase α β (x - ξ) * biOrderKernelBase α β (t - τ))
      (μ.prod ν) := by
    have hk_prod : Integrable (fun p : ℝ × ℝ ↦
        max M 0 * (biOrderKernelBase α β (x - p.1) * biOrderKernelBase α β (t - p.2)))
        (μ.prod ν) :=
      ((integrableOn_biOrderKernelBase_sub_Ioo (α := α) (β := β) (a := 0) (x := x)
        hα1 hβ0 hβ1).mul_prod
        (integrableOn_biOrderKernelBase_sub_Ioo (α := α) (β := β) (a := 0) (x := t)
          hα1 hβ0 hβ1)).const_mul (max M 0)
    refine hk_prod.mono' ?_ ?_
    · rw [Measure.prod_restrict]
      have hcont_int : ContinuousOn (fun p : ℝ × ℝ ↦
          partialMixedXT f p.1 p.2 * biOrderKernelBase α β (x - p.1) *
            biOrderKernelBase α β (t - p.2)) (Ioo 0 x ×ˢ Ioo 0 t) := by
        refine ((hcontXT.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).mul ?_).mul ?_
        · exact (continuousOn_biOrderKernelBase_Ioi hβ0).comp
            (continuousOn_const.sub continuousOn_fst)
            fun p hp ↦ sub_pos.mpr hp.1.2
        · exact (continuousOn_biOrderKernelBase_Ioi hβ0).comp
            (continuousOn_const.sub continuousOn_snd)
            fun p hp ↦ sub_pos.mpr hp.2.2
      exact hcont_int.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      have hk1 : 0 ≤ biOrderKernelBase α β (x - p.1) :=
        biOrderKernelBase_nonneg hβ0 hβ1 (sub_pos.mpr hp.1.2).le
      have hk2 : 0 ≤ biOrderKernelBase α β (t - p.2) :=
        biOrderKernelBase_nonneg hβ0 hβ1 (sub_pos.mpr hp.2.2).le
      dsimp only [Function.uncurry_def]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hk1, Real.norm_of_nonneg hk2, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((hM p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).trans (le_max_left M 0))
        (mul_nonneg hk1 hk2)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
  rw [hclair ξ hξ τ hτ]
  ring

/-! ### Section 5: Numerical Approximation, Exactness, Error Bound, and Errata Witnesses -/

/-- Uniform grid point $t_i = i \cdot (T / n)$ for mesh step $T / n$. -/
noncomputable def gridPoint (T : ℝ) (n i : ℕ) : ℝ :=
  (i : ℝ) * (T / n)

/-- Definitional unfolding of `gridPoint`. -/
lemma gridPoint_def (T : ℝ) (n i : ℕ) : gridPoint T n i = (i : ℝ) * (T / n) := rfl

/-- The initial grid point at index $0$ vanishes. -/
@[simp, grind =]
theorem gridPoint_zero (T : ℝ) (n : ℕ) : gridPoint T n 0 = 0 := by
  rw [gridPoint_def, Nat.cast_zero, zero_mul]

/-- The terminal grid point at index $n \ne 0$ equals $T$. -/
@[simp, grind =]
theorem gridPoint_self (T : ℝ) {n : ℕ} (hn : n ≠ 0) : gridPoint T n n = T := by
  rw [gridPoint_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- Forward-difference coefficient $\delta_{n,i}$ with reversed limits, duplicated argument
$(t_n - t_{i+1})^{\beta+\alpha}$, and $E_{\beta, 2-\alpha}$ in place of the kernel
antiderivative. -/
noncomputable def paperDelta (α β T : ℝ) (n i : ℕ) : ℝ :=
  (gridPoint T n n - gridPoint T n (i + 1)) ^ (1 - α) *
    Real.mittagLeffler β (2 - α)
      (-(β / (1 - β)) * (gridPoint T n n - gridPoint T n (i + 1)) ^ (β + α)) -
  (gridPoint T n n - gridPoint T n i) ^ (1 - α) *
    Real.mittagLeffler β (2 - α)
      (-(β / (1 - β)) * (gridPoint T n n - gridPoint T n (i + 1)) ^ (β + α))

/-- Definitional unfolding of `paperDelta`. -/
lemma paperDelta_def (α β T : ℝ) (n i : ℕ) :
    paperDelta α β T n i =
      (gridPoint T n n - gridPoint T n (i + 1)) ^ (1 - α) *
        Real.mittagLeffler β (2 - α)
          (-(β / (1 - β)) * (gridPoint T n n - gridPoint T n (i + 1)) ^ (β + α)) -
      (gridPoint T n n - gridPoint T n i) ^ (1 - α) *
        Real.mittagLeffler β (2 - α)
          (-(β / (1 - β)) * (gridPoint T n n - gridPoint T n (i + 1)) ^ (β + α)) := rfl

/-- Literal forward-difference approximation formula for ${}_0^{AC} D_t^{\alpha, \beta} f(T)$
with denominator $2 (T / n)$, upper index $n$ (via `Finset.range (n + 1)`), and `paperDelta`. -/
noncomputable def paperApprox (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  biOrderPrefactor A α β * ∑ i ∈ Finset.range (n + 1),
    ((f (gridPoint T n (i + 1)) - f (gridPoint T n i)) / (2 * (T / n))) *
      paperDelta α β T n i

/-- Definitional unfolding of `paperApprox`. -/
lemma paperApprox_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    paperApprox A α β f T n =
      biOrderPrefactor A α β * ∑ i ∈ Finset.range (n + 1),
        ((f (gridPoint T n (i + 1)) - f (gridPoint T n i)) / (2 * (T / n))) *
          paperDelta α β T n i := rfl

/-- In-domain restriction ($0 \le i < n$) of the literal forward-difference numerical scheme with
denominator $2 (T / n)$ and coefficient `paperDelta`. -/
noncomputable def paperApproxInDomain (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ)
    (T : ℝ) (n : ℕ) : ℝ :=
  biOrderPrefactor A α β * ∑ i ∈ Finset.range n,
    ((f (gridPoint T n (i + 1)) - f (gridPoint T n i)) / (2 * (T / n))) *
      paperDelta α β T n i

/-- Definitional unfolding of `paperApproxInDomain`. -/
lemma paperApproxInDomain_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    paperApproxInDomain A α β f T n =
      biOrderPrefactor A α β * ∑ i ∈ Finset.range n,
        ((f (gridPoint T n (i + 1)) - f (gridPoint T n i)) / (2 * (T / n))) *
          paperDelta α β T n i := rfl

/-- Repaired piecewise-linear forward-difference quadrature approximation to
$({}_0^{AC} D_t^{\alpha, \beta} f)(T)$ on $n$ uniform subintervals of $[0, T]$:
$$\frac{A(\beta)}{(1 - \beta)\Gamma(1 - \alpha)} \sum_{i=0}^{n-1}
\frac{f(t_{i+1}) - f(t_i)}{T / n} \bigl(\Phi_{\alpha, \beta}(T - t_i) -
\Phi_{\alpha, \beta}(T - t_{i+1})\bigr).$$ -/
noncomputable def biOrderCaputoApprox (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ)
    (T : ℝ) (n : ℕ) : ℝ :=
  biOrderPrefactor A α β * ∑ i ∈ Finset.range n,
    ((f (gridPoint T n (i + 1)) - f (gridPoint T n i)) / (T / n)) *
      (biOrderKernelAntideriv α β (T - gridPoint T n i) -
        biOrderKernelAntideriv α β (T - gridPoint T n (i + 1)))

/-- Definitional unfolding of `biOrderCaputoApprox`. -/
lemma biOrderCaputoApprox_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    biOrderCaputoApprox A α β f T n =
      biOrderPrefactor A α β * ∑ i ∈ Finset.range n,
        ((f (gridPoint T n (i + 1)) - f (gridPoint T n i)) / (T / n)) *
          (biOrderKernelAntideriv α β (T - gridPoint T n i) -
            biOrderKernelAntideriv α β (T - gridPoint T n (i + 1))) := rfl

/-- The quadrature approximation vanishes on the zero function. -/
@[simp, grind =]
theorem biOrderCaputoApprox_zero (A : ℝ → ℝ) (α β T : ℝ) (n : ℕ) :
    biOrderCaputoApprox A α β 0 T n = 0 := by
  rw [biOrderCaputoApprox_def]
  simp

/-- The quadrature approximation vanishes on constant functions. -/
@[simp]
theorem biOrderCaputoApprox_const (A : ℝ → ℝ) (α β c T : ℝ) (n : ℕ) :
    biOrderCaputoApprox A α β (fun _ ↦ c) T n = 0 := by
  rw [biOrderCaputoApprox_def]
  simp

/-- The quadrature approximation vanishes at final time $T = 0$. -/
@[simp, grind =]
theorem biOrderCaputoApprox_zero_time (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    biOrderCaputoApprox A α β f 0 n = 0 := by
  rw [biOrderCaputoApprox_def]
  simp [gridPoint_def]

private lemma sum_range_sub_rev (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (g i - g (i + 1)) = g 0 - g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma gridPoint_step (T : ℝ) (n i : ℕ) :
    gridPoint T n (i + 1) - gridPoint T n i = T / n := by
  rw [gridPoint_def, gridPoint_def, Nat.cast_add, Nat.cast_one]
  ring

private lemma gridPoint_le_of_le {T : ℝ} (hT : 0 ≤ T) {n i j : ℕ} (hij : i ≤ j) :
    gridPoint T n i ≤ gridPoint T n j := by
  rw [gridPoint_def, gridPoint_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (div_nonneg hT (Nat.cast_nonneg n))

private lemma gridPoint_lt_of_lt {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    {i j : ℕ} (hij : i < j) :
    gridPoint T n i < gridPoint T n j := by
  rw [gridPoint_def, gridPoint_def]
  have hstep : 0 < T / n := div_pos hT (Nat.cast_pos.mpr hn)
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hstep

/-- Exactness of `biOrderCaputoApprox` on affine functions $f(t) = c t + d$ for
$\alpha, \beta \in (0, 1)$, $T \ge 0$, and $n \ge 1$. -/
theorem biOrderCaputoApprox_affine_eq (A : ℝ → ℝ) {α β T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hT : 0 ≤ T) {n : ℕ} (hn : 1 ≤ n) (c d : ℝ) :
    biOrderCaputoApprox A α β (fun t ↦ c * t + d) T n =
      biOrderCaputo A α β 0 (fun t ↦ c * t + d) T := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · rw [biOrderCaputoApprox_zero_time, biOrderCaputo_same]
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hstep_ne : T / n ≠ 0 := (div_pos hT_pos (Nat.cast_pos.mpr hn)).ne'
  rw [biOrderCaputoApprox_def, biOrderCaputo_def]
  congr 1
  have hterm : ∀ i : ℕ,
      ((c * gridPoint T n (i + 1) + d - (c * gridPoint T n i + d)) / (T / n)) = c := fun i ↦ by
    have hdiff : c * gridPoint T n (i + 1) + d - (c * gridPoint T n i + d) =
        c * (gridPoint T n (i + 1) - gridPoint T n i) := by ring
    rw [hdiff, gridPoint_step, mul_div_cancel_right₀ _ hstep_ne]
  simp_rw [hterm, ← Finset.mul_sum, sum_range_sub_rev, gridPoint_zero, gridPoint_self T hn0,
    sub_zero, sub_self, biOrderKernelAntideriv_zero hα1 β, sub_zero]
  have hderiv : ∀ t : ℝ, deriv (fun u ↦ c * u + d) t = c := fun t ↦ by
    simp
  simp_rw [hderiv]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT_pos.le]
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := T) (biOrderKernelBase α β) T
  rw [sub_self, sub_zero] at hsub
  rw [hsub, intervalIntegral.integral_of_le hT_pos.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 hT_pos.le]

private lemma integral_Ioo_sub_biOrderKernelBase_eq {α β T a b : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hab : a ≤ b) (hb : b ≤ T) :
    (∫ t in Ioo a b, biOrderKernelBase α β (T - t)) =
      biOrderKernelAntideriv α β (T - a) - biOrderKernelAntideriv α β (T - b) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hsub := intervalIntegral.integral_comp_sub_left (a := a) (b := b) (biOrderKernelBase α β) T
  have hint1 : IntervalIntegrable (biOrderKernelBase α β) volume 0 (T - b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_nonneg.mpr hb)).mpr
      (integrableOn_biOrderKernelBase_Ioo hα1 hβ0 hβ1)
  have hint2 : IntervalIntegrable (biOrderKernelBase α β) volume 0 (T - a) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_nonneg.mpr (hab.trans hb))).mpr
      (integrableOn_biOrderKernelBase_Ioo hα1 hβ0 hβ1)
  rw [hsub, ← intervalIntegral.integral_interval_sub_left hint2 hint1,
    intervalIntegral.integral_of_le (sub_nonneg.mpr (hab.trans hb)),
    intervalIntegral.integral_of_le (sub_nonneg.mpr hb),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 (sub_nonneg.mpr (hab.trans hb)),
    integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 (sub_nonneg.mpr hb)]

/-- First-order $O(\Delta t)$ error bound for `biOrderCaputoApprox` in terms of
`biOrderKernelAntideriv` for $\alpha, \beta \in (0, 1)$, $T > 0$, $n \ge 1$, and $f$ continuous on
$[0, T]$ with $f'$ continuous on $[0, T]$, twice differentiable on $(0, T)$, and $|f''| \le M$ on
$(0, T)$. -/
theorem abs_biOrderCaputo_sub_biOrderCaputoApprox_le (A : ℝ → ℝ) {α β T M : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 < T)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_diff : DifferentiableOn ℝ f (Ioo 0 T))
    (hf'_cont : ContinuousOn (deriv f) (Icc 0 T))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Ioo 0 T))
    (hM : ∀ t ∈ Ioo 0 T, |iteratedDeriv 2 f t| ≤ M) :
    |biOrderCaputo A α β 0 f T - biOrderCaputoApprox A α β f T n| ≤
      |biOrderPrefactor A α β| * M * biOrderKernelAntideriv α β T * (T / n) := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hstep_pos : 0 < T / n := div_pos hT (Nat.cast_pos.mpr hn)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (T / 2) ⟨half_pos hT, half_lt_self hT⟩)
  have hgrid_mem : ∀ i ≤ n, gridPoint T n i ∈ Icc 0 T := fun i hi ↦ by
    refine ⟨?_, ?_⟩
    · simpa only [gridPoint_zero] using gridPoint_le_of_le (n := n) hT.le (Nat.zero_le i)
    · simpa only [gridPoint_self T hn0] using gridPoint_le_of_le (n := n) hT.le hi
  have hmvt : ∀ i ∈ Finset.range n, ∃ ξ ∈ Ioo (gridPoint T n i) (gridPoint T n (i + 1)),
      deriv f ξ = (f (gridPoint T n (i + 1)) - f (gridPoint T n i)) / (T / n) := fun i hi ↦ by
    have hin : i + 1 ≤ n := Finset.mem_range.mp hi
    have hlt : gridPoint T n i < gridPoint T n (i + 1) :=
      gridPoint_lt_of_lt hT hn (Nat.lt_succ_self i)
    have hsub_Icc : Icc (gridPoint T n i) (gridPoint T n (i + 1)) ⊆ Icc 0 T :=
      Icc_subset_Icc (hgrid_mem i (Nat.le_of_lt (Finset.mem_range.mp hi))).1
        (hgrid_mem (i + 1) hin).2
    have hsub_Ioo : Ioo (gridPoint T n i) (gridPoint T n (i + 1)) ⊆ Ioo 0 T :=
      fun t ht ↦ ⟨(hgrid_mem i (Nat.le_of_lt (Finset.mem_range.mp hi))).1.trans_lt ht.1,
        ht.2.trans_le (hgrid_mem (i + 1) hin).2⟩
    have hderiv_at : ∀ t ∈ Ioo (gridPoint T n i) (gridPoint T n (i + 1)),
        HasDerivAt f (deriv f t) t := fun t ht ↦
      (hf_diff.differentiableAt (isOpen_Ioo.mem_nhds (hsub_Ioo ht))).hasDerivAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
      (hf_cont.mono hsub_Icc) hderiv_at
    rw [gridPoint_step] at hslope
    exact ⟨ξ, hξ, hslope⟩
  have hderiv_lip : ∀ t ξ, t ∈ Ioo 0 T → ξ ∈ Ioo 0 T → |t - ξ| ≤ T / n →
      |deriv f t - deriv f ξ| ≤ M * (T / n) := fun t ξ ht hξ hdist ↦ by
    have hseg : ∀ a b, a ∈ Ioo 0 T → b ∈ Ioo 0 T → a < b →
        |deriv f b - deriv f a| ≤ M * (b - a) := fun a b ha hb hab ↦ by
      have hsub_Icc : Icc a b ⊆ Icc 0 T :=
        Icc_subset_Icc ha.1.le hb.2.le
      have hsub_Ioo : Ioo a b ⊆ Ioo 0 T :=
        fun s hs ↦ ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
      have hd2 : ∀ s ∈ Ioo a b, HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := fun s hs ↦ by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        exact (hf'_diff.differentiableAt (isOpen_Ioo.mem_nhds (hsub_Ioo hs))).hasDerivAt
      obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (deriv f) (iteratedDeriv 2 f) hab
        (hf'_cont.mono hsub_Icc) hd2
      have heq : deriv f b - deriv f a = iteratedDeriv 2 f η * (b - a) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
      rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hab)]
      exact mul_le_mul_of_nonneg_right (hM η (hsub_Ioo hη)) (sub_pos.mpr hab).le
    rcases lt_trichotomy t ξ with hlt | rfl | hgt
    · rw [abs_sub_comm]
      refine (hseg t ξ ht hξ hlt).trans ?_
      exact mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hdist)
        hM0
    · rw [sub_self, abs_zero]
      exact mul_nonneg hM0 hstep_pos.le
    · refine (hseg ξ t hξ ht hgt).trans ?_
      exact mul_le_mul_of_nonneg_left (by rwa [abs_of_pos (sub_pos.mpr hgt)] at hdist) hM0
  have hint_full : IntegrableOn (fun t : ℝ ↦ deriv f t * biOrderKernelBase α β (T - t))
      (Ioo 0 T) :=
    integrableOn_biOrderCaputo_of_continuousOn_deriv hα1 hβ0 hβ1 hf'_cont
  have hdecomp : (∫ t in Ioo 0 T, deriv f t * biOrderKernelBase α β (T - t)) =
      ∑ i ∈ Finset.range n,
        ∫ t in Ioo (gridPoint T n i) (gridPoint T n (i + 1)),
          deriv f t * biOrderKernelBase α β (T - t) := by
    have hint_adj : ∀ k < n, IntervalIntegrable
        (fun t : ℝ ↦ deriv f t * biOrderKernelBase α β (T - t)) volume
        (gridPoint T n k) (gridPoint T n (k + 1)) := fun k hk ↦ by
      have hle := (gridPoint_lt_of_lt hT hn (Nat.lt_succ_self k)).le
      have hsub_Ioo : Ioo (gridPoint T n k) (gridPoint T n (k + 1)) ⊆ Ioo 0 T :=
        Ioo_subset_Ioo (hgrid_mem k hk.le).1 (hgrid_mem (k + 1) hk).2
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr (hint_full.mono_set hsub_Ioo)
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint_adj
    rw [gridPoint_zero, gridPoint_self T hn0, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_of_le (gridPoint_lt_of_lt hT hn (Nat.lt_succ_self i)).le,
      integral_Ioc_eq_integral_Ioo]
  rw [biOrderCaputo_def, biOrderCaputoApprox_def, ← mul_sub, abs_mul, hdecomp]
  have hpiece_bound : ∀ i ∈ Finset.range n,
      |(∫ t in Ioo (gridPoint T n i) (gridPoint T n (i + 1)),
          deriv f t * biOrderKernelBase α β (T - t)) -
        ((f (gridPoint T n (i + 1)) - f (gridPoint T n i)) / (T / n)) *
          (biOrderKernelAntideriv α β (T - gridPoint T n i) -
            biOrderKernelAntideriv α β (T - gridPoint T n (i + 1)))| ≤
      M * (T / n) * (biOrderKernelAntideriv α β (T - gridPoint T n i) -
        biOrderKernelAntideriv α β (T - gridPoint T n (i + 1))) := fun i hi ↦ by
    obtain ⟨ξ, hξ, hξ_eq⟩ := hmvt i hi
    have hin : i + 1 ≤ n := Finset.mem_range.mp hi
    have ha : 0 ≤ gridPoint T n i := (hgrid_mem i (Nat.le_of_lt (Finset.mem_range.mp hi))).1
    have hab : gridPoint T n i ≤ gridPoint T n (i + 1) :=
      (gridPoint_lt_of_lt hT hn (Nat.lt_succ_self i)).le
    have hb : gridPoint T n (i + 1) ≤ T := (hgrid_mem (i + 1) hin).2
    have hk_eq := integral_Ioo_sub_biOrderKernelBase_eq hα0 hα1 hβ0 hβ1 hab hb
    have hrhs_eq : ((f (gridPoint T n (i + 1)) - f (gridPoint T n i)) / (T / n)) *
        (biOrderKernelAntideriv α β (T - gridPoint T n i) -
          biOrderKernelAntideriv α β (T - gridPoint T n (i + 1))) =
        ∫ t in Ioo (gridPoint T n i) (gridPoint T n (i + 1)),
          deriv f ξ * biOrderKernelBase α β (T - t) := by
      rw [← hξ_eq, ← hk_eq, integral_const_mul]
    rw [hrhs_eq]
    have hsub_Ioo : Ioo (gridPoint T n i) (gridPoint T n (i + 1)) ⊆ Ioo 0 T :=
      Ioo_subset_Ioo ha hb
    have hint_lhs : IntegrableOn (fun t : ℝ ↦ deriv f t * biOrderKernelBase α β (T - t))
        (Ioo (gridPoint T n i) (gridPoint T n (i + 1))) :=
      hint_full.mono_set hsub_Ioo
    have hint_rhs : IntegrableOn (fun t : ℝ ↦ deriv f ξ * biOrderKernelBase α β (T - t))
        (Ioo (gridPoint T n i) (gridPoint T n (i + 1))) :=
      ((integrableOn_biOrderKernelBase_sub_Ioo (α := α) (β := β) (a := 0) (x := T)
        hα1 hβ0 hβ1).mono_set hsub_Ioo).const_mul _
    rw [← integral_sub hint_lhs hint_rhs]
    have hdiff_congr : (∫ t in Ioo (gridPoint T n i) (gridPoint T n (i + 1)),
          (deriv f t * biOrderKernelBase α β (T - t) -
            deriv f ξ * biOrderKernelBase α β (T - t))) =
        ∫ t in Ioo (gridPoint T n i) (gridPoint T n (i + 1)),
          (deriv f t - deriv f ξ) * biOrderKernelBase α β (T - t) :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
    change |∫ t in Ioo (gridPoint T n i) (gridPoint T n (i + 1)),
        (deriv f t * biOrderKernelBase α β (T - t) -
          deriv f ξ * biOrderKernelBase α β (T - t))| ≤ _
    rw [hdiff_congr]
    have hbound_int : IntegrableOn (fun t : ℝ ↦ M * (T / n) * biOrderKernelBase α β (T - t))
        (Ioo (gridPoint T n i) (gridPoint T n (i + 1))) :=
      ((integrableOn_biOrderKernelBase_sub_Ioo (α := α) (β := β) (a := 0) (x := T)
        hα1 hβ0 hβ1).mono_set hsub_Ioo).const_mul _
    calc |∫ t in Ioo (gridPoint T n i) (gridPoint T n (i + 1)),
            (deriv f t - deriv f ξ) * biOrderKernelBase α β (T - t)|
        ≤ ∫ t in Ioo (gridPoint T n i) (gridPoint T n (i + 1)),
            |(deriv f t - deriv f ξ) * biOrderKernelBase α β (T - t)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (f := fun t ↦ (deriv f t - deriv f ξ) * biOrderKernelBase α β (T - t))
      _ ≤ ∫ t in Ioo (gridPoint T n i) (gridPoint T n (i + 1)),
            M * (T / n) * biOrderKernelBase α β (T - t) := by
          refine setIntegral_mono_on ((hint_lhs.sub hint_rhs).congr_fun
            (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo |>.norm)
            hbound_int measurableSet_Ioo fun t ht ↦ ?_
          have hk_nn : 0 ≤ biOrderKernelBase α β (T - t) :=
            biOrderKernelBase_nonneg hβ0 hβ1 (sub_pos.mpr (ht.2.trans_le hb)).le
          rw [abs_mul, abs_of_nonneg hk_nn]
          refine mul_le_mul_of_nonneg_right ?_ hk_nn
          refine hderiv_lip t ξ (hsub_Ioo ht) (hsub_Ioo hξ) ?_
          have h1 : gridPoint T n i < t := ht.1
          have h2 : t < gridPoint T n (i + 1) := ht.2
          have h3 : gridPoint T n i < ξ := hξ.1
          have h4 : ξ < gridPoint T n (i + 1) := hξ.2
          have hstep_eq := gridPoint_step T n i
          rw [abs_le]
          constructor <;> linarith
      _ = M * (T / n) * (biOrderKernelAntideriv α β (T - gridPoint T n i) -
            biOrderKernelAntideriv α β (T - gridPoint T n (i + 1))) := by
          rw [integral_const_mul, hk_eq]
  rw [← Finset.sum_sub_distrib]
  have hsum_le : |∑ i ∈ Finset.range n,
      ((∫ t in Ioo (gridPoint T n i) (gridPoint T n (i + 1)),
          deriv f t * biOrderKernelBase α β (T - t)) -
        ((f (gridPoint T n (i + 1)) - f (gridPoint T n i)) / (T / n)) *
          (biOrderKernelAntideriv α β (T - gridPoint T n i) -
            biOrderKernelAntideriv α β (T - gridPoint T n (i + 1))))| ≤
      M * (T / n) * biOrderKernelAntideriv α β T := by
    calc |∑ i ∈ Finset.range n, _|
        ≤ ∑ i ∈ Finset.range n, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, M * (T / n) *
            (biOrderKernelAntideriv α β (T - gridPoint T n i) -
              biOrderKernelAntideriv α β (T - gridPoint T n (i + 1))) :=
          Finset.sum_le_sum hpiece_bound
      _ = M * (T / n) * biOrderKernelAntideriv α β T := by
          rw [← Finset.mul_sum, sum_range_sub_rev, gridPoint_zero, gridPoint_self T hn0,
            sub_zero, sub_self, biOrderKernelAntideriv_zero hα1 β, sub_zero]
  calc |biOrderPrefactor A α β| * |∑ i ∈ Finset.range n, _|
      ≤ |biOrderPrefactor A α β| * (M * (T / n) * biOrderKernelAntideriv α β T) :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    _ = |biOrderPrefactor A α β| * M * biOrderKernelAntideriv α β T * (T / n) := by ring

/-- Gamma-function upper bound for the $O(\Delta t)$ quadrature error of `biOrderCaputoApprox`
for $\alpha, \beta \in (0, 1)$, $T > 0$, $n \ge 1$, and $f$ continuous on $[0, T]$ with $f'$
continuous on $[0, T]$, twice differentiable on $(0, T)$, and $|f''| \le M$ on $(0, T)$:
$$|{}_0^{AC} D_t^{\alpha, \beta} f(T) - \mathrm{approx}| \le
\frac{|A(\beta)|}{(1 - \beta)\,\Gamma(2 - \alpha)} M T^{1 - \alpha} \frac{T}{n}.$$ -/
theorem abs_biOrderCaputo_sub_biOrderCaputoApprox_le_gamma (A : ℝ → ℝ) {α β T M : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 < T)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_diff : DifferentiableOn ℝ f (Ioo 0 T))
    (hf'_cont : ContinuousOn (deriv f) (Icc 0 T))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Ioo 0 T))
    (hM : ∀ t ∈ Ioo 0 T, |iteratedDeriv 2 f t| ≤ M) :
    |biOrderCaputo A α β 0 f T - biOrderCaputoApprox A α β f T n| ≤
      |A β| / ((1 - β) * Real.Gamma (2 - α)) * M * T ^ (1 - α) * (T / n) := by
  have hbase := abs_biOrderCaputo_sub_biOrderCaputoApprox_le A hα0 hα1 hβ0 hβ1 hT hn
    hf_cont hf_diff hf'_cont hf'_diff hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (T / 2) ⟨half_pos hT, half_lt_self hT⟩)
  have hstep_pos : 0 ≤ T / n := (div_pos hT (Nat.cast_pos.mpr hn)).le
  have hPhi_le : biOrderKernelAntideriv α β T ≤ T ^ (1 - α) / (1 - α) := by
    rw [← integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 hT.le]
    exact integral_Ioo_biOrderKernelBase_le hα1 hβ0 hβ1 hT.le
  have hpref_eq : |biOrderPrefactor A α β| * (T ^ (1 - α) / (1 - α)) =
      |A β| / ((1 - β) * Real.Gamma (2 - α)) * T ^ (1 - α) := by
    rw [biOrderPrefactor_def, abs_div, abs_div,
      abs_of_pos (sub_pos.mpr hβ1), abs_of_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))]
    have hG : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
      rw [show (2 - α : ℝ) = (1 - α) + 1 by ring,
        Real.Gamma_add_one (sub_pos.mpr hα1).ne']
    rw [hG]
    have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
    have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
    have hG1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    field_simp [h1α, h1β, hG1]
  refine hbase.trans ?_
  calc |biOrderPrefactor A α β| * M * biOrderKernelAntideriv α β T * (T / n)
      ≤ |biOrderPrefactor A α β| * M * (T ^ (1 - α) / (1 - α)) * (T / n) := by
        gcongr
    _ = (|biOrderPrefactor A α β| * (T ^ (1 - α) / (1 - α))) * M * (T / n) := by ring
    _ = |A β| / ((1 - β) * Real.Gamma (2 - α)) * M * T ^ (1 - α) * (T / n) := by
        rw [hpref_eq]; ring

/-- Counterexample witnessing that `paperDelta (1 / 2) (1 / 2) 1 1 0` is strictly
negative. -/
theorem paperDelta_one_zero_neg : paperDelta (1 / 2) (1 / 2) 1 1 0 < 0 := by
  rw [paperDelta_def, gridPoint_self 1 one_ne_zero, gridPoint_zero, sub_zero,
    show gridPoint 1 1 (0 + 1) = gridPoint 1 1 1 from rfl, gridPoint_self 1 one_ne_zero, sub_self,
    Real.zero_rpow (by norm_num : (1 - (1 / 2 : ℝ)) ≠ 0),
    Real.zero_rpow (by norm_num : (1 / 2 + 1 / 2 : ℝ) ≠ 0),
    mul_zero, zero_mul, Real.one_rpow, one_mul, Real.mittagLeffler_zero, zero_sub,
    neg_lt_zero, inv_pos]
  exact Real.Gamma_pos_of_pos (by norm_num)

/-- Counterexample witnessing that for all $A(\beta) > 0$, $\alpha, \beta \in (0, 1)$, $T > 0$,
and $n \ge 1$, summing the forward-difference scheme on $f = \mathrm{id}$ over all in-domain
subintervals $0 \le i < n$ (where every power base is nonnegative) yields a strictly negative
value, whereas `biOrderCaputo A α β 0 id T` is strictly positive. -/
theorem not_paperApproxInDomain_pos_id {A : ℝ → ℝ} {α β T : ℝ} {n : ℕ}
    (hA : 0 < A β) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hT : 0 < T) (hn : 1 ≤ n) :
    paperApproxInDomain A α β id T n < 0 ∧
      0 < biOrderCaputo A α β 0 id T := by
  have hpref : 0 < biOrderPrefactor A α β := biOrderPrefactor_pos hA hα1 hβ1
  have hstep_pos : 0 < T / n := div_pos hT (Nat.cast_pos.mpr hn)
  have hterm_neg : ∀ i ∈ Finset.range n,
      ((id (gridPoint T n (i + 1)) - id (gridPoint T n i)) / (2 * (T / n))) *
        paperDelta α β T n i < 0 := fun i hi ↦ by
    have hin : i + 1 ≤ n := Finset.mem_range.mp hi
    have hu_nn : 0 ≤ gridPoint T n n - gridPoint T n (i + 1) :=
      sub_nonneg.mpr (gridPoint_le_of_le hT.le hin)
    have huv : gridPoint T n n - gridPoint T n (i + 1) <
        gridPoint T n n - gridPoint T n i :=
      sub_lt_sub_left (gridPoint_lt_of_lt hT hn (Nat.lt_succ_self i)) _
    have hrpow_lt : (gridPoint T n n - gridPoint T n (i + 1)) ^ (1 - α) <
        (gridPoint T n n - gridPoint T n i) ^ (1 - α) :=
      Real.rpow_lt_rpow hu_nn huv (sub_pos.mpr hα1)
    have hml_pos : 0 < Real.mittagLeffler β (2 - α)
        (-(β / (1 - β)) * (gridPoint T n n - gridPoint T n (i + 1)) ^ (β + α)) := by
      rw [neg_mul]
      exact Real.mittagLeffler_neg_pos hβ0 hβ1.le (by linarith)
        (mul_nonneg (div_nonneg hβ0.le (sub_pos.mpr hβ1).le) (Real.rpow_nonneg hu_nn _))
    have hdelta_neg : paperDelta α β T n i < 0 := by
      rw [paperDelta_def, ← sub_mul]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hrpow_lt) hml_pos
    have hslope_eq : (id (gridPoint T n (i + 1)) - id (gridPoint T n i)) / (2 * (T / n)) =
        1 / 2 := by
      simp only [id_eq]
      rw [gridPoint_step]
      field_simp [hstep_pos.ne']
    rw [hslope_eq]
    exact mul_neg_of_pos_of_neg (by norm_num) hdelta_neg
  refine ⟨?_, ?_⟩
  · rw [paperApproxInDomain_def]
    refine mul_neg_of_pos_of_neg hpref ?_
    have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
    simpa only [Finset.sum_const_zero] using
      Finset.sum_lt_sum_of_nonempty hne hterm_neg
  · rw [biOrderCaputo_id_eq A hα0 hα1 hβ0 hβ1 hT.le, sub_zero]
    exact mul_pos hpref (biOrderKernelAntideriv_pos hα0 hα1 hβ0 hβ1 hT)

/-- Witnessing that for $T > 0$ and $n \ge 1$, every index $i < n$ stays inside $[0, T]$ with
nonnegative power base $t_n - t_{i+1} \ge 0$, whereas the terminal $i = n$ summand in
`paperApprox` steps outside $[0, T]$ ($T < t_{n+1}$) and produces a strictly negative power base
$t_n - t_{n+1} = -(T / n) < 0$ in `paperDelta`. -/
theorem paperApprox_last_term_out_of_domain (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ)
    {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) :
    paperApprox A α β f T n =
      paperApproxInDomain A α β f T n +
        biOrderPrefactor A α β *
          (((f (gridPoint T n (n + 1)) - f T) / (2 * (T / n))) * paperDelta α β T n n) ∧
      (∀ i ∈ Finset.range n,
        gridPoint T n (i + 1) ∈ Icc 0 T ∧ 0 ≤ gridPoint T n n - gridPoint T n (i + 1)) ∧
      T < gridPoint T n (n + 1) ∧
      gridPoint T n n - gridPoint T n (n + 1) = -(T / n) ∧
      gridPoint T n n - gridPoint T n (n + 1) < 0 := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hstep_pos : 0 < T / n := div_pos hT (Nat.cast_pos.mpr hn)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [paperApprox_def, paperApproxInDomain_def, Finset.sum_range_succ, mul_add,
      gridPoint_self T hn0]
  · intro i hi
    have hin : i + 1 ≤ n := Finset.mem_range.mp hi
    refine ⟨⟨?_, ?_⟩, sub_nonneg.mpr (gridPoint_le_of_le (n := n) hT.le hin)⟩
    · simpa only [gridPoint_zero] using gridPoint_le_of_le (n := n) hT.le (Nat.zero_le (i + 1))
    · simpa only [gridPoint_self T hn0] using gridPoint_le_of_le (n := n) hT.le hin
  · simpa only [gridPoint_self T hn0] using gridPoint_lt_of_lt hT hn (Nat.lt_succ_self n)
  · rw [← neg_sub, gridPoint_step]
  · rw [← neg_sub, gridPoint_step, neg_lt_zero]
    exact hstep_pos

/-- Counterexample witnessing that the intermediate forward-difference integrand
$(f(t) - f(t + \Delta t)) / (2 \Delta t)$ on $f = \mathrm{id}$ produces a strictly negative
integral while `biOrderCaputo A (1 / 2) (1 / 2) 0 id t` is strictly positive for $t > 0$,
$\Delta t > 0$, and $A(1 / 2) > 0$. -/
theorem paperEq607_id_neg {A : ℝ → ℝ} (hA : 0 < A (1 / 2)) {t dt : ℝ}
    (ht : 0 < t) (hdt : 0 < dt) :
    biOrderPrefactor A (1 / 2) (1 / 2) * ∫ τ in Ioo 0 t,
        ((id t - id (t + dt)) / (2 * dt)) * biOrderKernelBase (1 / 2) (1 / 2) (t - τ) < 0 ∧
      0 < biOrderCaputo A (1 / 2) (1 / 2) 0 id t := by
  have hpref : 0 < biOrderPrefactor A (1 / 2) (1 / 2) :=
    biOrderPrefactor_pos hA (by norm_num) (by norm_num)
  have hPhi : 0 < biOrderKernelAntideriv (1 / 2) (1 / 2) t :=
    biOrderKernelAntideriv_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
  refine ⟨?_, ?_⟩
  · have hslope : (id t - id (t + dt)) / (2 * dt) = -(1 / 2 : ℝ) := by
      simp only [id_eq]
      field_simp [hdt.ne']
      ring
    simp_rw [hslope, integral_const_mul]
    have hk : (∫ τ in Ioo 0 t, biOrderKernelBase (1 / 2) (1 / 2) (t - τ)) =
        biOrderKernelAntideriv (1 / 2) (1 / 2) t := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
      have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (biOrderKernelBase (1 / 2) (1 / 2)) t
      rw [sub_self, sub_zero] at hsub
      rw [hsub, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioo_biOrderKernelBase_eq_antideriv (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) ht.le]
    rw [hk]
    exact mul_neg_of_pos_of_neg hpref (mul_neg_of_neg_of_pos (by norm_num) hPhi)
  · rw [biOrderCaputo_id_eq A (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht.le,
      sub_zero]
    exact mul_pos hpref hPhi

/-- First-order $O(\Delta x)$ error bound for the spatial piecewise-linear forward-difference
quadrature approximating $({}_0^{AC} D_x^{\alpha, \beta} f)(X, t)$ in terms of
`biOrderKernelAntideriv` for $\alpha, \beta \in (0, 1)$, $X > 0$, $n \ge 1$, and
$\xi \mapsto f(\xi, t)$ continuous on $[0, X]$ with continuous first derivative on $[0, X]$,
twice differentiable on $(0, X)$, and second derivative bounded by $M$ on $(0, X)$. -/
theorem abs_biOrderPartialCaputoX_sub_biOrderCaputoApprox_le (A : ℝ → ℝ) {α β X t M : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hX : 0 < X)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (fun ξ ↦ f ξ t) (Icc 0 X))
    (hf_diff : DifferentiableOn ℝ (fun ξ ↦ f ξ t) (Ioo 0 X))
    (hf'_cont : ContinuousOn (deriv (fun ξ ↦ f ξ t)) (Icc 0 X))
    (hf'_diff : DifferentiableOn ℝ (deriv (fun ξ ↦ f ξ t)) (Ioo 0 X))
    (hM : ∀ ξ ∈ Ioo 0 X, |iteratedDeriv 2 (fun ξ ↦ f ξ t) ξ| ≤ M) :
    |biOrderPartialCaputoX A α β f X t -
        biOrderCaputoApprox A α β (fun ξ ↦ f ξ t) X n| ≤
      |biOrderPrefactor A α β| * M * biOrderKernelAntideriv α β X * (X / n) := by
  rw [biOrderPartialCaputoX_def]
  exact abs_biOrderCaputo_sub_biOrderCaputoApprox_le A hα0 hα1 hβ0 hβ1 hX hn
    hf_cont hf_diff hf'_cont hf'_diff hM

/-- Gamma-function upper bound for the spatial $O(\Delta x)$ quadrature error for
$\alpha, \beta \in (0, 1)$, $X > 0$, $n \ge 1$, and $\xi \mapsto f(\xi, t)$ continuous on
$[0, X]$ with continuous first derivative on $[0, X]$, twice differentiable on $(0, X)$, and
second derivative bounded by $M$ on $(0, X)$:
$$|{}_0^{AC} D_x^{\alpha, \beta} f(X, t) - \mathrm{approx}_x| \le
\frac{|A(\beta)|}{(1 - \beta)\,\Gamma(2 - \alpha)} M X^{1 - \alpha} \frac{X}{n}.$$ -/
theorem abs_biOrderPartialCaputoX_sub_biOrderCaputoApprox_le_gamma (A : ℝ → ℝ) {α β X t M : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hX : 0 < X)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (fun ξ ↦ f ξ t) (Icc 0 X))
    (hf_diff : DifferentiableOn ℝ (fun ξ ↦ f ξ t) (Ioo 0 X))
    (hf'_cont : ContinuousOn (deriv (fun ξ ↦ f ξ t)) (Icc 0 X))
    (hf'_diff : DifferentiableOn ℝ (deriv (fun ξ ↦ f ξ t)) (Ioo 0 X))
    (hM : ∀ ξ ∈ Ioo 0 X, |iteratedDeriv 2 (fun ξ ↦ f ξ t) ξ| ≤ M) :
    |biOrderPartialCaputoX A α β f X t -
        biOrderCaputoApprox A α β (fun ξ ↦ f ξ t) X n| ≤
      |A β| / ((1 - β) * Real.Gamma (2 - α)) * M * X ^ (1 - α) * (X / n) := by
  rw [biOrderPartialCaputoX_def]
  exact abs_biOrderCaputo_sub_biOrderCaputoApprox_le_gamma A hα0 hα1 hβ0 hβ1 hX hn
    hf_cont hf_diff hf'_cont hf'_diff hM

end Papers.arxiv_1604_05184
