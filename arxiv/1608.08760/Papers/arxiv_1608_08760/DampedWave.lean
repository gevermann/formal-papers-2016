module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mounir Balti and Ramzi May, "Asymptotic for a semilinear hyperbolic equation with asymptotically
vanishing damping term, convex potential, and integrable source", arXiv:1608.08760v2,
https://arxiv.org/abs/1608.08760. Original paper copyright (c) 2016 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Sobolev.Duality.Riesz
public import Papers.arxiv_1608_08760.Defs

import PaperLib.Analysis.ODE.ContinuousOpial
import PaperLib.Analysis.Sobolev.Compactness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.UniformIntegrable
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nonlinear Damped Wave Equation on Bounded Domains (`arXiv:1608.08760v2`, §1)

Concrete realization of the functional-analytic hypotheses of Balti and May (`arXiv:1608.08760v2`,
Section 1, Remark 1.2, lines 226–258) for the semilinear damped wave equation with homogeneous
Dirichlet boundary conditions on a bounded open set `Ω ⊆ ℝ^N`:
`u_{tt} + γ(t) u_t - Δu + f(u) = g` on `Ω × (0, ∞)`, `u = 0` on `∂Ω × (0, ∞)`,
modeled on the Sobolev space `TauCeti.W1p0 volume Ω 2` (`H_0^1(Ω)`) continuously and densely
embedded in `Lp ℝ 2 (volume.restrict Ω)` (`L^2(Ω)`).

## Main declarations

- Gelfand triple `H_0^1(Ω) ↪ L^2(Ω) ↪ H^{-1}(Ω)`, Dirichlet Laplacian, semi-coercivity, and
  interpolation:
  `w1p0_valueL_injective`, `w1p0_valueL_denseRange`, `w1p0_gelfandDual_injective`,
  `dirichletLaplacianOp`, `dirichletLaplacianOp_def`, `dirichletLaplacianOp_apply`,
  `dirichletLaplacianOp_apply_self`, `dirichletLaplacianOp_symm`, `dirichletLaplacianOp_nonneg`,
  `norm_sq_eq_dirichletLaplacianOp_add_valueL_sq`, `isSemiCoercive_dirichletLaplacianOp`,
  `exists_coercive_dirichletLaplacianOp_of_isBounded`, `norm_w1p0_valueL_le_rpow_half`,
  `hasHolderInterpolation_w1p0_half`, `hasInterpolationP_w1p0`.
- Sobolev subcritical integrability and Nemytskii `L^2(Ω)` continuity:
  `memLp_value_max_two_two_mul`, `memLp_value_two_mul`, `memLp_nemytskiiL2`,
  `nemytskiiL2`, `nemytskiiL2_def`, `nemytskiiL2_ae`, `continuous_nemytskiiL2`.
- Nemytskii `H^{-1}(Ω)` operator, `C^1` convex potential `F`, and stationary equilibria:
  `nemytskiiDual`, `nemytskiiDual_def`, `nemytskiiDual_apply`, `continuous_nemytskiiDual`,
  `nemytskiiPotential`, `nemytskiiPotential_def`, `nemytskiiPotential_apply`,
  `nemytskiiPotential_zero`, `integrableOn_primitive_value`,
  `hasFDerivAt_nemytskiiPotential`, `fderiv_nemytskiiPotential`,
  `fderiv_nemytskiiPotential_apply`, `contDiff_nemytskiiPotential`,
  `convexOn_nemytskiiPotential`, `isConvexPotential_nemytskii`,
  `nemytskiiPotential_neg_of_odd`, `potential_dirichletLaplacianOp_nemytskii_even`,
  `zero_mem_argMinSet_potential_nemytskii_of_map_zero`,
  `argMinSet_potential_nemytskii_eq_singleton_zero`.
- Concrete 1D and 3D cubic damped wave instantiations on the unit ball:
  `cubicWaveUnitBall1D_instantiation`, `cubicWaveUnitBall3D_instantiation`.

## Source correspondence

- `main.tex` (§1, Remark 1.2, lines 226–258; §2, Lemma 2.3):
  - Gelfand triple `H_0^1(Ω) ↪ L^2(Ω) ↪ H^{-1}(Ω)`, Dirichlet form `a(v, w) = ∫_Ω ∇v · ∇w dx`,
    and Lemma 2.3 (`\label{Chill}`, lines 606–618) `θ = 1 / 2` interpolation:
    `w1p0_valueL_injective`, `w1p0_valueL_denseRange`, `w1p0_gelfandDual_injective`,
    `dirichletLaplacianOp`, `isSemiCoercive_dirichletLaplacianOp`,
    `exists_coercive_dirichletLaplacianOp_of_isBounded`, `norm_w1p0_valueL_le_rpow_half`,
    `hasHolderInterpolation_w1p0_half`, `hasInterpolationP_w1p0`.
  - Subcritical Nemytskii continuity `H_0^1(Ω) → L^2(Ω)` and `C^1` convex potential
    `F(v) = ∫_Ω ∫_0^{v(x)} f(s) ds dx` (`\label{ppr}`):
    `memLp_value_max_two_two_mul`, `memLp_value_two_mul`, `nemytskiiL2`,
    `continuous_nemytskiiL2`, `nemytskiiDual`, `nemytskiiPotential`,
    `hasFDerivAt_nemytskiiPotential`, `contDiff_nemytskiiPotential`,
    `convexOn_nemytskiiPotential`, `isConvexPotential_nemytskii`,
    `argMinSet_potential_nemytskii_eq_singleton_zero`,
    `cubicWaveUnitBall1D_instantiation`, `cubicWaveUnitBall3D_instantiation`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology intervalIntegral
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_1608_08760

/-! ### 1. Gelfand Triple `H_0^1(Ω) ↪ L^2(Ω) ↪ H^{-1}(Ω)`, Dirichlet Operator, and Interpolation -/

section GelfandAndDirichlet

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section AbstractSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

private lemma w1p0_valueL_injective_aux (Ω : Opens E) :
    Function.Injective (TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)) := by
  intro u v huv
  apply Subtype.ext
  apply TauCeti.W1p.ext_value
  simpa only [TauCeti.W1p0.valueL_apply] using huv

private lemma dirichletForm_symm_aux (Ω : Opens E) (u v : TauCeti.W1p0 mu Ω 2) :
    TauCeti.W1p0.dirichletForm mu Ω u v = TauCeti.W1p0.dirichletForm mu Ω v u := by
  rw [TauCeti.W1p0.dirichletForm_apply, TauCeti.W1p0.dirichletForm_apply]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  exact real_inner_comm _ _

private lemma dirichletForm_nonneg_aux (Ω : Opens E) (u : TauCeti.W1p0 mu Ω 2) :
    0 ≤ TauCeti.W1p0.dirichletForm mu Ω u u := by
  rw [TauCeti.W1p0.dirichletForm_apply_self]
  exact sq_nonneg _

private lemma norm_sq_eq_dirichletForm_add_valueL_sq_aux (Ω : Opens E)
    (u : TauCeti.W1p0 mu Ω 2) :
    ‖u‖ ^ 2 = TauCeti.W1p0.dirichletForm mu Ω u u +
      ‖TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2) u‖ ^ 2 := by
  rw [TauCeti.W1p0.dirichletForm_apply_self, TauCeti.W1p0.valueL_apply, ← Submodule.norm_coe,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, add_comm]

private lemma isSemiCoercive_dirichletForm_aux (Ω : Opens E) :
    IsSemiCoercive (TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2))
      (TauCeti.W1p0.dirichletForm mu Ω) := by
  rw [isSemiCoercive_iff]
  refine ⟨dirichletForm_symm_aux Ω, dirichletForm_nonneg_aux Ω, 1, 1, zero_le_one,
    zero_lt_one, fun v ↦ ?_⟩
  rw [one_mul, one_mul, ← norm_sq_eq_dirichletForm_add_valueL_sq_aux]

private lemma norm_w1p0_valueL_le_rpow_half_aux (Ω : Opens E) (u : TauCeti.W1p0 mu Ω 2) :
    ‖TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2) u‖ ≤
      ‖(TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)).gelfandDual
          (TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2) u)‖ ^ (1 / 2 : ℝ) *
        ‖u‖ ^ (1 / 2 : ℝ) := by
  let ι := TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)
  calc ‖ι u‖ ≤ Real.sqrt (‖ι.gelfandDual (ι u)‖ * ‖u‖) :=
        ι.norm_le_sqrt_gelfandDual_mul_norm u
    _ = (‖ι.gelfandDual (ι u)‖ * ‖u‖) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    _ = ‖ι.gelfandDual (ι u)‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)

private lemma hasHolderInterpolation_w1p0_half_aux (Ω : Opens E) :
    HasHolderInterpolation (TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)) := by
  rw [hasHolderInterpolation_iff]
  refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun v ↦ ?_⟩
  rw [one_mul, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact norm_w1p0_valueL_le_rpow_half_aux Ω v

private lemma exists_coercive_dirichletForm_of_isBounded_aux [Nontrivial E] {Ω : Opens E}
    (hΩ_bdd : IsBounded (Ω : Set E)) :
    ∃ μ > 0, ∀ u : TauCeti.W1p0 mu Ω 2, μ * ‖u‖ ^ 2 ≤ TauCeti.W1p0.dirichletForm mu Ω u u := by
  have hfin : mu Ω ≠ ∞ := hΩ_bdd.measure_lt_top.ne
  have hpos : 0 < (Module.finrank ℝ E : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
  set C : ℝ≥0∞ := ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ *
    mu.real (ball 0 1) ^ (-(Module.finrank ℝ E : ℝ)⁻¹) *
    ((1 - 0) / ((Module.finrank ℝ E : ℝ)⁻¹ - 0)) ^ (1 - (0 : ℝ))) *
    mu Ω ^ ((Module.finrank ℝ E : ℝ)⁻¹ - 0)
  have hC_top : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hpos.le) hfin)
  set P : ℝ := C.toReal
  have hP_nn : 0 ≤ P := ENNReal.toReal_nonneg
  refine ⟨(1 + P ^ 2)⁻¹, inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg P)),
    fun u ↦ ?_⟩
  have heLp : eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p mu Ω 2)) (2 : ℝ≥0) (mu.restrict Ω) ≤
      C * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2)‖ₑ :=
    TauCeti.W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
      ENNReal.ofNat_ne_top hfin (by norm_num) (by norm_num) hpos
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp u.2)
  have hval_le : ‖TauCeti.W1p.value (u : TauCeti.W1p mu Ω 2)‖ ≤
      P * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2)‖ := by
    rw [Lp.norm_def]
    have hfin_rhs : C * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2)‖ₑ ≠ ∞ :=
      ENNReal.mul_ne_top hC_top (by finiteness)
    have hreal := ENNReal.toReal_mono hfin_rhs heLp
    rwa [ENNReal.coe_ofNat, ENNReal.toReal_mul, toReal_eNorm] at hreal
  have hnorm_sq : ‖u‖ ^ 2 =
      ‖TauCeti.W1p.value (u : TauCeti.W1p mu Ω 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2)‖ ^ 2 := by
    rw [← Submodule.norm_coe]
    exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : TauCeti.W1p mu Ω 2)
  rw [TauCeti.W1p0.dirichletForm_apply_self, hnorm_sq,
    inv_mul_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg P))]
  have hsq : ‖TauCeti.W1p.value (u : TauCeti.W1p mu Ω 2)‖ ^ 2 ≤
      (P * ‖TauCeti.W1p.gradient (u : TauCeti.W1p mu Ω 2)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hval_le 2
  nlinarith

end AbstractSpace

variable {N : ℕ}

/-- The canonical value inclusion `H_0^1(Ω) →L[ℝ] L^2(Ω)` (`TauCeti.W1p0.valueL`) is injective on
every open set `Ω ⊆ ℝ^N`. -/
theorem w1p0_valueL_injective (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    Function.Injective (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
  w1p0_valueL_injective_aux Ω

/-- The canonical value inclusion `H_0^1(Ω) →L[ℝ] L^2(Ω)` (`TauCeti.W1p0.valueL`) has dense range
in `L^2(Ω)` on every open set `Ω ⊆ ℝ^N`. -/
theorem w1p0_valueL_denseRange (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    DenseRange (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
  TauCeti.W1p0.denseRange_valueL_two

/-- Because `H_0^1(Ω) ↪ L^2(Ω)` has dense range, the Gelfand dual embedding
`L^2(Ω) →L[ℝ] H^{-1}(Ω)` is injective. -/
theorem w1p0_gelfandDual_injective (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    Function.Injective
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual :=
  (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual_injective
    (w1p0_valueL_denseRange Ω)

/-- Weak Dirichlet Laplacian `-Δ : H_0^1(Ω) →L[ℝ] H^{-1}(Ω)` associated with the gradient bilinear
form `(u, v) ↦ ∫_Ω ⟪∇u(x), ∇v(x)⟫ dx`. -/
def dirichletLaplacianOp (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Ω 2) :=
  TauCeti.W1p0.dirichletForm volume Ω

/-- Definitional identification of `dirichletLaplacianOp` with `TauCeti.W1p0.dirichletForm`. -/
theorem dirichletLaplacianOp_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    dirichletLaplacianOp Ω = TauCeti.W1p0.dirichletForm volume Ω :=
  rfl

/-- Integral evaluation formula for `dirichletLaplacianOp Ω u v`. -/
@[simp, grind =]
theorem dirichletLaplacianOp_apply (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u v : TauCeti.W1p0 volume Ω 2) :
    dirichletLaplacianOp Ω u v =
      ∫ x in Ω, ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ :=
  TauCeti.W1p0.dirichletForm_apply u v

/-- Diagonal quadratic-form identity `dirichletLaplacianOp Ω u u = ‖∇u‖_{L^2(Ω)}^2`. -/
theorem dirichletLaplacianOp_apply_self (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u : TauCeti.W1p0 volume Ω 2) :
    dirichletLaplacianOp Ω u u = ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
  TauCeti.W1p0.dirichletForm_apply_self u

/-- Symmetry of the Dirichlet bilinear form `⟨-Δu, v⟩ = ⟨-Δv, u⟩` on `H_0^1(Ω)`. -/
theorem dirichletLaplacianOp_symm (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u v : TauCeti.W1p0 volume Ω 2) :
    dirichletLaplacianOp Ω u v = dirichletLaplacianOp Ω v u :=
  dirichletForm_symm_aux Ω u v

/-- Nonnegativity `0 ≤ ⟨-Δu, u⟩` on `H_0^1(Ω)`. -/
theorem dirichletLaplacianOp_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u : TauCeti.W1p0 volume Ω 2) :
    0 ≤ dirichletLaplacianOp Ω u u :=
  dirichletForm_nonneg_aux Ω u

/-- Exact `H_0^1(Ω)` graph-norm identity `‖u‖_{H^1}^2 = ⟨-Δu, u⟩ + ‖u‖_{L^2}^2`. -/
theorem norm_sq_eq_dirichletLaplacianOp_add_valueL_sq (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u : TauCeti.W1p0 volume Ω 2) :
    ‖u‖ ^ 2 = dirichletLaplacianOp Ω u u +
      ‖TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) u‖ ^ 2 :=
  norm_sq_eq_dirichletForm_add_valueL_sq_aux Ω u

/-- Semi-coercivity of `-Δ` on `H_0^1(Ω)` relative to `L^2(Ω)` (`λ = 1, μ = 1`). -/
theorem isSemiCoercive_dirichletLaplacianOp (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    IsSemiCoercive (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))
      (dirichletLaplacianOp Ω) :=
  isSemiCoercive_dirichletForm_aux Ω

/-- Stronger Poincaré coercivity (`λ = 0`) of `dirichletLaplacianOp Ω` when `Ω ⊆ ℝ^N` (`N ≥ 1`)
is bounded: there exists `μ > 0` such that `μ ‖u‖_{H^1}^2 ≤ ⟨-Δu, u⟩` for all `u ∈ H_0^1(Ω)`. -/
theorem exists_coercive_dirichletLaplacianOp_of_isBounded [NeZero N]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ μ > 0, ∀ u : TauCeti.W1p0 volume Ω 2, μ * ‖u‖ ^ 2 ≤ dirichletLaplacianOp Ω u u := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
    rw [finrank_euclideanSpace, Fintype.card_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne N)
  exact exists_coercive_dirichletForm_of_isBounded_aux hΩ_bdd

/-- Explicit `θ = 1 / 2`, `C = 1` Gelfand-triple interpolation estimate on `H_0^1(Ω) ↪ L^2(Ω)`:
`‖u‖_{L^2} ≤ ‖u‖_{H^{-1}}^{1/2} ‖u‖_{H_0^1}^{1/2}`. -/
theorem norm_w1p0_valueL_le_rpow_half (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u : TauCeti.W1p0 volume Ω 2) :
    ‖TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) u‖ ≤
      ‖(TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2) u)‖ ^ (1 / 2 : ℝ) *
        ‖u‖ ^ (1 / 2 : ℝ) :=
  norm_w1p0_valueL_le_rpow_half_aux Ω u

/-- Hölder interpolation holds for `H_0^1(Ω) ↪ L^2(Ω)` with `C = 1` and `θ = 1 / 2`. -/
theorem hasHolderInterpolation_w1p0_half (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    HasHolderInterpolation (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
  hasHolderInterpolation_w1p0_half_aux Ω

/-- Young-weighted interpolation holds for `H_0^1(Ω) ↪ L^2(Ω)` on every open set `Ω ⊆ ℝ^N`. -/
theorem hasInterpolationP_w1p0 (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    HasInterpolationP (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
  (hasHolderInterpolation_w1p0_half Ω).toHasInterpolationP

end GelfandAndDirichlet

/-! ### 2. Subcritical Sobolev Integrability and Nemytskii Continuity into `L^2(Ω)` -/

section NemytskiiL2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma exists_eLpNorm_value_max_two_two_mul_le_of_finrank
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {N : ℕ} [NeZero N] (hdim : Module.finrank ℝ E = N)
    {Ω : Opens E} {m : ℝ}
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hΩ_bdd : IsBounded (Ω : Set E)) :
    ∃ C : ℝ≥0, ∀ v : TauCeti.W1p0 mu Ω 2,
      eLpNorm (TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2))
        (ENNReal.ofReal (max 2 (2 * m))) (mu.restrict Ω) ≤ C * ‖v‖ₑ := by
  set q : ℝ≥0∞ := ENNReal.ofReal (max 2 (2 * m))
  have hq_ne_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hfin : (mu.restrict (Ω : Set E)) univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ]
    exact hΩ_bdd.measure_lt_top.ne
  by_cases hN3 : 3 ≤ N
  · have hm_le : m ≤ (N : ℝ) / ((N : ℝ) - 2) := hmN hN3
    have hN_gt2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
    have hN_sub_pos : 0 < (N : ℝ) - 2 := sub_pos.mpr hN_gt2
    have hN_pos : 0 < (N : ℝ) := by positivity
    set pstarR : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
    have hpstarR_pos : 0 < pstarR := div_pos (mul_pos zero_lt_two hN_pos) hN_sub_pos
    set pstar : ℝ≥0∞ := ENNReal.ofReal pstarR
    have hpstar_ne_top : pstar ≠ ∞ := ENNReal.ofReal_ne_top
    have hexp : pstar⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [hdim, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_inv_of_pos hpstarR_pos,
        ← ENNReal.ofReal_inv_of_pos hN_pos,
        ← ENNReal.ofReal_inv_of_pos zero_lt_two,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hpstarR_pos.le) (inv_nonneg.mpr hN_pos.le)]
      congr 1
      dsimp only [pstarR]
      field_simp [hN_pos.ne', hN_sub_pos.ne']
      ring
    have h1_pstar : (1 : ℝ≥0∞) ≤ pstar := TauCeti.one_le_of_inv_add_eq_inv (p := 2) hexp
    have : Fact (1 ≤ pstar) := ⟨h1_pstar⟩
    have hq_le_pstar : q ≤ pstar := by
      refine ENNReal.ofReal_le_ofReal (max_le ?_ ?_)
      · rw [le_div_iff₀ hN_sub_pos]
        linarith
      · calc 2 * m ≤ 2 * ((N : ℝ) / ((N : ℝ) - 2)) := by gcongr
          _ = pstarR := by ring
    exact TauCeti.exists_eLpNorm_le_mul_enorm_of_ae_eq hfin hq_le_pstar
      (TauCeti.W1p0.sobolevEmbeddingL hpstar_ne_top hexp)
      (TauCeti.W1p0.coeFn_sobolevEmbeddingL hpstar_ne_top hexp)
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hN_le2 : N ≤ 2 := by omega
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (hdim ▸ hN_pos)
    have hpq : (2 : ℝ≥0∞)⁻¹ < q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹ := by
      rw [hdim]
      have hinv_le : (2 : ℝ≥0∞)⁻¹ ≤ (N : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_le_inv.mpr (by exact_mod_cast hN_le2)
      have hN_inv_ne_top : (N : ℝ≥0∞)⁻¹ ≠ ∞ :=
        ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))
      have hq_inv_ne_zero : q⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hq_ne_top
      rw [add_comm]
      exact hinv_le.trans_lt (ENNReal.lt_add_right hN_inv_ne_top hq_inv_ne_zero)
    exact TauCeti.W1p0.exists_eLpNorm_value_le_of_subcritical ENNReal.ofNat_ne_top hq_ne_top
      hpq hΩ_bdd

private lemma memLp_rpow_one_add_abs_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hg : MemLp g (ENNReal.ofReal (max 2 (2 * m))) μ) :
    MemLp (fun x ↦ (1 + |g x|) ^ m) 2 μ := by
  set q : ℝ := max 1 m
  have hq1 : 1 ≤ q := le_max_left 1 m
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  have hmq : m ≤ q := le_max_right 1 m
  have h2q : max 2 (2 * m) = 2 * q := by
    dsimp only [q]
    rw [mul_max_of_nonneg 1 m zero_le_two, mul_one]
  have hp_eq : ENNReal.ofReal (max 2 (2 * m)) = 2 * ENNReal.ofReal q := by
    rw [h2q, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hone_add : MemLp (fun x ↦ 1 + |g x|) (2 * ENNReal.ofReal q) μ := by
    rw [← hp_eq]
    exact (memLp_const (1 : ℝ)).add hg.abs
  have hrpow_q : MemLp (fun x ↦ ‖1 + |g x|‖ ^ q) 2 μ := by
    have hdiv := hone_add.norm_rpow_div (ENNReal.ofReal q)
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hq_netop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hq_pos.le, mul_div_assoc, ENNReal.div_self hq_ne0 hq_netop,
      mul_one] at hdiv
  have hmeas : AEStronglyMeasurable (fun x ↦ (1 + |g x|) ^ m) μ :=
    ((continuous_const.add continuous_abs).rpow_const fun _ ↦ Or.inr hm).comp_aestronglyMeasurable
      hg.aestronglyMeasurable
  refine hrpow_q.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hbase_ge : 1 ≤ 1 + |g x| := le_add_of_nonneg_right (abs_nonneg _)
  have hbase_pos : 0 ≤ 1 + |g x| := zero_le_one.trans hbase_ge
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hbase_pos m), Real.norm_of_nonneg hbase_pos]
  exact Real.rpow_le_rpow_of_exponent_le hbase_ge hmq

private lemma continuous_nemytskiiL2_of_finrank
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {N : ℕ} [NeZero N] (hdim : Module.finrank ℝ E = N)
    (Ω : Opens E) (f : ℝ → ℝ)
    {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set E))
    (hmem : ∀ v : TauCeti.W1p0 mu Ω 2,
      MemLp (fun x ↦ f (TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x)) 2 (mu.restrict Ω)) :
    Continuous (fun v : TauCeti.W1p0 mu Ω 2 ↦
      (hmem v).toLp (fun x ↦ f (TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x))) := by
  let ν := mu.restrict (Ω : Set E)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  rw [continuous_iff_seqContinuous]
  intro u u₀ hu
  obtain ⟨K, hK⟩ := exists_eLpNorm_value_max_two_two_mul_le_of_finrank (mu := mu) hdim hmN hΩ_bdd
  set q : ℝ := max 1 m
  have hq1 : 1 ≤ q := le_max_left 1 m
  have hq_pos : 0 < q := zero_lt_one.trans_le hq1
  have hmq : m ≤ q := le_max_right 1 m
  set p_sub : ℝ≥0∞ := 2 * ENNReal.ofReal q
  have h2q : max 2 (2 * m) = 2 * q := by
    dsimp only [q]
    rw [mul_max_of_nonneg 1 m zero_le_two, mul_one]
  have hp_eq : ENNReal.ofReal (max 2 (2 * m)) = p_sub := by
    dsimp only [p_sub]
    rw [h2q, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hp_sub_one : 1 ≤ p_sub := by
    calc (1 : ℝ≥0∞) ≤ 2 * 1 := by norm_num
      _ ≤ 2 * ENNReal.ofReal q := by
        gcongr
        exact ENNReal.one_le_ofReal.mpr hq1
  have hp_sub_ne_top : p_sub ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  let val (v : TauCeti.W1p0 mu Ω 2) : E → ℝ :=
    TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2)
  have hval_mem (v : TauCeti.W1p0 mu Ω 2) : MemLp (val v) p_sub ν := by
    rw [← hp_eq]
    exact (hK v).trans_lt (by finiteness)
  let g : ℕ → E → ℝ := fun n x ↦ 1 + |val (u n) x|
  let g₀ : E → ℝ := fun x ↦ 1 + |val u₀ x|
  have hg_mem (n : ℕ) : MemLp (g n) p_sub ν := (memLp_const (1 : ℝ)).add (hval_mem (u n)).abs
  have hg₀_mem : MemLp g₀ p_sub ν := (memLp_const (1 : ℝ)).add (hval_mem u₀).abs
  have hg_tendsto : Tendsto (fun n ↦ eLpNorm (g n - g₀) p_sub ν) atTop (𝓝 0) := by
    have hnorm_zero : Tendsto (fun n ↦ (K : ℝ≥0∞) * ‖u n - u₀‖ₑ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, eNorm_zero, mul_zero] using
        ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto 0).comp
          (tendsto_sub_nhds_zero_iff.mpr hu)) (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_zero
      (fun _ ↦ zero_le) fun n ↦ ?_
    calc eLpNorm (g n - g₀) p_sub ν
        ≤ eLpNorm (val (u n) - val u₀) p_sub ν := by
          refine eLpNorm_mono_eNorm ((hg_mem n).sub hg₀_mem).aestronglyMeasurable fun x ↦ ?_
          simp only [g, g₀, Pi.sub_apply, add_sub_add_left_eq_sub, ← ofReal_norm,
            Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub _ _)
      _ = eLpNorm (val (u n - u₀)) p_sub ν := by
          refine eLpNorm_congr_ae ?_
          exact (TauCeti.W1p.value_sub_ae (u n : TauCeti.W1p mu Ω 2)
            (u₀ : TauCeti.W1p mu Ω 2)).symm
      _ ≤ (K : ℝ≥0∞) * ‖u n - u₀‖ₑ := by
          rw [← hp_eq]
          exact hK (u n - u₀)
  have hui_g : UnifIntegrable g p_sub ν :=
    unifIntegrable_of_tendsto_Lp hp_sub_one hp_sub_ne_top hg_mem hg₀_mem hg_tendsto
  have hui_rpow : UnifIntegrable (fun n x ↦ (C + 1) * ‖g n x‖ ^ q) 2 ν := by
    rw [unifIntegrable_iff]
    intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hε_top
    · exact ⟨1, zero_lt_one, fun _ _ _ ↦ le_top⟩
    set M : ℝ≥0∞ := ENNReal.ofReal (C + 1)
    have hM_pos : 0 < M := ENNReal.ofReal_pos.mpr (by linarith)
    have hM_top : M ≠ ∞ := ENNReal.ofReal_ne_top
    set ε₁ : ℝ≥0∞ := (ε / M) ^ (1 / q)
    have hε₁_pos : 0 < ε₁ :=
      ENNReal.rpow_pos (ENNReal.div_pos hε.ne' hM_top) (ENNReal.div_ne_top hε_top hM_pos.ne')
    obtain ⟨δ, hδ, hδ_bound⟩ := unifIntegrable_iff.mp hui_g ε₁ hε₁_pos
    refine ⟨δ, hδ, fun n s hs ↦ ?_⟩
    have h_smul : (fun x ↦ (C + 1) * ‖g n x‖ ^ q) = (C + 1) • (fun x ↦ ‖g n x‖ ^ q) := rfl
    rw [h_smul, eLpNorm_const_smul,
      eLpNorm_norm_rpow (g n) (hg_mem n).aestronglyMeasurable.restrict hq_pos]
    have hle := hδ_bound n s hs
    have hrpow : eLpNorm (g n) p_sub (ν.restrict s) ^ q ≤ ε / M := by
      calc eLpNorm (g n) p_sub (ν.restrict s) ^ q
          ≤ ε₁ ^ q := ENNReal.rpow_le_rpow hle hq_pos.le
        _ = ε / M := by
          dsimp only [ε₁]
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
    have hM_enorm : ‖C + 1‖ₑ = M := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by linarith)]
    rw [hM_enorm]
    calc M * eLpNorm (g n) p_sub (ν.restrict s) ^ q
        ≤ M * (ε / M) := by gcongr
      _ = ε := ENNReal.mul_div_cancel hM_pos.ne' hM_top
  let F_seq : ℕ → E → ℝ := fun n x ↦ f (val (u n) x)
  let F₀ : E → ℝ := fun x ↦ f (val u₀ x)
  have hF_mem (n : ℕ) : MemLp (F_seq n) 2 ν := hmem (u n)
  have hF₀_mem : MemLp F₀ 2 ν := hmem u₀
  have hui_F : UnifIntegrable F_seq 2 ν := by
    refine hui_rpow.ae_mono (fun n ↦ (hF_mem n).aestronglyMeasurable) (fun n ↦ ?_)
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbase_ge : 1 ≤ 1 + |val (u n) x| := le_add_of_nonneg_right (abs_nonneg _)
    have hbase_pos : 0 ≤ 1 + |val (u n) x| := zero_le_one.trans hbase_ge
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) q))]
    calc |f (val (u n) x)|
        ≤ C * (1 + |val (u n) x|) ^ m := hf_growth _
      _ ≤ (C + 1) * (1 + |val (u n) x|) ^ m := by
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hbase_pos m)
      _ ≤ (C + 1) * (1 + |val (u n) x|) ^ q := by
          gcongr
      _ = (C + 1) * ‖g n x‖ ^ q := by
          dsimp only [g]
          rw [Real.norm_of_nonneg hbase_pos]
  change Tendsto (fun n ↦ (hF_mem n).toLp (F_seq n)) atTop (𝓝 (hF₀_mem.toLp F₀))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F_seq hF_mem F₀ hF₀_mem]
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hval_L2 : Tendsto (fun k ↦ TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)
      (u (ns k))) atTop
      (𝓝 (TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2) u₀)) :=
    ((TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)).continuous.tendsto u₀).comp
      (hu.comp hns)
  obtain ⟨ms, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval_L2).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_Lp_finite_of_tendsto_ae one_le_two ENNReal.ofNat_ne_top
    (fun k ↦ (hF_mem (ns (ms k))).aestronglyMeasurable) hF₀_mem (hui_F.comp (ns ∘ ms)) ?_⟩
  filter_upwards [hae] with x hx
  have hx' : Tendsto (fun i ↦ val (u (ns (ms i))) x) atTop (𝓝 (val u₀ x)) := by
    simpa only [TauCeti.W1p0.valueL_apply] using hx
  exact (hf_cont.tendsto _).comp hx'

variable {N : ℕ}

private lemma exists_eLpNorm_value_max_two_two_mul_le [NeZero N]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {m : ℝ}
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C : ℝ≥0, ∀ v : TauCeti.W1p0 volume Ω 2,
      eLpNorm (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2))
        (ENNReal.ofReal (max 2 (2 * m))) (volume.restrict Ω) ≤ C * ‖v‖ₑ :=
  exists_eLpNorm_value_max_two_two_mul_le_of_finrank
    (by rw [finrank_euclideanSpace, Fintype.card_fin]) hmN hΩ_bdd

/-- On a bounded open set `Ω ⊆ ℝ^N` (`N ≥ 1`), for any `m` satisfying `m ≤ N / (N - 2)` when
`3 ≤ N`, every `v ∈ H_0^1(Ω)` has value in `L^{max(2, 2m)}(Ω)`. -/
theorem memLp_value_max_two_two_mul [NeZero N] {Ω : Opens (EuclideanSpace ℝ (Fin N))} {m : ℝ}
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v : TauCeti.W1p0 volume Ω 2) :
    MemLp (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2))
      (ENNReal.ofReal (max 2 (2 * m))) (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_value_max_two_two_mul_le hmN hΩ_bdd
  exact (hC v).trans_lt (by finiteness)

/-- On a bounded open set `Ω ⊆ ℝ^N` (`N ≥ 1`), for any `m` satisfying `m ≤ N / (N - 2)` when
`3 ≤ N`, every `v ∈ H_0^1(Ω)` has value in `L^{2m}(Ω)`. -/
theorem memLp_value_two_mul [NeZero N] {Ω : Opens (EuclideanSpace ℝ (Fin N))} {m : ℝ}
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v : TauCeti.W1p0 volume Ω 2) :
    MemLp (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2))
      (ENNReal.ofReal (2 * m)) (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  exact (memLp_value_max_two_two_mul hmN hΩ_bdd v).mono_exponent
    (ENNReal.ofReal_le_ofReal (le_max_right 2 (2 * m)))

/-- Under the subcritical growth bound `|f(s)| ≤ C (1 + |s|)^m`, `x ↦ f(v(x))` belongs to
`L^2(Ω)` for every `v ∈ H_0^1(Ω)`. -/
theorem memLp_nemytskiiL2 [NeZero N] {Ω : Opens (EuclideanSpace ℝ (Fin N))} {f : ℝ → ℝ}
    {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v : TauCeti.W1p0 volume Ω 2) :
    MemLp (fun x ↦ f (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x))
      2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  have hdom : MemLp (fun x ↦ C * (1 + |TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x|) ^ m)
      2 (volume.restrict Ω) :=
    (memLp_rpow_one_add_abs_two hm (memLp_value_max_two_two_mul hmN hΩ_bdd v)).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun x ↦ f (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x)) (volume.restrict Ω) :=
    hf_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  refine hdom.mono hmeas (Eventually.of_forall fun x ↦ ?_)
  have hC_mul : 0 ≤ C * (1 + |TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x|) ^ m :=
    mul_nonneg hC (Real.rpow_nonneg (by positivity) m)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hC_mul]
  exact hf_growth _

/-- The Nemytskii superposition operator `v ↦ [x ↦ f(v(x))]_{L^2(Ω)}` from `H_0^1(Ω)` into
`L^2(Ω)` under Sobolev subcritical growth. -/
def nemytskiiL2 [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f : ℝ → ℝ)
    {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v : TauCeti.W1p0 volume Ω 2) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (memLp_nemytskiiL2 hf_cont hC hm hmN hf_growth hΩ_bdd v).toLp
    (fun x ↦ f (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x))

/-- Definitional unfolding of `nemytskiiL2`. -/
theorem nemytskiiL2_def [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f : ℝ → ℝ)
    {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v : TauCeti.W1p0 volume Ω 2) :
    nemytskiiL2 Ω f hf_cont hC hm hmN hf_growth hΩ_bdd v =
      (memLp_nemytskiiL2 hf_cont hC hm hmN hf_growth hΩ_bdd v).toLp
        (fun x ↦ f (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x)) :=
  rfl

/-- Almost everywhere on `Ω`, `nemytskiiL2` evaluates to `x ↦ f(v(x))`. -/
theorem nemytskiiL2_ae [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f : ℝ → ℝ)
    {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v : TauCeti.W1p0 volume Ω 2) :
    nemytskiiL2 Ω f hf_cont hC hm hmN hf_growth hΩ_bdd v =ᵐ[volume.restrict Ω]
      fun x ↦ f (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) :=
  (memLp_nemytskiiL2 hf_cont hC hm hmN hf_growth hΩ_bdd v).coeFn_toLp

/-- Continuity of the subcritical Nemytskii operator `nemytskiiL2 : H_0^1(Ω) → L^2(Ω)`. -/
theorem continuous_nemytskiiL2 [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f : ℝ → ℝ)
    {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    Continuous (nemytskiiL2 Ω f hf_cont hC hm hmN hf_growth hΩ_bdd) :=
  continuous_nemytskiiL2_of_finrank (by rw [finrank_euclideanSpace, Fintype.card_fin])
    Ω f hf_cont hC hmN hf_growth hΩ_bdd
    (memLp_nemytskiiL2 hf_cont hC hm hmN hf_growth hΩ_bdd)

/-! ### 3. Nemytskii Dual Operator, `C^1` Convex Potential, and Equilibria -/

private lemma hasDerivAt_primitive_zero {f : ℝ → ℝ} (hf_cont : Continuous f) (t : ℝ) :
    HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
    hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt

private lemma continuous_primitive_zero {f : ℝ → ℝ} (hf_cont : Continuous f) :
    Continuous (fun r ↦ ∫ s in (0 : ℝ)..r, f s) :=
  intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0

private lemma abs_primitive_zero_le {f : ℝ → ℝ} {C m : ℝ} (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m) (t : ℝ) :
    |∫ s in (0 : ℝ)..t, f s| ≤ C * (1 + |t|) ^ m * |t| := by
  have hbound : ∀ s ∈ uIoc 0 t, ‖f s‖ ≤ C * (1 + |t|) ^ m := by
    intro s hs
    have hs_cc : s ∈ uIcc 0 t := uIoc_subset_uIcc hs
    have habs_le : |s| ≤ |t| := by
      rw [mem_uIcc] at hs_cc
      rcases hs_cc with ⟨h0s, hst⟩ | ⟨hts, hs0⟩
      · rw [abs_of_nonneg h0s, abs_of_nonneg (h0s.trans hst)]
        exact hst
      · rw [abs_of_nonpos hs0, abs_of_nonpos (hts.trans hs0)]
        linarith
    rw [Real.norm_eq_abs]
    calc |f s| ≤ C * (1 + |s|) ^ m := hf_growth s
      _ ≤ C * (1 + |t|) ^ m := by gcongr
  simpa only [Real.norm_eq_abs, sub_zero] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

section AbstractPotential

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

private lemma integrable_primitive_value_aux {N : ℕ} [NeZero N] (hdim : Module.finrank ℝ E = N)
    {Ω : Opens E} {f : ℝ → ℝ} {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set E)) (v : TauCeti.W1p0 mu Ω 2) :
    Integrable (fun x ↦ ∫ s in (0 : ℝ)..TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x, f s)
      (mu.restrict Ω) := by
  let ν := mu.restrict (Ω : Set E)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  obtain ⟨K, hK⟩ := exists_eLpNorm_value_max_two_two_mul_le_of_finrank (mu := mu) hdim hmN hΩ_bdd
  have hv_max : MemLp (TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2))
      (ENNReal.ofReal (max 2 (2 * m))) ν :=
    (hK v).trans_lt (by finiteness)
  have hdom1 : MemLp (fun x ↦ C * (1 + |TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x|) ^ m)
      2 ν :=
    (memLp_rpow_one_add_abs_two hm hv_max).const_mul C
  have hdom2 : MemLp (fun x ↦ |TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x|) 2 ν :=
    (Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2))).abs
  have hdom_int : Integrable
      (fun x ↦ C * (1 + |TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x|) ^ m *
        |TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x|) ν :=
    hdom1.integrable_mul hdom2
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ∫ s in (0 : ℝ)..TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x, f s) ν :=
    (continuous_primitive_zero hf_cont).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  refine hdom_int.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_primitive_zero_le hC hm hf_growth _

private lemma gelfandDual_toLp_apply_aux {Ω : Opens E} {f : ℝ → ℝ}
    (v w : TauCeti.W1p0 mu Ω 2)
    (hv : MemLp (fun x ↦ f (TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x)) 2 (mu.restrict Ω)) :
    (TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)).gelfandDual
      (hv.toLp (fun x ↦ f (TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x))) w =
      ∫ x in Ω, f (TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x) *
        TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2) x ∂mu := by
  rw [ContinuousLinearMap.gelfandDual_apply, TauCeti.W1p0.valueL_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]
  simp [RCLike.inner_apply, mul_comm]

private lemma hasDerivAt_line_potential_aux {N : ℕ} [NeZero N] (hdim : Module.finrank ℝ E = N)
    {Ω : Opens E} {f : ℝ → ℝ} {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set E))
    (u h : TauCeti.W1p0 mu Ω 2) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun θ : ℝ ↦ ∫ x in Ω,
        (∫ s in (0 : ℝ)..TauCeti.W1p.value ((u + θ • h : TauCeti.W1p0 mu Ω 2) :
          TauCeti.W1p mu Ω 2) x, f s) ∂mu)
      (∫ x in Ω,
        f (TauCeti.W1p.value ((u + θ₀ • h : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) x) *
          TauCeti.W1p.value (h : TauCeti.W1p mu Ω 2) x ∂mu) θ₀ := by
  let ν := mu.restrict (Ω : Set E)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  obtain ⟨K, hK⟩ := exists_eLpNorm_value_max_two_two_mul_le_of_finrank (mu := mu) hdim hmN hΩ_bdd
  let u_fn : E → ℝ := TauCeti.W1p.value (u : TauCeti.W1p mu Ω 2)
  let h_fn : E → ℝ := TauCeti.W1p.value (h : TauCeti.W1p mu Ω 2)
  have hu_max : MemLp u_fn (ENNReal.ofReal (max 2 (2 * m))) ν :=
    (hK u).trans_lt (by finiteness)
  have hh_max : MemLp h_fn (ENNReal.ofReal (max 2 (2 * m))) ν :=
    (hK h).trans_lt (by finiteness)
  let w_fn : E → ℝ := fun x ↦ |u_fn x| + 2 * |h_fn x|
  have hw_max : MemLp w_fn (ENNReal.ofReal (max 2 (2 * m))) ν :=
    hu_max.abs.add (hh_max.abs.const_mul 2)
  let bound : E → ℝ := fun x ↦ C * (1 + |w_fn x|) ^ m * |h_fn x|
  have hbound_int : Integrable bound ν :=
    ((memLp_rpow_one_add_abs_two hm hw_max).const_mul C).integrable_mul
      (Lp.memLp (TauCeti.W1p.value (h : TauCeti.W1p mu Ω 2))).abs
  let F : ℝ → E → ℝ := fun θ x ↦ ∫ s in (0 : ℝ)..(u_fn x + θ * h_fn x), f s
  let F' : ℝ → E → ℝ := fun θ x ↦ f (u_fn x + θ * h_fn x) * h_fn x
  have hae_val (θ : ℝ) :
      TauCeti.W1p.value ((u + θ • h : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) =ᵐ[ν]
        fun x ↦ u_fn x + θ * h_fn x := by
    have hadd := TauCeti.W1p.value_add_ae (u : TauCeti.W1p mu Ω 2) (θ • (h : TauCeti.W1p mu Ω 2))
    have hsmul := TauCeti.W1p.value_smul_ae θ (h : TauCeti.W1p mu Ω 2)
    filter_upwards [hadd, hsmul] with x hx1 hx2
    simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] using hx1.trans (congrArg (u_fn x + ·) hx2)
  have hpot_eq :
      (fun θ : ℝ ↦ ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value
        ((u + θ • h : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) x, f s) ∂mu) =
        fun θ : ℝ ↦ ∫ x, F θ x ∂ν := by
    ext θ
    refine integral_congr_ae ?_
    filter_upwards [hae_val θ] with x hx
    dsimp only [F]
    rw [hx]
  have hdual_eq :
      (∫ x in Ω,
        f (TauCeti.W1p.value ((u + θ₀ • h : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) x) *
          TauCeti.W1p.value (h : TauCeti.W1p mu Ω 2) x ∂mu) = ∫ x, F' θ₀ x ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hae_val θ₀] with x hx
    dsimp only [F']
    rw [hx]
  have hs_nhds : Icc (-1 : ℝ) 2 ∈ 𝓝 θ₀ :=
    Icc_mem_nhds (by linarith [hθ₀.1]) (by linarith [hθ₀.2])
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (F θ) ν := by
    refine Eventually.of_forall fun θ ↦ ?_
    exact (continuous_primitive_zero hf_cont).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable _).add ((Lp.aestronglyMeasurable _).const_mul θ))
  have hF_int : Integrable (F θ₀) ν := by
    refine (integrable_primitive_value_aux hdim hf_cont hC hm hmN hf_growth hΩ_bdd
      (u + θ₀ • h)).congr ?_
    filter_upwards [hae_val θ₀] with x hx
    dsimp only [F]
    rw [hx]
  have hF'_meas : AEStronglyMeasurable (F' θ₀) ν :=
    (hf_cont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable _).add ((Lp.aestronglyMeasurable _).const_mul θ₀))).mul
      (Lp.aestronglyMeasurable _)
  have h_bound : ∀ᵐ x ∂ν, ∀ θ ∈ Icc (-1 : ℝ) 2, ‖F' θ x‖ ≤ bound x := by
    refine Eventually.of_forall fun x θ hθ ↦ ?_
    have hθ_abs : |θ| ≤ 2 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    have hval_abs : |u_fn x + θ * h_fn x| ≤ |w_fn x| := by
      have hw_nonneg : 0 ≤ w_fn x := by dsimp only [w_fn]; positivity
      rw [abs_of_nonneg hw_nonneg]
      calc |u_fn x + θ * h_fn x|
          ≤ |u_fn x| + |θ * h_fn x| := abs_add_le _ _
        _ = |u_fn x| + |θ| * |h_fn x| := by rw [abs_mul]
        _ ≤ |u_fn x| + 2 * |h_fn x| := by gcongr
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul]
    gcongr
    calc |f (u_fn x + θ * h_fn x)|
        ≤ C * (1 + |u_fn x + θ * h_fn x|) ^ m := hf_growth _
      _ ≤ C * (1 + |w_fn x|) ^ m := by gcongr
  have h_diff : ∀ᵐ x ∂ν, ∀ θ ∈ Icc (-1 : ℝ) 2, HasDerivAt (F · x) (F' θ x) θ := by
    refine Eventually.of_forall fun x θ _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ u_fn x + r * h_fn x) (h_fn x) θ := by
      have hid : HasDerivAt (fun r : ℝ ↦ r * h_fn x) (1 * h_fn x) θ :=
        (hasDerivAt_id' θ).mul_const (h_fn x)
      rw [one_mul] at hid
      exact hid.const_add (u_fn x)
    exact (hasDerivAt_primitive_zero hf_cont (u_fn x + θ * h_fn x)).comp θ hlin
  rw [hpot_eq, hdual_eq]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2

private lemma hasFDerivAt_of_continuous_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : V → ℝ} {D : V → StrongDual ℝ V} (hD_cont : Continuous D) (u : V)
    (hd_line : ∀ (h : V), ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ P (u + r • h)) (D (u + θ • h) h) θ) :
    HasFDerivAt P (D u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hD_cont.continuousAt ε hε
  filter_upwards [ball_mem_nhds (0 : V) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  have hcont_line : ContinuousOn (fun r : ℝ ↦ P (u + r • h)) (Icc 0 1) :=
    fun θ hθ ↦ (hd_line h θ hθ).continuousAt.continuousWithinAt
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ P (u + r • h))
    (fun r : ℝ ↦ D (u + r • h) h) zero_lt_one hcont_line
    (fun θ hθ ↦ hd_line h θ (Ioo_subset_Icc_self hθ))
  rw [sub_zero, div_one, one_smul, zero_smul, add_zero] at hθ_eq
  have hdiff_eq : P (u + h) - P u - D u h = (D (u + θ • h) - D u) h := by
    rw [← hθ_eq, sub_apply]
  have hdist_lt : dist (u + θ • h) u < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ_mem.1.le]
    calc θ * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hθ_mem.2.le (norm_nonneg h)
      _ = ‖h‖ := one_mul _
      _ < δ := hh
  have hD_lt : ‖D (u + θ • h) - D u‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hδ_cont hdist_lt).le
  rw [Real.norm_eq_abs, hdiff_eq, ← Real.norm_eq_abs]
  calc ‖(D (u + θ • h) - D u) h‖
      ≤ ‖D (u + θ • h) - D u‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
    _ ≤ ε * ‖h‖ := by gcongr

private lemma hasFDerivAt_potential_aux {N : ℕ} [NeZero N] (hdim : Module.finrank ℝ E = N)
    {Ω : Opens E} {f : ℝ → ℝ} {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set E))
    (hmem : ∀ v : TauCeti.W1p0 mu Ω 2,
      MemLp (fun x ↦ f (TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x)) 2 (mu.restrict Ω))
    (u : TauCeti.W1p0 mu Ω 2) :
    HasFDerivAt
      (fun v : TauCeti.W1p0 mu Ω 2 ↦
        ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x, f s) ∂mu)
      ((TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)).gelfandDual ((hmem u).toLp _)) u := by
  refine hasFDerivAt_of_continuous_line
    ((TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)).gelfandDual.continuous.comp
      (continuous_nemytskiiL2_of_finrank hdim Ω f hf_cont hC hmN hf_growth hΩ_bdd hmem))
    u fun h θ hθ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [gelfandDual_toLp_apply_aux (u + θ • h) h (hmem (u + θ • h))]
  exact hasDerivAt_line_potential_aux hdim hf_cont hC hm hmN hf_growth hΩ_bdd u h hθ

private lemma contDiff_potential_aux {N : ℕ} [NeZero N] (hdim : Module.finrank ℝ E = N)
    {Ω : Opens E} {f : ℝ → ℝ} {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set E))
    (hmem : ∀ v : TauCeti.W1p0 mu Ω 2,
      MemLp (fun x ↦ f (TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x)) 2 (mu.restrict Ω)) :
    ContDiff ℝ 1 (fun v : TauCeti.W1p0 mu Ω 2 ↦
      ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x, f s) ∂mu) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun v ↦ (TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)).gelfandDual
        ((hmem v).toLp _),
      (TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)).gelfandDual.continuous.comp
        (continuous_nemytskiiL2_of_finrank hdim Ω f hf_cont hC hmN hf_growth hΩ_bdd hmem),
      hasFDerivAt_potential_aux hdim hf_cont hC hm hmN hf_growth hΩ_bdd hmem⟩

private lemma convexOn_potential_aux {N : ℕ} [NeZero N] (hdim : Module.finrank ℝ E = N)
    {Ω : Opens E} {f : ℝ → ℝ} {C m : ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (hC : 0 ≤ C) (hm : 0 ≤ m) (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m) (hΩ_bdd : IsBounded (Ω : Set E)) :
    ConvexOn ℝ univ (fun v : TauCeti.W1p0 mu Ω 2 ↦
      ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x, f s) ∂mu) := by
  let P_1d : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, f s
  have hP_diff : Differentiable ℝ P_1d :=
    fun r ↦ (hasDerivAt_primitive_zero hf_cont r).differentiableAt
  have hP_deriv : deriv P_1d = f :=
    funext fun r ↦ (hasDerivAt_primitive_zero hf_cont r).deriv
  have hP_conv : ConvexOn ℝ univ P_1d :=
    Monotone.convexOn_univ_of_deriv hP_diff (hP_deriv ▸ hf_mono)
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hint_u := integrable_primitive_value_aux (mu := mu) hdim hf_cont hC hm hmN hf_growth hΩ_bdd u
  have hint_v := integrable_primitive_value_aux (mu := mu) hdim hf_cont hC hm hmN hf_growth hΩ_bdd v
  have hint_comb := integrable_primitive_value_aux (mu := mu) hdim hf_cont hC hm hmN hf_growth
    hΩ_bdd (a • u + b • v)
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← integral_add (hint_u.const_mul a) (hint_v.const_mul b)]
  refine integral_mono_ae hint_comb ((hint_u.const_mul a).add (hint_v.const_mul b)) ?_
  have hadd := TauCeti.W1p.value_add_ae (a • (u : TauCeti.W1p mu Ω 2))
    (b • (v : TauCeti.W1p mu Ω 2))
  have hsmul_u := TauCeti.W1p.value_smul_ae a (u : TauCeti.W1p mu Ω 2)
  have hsmul_v := TauCeti.W1p.value_smul_ae b (v : TauCeti.W1p mu Ω 2)
  filter_upwards [hadd, hsmul_u, hsmul_v] with x h1 h2 h3
  have hval_x : TauCeti.W1p.value ((a • u + b • v : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) x =
      a * TauCeti.W1p.value (u : TauCeti.W1p mu Ω 2) x +
        b * TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x := by
    simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] using h1.trans (congrArg₂ (· + ·) h2 h3)
  change P_1d (TauCeti.W1p.value ((a • u + b • v : TauCeti.W1p0 mu Ω 2) :
      TauCeti.W1p mu Ω 2) x) ≤
    a * P_1d (TauCeti.W1p.value (u : TauCeti.W1p mu Ω 2) x) +
      b * P_1d (TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x)
  rw [hval_x]
  simpa only [smul_eq_mul] using hP_conv.2 (mem_univ _) (mem_univ _) ha hb hab

private lemma isConvexPotential_aux {N : ℕ} [NeZero N] (hdim : Module.finrank ℝ E = N)
    {Ω : Opens E} {f : ℝ → ℝ} {C m : ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (hC : 0 ≤ C) (hm : 0 ≤ m) (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m) (hΩ_bdd : IsBounded (Ω : Set E))
    (hmem : ∀ v : TauCeti.W1p0 mu Ω 2,
      MemLp (fun x ↦ f (TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x)) 2 (mu.restrict Ω)) :
    IsConvexPotential
      (fun v : TauCeti.W1p0 mu Ω 2 ↦
        (TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)).gelfandDual ((hmem v).toLp _))
      (fun v : TauCeti.W1p0 mu Ω 2 ↦
        ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x, f s) ∂mu) := by
  rw [isConvexPotential_iff]
  refine ⟨(TauCeti.W1p0.valueL (mu := mu) (Omega := Ω) (p := 2)).gelfandDual.continuous.comp
      (continuous_nemytskiiL2_of_finrank hdim Ω f hf_cont hC hmN hf_growth hΩ_bdd hmem),
    contDiff_potential_aux hdim hf_cont hC hm hmN hf_growth hΩ_bdd hmem,
    convexOn_potential_aux hdim hf_cont hf_mono hC hm hmN hf_growth hΩ_bdd,
    fun u w ↦ ?_⟩
  rw [(hasFDerivAt_potential_aux hdim hf_cont hC hm hmN hf_growth hΩ_bdd hmem u).fderiv]

private lemma primitive_zero_even_of_odd {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_odd : ∀ s : ℝ, f (-s) = -f s) (t : ℝ) :
    (∫ s in (0 : ℝ)..(-t), f s) = ∫ s in (0 : ℝ)..t, f s := by
  let d : ℝ → ℝ := fun r ↦ (∫ s in (0 : ℝ)..(-r), f s) - ∫ s in (0 : ℝ)..r, f s
  have hd_deriv : ∀ r : ℝ, HasDerivAt d 0 r := fun r ↦ by
    have hneg : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..(-x), f s) (f (-r) * (-1)) r :=
      (hasDerivAt_primitive_zero hf_cont (-r)).comp r (hasDerivAt_id r).neg
    have hpos := hasDerivAt_primitive_zero hf_cont r
    have hval : f (-r) * (-1) - f r = 0 := by rw [hf_odd r]; ring
    exact hval ▸ hneg.sub hpos
  have hd_const : d t = d 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hd_deriv r).differentiableAt)
      (fun r ↦ (hd_deriv r).deriv) t 0
  have hd0 : d 0 = 0 := by simp [d]
  linarith

private lemma primitive_zero_nonneg {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hf0 : f 0 = 0) (t : ℝ) :
    0 ≤ ∫ s in (0 : ℝ)..t, f s := by
  rcases le_total 0 t with ht | ht
  · exact intervalIntegral.integral_nonneg ht fun s hs ↦ hf0 ▸ hf_mono hs.1
  · rw [intervalIntegral.integral_symm t 0, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg ht fun s hs ↦ neg_nonneg.mpr (hf0 ▸ hf_mono hs.2)

private lemma potential_zero_aux (Ω : Opens E) (f : ℝ → ℝ) :
    (∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value
      ((0 : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2) x, f s) ∂mu) = 0 := by
  have hzero_ae : TauCeti.W1p.value ((0 : TauCeti.W1p0 mu Ω 2) : TauCeti.W1p mu Ω 2)
      =ᵐ[mu.restrict (Ω : Set E)] 0 := by
    rw [Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 _
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hzero_ae] with x hx
  rw [hx, Pi.zero_apply, intervalIntegral.integral_same]

private lemma potential_neg_of_odd_aux (Ω : Opens E) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_odd : ∀ s : ℝ, f (-s) = -f s) (v : TauCeti.W1p0 mu Ω 2) :
    (∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value ((-v : TauCeti.W1p0 mu Ω 2) :
      TauCeti.W1p mu Ω 2) x, f s) ∂mu) =
      ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x, f s) ∂mu := by
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_neg_ae (v : TauCeti.W1p mu Ω 2)] with x hx
  simpa only [Submodule.coe_neg, Pi.neg_apply, hx] using primitive_zero_even_of_odd hf_cont hf_odd _

private lemma total_potential_even_aux (Ω : Opens E) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_odd : ∀ s : ℝ, f (-s) = -f s) (v : TauCeti.W1p0 mu Ω 2) :
    potential (TauCeti.W1p0.dirichletForm mu Ω)
      (fun w : TauCeti.W1p0 mu Ω 2 ↦
        ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2) x, f s) ∂mu)
      (-v) =
      potential (TauCeti.W1p0.dirichletForm mu Ω)
        (fun w : TauCeti.W1p0 mu Ω 2 ↦
          ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2) x, f s) ∂mu)
        v := by
  have hdir : TauCeti.W1p0.dirichletForm mu Ω (-v) (-v) =
      TauCeti.W1p0.dirichletForm mu Ω v v := by
    rw [TauCeti.W1p0.dirichletForm_apply_self, TauCeti.W1p0.dirichletForm_apply_self,
      Submodule.coe_neg, TauCeti.W1p.gradient_neg, norm_neg]
  rw [potential_apply, potential_apply, hdir]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_neg_ae (v : TauCeti.W1p mu Ω 2)] with x hx
  simpa only [Submodule.coe_neg, Pi.neg_apply, hx] using primitive_zero_even_of_odd hf_cont hf_odd _

private lemma total_potential_zero_aux (Ω : Opens E) (f : ℝ → ℝ) :
    potential (TauCeti.W1p0.dirichletForm mu Ω)
      (fun w : TauCeti.W1p0 mu Ω 2 ↦
        ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2) x, f s) ∂mu)
      0 = 0 := by
  have hdir0 : TauCeti.W1p0.dirichletForm mu Ω 0 0 = 0 := by
    rw [TauCeti.W1p0.dirichletForm_apply_self, Submodule.coe_zero,
      ← TauCeti.W1p.gradientL_apply, map_zero, norm_zero, sq, mul_zero]
  rw [potential_apply, hdir0, mul_zero, zero_add, potential_zero_aux Ω f]

private lemma zero_mem_argMinSet_aux {Ω : Opens E} {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hf0 : f 0 = 0) :
    (0 : TauCeti.W1p0 mu Ω 2) ∈
      argMinSet (potential (TauCeti.W1p0.dirichletForm mu Ω)
        (fun w : TauCeti.W1p0 mu Ω 2 ↦
          ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2) x, f s) ∂mu)) := by
  rw [mem_argMinSet_iff_forall_le]
  intro w
  rw [total_potential_zero_aux Ω f, potential_apply]
  have hdir : 0 ≤ (1 / 2 : ℝ) * TauCeti.W1p0.dirichletForm mu Ω w w :=
    mul_nonneg (by positivity) (dirichletForm_nonneg_aux Ω w)
  have hpot : 0 ≤ ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2) x,
      f s) ∂mu :=
    integral_nonneg fun x ↦ primitive_zero_nonneg hf_mono hf0 _
  linarith

private lemma argMinSet_eq_singleton_zero_aux {N : ℕ} [NeZero N] (hdim : Module.finrank ℝ E = N)
    {Ω : Opens E} {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hf0 : f 0 = 0) (hΩ_bdd : IsBounded (Ω : Set E)) :
    argMinSet (potential (TauCeti.W1p0.dirichletForm mu Ω)
      (fun w : TauCeti.W1p0 mu Ω 2 ↦
        ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2) x, f s) ∂mu)) =
      {0} := by
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (hdim ▸ Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨μ_c, hμ_pos, hcoercive⟩ := exists_coercive_dirichletForm_of_isBounded_aux
    (mu := mu) hΩ_bdd
  ext v
  rw [Set.mem_singleton_iff]
  constructor
  · intro hv
    have hle0 := (mem_argMinSet_iff_forall_le.mp hv) 0
    rw [total_potential_zero_aux Ω f, potential_apply] at hle0
    have hpot_nn : 0 ≤ ∫ x in Ω,
        (∫ s in (0 : ℝ)..TauCeti.W1p.value (v : TauCeti.W1p mu Ω 2) x, f s) ∂mu :=
      integral_nonneg fun x ↦ primitive_zero_nonneg hf_mono hf0 _
    have hdir_le : TauCeti.W1p0.dirichletForm mu Ω v v ≤ 0 := by linarith
    have hnorm_sq_le : μ_c * ‖v‖ ^ 2 ≤ 0 := (hcoercive v).trans hdir_le
    have hv_sq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnorm_sq_le hμ_pos
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv_sq (sq_nonneg ‖v‖)))
  · rintro rfl
    exact zero_mem_argMinSet_aux hf_mono hf0

private lemma exists_ne_zero_pos_potential_aux {N : ℕ} [NeZero N] (hdim : Module.finrank ℝ E = N)
    {Ω : Opens E} (hΩ_ne : (Ω : Set E).Nonempty)
    {f : ℝ → ℝ} (hf_mono : Monotone f)
    (hf0 : f 0 = 0) (hΩ_bdd : IsBounded (Ω : Set E)) :
    ∃ u : TauCeti.W1p0 mu Ω 2, u ≠ 0 ∧
      0 < potential (TauCeti.W1p0.dirichletForm mu Ω)
        (fun w : TauCeti.W1p0 mu Ω 2 ↦
          ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2) x, f s) ∂mu)
        u := by
  let P_fn (w : TauCeti.W1p0 mu Ω 2) : ℝ :=
    ∫ x in Ω, (∫ s in (0 : ℝ)..TauCeti.W1p.value (w : TauCeti.W1p mu Ω 2) x, f s) ∂mu
  have h0_mem := zero_mem_argMinSet_aux (mu := mu) (Ω := Ω) hf_mono hf0
  have h_eq_zero := argMinSet_eq_singleton_zero_aux (mu := mu) hdim hf_mono hf0 hΩ_bdd
  have hnt : Nontrivial (TauCeti.W1p0 mu Ω 2) := TauCeti.W1p0.nontrivial_of_nonempty hΩ_ne
  obtain ⟨u, hu_ne⟩ := exists_ne (0 : TauCeti.W1p0 mu Ω 2)
  refine ⟨u, hu_ne, ?_⟩
  have hle : potential (TauCeti.W1p0.dirichletForm mu Ω) P_fn 0 ≤
      potential (TauCeti.W1p0.dirichletForm mu Ω) P_fn u :=
    (mem_argMinSet_iff_forall_le.mp h0_mem) u
  have h0_val : potential (TauCeti.W1p0.dirichletForm mu Ω) P_fn 0 = 0 :=
    total_potential_zero_aux Ω f
  rw [h0_val] at hle
  refine hle.lt_of_ne fun h_eq ↦ hu_ne ?_
  have hu_min : u ∈ argMinSet (potential (TauCeti.W1p0.dirichletForm mu Ω) P_fn) := by
    rw [mem_argMinSet_iff_forall_le]
    intro w
    rw [← h_eq, ← h0_val]
    exact (mem_argMinSet_iff_forall_le.mp h0_mem) w
  rwa [h_eq_zero, Set.mem_singleton_iff] at hu_min

end AbstractPotential

/-- The Nemytskii nonlinear operator `v ↦ f(v)` viewed in `H^{-1}(Ω)` via the Gelfand dual
inclusion `L^2(Ω) ↪ H^{-1}(Ω)`. -/
def nemytskiiDual [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f : ℝ → ℝ)
    {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v : TauCeti.W1p0 volume Ω 2) : StrongDual ℝ (TauCeti.W1p0 volume Ω 2) :=
  (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
    (nemytskiiL2 Ω f hf_cont hC hm hmN hf_growth hΩ_bdd v)

/-- Definitional unfolding of `nemytskiiDual`. -/
theorem nemytskiiDual_def [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f : ℝ → ℝ)
    {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v : TauCeti.W1p0 volume Ω 2) :
    nemytskiiDual Ω f hf_cont hC hm hmN hf_growth hΩ_bdd v =
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (nemytskiiL2 Ω f hf_cont hC hm hmN hf_growth hΩ_bdd v) :=
  rfl

/-- Integral pairing formula `⟨nemytskiiDual v, w⟩ = ∫_Ω f(v(x)) w(x) dx`. -/
@[simp, grind =]
theorem nemytskiiDual_apply [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f : ℝ → ℝ)
    {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v w : TauCeti.W1p0 volume Ω 2) :
    nemytskiiDual Ω f hf_cont hC hm hmN hf_growth hΩ_bdd v w =
      ∫ x in Ω, f (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x) *
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x :=
  gelfandDual_toLp_apply_aux v w (memLp_nemytskiiL2 hf_cont hC hm hmN hf_growth hΩ_bdd v)

/-- Continuity of `nemytskiiDual : H_0^1(Ω) → H^{-1}(Ω)`. -/
theorem continuous_nemytskiiDual [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f : ℝ → ℝ)
    {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    Continuous (nemytskiiDual Ω f hf_cont hC hm hmN hf_growth hΩ_bdd) :=
  (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual.continuous.comp
    (continuous_nemytskiiL2 Ω f hf_cont hC hm hmN hf_growth hΩ_bdd)

/-- The Nemytskii potential functional `F(v) = ∫_Ω ∫_0^{v(x)} f(s) ds dx` on `H_0^1(Ω)`. -/
def nemytskiiPotential (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f : ℝ → ℝ)
    (v : TauCeti.W1p0 volume Ω 2) : ℝ :=
  ∫ x in Ω, ∫ s in (0 : ℝ)..TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x, f s

/-- Definitional unfolding of `nemytskiiPotential`. -/
theorem nemytskiiPotential_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f : ℝ → ℝ)
    (v : TauCeti.W1p0 volume Ω 2) :
    nemytskiiPotential Ω f v =
      ∫ x in Ω, ∫ s in (0 : ℝ)..TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x, f s :=
  rfl

/-- Evaluation formula for `nemytskiiPotential`. -/
@[simp, grind =]
theorem nemytskiiPotential_apply (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f : ℝ → ℝ)
    (v : TauCeti.W1p0 volume Ω 2) :
    nemytskiiPotential Ω f v =
      ∫ x in Ω, ∫ s in (0 : ℝ)..TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x, f s :=
  rfl

/-- The Nemytskii potential vanishes at `0 ∈ H_0^1(Ω)`. -/
theorem nemytskiiPotential_zero (Ω : Opens (EuclideanSpace ℝ (Fin N))) (f : ℝ → ℝ) :
    nemytskiiPotential Ω f 0 = 0 :=
  potential_zero_aux Ω f

/-- Integrability of the pointwise primitive `x ↦ ∫_0^{v(x)} f(s) ds` on a bounded open set
`Ω ⊆ ℝ^N` (`N ≥ 1`) under subcritical growth. -/
theorem integrableOn_primitive_value [NeZero N] {Ω : Opens (EuclideanSpace ℝ (Fin N))} {f : ℝ → ℝ}
    {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (v : TauCeti.W1p0 volume Ω 2) :
    IntegrableOn (fun x ↦ ∫ s in (0 : ℝ)..TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x, f s)
      Ω volume :=
  integrable_primitive_value_aux (by rw [finrank_euclideanSpace, Fintype.card_fin])
    hf_cont hC hm hmN hf_growth hΩ_bdd v

/-- Fréchet differentiability of `nemytskiiPotential Ω f` on `H_0^1(Ω)` with derivative
`nemytskiiDual ... u` at every `u ∈ H_0^1(Ω)`. -/
theorem hasFDerivAt_nemytskiiPotential [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f : ℝ → ℝ) {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.W1p0 volume Ω 2) :
    HasFDerivAt (nemytskiiPotential Ω f)
      (nemytskiiDual Ω f hf_cont hC hm hmN hf_growth hΩ_bdd u) u :=
  hasFDerivAt_potential_aux (by rw [finrank_euclideanSpace, Fintype.card_fin])
    hf_cont hC hm hmN hf_growth hΩ_bdd
    (memLp_nemytskiiL2 hf_cont hC hm hmN hf_growth hΩ_bdd) u

/-- Fréchet derivative identity `fderiv ℝ (nemytskiiPotential Ω f) u = nemytskiiDual ... u`. -/
theorem fderiv_nemytskiiPotential [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f : ℝ → ℝ) {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.W1p0 volume Ω 2) :
    fderiv ℝ (nemytskiiPotential Ω f) u =
      nemytskiiDual Ω f hf_cont hC hm hmN hf_growth hΩ_bdd u :=
  (hasFDerivAt_nemytskiiPotential Ω f hf_cont hC hm hmN hf_growth hΩ_bdd u).fderiv

/-- Directional evaluation `F'(u)(w) = ∫_Ω f(u(x)) w(x) dx` on `H_0^1(Ω)`. -/
theorem fderiv_nemytskiiPotential_apply [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f : ℝ → ℝ) {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (u w : TauCeti.W1p0 volume Ω 2) :
    fderiv ℝ (nemytskiiPotential Ω f) u w =
      ∫ x in Ω, f (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) *
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x := by
  have hfderiv := (hasFDerivAt_nemytskiiPotential Ω f hf_cont hC hm hmN hf_growth hΩ_bdd u).fderiv
  exact (DFunLike.congr_fun hfderiv w).trans
    (nemytskiiDual_apply Ω f hf_cont hC hm hmN hf_growth hΩ_bdd u w)

/-- `C^1` smoothness of `nemytskiiPotential Ω f` on `H_0^1(Ω)`. -/
theorem contDiff_nemytskiiPotential [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f : ℝ → ℝ) {C m : ℝ} (hf_cont : Continuous f) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ContDiff ℝ 1 (nemytskiiPotential Ω f) :=
  contDiff_potential_aux (by rw [finrank_euclideanSpace, Fintype.card_fin])
    hf_cont hC hm hmN hf_growth hΩ_bdd
    (memLp_nemytskiiL2 hf_cont hC hm hmN hf_growth hΩ_bdd)

/-- Convexity of `nemytskiiPotential Ω f` on `H_0^1(Ω)` when `f` is monotone nondecreasing. -/
theorem convexOn_nemytskiiPotential [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f : ℝ → ℝ) {C m : ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (hC : 0 ≤ C) (hm : 0 ≤ m) (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ConvexOn ℝ univ (nemytskiiPotential Ω f) :=
  convexOn_potential_aux (by rw [finrank_euclideanSpace, Fintype.card_fin])
    hf_cont hf_mono hC hm hmN hf_growth hΩ_bdd

/-- `nemytskiiDual` and `nemytskiiPotential` form a continuous operator deriving from a `C^1`
convex potential on `H_0^1(Ω)`. -/
theorem isConvexPotential_nemytskii [NeZero N] (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (f : ℝ → ℝ) {C m : ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (hC : 0 ≤ C) (hm : 0 ≤ m) (hmN : 3 ≤ N → m ≤ (N : ℝ) / ((N : ℝ) - 2))
    (hf_growth : ∀ s : ℝ, |f s| ≤ C * (1 + |s|) ^ m)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    IsConvexPotential
      (nemytskiiDual Ω f hf_cont hC hm hmN hf_growth hΩ_bdd)
      (nemytskiiPotential Ω f) :=
  isConvexPotential_aux (by rw [finrank_euclideanSpace, Fintype.card_fin])
    hf_cont hf_mono hC hm hmN hf_growth hΩ_bdd
    (memLp_nemytskiiL2 hf_cont hC hm hmN hf_growth hΩ_bdd)

/-- When `f : ℝ → ℝ` is continuous and odd, `nemytskiiPotential Ω f` is even on `H_0^1(Ω)`. -/
theorem nemytskiiPotential_neg_of_odd (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_odd : ∀ s : ℝ, f (-s) = -f s)
    (v : TauCeti.W1p0 volume Ω 2) :
    nemytskiiPotential Ω f (-v) = nemytskiiPotential Ω f v :=
  potential_neg_of_odd_aux Ω hf_cont hf_odd v

/-- When `f : ℝ → ℝ` is continuous and odd, the total wave potential
`Φ(v) = (1 / 2) ∫_Ω |∇v|^2 dx + F(v)` is an even functional on `H_0^1(Ω)`. -/
theorem potential_dirichletLaplacianOp_nemytskii_even (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_odd : ∀ s : ℝ, f (-s) = -f s)
    (v : TauCeti.W1p0 volume Ω 2) :
    potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f) (-v) =
      potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f) v :=
  total_potential_even_aux Ω hf_cont hf_odd v

/-- Whenever `f(0) = 0` and `f` is monotone nondecreasing, `0 ∈ H_0^1(Ω)` is a global minimizer
of the wave potential `Φ = potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f)`. -/
theorem zero_mem_argMinSet_potential_nemytskii_of_map_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hf0 : f 0 = 0) :
    (0 : TauCeti.W1p0 volume Ω 2) ∈
      argMinSet (potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f)) :=
  zero_mem_argMinSet_aux hf_mono hf0

/-- On a bounded open set `Ω ⊆ ℝ^N` (`N ≥ 1`), when `f` is monotone nondecreasing and satisfies
`f(0) = 0`, the equilibrium set `\arg\min Φ` is `{0}`. -/
theorem argMinSet_potential_nemytskii_eq_singleton_zero [NeZero N]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hf0 : f 0 = 0)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    argMinSet (potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f)) = {0} :=
  argMinSet_eq_singleton_zero_aux (by rw [finrank_euclideanSpace, Fintype.card_fin])
    hf_mono hf0 hΩ_bdd

end NemytskiiL2

/-! ### 4. Concrete Instantiations on the Unit Ball in 1D and 3D -/

section ConcreteExamples

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma continuous_cubic : Continuous (fun s : ℝ ↦ s ^ 3) :=
  continuous_pow 3

private lemma monotone_cubic : Monotone (fun s : ℝ ↦ s ^ 3) :=
  (Odd.strictMono_pow (by decide : Odd 3)).monotone

private lemma abs_cubic_le_rpow (s : ℝ) : |s ^ 3| ≤ 1 * (1 + |s|) ^ (3 : ℝ) := by
  rw [one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg s) (by linarith [abs_nonneg s]) 3

/-- Complete concrete instantiation of the damped wave hypotheses on the 1D unit ball
`Ω = B(0, 1) ⊆ ℝ^1` with defocusing cubic nonlinearity `f(s) = s^3`: `-Δ` is semi-coercive,
`H_0^1(Ω) ↪ L^2(Ω)` satisfies `θ = 1 / 2` Hölder and Young-weighted interpolation, `f(v) = v^3`
derives from the even `C^1` convex potential `F(v) = ∫_Ω ∫_0^{v(x)} s^3 ds dx`, `\arg\min Φ = {0}`
is nonempty, and `H_0^1(Ω)` contains nonzero states of strictly positive potential energy. -/
theorem cubicWaveUnitBall1D_instantiation :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
    let f : ℝ → ℝ := fun s ↦ s ^ 3
    ∃ (hf_cont : Continuous f) (hC : (0 : ℝ) ≤ 1) (hm : (0 : ℝ) ≤ 3)
      (hmN : 3 ≤ 1 → (3 : ℝ) ≤ ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) - 2))
      (hf_growth : ∀ s : ℝ, |f s| ≤ 1 * (1 + |s|) ^ (3 : ℝ))
      (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1)))),
      IsSemiCoercive (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))
        (dirichletLaplacianOp Ω) ∧
      HasHolderInterpolation (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) ∧
      HasInterpolationP (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) ∧
      IsConvexPotential (nemytskiiDual Ω f hf_cont hC hm hmN hf_growth hΩ_bdd)
        (nemytskiiPotential Ω f) ∧
      (∀ v : TauCeti.W1p0 volume Ω 2,
        potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f) (-v) =
          potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f) v) ∧
      (0 : TauCeti.W1p0 volume Ω 2) ∈
        argMinSet (potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f)) ∧
      (argMinSet (potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f))).Nonempty ∧
      ∃ u : TauCeti.W1p0 volume Ω 2, u ≠ 0 ∧
        0 < potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f) u := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
  let f : ℝ → ℝ := fun s ↦ s ^ 3
  have hmN : 3 ≤ 1 → (3 : ℝ) ≤ ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) - 2) := fun h ↦ absurd h (by omega)
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := isBounded_ball
  have h0_mem : (0 : TauCeti.W1p0 volume Ω 2) ∈
      argMinSet (potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f)) :=
    zero_mem_argMinSet_potential_nemytskii_of_map_zero monotone_cubic (by norm_num)
  have hex_pos : ∃ u : TauCeti.W1p0 volume Ω 2, u ≠ 0 ∧
      0 < potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f) u :=
    exists_ne_zero_pos_potential_aux (by rw [finrank_euclideanSpace, Fintype.card_fin])
      ⟨0, mem_ball_self zero_lt_one⟩ monotone_cubic (by norm_num) hΩ_bdd
  exact ⟨continuous_cubic, zero_le_one, by norm_num, hmN, abs_cubic_le_rpow, hΩ_bdd,
    isSemiCoercive_dirichletLaplacianOp Ω, hasHolderInterpolation_w1p0_half Ω,
    hasInterpolationP_w1p0 Ω,
    isConvexPotential_nemytskii Ω f continuous_cubic monotone_cubic zero_le_one (by norm_num)
      hmN abs_cubic_le_rpow hΩ_bdd,
    potential_dirichletLaplacianOp_nemytskii_even Ω continuous_cubic (fun _ ↦ by ring),
    h0_mem, ⟨0, h0_mem⟩, hex_pos⟩

/-- Complete concrete instantiation in the `N = 3` critical Sobolev regime on the 3D unit ball
`Ω = B(0, 1) ⊆ ℝ^3` with cubic nonlinearity `f(s) = s^3` at the exact critical exponent
`m = 3 = N / (N - 2)`. -/
theorem cubicWaveUnitBall3D_instantiation :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
    let f : ℝ → ℝ := fun s ↦ s ^ 3
    ∃ (hf_cont : Continuous f) (hC : (0 : ℝ) ≤ 1) (hm : (0 : ℝ) ≤ 3)
      (hmN : 3 ≤ 3 → (3 : ℝ) ≤ ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2))
      (hf_growth : ∀ s : ℝ, |f s| ≤ 1 * (1 + |s|) ^ (3 : ℝ))
      (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3)))),
      IsSemiCoercive (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))
        (dirichletLaplacianOp Ω) ∧
      HasHolderInterpolation (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) ∧
      HasInterpolationP (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) ∧
      IsConvexPotential (nemytskiiDual Ω f hf_cont hC hm hmN hf_growth hΩ_bdd)
        (nemytskiiPotential Ω f) ∧
      (∀ v : TauCeti.W1p0 volume Ω 2,
        potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f) (-v) =
          potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f) v) ∧
      argMinSet (potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f)) = {0} ∧
      ∃ u : TauCeti.W1p0 volume Ω 2, u ≠ 0 ∧
        0 < potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f) u := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
  let f : ℝ → ℝ := fun s ↦ s ^ 3
  have hmN : 3 ≤ 3 → (3 : ℝ) ≤ ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2) := fun _ ↦ by norm_num
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))) := isBounded_ball
  have h_eq_zero : argMinSet (potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f)) = {0} :=
    argMinSet_potential_nemytskii_eq_singleton_zero monotone_cubic (by norm_num) hΩ_bdd
  have hex_pos : ∃ u : TauCeti.W1p0 volume Ω 2, u ≠ 0 ∧
      0 < potential (dirichletLaplacianOp Ω) (nemytskiiPotential Ω f) u :=
    exists_ne_zero_pos_potential_aux (by rw [finrank_euclideanSpace, Fintype.card_fin])
      ⟨0, mem_ball_self zero_lt_one⟩ monotone_cubic (by norm_num) hΩ_bdd
  exact ⟨continuous_cubic, zero_le_one, by norm_num, hmN, abs_cubic_le_rpow, hΩ_bdd,
    isSemiCoercive_dirichletLaplacianOp Ω, hasHolderInterpolation_w1p0_half Ω,
    hasInterpolationP_w1p0 Ω,
    isConvexPotential_nemytskii Ω f continuous_cubic monotone_cubic zero_le_one (by norm_num)
      hmN abs_cubic_le_rpow hΩ_bdd,
    potential_dirichletLaplacianOp_nemytskii_even Ω continuous_cubic (fun _ ↦ by ring),
    h_eq_zero, hex_pos⟩

end ConcreteExamples

end Papers.arxiv_1608_08760

end
