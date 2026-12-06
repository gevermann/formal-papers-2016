module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huyuan Chen, Feng Zhou, "Isolated
   singularities of positive solutions for Choquard equations in sublinear case",
   arXiv:1610.09062, https://arxiv.org/abs/1610.09062. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Core Definitions, Parameter Regimes, and Exponent Iteration for Sublinear Choquard Equations

This module provides the shared definitions, PDE solution predicates, parameter-regime predicates,
and exponent-iteration lemmas for the formalization of Huyuan Chen and Feng Zhou, *"Isolated
singularities of positive solutions for Choquard equations in sublinear case"*, `arXiv:1610.09062`,
in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `newtonianConst`, `newtonianConst_def`, `newtonianConst_pos`,
  `newtonianKernel_eq_newtonianConst_mul`, `newtonianConst_three`: normalized fundamental-solution
  constant for `-Δ` on `ℝ^N` matching `TauCeti.newtonianKernel`.
* `IsRieszIntegrableAt`, `rieszPotentialReal`, and compatibility lemmas bridging to `lintegral` and
  `TauCeti.rieszPotential` (excluding infinite-integral defaults).
* `tendsto_cocompact_iff_norm_atTop`, `tendsto_cocompact_iff_forall_norm_le`: equivalence between
  cocompact limits and `‖x‖ → ∞` in finite-dimensional Euclidean space.
* `IsClassicalPuncturedChoquardSol`, `IsClassicalWholeSpaceChoquardSol`,
  `IsDistributionalDiracChoquardSol`, `IsClassicalPuncturedChoquardSupersol`: classical,
  distributional-Dirac, and supersolution predicates for the sublinear Choquard equation, together
  with Green-identity compatibility
  (`IsClassicalWholeSpaceChoquardSol.isDistributionalDiracChoquardSol`) and zero-solution
  benchmarks.
* `IsSublinearNonexistRegime`, `IsSingularClassifRegime`, `IsSupercriticalDiracRegime`,
  `IsSubcriticalDiracRegime`, `IsStrictSubcriticalExistRegime`, `IsInconsistentDecayRegime`:
  parameter regimes and their algebraic implications, including `not_regime19_of_lt_critical` and
  the `α ≤ 2` simplifications.
* `tauZero`, `tauSeq`, `strictMono_tauSeq`, `exists_tauSeq_ge_neg_div`,
  `exists_pos_tauSeq_crossing_of_tauZero_lt`, `tauSeq_crossing_counterexample`: the decay-exponent
  sequence, monotonicity, threshold crossing, and counterexample showing `τ₀ < -α / p` is required
  for a positive-index crossing.

## Source correspondence

All references are to `sublinear_1_20161029_2_.tex`:

* Eq. (1.1): `IsClassicalPuncturedChoquardSol`.
* Eq. (1.5): `IsDistributionalDiracChoquardSol`.
* Eq. (1.9): `IsClassicalWholeSpaceChoquardSol`.
* Eq. (3.6): `IsClassicalPuncturedChoquardSupersol`.
* Eq. (1.10): `newtonianConst` (`c_N`).
* Eq. (1.3): `IsSublinearNonexistRegime`.
* Eq. (1.4): `IsSingularClassifRegime`.
* Eq. (1.7): `IsSupercriticalDiracRegime`.
* Eq. (1.8): `IsSubcriticalDiracRegime`.
* Eq. (1.11): `IsStrictSubcriticalExistRegime`.
* Eq. (1.13): `IsInconsistentDecayRegime`.
* Lines 396–397 (`α ∈ (0, 2]`): `isSublinearNonexistRegime_iff_of_le_two`,
  `isSingularClassifRegime_iff_of_le_two`.
* Eqs. (2.1), (2.2), (2.5): `tauZero`, `tauSeq`, `tauSeq_succ_sub_tauSeq`.
* Lemma 2.1, Eq. (2.3): `strictMono_tauSeq`, `exists_tauSeq_ge_neg_div`,
  `exists_pos_tauSeq_crossing_of_tauZero_lt`.

## Formalization notes

* **Threshold crossing in Lemma 2.1 (Eq. (2.3))**: The lemma states that under Eq. (1.3) there
  exists `j₀ ∈ ℕ` with `τ_{j₀ - 1} < -α / p ≤ τ_{j₀}` (and uses `j₀ > 0` in the proof). This
  holds only when `τ₀ < -α / p`: if `-α / p ≤ τ₀`, then by monotonicity every `τ_j ≥ τ₀ ≥ -α / p`
  (`tauSeq_crossing_counterexample` for `N = 3`, `α = 2`, `p = 1 / 10`, `q = 1 / 2`, where
  `τ₀ = -2 ≥ -20 = -α / p`). Unconditionally under Eq. (1.3), there exists `j : ℕ` with
  `-α / p ≤ τ_j` (`exists_tauSeq_ge_neg_div`), which suffices for the nonexistence argument.
* **Empty decay regime Eq. (1.13) in Theorem 1.3**: Under the hypotheses `N ≥ 3`, `α > 0`, and
  `p < N / (N - 2)`, the lower bound `1 + α / (N - 2) ≤ p + q` implies
  `1 < (1 - α / N) * p + q` (`one_lt_one_sub_div_mul_add_of_add_le`), so condition Eq. (1.13)
  (`(1 - α / N) * p + q ≤ 1` and `1 + α / (N - 2) ≤ p + q < (N + α) / (N - 2)`) is impossible
  (`not_regime19_of_lt_critical`).
-/

public section

namespace Papers.arxiv_1610_09062

open InnerProductSpace Laplacian MeasureTheory Metric Filter Set Topology
open scoped ContDiff Distributions ENNReal NNReal

section NewtonianAndRiesz

/-- The normalized fundamental-solution constant
`((N : ℝ) * ((N : ℝ) - 2) * volume.real (ball 0 1))⁻¹` for `-Δ` on `ℝ^N`, matching
`TauCeti.newtonianKernel`. -/
noncomputable def newtonianConst (N : ℕ) : ℝ :=
  ((N : ℝ) * ((N : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹

/-- Unfolding lemma for `newtonianConst`. -/
theorem newtonianConst_def (N : ℕ) :
    newtonianConst N =
      ((N : ℝ) * ((N : ℝ) - 2) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ := by
  rw [newtonianConst]

/-- In dimension `N ≥ 3`, `newtonianConst N` is strictly positive. -/
theorem newtonianConst_pos {N : ℕ} (hN : 3 ≤ N) : 0 < newtonianConst N := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    TauCeti.volume_real_unitBall_pos N
  rw [newtonianConst_def]
  exact inv_pos.mpr (mul_pos (mul_pos (by linarith) (by linarith)) hvol)

/-- `TauCeti.newtonianKernel N x` factors as `newtonianConst N * ‖x‖ ^ (2 - (N : ℝ))`. -/
theorem newtonianKernel_eq_newtonianConst_mul {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    TauCeti.newtonianKernel N x = newtonianConst N * ‖x‖ ^ (2 - (N : ℝ)) := by
  rw [TauCeti.newtonianKernel_def, newtonianConst_def]

/-- In dimension `3`, `newtonianConst 3` equals `(4 * Real.pi)⁻¹`. -/
theorem newtonianConst_three : newtonianConst 3 = (4 * Real.pi)⁻¹ := by
  have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [newtonianConst_def, hvol]
  norm_num [Real.pi_ne_zero]
  field_simp [Real.pi_ne_zero]

/-- Pointwise Riesz-potential integrability of order `α` for `g : ℝ^N → ℝ` at `x`:
the integrand `y ↦ ‖x - y‖ ^ (α - N) * g y` is Lebesgue integrable with respect to `volume`. -/
def IsRieszIntegrableAt {N : ℕ} (α : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (α - (N : ℝ)) * g y) volume

/-- Unfolding equivalence for `IsRieszIntegrableAt`. -/
theorem isRieszIntegrableAt_iff {N : ℕ} (α : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsRieszIntegrableAt α g x ↔
      Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (α - (N : ℝ)) * g y) volume :=
  Iff.rfl

/-- Real-valued Riesz potential of order `α` of `g : ℝ^N → ℝ` evaluated at `x`:
`∫ y, ‖x - y‖ ^ (α - N) * g y`. Callers pair this with `IsRieszIntegrableAt α g x` to exclude
divergent integrals. -/
noncomputable def rieszPotentialReal {N : ℕ} (α : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin N), ‖x - y‖ ^ (α - (N : ℝ)) * g y

/-- Unfolding lemma for `rieszPotentialReal`. -/
theorem rieszPotentialReal_def {N : ℕ} (α : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialReal α g x =
      ∫ y : EuclideanSpace ℝ (Fin N), ‖x - y‖ ^ (α - (N : ℝ)) * g y := by
  rw [rieszPotentialReal]

/-- The zero function is Riesz integrable at every point. -/
@[simp]
theorem isRieszIntegrableAt_zero {N : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    IsRieszIntegrableAt α (0 : EuclideanSpace ℝ (Fin N) → ℝ) x := by
  simp [isRieszIntegrableAt_iff]

/-- The real-valued Riesz potential of the zero function is zero. -/
@[simp]
theorem rieszPotentialReal_zero {N : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialReal α (0 : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
  simp [rieszPotentialReal_def]

/-- Riesz integrability is invariant under a.e. equality. -/
theorem isRieszIntegrableAt_congr_ae {N : ℕ} {α : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (h : g₁ =ᵐ[volume] g₂) (hg₁ : IsRieszIntegrableAt α g₁ x) :
    IsRieszIntegrableAt α g₂ x :=
  hg₁.congr (h.mono fun _ hy ↦ by simp [hy])

/-- The real-valued Riesz potential is invariant under a.e. equality. -/
theorem rieszPotentialReal_congr_ae {N : ℕ} {α : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (h : g₁ =ᵐ[volume] g₂) :
    rieszPotentialReal α g₁ x = rieszPotentialReal α g₂ x :=
  integral_congr_ae (h.mono fun _ hy ↦ by simp [hy])

/-- Nonnegativity of `rieszPotentialReal` for an a.e. nonnegative function. -/
theorem rieszPotentialReal_nonneg_of_ae {N : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg : ∀ᵐ y ∂volume, 0 ≤ g y) :
    0 ≤ rieszPotentialReal α g x :=
  integral_nonneg_of_ae (hg.mono fun _ hy ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy)

/-- Nonnegativity of `rieszPotentialReal` for an everywhere nonnegative function. -/
theorem rieszPotentialReal_nonneg {N : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg : ∀ y, 0 ≤ g y) :
    0 ≤ rieszPotentialReal α g x :=
  rieszPotentialReal_nonneg_of_ae (ae_of_all _ hg)

/-- Pointwise domination by a Riesz-integrable function preserves `IsRieszIntegrableAt` for any
a.e. strongly measurable nonnegative function. -/
theorem isRieszIntegrableAt_of_nonneg_le_ae {N : ℕ} {α : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg₁_meas : AEStronglyMeasurable g₁ volume) (hg₁_nn : ∀ᵐ y ∂volume, 0 ≤ g₁ y)
    (hle : ∀ᵐ y ∂volume, g₁ y ≤ g₂ y) (hg₂ : IsRieszIntegrableAt α g₂ x) :
    IsRieszIntegrableAt α g₁ x := by
  have hk_meas : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (α - (N : ℝ))) := by
    fun_prop
  refine hg₂.mono' (hk_meas.aestronglyMeasurable.mul hg₁_meas) ?_
  filter_upwards [hg₁_nn, hle] with y hy0 hy
  have hkn : 0 ≤ ‖x - y‖ ^ (α - (N : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_of_nonneg (mul_nonneg hkn hy0)]
  exact mul_le_mul_of_nonneg_left hy hkn

/-- Monotonicity of `rieszPotentialReal` given integrability of both functions. -/
theorem rieszPotentialReal_mono_of_integrable {N : ℕ} {α : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg₁ : IsRieszIntegrableAt α g₁ x) (hg₂ : IsRieszIntegrableAt α g₂ x)
    (hle : ∀ᵐ y ∂volume, g₁ y ≤ g₂ y) :
    rieszPotentialReal α g₁ x ≤ rieszPotentialReal α g₂ x :=
  integral_mono_ae hg₁ hg₂
    (hle.mono fun _ hy ↦ mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg (norm_nonneg _) _))

/-- Monotonicity of `rieszPotentialReal` under a.e. domination `0 ≤ g₁ ≤ g₂` when `g₁` is a.e.
strongly measurable and `g₂` is Riesz integrable at `x`. -/
theorem rieszPotentialReal_mono {N : ℕ} {α : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg₁_meas : AEStronglyMeasurable g₁ volume) (hg₁_nn : ∀ᵐ y ∂volume, 0 ≤ g₁ y)
    (hle : ∀ᵐ y ∂volume, g₁ y ≤ g₂ y) (hg₂ : IsRieszIntegrableAt α g₂ x) :
    rieszPotentialReal α g₁ x ≤ rieszPotentialReal α g₂ x :=
  rieszPotentialReal_mono_of_integrable
    (isRieszIntegrableAt_of_nonneg_le_ae hg₁_meas hg₁_nn hle hg₂) hg₂ hle

/-- Riesz integrability is preserved under scalar multiplication. -/
theorem isRieszIntegrableAt_const_mul {N : ℕ} {α : ℝ} (c : ℝ)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg : IsRieszIntegrableAt α g x) :
    IsRieszIntegrableAt α (fun y ↦ c * g y) x := by
  simpa only [IsRieszIntegrableAt, mul_left_comm] using hg.const_mul c

/-- Scaling a function by a constant scales `rieszPotentialReal` by the same constant. -/
theorem rieszPotentialReal_const_mul {N : ℕ} (α c : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    rieszPotentialReal α (fun y ↦ c * g y) x = c * rieszPotentialReal α g x := by
  simp_rw [rieszPotentialReal_def, mul_left_comm]
  exact integral_const_mul c _

/-- Riesz integrability is closed under pointwise addition. -/
theorem isRieszIntegrableAt_add {N : ℕ} {α : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg₁ : IsRieszIntegrableAt α g₁ x) (hg₂ : IsRieszIntegrableAt α g₂ x) :
    IsRieszIntegrableAt α (g₁ + g₂) x := by
  refine (hg₁.add hg₂).congr (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.add_apply, mul_add]

/-- Additivity of `rieszPotentialReal` for Riesz-integrable functions. -/
theorem rieszPotentialReal_add {N : ℕ} {α : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg₁ : IsRieszIntegrableAt α g₁ x) (hg₂ : IsRieszIntegrableAt α g₂ x) :
    rieszPotentialReal α (g₁ + g₂) x =
      rieszPotentialReal α g₁ x + rieszPotentialReal α g₂ x := by
  simp_rw [rieszPotentialReal_def, Pi.add_apply, mul_add]
  exact integral_add hg₁ hg₂

/-- Characterization of `IsRieszIntegrableAt α g x` as finiteness of the extended Lebesgue
integral `∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (α - N) * g y)` for a.e. strongly measurable,
a.e. nonnegative `g`. -/
theorem isRieszIntegrableAt_iff_lintegral_lt_top {N : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg_meas : AEStronglyMeasurable g volume) (hg_nn : ∀ᵐ y ∂volume, 0 ≤ g y) :
    IsRieszIntegrableAt α g x ↔
      (∫⁻ y : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (‖x - y‖ ^ (α - (N : ℝ)) * g y)) < ⊤ := by
  have hk_meas : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (α - (N : ℝ))) := by
    fun_prop
  have hf_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ (α - (N : ℝ)) * g y) volume :=
    hk_meas.aestronglyMeasurable.mul hg_meas
  have hcongr : (∫⁻ y : EuclideanSpace ℝ (Fin N), ‖‖x - y‖ ^ (α - (N : ℝ)) * g y‖ₑ) =
      ∫⁻ y : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (‖x - y‖ ^ (α - (N : ℝ)) * g y) := by
    refine lintegral_congr_ae (hg_nn.mono fun y hy ↦ ?_)
    have hnn : 0 ≤ ‖x - y‖ ^ (α - (N : ℝ)) * g y :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
  rw [isRieszIntegrableAt_iff, Integrable, HasFiniteIntegral, hcongr]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hf_meas, h⟩⟩

/-- When `g` is a.e. nonnegative and Riesz integrable at `x`,
`ENNReal.ofReal (rieszPotentialReal α g x)` equals
`∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (α - N) * g y)`. -/
theorem ofReal_rieszPotentialReal_eq_lintegral {N : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg_nn : ∀ᵐ y ∂volume, 0 ≤ g y) (hg_int : IsRieszIntegrableAt α g x) :
    ENNReal.ofReal (rieszPotentialReal α g x) =
      ∫⁻ y : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (‖x - y‖ ^ (α - (N : ℝ)) * g y) :=
  ofReal_integral_eq_lintegral_ofReal hg_int
    (hg_nn.mono fun _ hy ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hy)

/-- In positive dimension `0 < N`, the `ENNReal.ofReal` Riesz integral of an a.e. nonnegative
function agrees with `TauCeti.rieszPotential volume α g x`. -/
theorem lintegral_ofReal_riesz_eq_rieszPotential {N : ℕ} (hN : 0 < N) (α : ℝ)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_nn : ∀ᵐ y ∂volume, 0 ≤ g y)
    (x : EuclideanSpace ℝ (Fin N)) :
    (∫⁻ y : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (‖x - y‖ ^ (α - (N : ℝ)) * g y)) =
      TauCeti.rieszPotential volume α g x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hN)
  have hne : ∀ᵐ y : EuclideanSpace ℝ (Fin N) ∂volume, y ≠ x :=
    MeasureTheory.compl_mem_ae_iff.mpr (measure_singleton x)
  rw [TauCeti.rieszPotential_def]
  refine lintegral_congr_ae ?_
  filter_upwards [hg_nn, hne] with y hy0 hyx
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hnorm.le _), ← ENNReal.ofReal_rpow_of_pos hnorm,
    ofReal_norm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy0, finrank_euclideanSpace_fin]

/-- In positive dimension `0 < N`, `IsRieszIntegrableAt α g x` is equivalent to finiteness of
`TauCeti.rieszPotential volume α g x` for a.e. strongly measurable, a.e. nonnegative `g`. -/
theorem isRieszIntegrableAt_iff_rieszPotential_lt_top {N : ℕ} (hN : 0 < N) {α : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg_meas : AEStronglyMeasurable g volume) (hg_nn : ∀ᵐ y ∂volume, 0 ≤ g y) :
    IsRieszIntegrableAt α g x ↔ TauCeti.rieszPotential volume α g x < ⊤ := by
  rw [isRieszIntegrableAt_iff_lintegral_lt_top hg_meas hg_nn,
    lintegral_ofReal_riesz_eq_rieszPotential hN α hg_nn x]

/-- When `0 < N`, `g` is a.e. nonnegative, and `IsRieszIntegrableAt α g x`,
`ENNReal.ofReal (rieszPotentialReal α g x)` equals `TauCeti.rieszPotential volume α g x`. -/
theorem ofReal_rieszPotentialReal_eq_rieszPotential {N : ℕ} (hN : 0 < N) {α : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg_nn : ∀ᵐ y ∂volume, 0 ≤ g y) (hg_int : IsRieszIntegrableAt α g x) :
    ENNReal.ofReal (rieszPotentialReal α g x) = TauCeti.rieszPotential volume α g x := by
  rw [ofReal_rieszPotentialReal_eq_lintegral hg_nn hg_int,
    lintegral_ofReal_riesz_eq_rieszPotential hN α hg_nn x]

/-- When `0 < N`, `g` is a.e. nonnegative, and `IsRieszIntegrableAt α g x`,
`rieszPotentialReal α g x` equals `(TauCeti.rieszPotential volume α g x).toReal`. -/
theorem rieszPotentialReal_eq_toReal_rieszPotential {N : ℕ} (hN : 0 < N) {α : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg_nn : ∀ᵐ y ∂volume, 0 ≤ g y) (hg_int : IsRieszIntegrableAt α g x) :
    rieszPotentialReal α g x = (TauCeti.rieszPotential volume α g x).toReal := by
  rw [← ofReal_rieszPotentialReal_eq_rieszPotential hN hg_nn hg_int,
    ENNReal.toReal_ofReal (rieszPotentialReal_nonneg_of_ae hg_nn)]

end NewtonianAndRiesz

section SolutionPredicates

/-- Helper showing `(0 : ℝ^N → ℝ) ^ p` is the zero function for `p > 0`. -/
private lemma zero_rpow_fun {N : ℕ} {p : ℝ} (hp : 0 < p) :
    (fun y : EuclideanSpace ℝ (Fin N) ↦ (0 : EuclideanSpace ℝ (Fin N) → ℝ) y ^ p) = 0 := by
  ext
  simp [Real.zero_rpow hp.ne']

/-- Helper showing the Laplacian of the zero function vanishes pointwise. -/
private lemma laplacian_zero_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    Δ (0 : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
  change Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ)) x = 0
  rw [laplacian_const]
  rfl

/-- In `EuclideanSpace ℝ (Fin N)`, `cocompact` coincides with the pullback of `atTop` along
`‖·‖`. -/
theorem tendsto_cocompact_iff_norm_atTop {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ} :
    Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 L) ↔
      Tendsto u (comap (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖) atTop) (𝓝 L) := by
  have hfilt : comap (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖) atTop =
      cocompact (EuclideanSpace ℝ (Fin N)) := by
    have hdist : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖) = dist 0 := by
      funext x
      exact (dist_zero_left x).symm
    rw [hdist]
    exact comap_dist_left_atTop_eq_cocompact (0 : EuclideanSpace ℝ (Fin N))
  rw [hfilt]

/-- Epsilon-radius characterization of
`Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 L)`. -/
theorem tendsto_cocompact_iff_forall_norm_le {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ} :
    Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 L) ↔
      ∀ ε > 0, ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin N), R ≤ ‖x‖ → |u x - L| < ε := by
  rw [tendsto_cocompact_iff_norm_atTop, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp (h ε hε))
    refine ⟨max R₀ 1, by positivity, fun x hx ↦ ?_⟩
    exact hR₀ (‖x‖) (le_trans (le_max_left R₀ 1) hx) x rfl
  · intro h ε hε
    obtain ⟨R, _, hR⟩ := h ε hε
    refine Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨R, fun b hb x hx ↦ ?_⟩)
    rw [Real.dist_eq]
    exact hR x (hx ▸ hb)

/-- Classical solution predicate for the Choquard equation `-Δ u + u = I_α[u^p] u^q` on the
punctured Euclidean space `ℝ^N \ {0}` with `u(x) → 0` as `‖x‖ → ∞`. -/
def IsClassicalPuncturedChoquardSol {N : ℕ} (α p q : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
    (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → IsRieszIntegrableAt α (fun y ↦ u y ^ p) x) ∧
    (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      -Δ u x + u x = rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q) ∧
    Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0)

/-- Unfolding equivalence for `IsClassicalPuncturedChoquardSol`. -/
theorem isClassicalPuncturedChoquardSol_iff {N : ℕ} (α p q : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsClassicalPuncturedChoquardSol α p q u ↔
      ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
        (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → IsRieszIntegrableAt α (fun y ↦ u y ^ p) x) ∧
        (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
          -Δ u x + u x = rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q) ∧
        Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) :=
  Iff.rfl

/-- `C²` regularity away from the origin for a classical punctured Choquard solution. -/
theorem IsClassicalPuncturedChoquardSol.contDiffOn {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalPuncturedChoquardSol α p q u) :
    ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
  hu.1

/-- Pointwise Riesz integrability away from the origin for a classical punctured Choquard
solution. -/
theorem IsClassicalPuncturedChoquardSol.rieszIntegrable {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalPuncturedChoquardSol α p q u)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    IsRieszIntegrableAt α (fun y ↦ u y ^ p) x :=
  hu.2.1 x hx

/-- Pointwise PDE identity away from the origin for a classical punctured Choquard solution. -/
theorem IsClassicalPuncturedChoquardSol.eq {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalPuncturedChoquardSol α p q u)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    -Δ u x + u x = rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q :=
  hu.2.2.1 x hx

/-- Decay at infinity for a classical punctured Choquard solution. -/
theorem IsClassicalPuncturedChoquardSol.tendsto_zero {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalPuncturedChoquardSol α p q u) :
    Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) :=
  hu.2.2.2

/-- The zero function is a classical punctured Choquard solution whenever `p > 0` and `q > 0`. -/
theorem isClassicalPuncturedChoquardSol_zero {N : ℕ} {α p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    IsClassicalPuncturedChoquardSol (N := N) α p q 0 := by
  refine ⟨contDiffOn_const, fun x _ ↦ ?_, fun x _ ↦ ?_, tendsto_const_nhds⟩
  · rw [zero_rpow_fun hp]
    exact isRieszIntegrableAt_zero (N := N) α x
  · simp [laplacian_zero_apply, Real.zero_rpow hq.ne']

/-- Classical whole-space solution predicate for `-Δ u + u = I_α[u^p] u^q` on `ℝ^N` with
`u(x) → 0` as `‖x‖ → ∞`. -/
def IsClassicalWholeSpaceChoquardSol {N : ℕ} (α p q : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
    (∀ x : EuclideanSpace ℝ (Fin N), IsRieszIntegrableAt α (fun y ↦ u y ^ p) x) ∧
    (∀ x : EuclideanSpace ℝ (Fin N),
      -Δ u x + u x = rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q) ∧
    Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0)

/-- Unfolding equivalence for `IsClassicalWholeSpaceChoquardSol`. -/
theorem isClassicalWholeSpaceChoquardSol_iff {N : ℕ} (α p q : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsClassicalWholeSpaceChoquardSol α p q u ↔
      ContDiff ℝ 2 u ∧
        (∀ x : EuclideanSpace ℝ (Fin N), IsRieszIntegrableAt α (fun y ↦ u y ^ p) x) ∧
        (∀ x : EuclideanSpace ℝ (Fin N),
          -Δ u x + u x = rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q) ∧
        Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) :=
  Iff.rfl

/-- Global `C²` regularity of a whole-space classical Choquard solution. -/
theorem IsClassicalWholeSpaceChoquardSol.contDiff {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalWholeSpaceChoquardSol α p q u) :
    ContDiff ℝ 2 u :=
  hu.1

/-- Everywhere Riesz integrability of a whole-space classical Choquard solution. -/
theorem IsClassicalWholeSpaceChoquardSol.rieszIntegrable {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalWholeSpaceChoquardSol α p q u)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsRieszIntegrableAt α (fun y ↦ u y ^ p) x :=
  hu.2.1 x

/-- Global pointwise PDE identity for a whole-space classical Choquard solution. -/
theorem IsClassicalWholeSpaceChoquardSol.eq {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalWholeSpaceChoquardSol α p q u)
    (x : EuclideanSpace ℝ (Fin N)) :
    -Δ u x + u x = rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q :=
  hu.2.2.1 x

/-- Decay at infinity for a whole-space classical Choquard solution. -/
theorem IsClassicalWholeSpaceChoquardSol.tendsto_zero {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalWholeSpaceChoquardSol α p q u) :
    Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) :=
  hu.2.2.2

/-- Every classical whole-space Choquard solution restricts to a classical punctured solution. -/
theorem IsClassicalWholeSpaceChoquardSol.isClassicalPuncturedChoquardSol {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalWholeSpaceChoquardSol α p q u) :
    IsClassicalPuncturedChoquardSol α p q u :=
  ⟨hu.contDiff.contDiffOn, fun x _ ↦ hu.rieszIntegrable x, fun x _ ↦ hu.eq x, hu.tendsto_zero⟩

/-- The zero function is a classical whole-space Choquard solution whenever `p > 0` and `q > 0`. -/
theorem isClassicalWholeSpaceChoquardSol_zero {N : ℕ} {α p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    IsClassicalWholeSpaceChoquardSol (N := N) α p q 0 := by
  refine ⟨contDiff_const, fun x ↦ ?_, fun x ↦ ?_, tendsto_const_nhds⟩
  · rw [zero_rpow_fun hp]
    exact isRieszIntegrableAt_zero (N := N) α x
  · simp [laplacian_zero_apply, Real.zero_rpow hq.ne']

/-- Distributional solution predicate for `-Δ u + u = I_α[u^p] u^q + k δ₀` on `ℝ^N` with
`u(x) → 0` as `‖x‖ → ∞`, with explicit `L¹_loc` guards on both `u` and the nonlinearity. -/
def IsDistributionalDiracChoquardSol {N : ℕ} (α p q k : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  LocallyIntegrable u volume ∧
    (∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, IsRieszIntegrableAt α (fun y ↦ u y ^ p) x) ∧
    LocallyIntegrable (fun x ↦ rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q) volume ∧
    (∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      ∫ x, (u x * (-Δ ξ x) + u x * ξ x -
        rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q * ξ x) = k * ξ 0) ∧
    Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0)

/-- Unfolding equivalence for `IsDistributionalDiracChoquardSol`. -/
theorem isDistributionalDiracChoquardSol_iff {N : ℕ} (α p q k : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsDistributionalDiracChoquardSol α p q k u ↔
      LocallyIntegrable u volume ∧
        (∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, IsRieszIntegrableAt α (fun y ↦ u y ^ p) x) ∧
        LocallyIntegrable
          (fun x ↦ rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q) volume ∧
        (∀ ξ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
          ∫ x, (u x * (-Δ ξ x) + u x * ξ x -
            rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q * ξ x) = k * ξ 0) ∧
        Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) :=
  Iff.rfl

/-- Local integrability of a distributional Dirac Choquard solution. -/
theorem IsDistributionalDiracChoquardSol.locallyIntegrable {N : ℕ} {α p q k : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDistributionalDiracChoquardSol α p q k u) :
    LocallyIntegrable u volume :=
  hu.1

/-- Almost everywhere Riesz integrability of a distributional Dirac Choquard solution. -/
theorem IsDistributionalDiracChoquardSol.ae_rieszIntegrable {N : ℕ} {α p q k : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDistributionalDiracChoquardSol α p q k u) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, IsRieszIntegrableAt α (fun y ↦ u y ^ p) x :=
  hu.2.1

/-- Local integrability of the nonlocal nonlinearity of a distributional Dirac Choquard
solution. -/
theorem IsDistributionalDiracChoquardSol.locallyIntegrable_nonlinearity {N : ℕ} {α p q k : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDistributionalDiracChoquardSol α p q k u) :
    LocallyIntegrable (fun x ↦ rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q) volume :=
  hu.2.2.1

/-- Weak testing identity against `C^∞_c` functions for a distributional Dirac Choquard
solution. -/
theorem IsDistributionalDiracChoquardSol.integral_eq {N : ℕ} {α p q k : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDistributionalDiracChoquardSol α p q k u)
    {ξ : EuclideanSpace ℝ (Fin N) → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ) :
    ∫ x, (u x * (-Δ ξ x) + u x * ξ x -
      rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q * ξ x) = k * ξ 0 :=
  hu.2.2.2.1 ξ hξ hξc

/-- Decay at infinity for a distributional Dirac Choquard solution. -/
theorem IsDistributionalDiracChoquardSol.tendsto_zero {N : ℕ} {α p q k : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDistributionalDiracChoquardSol α p q k u) :
    Tendsto u (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) :=
  hu.2.2.2.2

/-- Every classical whole-space Choquard solution is a distributional solution with Dirac mass
`k = 0`, by Green's second identity. -/
theorem IsClassicalWholeSpaceChoquardSol.isDistributionalDiracChoquardSol {N : ℕ} {α p q : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsClassicalWholeSpaceChoquardSol α p q u) :
    IsDistributionalDiracChoquardSol α p q 0 u := by
  have hu_cont : Continuous u := hu.contDiff.continuous
  have hΔ_cont : Continuous (Δ u) := hu.contDiff.continuous_laplacian
  have hrhs_eq : (fun x ↦ rieszPotentialReal α (fun y ↦ u y ^ p) x * u x ^ q) =
      fun x ↦ -Δ u x + u x :=
    funext fun x ↦ (hu.eq x).symm
  have hrhs_cont : Continuous (fun x ↦ -Δ u x + u x) := hΔ_cont.neg.add hu_cont
  refine ⟨hu_cont.locallyIntegrable, ae_of_all _ hu.rieszIntegrable, ?_, ?_, hu.tendsto_zero⟩
  · rw [hrhs_eq]
    exact hrhs_cont.locallyIntegrable
  · intro ξ hξ hξc
    let φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
      ⟨ξ, hξ.of_le (by simp), hξc, Set.subset_univ _⟩
    have hgreen : ∫ x, Δ ξ x * u x = ∫ x, ξ x * Δ u x := by
      simpa only [φ, smul_eq_mul, TestFunction.coe_mk] using
        hu.contDiff.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    have hΔξ_cont : Continuous (Δ ξ) := (hξ.of_le (by simp)).continuous_laplacian
    have hint1 : Integrable (fun x ↦ u x * (-Δ ξ x)) volume :=
      (hu_cont.mul hΔξ_cont.neg).integrable_of_hasCompactSupport
        hξc.laplacian.neg.mul_left
    have hint2 : Integrable (fun x ↦ u x * ξ x) volume :=
      (hu_cont.mul hξ.continuous).integrable_of_hasCompactSupport hξc.mul_left
    have hint3 : Integrable (fun x ↦ (-Δ u x + u x) * ξ x) volume :=
      (hrhs_cont.mul hξ.continuous).integrable_of_hasCompactSupport hξc.mul_left
    simp_rw [← hu.eq]
    have hint12 : Integrable (fun x ↦ u x * (-Δ ξ x) + u x * ξ x) volume := by
      refine (hint1.add hint2).congr (ae_of_all _ fun _ ↦ ?_)
      simp only [Pi.add_apply]
    rw [integral_sub hint12 hint3, integral_add hint1 hint2]
    have h1 : ∫ x, u x * (-Δ ξ x) = -∫ x, Δ ξ x * u x := by
      simp_rw [mul_neg, mul_comm (u _) (Δ ξ _)]
      exact integral_neg _
    have h3 : ∫ x, (-Δ u x + u x) * ξ x = -(∫ x, ξ x * Δ u x) + ∫ x, u x * ξ x := by
      have ha : Integrable (fun x ↦ -(ξ x * Δ u x)) volume :=
        (hξ.continuous.mul hΔ_cont).neg.integrable_of_hasCompactSupport hξc.mul_right.neg
      have hb : Integrable (fun x ↦ u x * ξ x) volume := hint2
      have hcongr : ∫ x, (-Δ u x + u x) * ξ x = ∫ x, (-(ξ x * Δ u x) + u x * ξ x) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      rw [hcongr, integral_add ha hb, integral_neg]
    rw [h1, h3, hgreen]
    ring

/-- The zero function is a distributional Dirac Choquard solution with mass `k = 0` whenever
`p > 0` and `q > 0`. -/
theorem isDistributionalDiracChoquardSol_zero {N : ℕ} {α p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    IsDistributionalDiracChoquardSol (N := N) α p q 0 0 :=
  (isClassicalWholeSpaceChoquardSol_zero hp hq).isDistributionalDiracChoquardSol

/-- Classical supersolution predicate on `ℝ^N \ {0}` requiring nonnegativity, Riesz integrability,
and `-Δ w + w ≥ I_α[w^p] w^q` away from the origin. -/
def IsClassicalPuncturedChoquardSupersol {N : ℕ} (α p q : ℝ)
    (w : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 2 w ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
    (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ w x) ∧
    (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → IsRieszIntegrableAt α (fun y ↦ w y ^ p) x) ∧
    (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
      rieszPotentialReal α (fun y ↦ w y ^ p) x * w x ^ q ≤ -Δ w x + w x)

/-- Unfolding equivalence for `IsClassicalPuncturedChoquardSupersol`. -/
theorem isClassicalPuncturedChoquardSupersol_iff {N : ℕ} (α p q : ℝ)
    (w : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsClassicalPuncturedChoquardSupersol α p q w ↔
      ContDiffOn ℝ 2 w ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) ∧
        (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → 0 ≤ w x) ∧
        (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 → IsRieszIntegrableAt α (fun y ↦ w y ^ p) x) ∧
        (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
          rieszPotentialReal α (fun y ↦ w y ^ p) x * w x ^ q ≤ -Δ w x + w x) :=
  Iff.rfl

/-- `C²` regularity away from the origin for a classical punctured Choquard supersolution. -/
theorem IsClassicalPuncturedChoquardSupersol.contDiffOn {N : ℕ} {α p q : ℝ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : IsClassicalPuncturedChoquardSupersol α p q w) :
    ContDiffOn ℝ 2 w ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
  hw.1

/-- Nonnegativity away from the origin for a classical punctured Choquard supersolution. -/
theorem IsClassicalPuncturedChoquardSupersol.nonneg {N : ℕ} {α p q : ℝ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : IsClassicalPuncturedChoquardSupersol α p q w)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    0 ≤ w x :=
  hw.2.1 x hx

/-- Pointwise Riesz integrability away from the origin for a classical punctured Choquard
supersolution. -/
theorem IsClassicalPuncturedChoquardSupersol.rieszIntegrable {N : ℕ} {α p q : ℝ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : IsClassicalPuncturedChoquardSupersol α p q w)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    IsRieszIntegrableAt α (fun y ↦ w y ^ p) x :=
  hw.2.2.1 x hx

/-- Pointwise differential inequality away from the origin for a classical punctured Choquard
supersolution. -/
theorem IsClassicalPuncturedChoquardSupersol.ineq {N : ℕ} {α p q : ℝ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : IsClassicalPuncturedChoquardSupersol α p q w)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    rieszPotentialReal α (fun y ↦ w y ^ p) x * w x ^ q ≤ -Δ w x + w x :=
  hw.2.2.2 x hx

/-- The zero function is a classical punctured Choquard supersolution whenever `p > 0` and
`q > 0`. -/
theorem isClassicalPuncturedChoquardSupersol_zero {N : ℕ} {α p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    IsClassicalPuncturedChoquardSupersol (N := N) α p q 0 := by
  refine ⟨contDiffOn_const, fun _ _ ↦ le_rfl, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rw [zero_rpow_fun hp]
    exact isRieszIntegrableAt_zero (N := N) α x
  · simp [laplacian_zero_apply, Real.zero_rpow hq.ne']

end SolutionPredicates

section ParameterRegimes

/-- The sublinear nonexistence parameter regime:
`(1 - α / N) * p + q < 1` and `p + q < 1 + α / (N - 2)`. -/
def IsSublinearNonexistRegime (N : ℕ) (α p q : ℝ) : Prop :=
  (1 - α / (N : ℝ)) * p + q < 1 ∧ p + q < 1 + α / ((N : ℝ) - 2)

/-- Unfolding equivalence for `IsSublinearNonexistRegime`. -/
theorem isSublinearNonexistRegime_iff (N : ℕ) (α p q : ℝ) :
    IsSublinearNonexistRegime N α p q ↔
      (1 - α / (N : ℝ)) * p + q < 1 ∧ p + q < 1 + α / ((N : ℝ) - 2) :=
  Iff.rfl

/-- The complementary singular-classification parameter regime:
`1 ≤ (1 - α / N) * p + q` or `1 + α / (N - 2) ≤ p + q`. -/
def IsSingularClassifRegime (N : ℕ) (α p q : ℝ) : Prop :=
  1 ≤ (1 - α / (N : ℝ)) * p + q ∨ 1 + α / ((N : ℝ) - 2) ≤ p + q

/-- Unfolding equivalence for `IsSingularClassifRegime`. -/
theorem isSingularClassifRegime_iff (N : ℕ) (α p q : ℝ) :
    IsSingularClassifRegime N α p q ↔
      1 ≤ (1 - α / (N : ℝ)) * p + q ∨ 1 + α / ((N : ℝ) - 2) ≤ p + q :=
  Iff.rfl

/-- The supercritical parameter regime where Dirac singularities are absent:
`(N + α) / (N - 2) ≤ p + q` or `N / (N - 2) ≤ p`. -/
def IsSupercriticalDiracRegime (N : ℕ) (α p q : ℝ) : Prop :=
  ((N : ℝ) + α) / ((N : ℝ) - 2) ≤ p + q ∨ (N : ℝ) / ((N : ℝ) - 2) ≤ p

/-- Unfolding equivalence for `IsSupercriticalDiracRegime`. -/
theorem isSupercriticalDiracRegime_iff (N : ℕ) (α p q : ℝ) :
    IsSupercriticalDiracRegime N α p q ↔
      ((N : ℝ) + α) / ((N : ℝ) - 2) ≤ p + q ∨ (N : ℝ) / ((N : ℝ) - 2) ≤ p :=
  Iff.rfl

/-- The subcritical parameter regime for Dirac singularities:
`p + q < (N + α) / (N - 2)` and `p < N / (N - 2)`. -/
def IsSubcriticalDiracRegime (N : ℕ) (α p q : ℝ) : Prop :=
  p + q < ((N : ℝ) + α) / ((N : ℝ) - 2) ∧ p < (N : ℝ) / ((N : ℝ) - 2)

/-- Unfolding equivalence for `IsSubcriticalDiracRegime`. -/
theorem isSubcriticalDiracRegime_iff (N : ℕ) (α p q : ℝ) :
    IsSubcriticalDiracRegime N α p q ↔
      p + q < ((N : ℝ) + α) / ((N : ℝ) - 2) ∧ p < (N : ℝ) / ((N : ℝ) - 2) :=
  Iff.rfl

/-- The strict subcritical existence regime:
`1 < (1 - α / N) * p + q` and `p + q < (N + α) / (N - 2)`. -/
def IsStrictSubcriticalExistRegime (N : ℕ) (α p q : ℝ) : Prop :=
  1 < (1 - α / (N : ℝ)) * p + q ∧ p + q < ((N : ℝ) + α) / ((N : ℝ) - 2)

/-- Unfolding equivalence for `IsStrictSubcriticalExistRegime`. -/
theorem isStrictSubcriticalExistRegime_iff (N : ℕ) (α p q : ℝ) :
    IsStrictSubcriticalExistRegime N α p q ↔
      1 < (1 - α / (N : ℝ)) * p + q ∧ p + q < ((N : ℝ) + α) / ((N : ℝ) - 2) :=
  Iff.rfl

/-- The second decay-branch parameter regime:
`(1 - α / N) * p + q ≤ 1`, `1 + α / (N - 2) ≤ p + q`, and `p + q < (N + α) / (N - 2)`. -/
def IsInconsistentDecayRegime (N : ℕ) (α p q : ℝ) : Prop :=
  (1 - α / (N : ℝ)) * p + q ≤ 1 ∧ 1 + α / ((N : ℝ) - 2) ≤ p + q ∧
    p + q < ((N : ℝ) + α) / ((N : ℝ) - 2)

/-- Unfolding equivalence for `IsInconsistentDecayRegime`. -/
theorem isInconsistentDecayRegime_iff (N : ℕ) (α p q : ℝ) :
    IsInconsistentDecayRegime N α p q ↔
      (1 - α / (N : ℝ)) * p + q ≤ 1 ∧ 1 + α / ((N : ℝ) - 2) ≤ p + q ∧
        p + q < ((N : ℝ) + α) / ((N : ℝ) - 2) :=
  Iff.rfl

/-- `IsSingularClassifRegime` is the exact negation of `IsSublinearNonexistRegime`. -/
theorem not_isSublinearNonexistRegime_iff (N : ℕ) (α p q : ℝ) :
    ¬ IsSublinearNonexistRegime N α p q ↔ IsSingularClassifRegime N α p q := by
  rw [isSublinearNonexistRegime_iff, isSingularClassifRegime_iff, not_and_or, not_lt, not_lt]

/-- `IsSubcriticalDiracRegime` is the exact negation of `IsSupercriticalDiracRegime`. -/
theorem not_isSupercriticalDiracRegime_iff (N : ℕ) (α p q : ℝ) :
    ¬ IsSupercriticalDiracRegime N α p q ↔ IsSubcriticalDiracRegime N α p q := by
  rw [isSupercriticalDiracRegime_iff, isSubcriticalDiracRegime_iff, not_or, not_le, not_le]

/-- Under `3 ≤ N`, `0 < α`, and `p < N / (N - 2)`, the inequality `1 + α / (N - 2) ≤ p + q`
forces the strict lower bound `1 < (1 - α / N) * p + q`. -/
theorem one_lt_one_sub_div_mul_add_of_add_le {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα : 0 < α) (hp : p < (N : ℝ) / ((N : ℝ) - 2))
    (hpq : 1 + α / ((N : ℝ) - 2) ≤ p + q) :
    1 < (1 - α / (N : ℝ)) * p + q := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hmul : α / (N : ℝ) * p < α / ((N : ℝ) - 2) := by
    calc α / (N : ℝ) * p
        < α / (N : ℝ) * ((N : ℝ) / ((N : ℝ) - 2)) :=
          mul_lt_mul_of_pos_left hp (div_pos hα hN0)
      _ = α / ((N : ℝ) - 2) := by field_simp [hN0.ne', hN2.ne']
  linarith

/-- When `3 ≤ N`, `0 < α`, and `p < N / (N - 2)`, the singular classification regime reduces to
`1 ≤ (1 - α / N) * p + q`. -/
theorem isSingularClassifRegime_iff_of_lt_critical {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα : 0 < α) (hp : p < (N : ℝ) / ((N : ℝ) - 2)) :
    IsSingularClassifRegime N α p q ↔ 1 ≤ (1 - α / (N : ℝ)) * p + q := by
  rw [isSingularClassifRegime_iff]
  refine ⟨fun h ↦ ?_, Or.inl⟩
  rcases h with h1 | h2
  · exact h1
  · exact (one_lt_one_sub_div_mul_add_of_add_le hN hα hp h2).le

/-- Under `3 ≤ N`, `0 < α`, and `p < N / (N - 2)`, the regime `IsInconsistentDecayRegime` is
impossible. -/
theorem not_regime19_of_lt_critical {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα : 0 < α) (hp : p < (N : ℝ) / ((N : ℝ) - 2)) :
    ¬ IsInconsistentDecayRegime N α p q := by
  intro ⟨h1, h2, _⟩
  exact absurd (one_lt_one_sub_div_mul_add_of_add_le hN hα hp h2) (not_lt.mpr h1)

/-- In the range `α ≤ 2` (with `3 ≤ N`, `0 < α`, `0 ≤ q`), `IsSublinearNonexistRegime` reduces to
the single inequality `(1 - α / N) * p + q < 1`. -/
theorem isSublinearNonexistRegime_iff_of_le_two {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hq₀ : 0 ≤ q) :
    IsSublinearNonexistRegime N α p q ↔ (1 - α / (N : ℝ)) * p + q < 1 := by
  rw [isSublinearNonexistRegime_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hNα : (0 : ℝ) < (N : ℝ) - α := by linarith
  have hp_bound : p < ((N : ℝ) / ((N : ℝ) - α)) * (1 - q) := by
    have hcoeff : 0 < ((N : ℝ) - α) / (N : ℝ) := div_pos hNα hN0
    have h1 : ((N : ℝ) - α) / (N : ℝ) * p < 1 - q := by
      have : (1 - α / (N : ℝ)) * p = ((N : ℝ) - α) / (N : ℝ) * p := by
        field_simp [hN0.ne']
      linarith
    calc p = ((N : ℝ) / ((N : ℝ) - α)) * (((N : ℝ) - α) / (N : ℝ) * p) := by
          field_simp [hN0.ne', hNα.ne']
      _ < ((N : ℝ) / ((N : ℝ) - α)) * (1 - q) :=
          mul_lt_mul_of_pos_left h1 (div_pos hN0 hNα)
  have hsplit : ((N : ℝ) / ((N : ℝ) - α)) * (1 - q) + q =
      1 + (α / ((N : ℝ) - α)) * (1 - q) := by
    field_simp [hNα.ne']
    ring
  have h1q : (α / ((N : ℝ) - α)) * (1 - q) ≤ α / ((N : ℝ) - α) := by
    calc (α / ((N : ℝ) - α)) * (1 - q)
        ≤ (α / ((N : ℝ) - α)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos hα₀ hNα).le
      _ = α / ((N : ℝ) - α) := mul_one _
  have hcomp : α / ((N : ℝ) - α) ≤ α / ((N : ℝ) - 2) :=
    div_le_div_of_nonneg_left hα₀.le hN2 (by linarith)
  linarith

/-- In the range `α ≤ 2` (with `3 ≤ N`, `0 < α`, `0 ≤ q`), `IsSingularClassifRegime` reduces to
`1 ≤ (1 - α / N) * p + q`. -/
theorem isSingularClassifRegime_iff_of_le_two {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hq₀ : 0 ≤ q) :
    IsSingularClassifRegime N α p q ↔ 1 ≤ (1 - α / (N : ℝ)) * p + q := by
  rw [← not_isSublinearNonexistRegime_iff, isSublinearNonexistRegime_iff_of_le_two hN hα₀ hα₂ hq₀,
    not_lt]

end ParameterRegimes

section ExponentSequence

/-- Initial decay exponent `τ₀ = -max ((N - α) / (1 - q)) (N - 2)`. -/
noncomputable def tauZero (N : ℕ) (α q : ℝ) : ℝ :=
  -max (((N : ℝ) - α) / (1 - q)) ((N : ℝ) - 2)

/-- Unfolding lemma for `tauZero`. -/
theorem tauZero_def (N : ℕ) (α q : ℝ) :
    tauZero N α q = -max (((N : ℝ) - α) / (1 - q)) ((N : ℝ) - 2) := by
  rw [tauZero]

/-- `tauZero N α q ≤ 2 - N`. -/
theorem tauZero_le_two_sub_dim (N : ℕ) (α q : ℝ) : tauZero N α q ≤ 2 - (N : ℝ) := by
  rw [tauZero_def]
  linarith [le_max_right (((N : ℝ) - α) / (1 - q)) ((N : ℝ) - 2)]

/-- For `N ≥ 3`, `tauZero N α q` is strictly negative. -/
theorem tauZero_neg {N : ℕ} (hN : 3 ≤ N) (α q : ℝ) : tauZero N α q < 0 := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact lt_of_le_of_lt (tauZero_le_two_sub_dim N α q) (by linarith)

/-- Iterated decay-exponent sequence `τ_j` defined by `τ₀ = tauZero N α q` and
`τ_{j+1} = α / (1 - q) + (p / (1 - q)) * τ_j`. -/
noncomputable def tauSeq (N : ℕ) (α p q : ℝ) : ℕ → ℝ
  | 0 => tauZero N α q
  | j + 1 => α / (1 - q) + p / (1 - q) * tauSeq N α p q j

/-- Base case `τ_0 = tauZero N α q`. -/
@[simp]
theorem tauSeq_zero (N : ℕ) (α p q : ℝ) : tauSeq N α p q 0 = tauZero N α q := by
  rw [tauSeq]

/-- Recurrence step `τ_{j+1} = α / (1 - q) + (p / (1 - q)) * τ_j`. -/
@[simp]
theorem tauSeq_succ (N : ℕ) (α p q : ℝ) (j : ℕ) :
    tauSeq N α p q (j + 1) = α / (1 - q) + p / (1 - q) * tauSeq N α p q j := by
  rw [tauSeq]

/-- Geometric identity for consecutive differences:
`τ_{j+1} - τ_j = (p / (1 - q)) ^ j * (τ_1 - τ_0)`. -/
theorem tauSeq_succ_sub_tauSeq (N : ℕ) (α p q : ℝ) (j : ℕ) :
    tauSeq N α p q (j + 1) - tauSeq N α p q j =
      (p / (1 - q)) ^ j * (tauSeq N α p q 1 - tauSeq N α p q 0) := by
  induction j with
  | zero => simp
  | succ k ih =>
      calc tauSeq N α p q (k + 2) - tauSeq N α p q (k + 1)
          = (p / (1 - q)) * (tauSeq N α p q (k + 1) - tauSeq N α p q k) := by
            simp only [tauSeq_succ]
            ring
        _ = (p / (1 - q)) * ((p / (1 - q)) ^ k * (tauSeq N α p q 1 - tauSeq N α p q 0)) := by
            rw [ih]
        _ = (p / (1 - q)) ^ (k + 1) * (tauSeq N α p q 1 - tauSeq N α p q 0) := by
            rw [pow_succ']
            ring

/-- Under `3 ≤ N`, `0 < α`, `q < 1`, and `IsSublinearNonexistRegime N α p q`, the first step
increment `τ_1 - τ_0` is strictly positive. -/
private theorem tauSeq_one_sub_tauZero_pos {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα : 0 < α) (hq₁ : q < 1) (hreg : IsSublinearNonexistRegime N α p q) :
    0 < tauSeq N α p q 1 - tauSeq N α p q 0 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hdiff : tauSeq N α p q 1 - tauSeq N α p q 0 =
      (α - tauZero N α q * (1 - p - q)) / (1 - q) := by
    simp only [tauSeq_succ, tauSeq_zero]
    field_simp [h1q.ne']
    ring
  rw [hdiff]
  refine div_pos ?_ h1q
  by_cases hpq : p + q ≤ 1
  · have hmul : tauZero N α q * (1 - p - q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (tauZero_neg hN α q).le (by linarith)
    linarith
  · push Not at hpq
    have hpq0 : 0 < p + q - 1 := sub_pos.mpr hpq
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
    have hbound1 : ((N : ℝ) - α) / (1 - q) * (p + q - 1) < α := by
      have hqreg : (1 - α / (N : ℝ)) * p + q < 1 := hreg.1
      have hNp : ((N : ℝ) - α) * p < (N : ℝ) * (1 - q) := by
        have h' : ((N : ℝ) - α) / (N : ℝ) * p < 1 - q := by
          have : (1 - α / (N : ℝ)) * p = ((N : ℝ) - α) / (N : ℝ) * p := by
            field_simp [hN0.ne']
          linarith
        calc ((N : ℝ) - α) * p = (N : ℝ) * (((N : ℝ) - α) / (N : ℝ) * p) := by
              field_simp [hN0.ne']
          _ < (N : ℝ) * (1 - q) := mul_lt_mul_of_pos_left h' hN0
      have hnum : ((N : ℝ) - α) * (p + q - 1) < α * (1 - q) := by linarith
      calc ((N : ℝ) - α) / (1 - q) * (p + q - 1)
          = ((N : ℝ) - α) * (p + q - 1) / (1 - q) := by ring
        _ < (α * (1 - q)) / (1 - q) := div_lt_div_of_pos_right hnum h1q
        _ = α := mul_div_cancel_right₀ α h1q.ne'
    have hbound2 : ((N : ℝ) - 2) * (p + q - 1) < α := by
      have h2 : p + q - 1 < α / ((N : ℝ) - 2) := by linarith [hreg.2]
      calc ((N : ℝ) - 2) * (p + q - 1)
          < ((N : ℝ) - 2) * (α / ((N : ℝ) - 2)) := mul_lt_mul_of_pos_left h2 hN2
        _ = α := mul_div_cancel₀ α hN2.ne'
    have hmax : max (((N : ℝ) - α) / (1 - q)) ((N : ℝ) - 2) * (p + q - 1) < α := by
      rw [max_mul_of_nonneg _ _ hpq0.le]
      exact max_lt hbound1 hbound2
    rw [tauZero_def]
    linarith

/-- Under `3 ≤ N`, `0 < α`, `0 < p`, `q < 1`, and `IsSublinearNonexistRegime N α p q`, the
exponent sequence `tauSeq N α p q` is strictly increasing. -/
theorem strictMono_tauSeq {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα : 0 < α) (hp : 0 < p) (hq₁ : q < 1)
    (hreg : IsSublinearNonexistRegime N α p q) :
    StrictMono (tauSeq N α p q) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hd : 0 < tauSeq N α p q 1 - tauSeq N α p q 0 :=
    tauSeq_one_sub_tauZero_pos hN hα hq₁ hreg
  have hr : 0 < p / (1 - q) := div_pos hp (sub_pos.mpr hq₁)
  have hstep : 0 < tauSeq N α p q (j + 1) - tauSeq N α p q j := by
    rw [tauSeq_succ_sub_tauSeq]
    exact mul_pos (pow_pos hr j) hd
  linarith

/-- Unconditional threshold attainment in the sublinear nonexistence regime: there always exists
`j : ℕ` (possibly `j = 0`) with `-α / p ≤ tauSeq N α p q j`. -/
theorem exists_tauSeq_ge_neg_div {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα : 0 < α) (hp : 0 < p) (hq₁ : q < 1)
    (hreg : IsSublinearNonexistRegime N α p q) :
    ∃ j : ℕ, -α / p ≤ tauSeq N α p q j := by
  set r : ℝ := p / (1 - q)
  set d : ℝ := tauSeq N α p q 1 - tauSeq N α p q 0
  have hd : 0 < d := tauSeq_one_sub_tauZero_pos hN hα hq₁ hreg
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hr0 : 0 < r := div_pos hp h1q
  have hsum : ∀ j : ℕ, tauSeq N α p q j =
      tauZero N α q + (∑ k ∈ Finset.range j, r ^ k) * d := fun j ↦ by
    have htel := Finset.sum_range_sub (fun k ↦ tauSeq N α p q k) j
    have hdiff : ∑ k ∈ Finset.range j, (tauSeq N α p q (k + 1) - tauSeq N α p q k) =
        (∑ k ∈ Finset.range j, r ^ k) * d := by
      rw [Finset.sum_congr rfl (fun k _ ↦ tauSeq_succ_sub_tauSeq N α p q k), ← Finset.sum_mul]
    rw [hdiff, tauSeq_zero] at htel
    linarith
  by_cases hr1 : 1 ≤ r
  · obtain ⟨j, hj⟩ := exists_nat_ge ((-α / p - tauZero N α q) / d)
    refine ⟨j, ?_⟩
    have hgeom : (j : ℝ) ≤ ∑ k ∈ Finset.range j, r ^ k := by
      calc (j : ℝ) = ∑ _k ∈ Finset.range j, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range j, r ^ k := Finset.sum_le_sum fun k _ ↦ one_le_pow₀ hr1
    have hmul : (-α / p - tauZero N α q) ≤ (j : ℝ) * d := by
      calc -α / p - tauZero N α q = ((-α / p - tauZero N α q) / d) * d := by
            field_simp [hd.ne']
        _ ≤ (j : ℝ) * d := mul_le_mul_of_nonneg_right hj hd.le
    rw [hsum j]
    nlinarith [mul_le_mul_of_nonneg_right hgeom hd.le]
  · push Not at hr1
    have hpq1 : 0 < 1 - p - q := by
      have h' : p < 1 - q := (div_lt_one h1q).mp hr1
      linarith
    have h1r : 1 - r = (1 - p - q) / (1 - q) := by
      simp only [r]
      field_simp [h1q.ne']
      ring
    have halg : tauZero N α q + d / (1 - r) = α / (1 - p - q) := by
      have hd_eq : d = (α - tauZero N α q * (1 - p - q)) / (1 - q) := by
        simp only [d, tauSeq_succ, tauSeq_zero]
        field_simp [h1q.ne']
        ring
      rw [hd_eq, h1r]
      field_simp [h1q.ne', hpq1.ne']
      ring
    have hclosed : ∀ j : ℕ, tauSeq N α p q j =
        α / (1 - p - q) - r ^ j * (d / (1 - r)) := fun j ↦ by
      rw [hsum j, geom_sum_eq hr1.ne j]
      have hdiv : (r ^ j - 1) / (r - 1) * d = d / (1 - r) - r ^ j * (d / (1 - r)) := by
        field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hr1.ne.symm]
        ring
      rw [hdiv, ← halg]
      ring
    have hlim : Tendsto (fun j : ℕ ↦ tauSeq N α p q j) atTop (𝓝 (α / (1 - p - q))) := by
      simp_rw [hclosed]
      have hr_pow : Tendsto (fun j : ℕ ↦ r ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
      simpa using (tendsto_const_nhds.sub (hr_pow.mul_const (d / (1 - r))))
    have hpos : 0 < α / (1 - p - q) := div_pos hα hpq1
    obtain ⟨j, hj⟩ := (hlim.eventually (lt_mem_nhds hpos)).exists
    have hneg : -α / p < 0 := by
      rw [neg_div]
      exact neg_lt_zero.mpr (div_pos hα hp)
    exact ⟨j, (hneg.trans hj).le⟩

/-- Repaired crossing statement: when `tauZero N α q < -α / p` in addition to the sublinear
nonexistence hypotheses, there exists a positive index `j₀ ≥ 1` where `tauSeq` crosses `-α / p`,
namely `tauSeq N α p q (j₀ - 1) < -α / p ≤ tauSeq N α p q j₀`. -/
theorem exists_pos_tauSeq_crossing_of_tauZero_lt {N : ℕ} {α p q : ℝ}
    (hN : 3 ≤ N) (hα : 0 < α) (hp : 0 < p) (hq₁ : q < 1)
    (hreg : IsSublinearNonexistRegime N α p q) (htau : tauZero N α q < -α / p) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧ tauSeq N α p q (j₀ - 1) < -α / p ∧ -α / p ≤ tauSeq N α p q j₀ := by
  classical
  have hex : ∃ j : ℕ, -α / p ≤ tauSeq N α p q j :=
    exists_tauSeq_ge_neg_div hN hα hp hq₁ hreg
  let j₀ : ℕ := Nat.find hex
  have hj₀_spec : -α / p ≤ tauSeq N α p q j₀ := Nat.find_spec hex
  have hj₀_ne : j₀ ≠ 0 := by
    intro h0
    have hle : -α / p ≤ tauSeq N α p q 0 := h0 ▸ hj₀_spec
    rw [tauSeq_zero] at hle
    exact (not_le_of_gt htau) hle
  have hj₀_pos : 1 ≤ j₀ := Nat.one_le_iff_ne_zero.mpr hj₀_ne
  have hj₀_prev : tauSeq N α p q (j₀ - 1) < -α / p := by
    by_contra hnot
    exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hj₀_ne) one_pos) (not_lt.mp hnot)
  exact ⟨j₀, hj₀_pos, hj₀_prev, hj₀_spec⟩

/-- Counterexample showing that without `tauZero N α q < -α / p`, no crossing index `j₀` exists:
for `N = 3`, `α = 2`, `p = 1 / 10`, `q = 1 / 2`, all standing assumptions and
`IsSublinearNonexistRegime` hold, yet `-2 / (1 / 10) ≤ tauZero 3 2 (1 / 2)`, so no `j₀ ≥ 1` (and in
fact no `j₀ : ℕ`) satisfies `tauSeq 3 2 (1 / 10) (1 / 2) (j₀ - 1) < -2 / (1 / 10)`. -/
theorem tauSeq_crossing_counterexample :
    (3 ≤ 3 ∧ 0 < (2 : ℝ) ∧ (2 : ℝ) < 3 ∧ 0 < (1 / 10 : ℝ) ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    IsSublinearNonexistRegime 3 2 (1 / 10) (1 / 2) ∧
    -(2 : ℝ) / (1 / 10) ≤ tauZero 3 2 (1 / 2) ∧
    (¬ ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      tauSeq 3 2 (1 / 10) (1 / 2) (j₀ - 1) < -(2 : ℝ) / (1 / 10) ∧
      -(2 : ℝ) / (1 / 10) ≤ tauSeq 3 2 (1 / 10) (1 / 2) j₀) ∧
    (¬ ∃ j₀ : ℕ,
      tauSeq 3 2 (1 / 10) (1 / 2) (j₀ - 1) < -(2 : ℝ) / (1 / 10) ∧
      -(2 : ℝ) / (1 / 10) ≤ tauSeq 3 2 (1 / 10) (1 / 2) j₀) := by
  have hstand :
      3 ≤ 3 ∧ 0 < (2 : ℝ) ∧ (2 : ℝ) < 3 ∧ 0 < (1 / 10 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧
        (1 / 2 : ℝ) < 1 := by
    norm_num
  have hreg : IsSublinearNonexistRegime 3 2 (1 / 10) (1 / 2) := by
    rw [isSublinearNonexistRegime_iff]
    norm_num
  have htau0 : tauZero 3 2 (1 / 2) = -2 := by
    rw [tauZero_def]
    norm_num
  have hle0 : -(2 : ℝ) / (1 / 10) ≤ tauZero 3 2 (1 / 2) := by
    rw [htau0]
    norm_num
  have hmono : StrictMono (tauSeq 3 2 (1 / 10) (1 / 2)) :=
    strictMono_tauSeq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hreg
  have hno_any : ¬ ∃ j₀ : ℕ,
      tauSeq 3 2 (1 / 10) (1 / 2) (j₀ - 1) < -(2 : ℝ) / (1 / 10) ∧
      -(2 : ℝ) / (1 / 10) ≤ tauSeq 3 2 (1 / 10) (1 / 2) j₀ := by
    rintro ⟨j₀, hj_lt, _⟩
    have hge : tauZero 3 2 (1 / 2) ≤ tauSeq 3 2 (1 / 10) (1 / 2) (j₀ - 1) := by
      simpa [tauSeq_zero] using hmono.monotone (Nat.zero_le (j₀ - 1))
    linarith
  have hno_pos : ¬ ∃ j₀ : ℕ, 1 ≤ j₀ ∧
      tauSeq 3 2 (1 / 10) (1 / 2) (j₀ - 1) < -(2 : ℝ) / (1 / 10) ∧
      -(2 : ℝ) / (1 / 10) ≤ tauSeq 3 2 (1 / 10) (1 / 2) j₀ := by
    rintro ⟨j₀, _, hj_lt, hj_ge⟩
    exact hno_any ⟨j₀, hj_lt, hj_ge⟩
  exact ⟨hstand, hreg, hle0, hno_pos, hno_any⟩

end ExponentSequence

end Papers.arxiv_1610_09062
