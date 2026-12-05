module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang-an Zou, Bo Wang, "On the study of
   stochastic fractional-order differential equation systems", arXiv:1611.07618 (v1),
   https://arxiv.org/abs/1611.07618. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BihariOsgood
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Carathéodory Non-Lipschitz Moduli and Clamped Log-Power Osgood Functions

This module formalizes the non-Lipschitz Carathéodory conditions `(A1)`–`(A2)` and Remark 3.1 of
Section 3 of Guang-an Zou and Bo Wang, *On the study of stochastic fractional-order differential
equation systems* (`arXiv:1611.07618v1`), under standard Lean axioms:

* **Conditions (A1) and (A2)**: cylindrical Hilbert–Schmidt predicates (`IsCaratheodoryPairOn`,
  `IsMomentGrowthBoundOn`, `IsMomentDiffBoundOn`) and scalar-noise predicates
  (`IsScalarCaratheodoryPairOn`, `IsScalarMomentGrowthBoundOn`, `IsScalarMomentDiffBoundOn`).
* **Lipschitz equivalence and concave Jensen transfer**: equivalence between linear $L^2$
  difference bounds and spatial Lipschitz bounds (`isMomentDiffBoundOn_linear_iff_lipschitz`,
  `isScalarMomentDiffBoundOn_linear_iff_lipschitz`), Jensen transfer from concave moduli on
  $[0, \infty)$ (`isMomentDiffBoundOn_of_concaveOn`, `isScalarMomentDiffBoundOn_of_concaveOn`),
  and separable Osgood modulus transfer (`isMomentDiffBoundOn_mul_of_concaveOn_osgood`).
* **Clamped logarithmic-power Osgood moduli**: the family `logPowModulus` ($\theta \in (0, 1]$),
  global continuity, monotonicity, concavity on $[0, \infty)$, Osgood reciprocal integral
  divergence (`isOsgoodModulus_logPowModulus`), strict non-Lipschitzness at $0$
  (`not_lipschitz_logPowModulus`), and $L^q$-power transformation bounds
  (`rpow_logPowModulus_rpow_le`, `exists_osgood_bound_rpow_logPowModulus`).

## Main declarations

* `Papers.arxiv_1611_07618.IsCaratheodoryPairOn`, `IsScalarCaratheodoryPairOn`,
  `IsMomentGrowthBoundOn`, `IsScalarMomentGrowthBoundOn`, `IsMomentDiffBoundOn`,
  `IsScalarMomentDiffBoundOn`
* `Papers.arxiv_1611_07618.isMomentDiffBoundOn_linear_iff_lipschitz`,
  `isScalarMomentDiffBoundOn_linear_iff_lipschitz`, `isMomentDiffBoundOn_of_concaveOn`,
  `isScalarMomentDiffBoundOn_of_concaveOn`, `isMomentDiffBoundOn_mul_of_concaveOn_osgood`,
  `isScalarMomentDiffBoundOn_mul_of_concaveOn_osgood`
* `Papers.arxiv_1611_07618.logPowModulus`, `continuous_logPowModulus`,
  `monotoneOn_logPowModulus`, `concaveOn_logPowModulus`, `isOsgoodModulus_logPowModulus`,
  `not_lipschitz_logPowModulus`, `rpow_logPowModulus_rpow_le`,
  `exists_osgood_bound_rpow_logPowModulus`

## Source correspondence

* Section 3, Conditions (A1)–(A2), Eqs. (3.1)–(3.3), and Remark 3.1(1)–(3) (`SFOCS.tex`, lines
  180–207): `IsCaratheodoryPairOn`, `IsScalarCaratheodoryPairOn`, `IsMomentGrowthBoundOn`,
  `IsScalarMomentGrowthBoundOn`, `IsMomentDiffBoundOn`, `IsScalarMomentDiffBoundOn`,
  `isMomentDiffBoundOn_linear_iff_lipschitz`, `isMomentDiffBoundOn_of_concaveOn`, `logPowModulus`,
  `isOsgoodModulus_logPowModulus`, `not_lipschitz_logPowModulus`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_1611_07618

/-! ### Carathéodory and mean-square moment predicates -/

section CylindricalPredicates

variable {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Cylindrical Hilbert–Schmidt Carathéodory regularity** on $[0, T]$. -/
def IsCaratheodoryPairOn (T : ℝ) (f : ℝ → H → H) (σ : ℝ → H → (U →L[ℝ] H)) : Prop :=
  (∀ x : H, StronglyMeasurable (indicator (Icc 0 T) fun t ↦ f t x)) ∧
    (∀ x : H, StronglyMeasurable (indicator (Icc 0 T) fun t ↦ σ t x)) ∧
    (∀ t ∈ Icc 0 T, Continuous (f t)) ∧ (∀ t ∈ Icc 0 T, Continuous (σ t)) ∧
    (∀ t ∈ Icc 0 T, ∀ x : H, (σ t x).IsHilbertSchmidt)

/-- Definitional expansion of `IsCaratheodoryPairOn`. -/
theorem isCaratheodoryPairOn_def (T : ℝ) (f : ℝ → H → H) (σ : ℝ → H → (U →L[ℝ] H)) :
    IsCaratheodoryPairOn T f σ = ((∀ x : H, StronglyMeasurable (indicator (Icc 0 T) (f · x))) ∧
      (∀ x : H, StronglyMeasurable (indicator (Icc 0 T) (σ · x))) ∧
      (∀ t ∈ Icc 0 T, Continuous (f t)) ∧ (∀ t ∈ Icc 0 T, Continuous (σ t)) ∧
      (∀ t ∈ Icc 0 T, ∀ x : H, (σ t x).IsHilbertSchmidt)) := rfl

/-- Characterization of `IsCaratheodoryPairOn`. -/
@[simp, grind =]
theorem isCaratheodoryPairOn_iff {T : ℝ} {f : ℝ → H → H} {σ : ℝ → H → (U →L[ℝ] H)} :
    IsCaratheodoryPairOn T f σ ↔ (∀ x : H, StronglyMeasurable (indicator (Icc 0 T) (f · x))) ∧
      (∀ x : H, StronglyMeasurable (indicator (Icc 0 T) (σ · x))) ∧
      (∀ t ∈ Icc 0 T, Continuous (f t)) ∧ (∀ t ∈ Icc 0 T, Continuous (σ t)) ∧
      (∀ t ∈ Icc 0 T, ∀ x : H, (σ t x).IsHilbertSchmidt) := Iff.rfl

/-- **Mean-square growth bound** on $[0, T]$ for cylindrical Hilbert–Schmidt coefficients. -/
def IsMomentGrowthBoundOn (P : Measure Ω) (T : ℝ) (f : ℝ → H → H)
    (σ : ℝ → H → (U →L[ℝ] H)) (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ X : Ω → H, MemLp X 2 P →
    Integrable (fun ω ↦ ‖f t (X ω)‖ ^ 2) P ∧
      Integrable (fun ω ↦ (σ t (X ω)).hilbertSchmidtNorm ^ 2) P ∧
      (∫ ω, ‖f t (X ω)‖ ^ 2 ∂P) + (∫ ω, (σ t (X ω)).hilbertSchmidtNorm ^ 2 ∂P) ≤
        L t (∫ ω, ‖X ω‖ ^ 2 ∂P)

/-- Definitional expansion of `IsMomentGrowthBoundOn`. -/
theorem isMomentGrowthBoundOn_def (P : Measure Ω) (T : ℝ) (f : ℝ → H → H)
    (σ : ℝ → H → (U →L[ℝ] H)) (L : ℝ → ℝ → ℝ) :
    IsMomentGrowthBoundOn P T f σ L = (∀ t ∈ Icc 0 T, ∀ X : Ω → H, MemLp X 2 P →
      Integrable (fun ω ↦ ‖f t (X ω)‖ ^ 2) P ∧
        Integrable (fun ω ↦ (σ t (X ω)).hilbertSchmidtNorm ^ 2) P ∧
        (∫ ω, ‖f t (X ω)‖ ^ 2 ∂P) + (∫ ω, (σ t (X ω)).hilbertSchmidtNorm ^ 2 ∂P) ≤
          L t (∫ ω, ‖X ω‖ ^ 2 ∂P)) := rfl

/-- Characterization of `IsMomentGrowthBoundOn`. -/
@[simp, grind =]
theorem isMomentGrowthBoundOn_iff {P : Measure Ω} {T : ℝ} {f : ℝ → H → H}
    {σ : ℝ → H → (U →L[ℝ] H)} {L : ℝ → ℝ → ℝ} :
    IsMomentGrowthBoundOn P T f σ L ↔ ∀ t ∈ Icc 0 T, ∀ X : Ω → H, MemLp X 2 P →
      Integrable (fun ω ↦ ‖f t (X ω)‖ ^ 2) P ∧
        Integrable (fun ω ↦ (σ t (X ω)).hilbertSchmidtNorm ^ 2) P ∧
        (∫ ω, ‖f t (X ω)‖ ^ 2 ∂P) + (∫ ω, (σ t (X ω)).hilbertSchmidtNorm ^ 2 ∂P) ≤
          L t (∫ ω, ‖X ω‖ ^ 2 ∂P) := Iff.rfl

/-- **Mean-square difference bound** on $[0, T]$ for cylindrical Hilbert–Schmidt coefficients. -/
def IsMomentDiffBoundOn (P : Measure Ω) (T : ℝ) (f : ℝ → H → H)
    (σ : ℝ → H → (U →L[ℝ] H)) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ X Y : Ω → H, MemLp X 2 P → MemLp Y 2 P →
    Integrable (fun ω ↦ ‖f t (X ω) - f t (Y ω)‖ ^ 2) P ∧
      Integrable (fun ω ↦ (σ t (X ω) - σ t (Y ω)).hilbertSchmidtNorm ^ 2) P ∧
      (∫ ω, ‖f t (X ω) - f t (Y ω)‖ ^ 2 ∂P) +
          (∫ ω, (σ t (X ω) - σ t (Y ω)).hilbertSchmidtNorm ^ 2 ∂P) ≤
        K t (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P)

/-- Definitional expansion of `IsMomentDiffBoundOn`. -/
theorem isMomentDiffBoundOn_def (P : Measure Ω) (T : ℝ) (f : ℝ → H → H)
    (σ : ℝ → H → (U →L[ℝ] H)) (K : ℝ → ℝ → ℝ) :
    IsMomentDiffBoundOn P T f σ K = (∀ t ∈ Icc 0 T, ∀ X Y : Ω → H, MemLp X 2 P → MemLp Y 2 P →
      Integrable (fun ω ↦ ‖f t (X ω) - f t (Y ω)‖ ^ 2) P ∧
        Integrable (fun ω ↦ (σ t (X ω) - σ t (Y ω)).hilbertSchmidtNorm ^ 2) P ∧
        (∫ ω, ‖f t (X ω) - f t (Y ω)‖ ^ 2 ∂P) +
          (∫ ω, (σ t (X ω) - σ t (Y ω)).hilbertSchmidtNorm ^ 2 ∂P) ≤
            K t (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P)) := rfl

/-- Characterization of `IsMomentDiffBoundOn`. -/
@[simp, grind =]
theorem isMomentDiffBoundOn_iff {P : Measure Ω} {T : ℝ} {f : ℝ → H → H}
    {σ : ℝ → H → (U →L[ℝ] H)} {K : ℝ → ℝ → ℝ} :
    IsMomentDiffBoundOn P T f σ K ↔ ∀ t ∈ Icc 0 T, ∀ X Y : Ω → H, MemLp X 2 P → MemLp Y 2 P →
      Integrable (fun ω ↦ ‖f t (X ω) - f t (Y ω)‖ ^ 2) P ∧
        Integrable (fun ω ↦ (σ t (X ω) - σ t (Y ω)).hilbertSchmidtNorm ^ 2) P ∧
        (∫ ω, ‖f t (X ω) - f t (Y ω)‖ ^ 2 ∂P) +
          (∫ ω, (σ t (X ω) - σ t (Y ω)).hilbertSchmidtNorm ^ 2 ∂P) ≤
            K t (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) := Iff.rfl

end CylindricalPredicates

section ScalarPredicates

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]

/-- **Scalar-noise Carathéodory regularity** on $[0, T]$. -/
def IsScalarCaratheodoryPairOn (T : ℝ) (f σ : ℝ → H → H) : Prop :=
  (∀ x : H, StronglyMeasurable (indicator (Icc 0 T) (f · x))) ∧
    (∀ x : H, StronglyMeasurable (indicator (Icc 0 T) (σ · x))) ∧
    (∀ t ∈ Icc 0 T, Continuous (f t)) ∧ (∀ t ∈ Icc 0 T, Continuous (σ t))

/-- Definitional expansion of `IsScalarCaratheodoryPairOn`. -/
theorem isScalarCaratheodoryPairOn_def (T : ℝ) (f σ : ℝ → H → H) :
    IsScalarCaratheodoryPairOn T f σ =
      ((∀ x : H, StronglyMeasurable (indicator (Icc 0 T) (f · x))) ∧
        (∀ x : H, StronglyMeasurable (indicator (Icc 0 T) (σ · x))) ∧
        (∀ t ∈ Icc 0 T, Continuous (f t)) ∧ (∀ t ∈ Icc 0 T, Continuous (σ t))) := rfl

/-- Characterization of `IsScalarCaratheodoryPairOn`. -/
@[simp, grind =]
theorem isScalarCaratheodoryPairOn_iff {T : ℝ} {f σ : ℝ → H → H} :
    IsScalarCaratheodoryPairOn T f σ ↔
      (∀ x : H, StronglyMeasurable (indicator (Icc 0 T) (f · x))) ∧
        (∀ x : H, StronglyMeasurable (indicator (Icc 0 T) (σ · x))) ∧
        (∀ t ∈ Icc 0 T, Continuous (f t)) ∧ (∀ t ∈ Icc 0 T, Continuous (σ t)) := Iff.rfl

/-- **Mean-square growth bound** on $[0, T]$ for scalar-noise coefficients. -/
def IsScalarMomentGrowthBoundOn (P : Measure Ω) (T : ℝ) (f σ : ℝ → H → H)
    (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ X : Ω → H, MemLp X 2 P →
    Integrable (fun ω ↦ ‖f t (X ω)‖ ^ 2) P ∧ Integrable (fun ω ↦ ‖σ t (X ω)‖ ^ 2) P ∧
      (∫ ω, ‖f t (X ω)‖ ^ 2 ∂P) + (∫ ω, ‖σ t (X ω)‖ ^ 2 ∂P) ≤ L t (∫ ω, ‖X ω‖ ^ 2 ∂P)

/-- Definitional expansion of `IsScalarMomentGrowthBoundOn`. -/
theorem isScalarMomentGrowthBoundOn_def (P : Measure Ω) (T : ℝ) (f σ : ℝ → H → H)
    (L : ℝ → ℝ → ℝ) :
    IsScalarMomentGrowthBoundOn P T f σ L = (∀ t ∈ Icc 0 T, ∀ X : Ω → H, MemLp X 2 P →
      Integrable (fun ω ↦ ‖f t (X ω)‖ ^ 2) P ∧ Integrable (fun ω ↦ ‖σ t (X ω)‖ ^ 2) P ∧
        (∫ ω, ‖f t (X ω)‖ ^ 2 ∂P) + (∫ ω, ‖σ t (X ω)‖ ^ 2 ∂P) ≤
          L t (∫ ω, ‖X ω‖ ^ 2 ∂P)) := rfl

/-- Characterization of `IsScalarMomentGrowthBoundOn`. -/
@[simp, grind =]
theorem isScalarMomentGrowthBoundOn_iff {P : Measure Ω} {T : ℝ} {f σ : ℝ → H → H}
    {L : ℝ → ℝ → ℝ} :
    IsScalarMomentGrowthBoundOn P T f σ L ↔ ∀ t ∈ Icc 0 T, ∀ X : Ω → H, MemLp X 2 P →
      Integrable (fun ω ↦ ‖f t (X ω)‖ ^ 2) P ∧ Integrable (fun ω ↦ ‖σ t (X ω)‖ ^ 2) P ∧
        (∫ ω, ‖f t (X ω)‖ ^ 2 ∂P) + (∫ ω, ‖σ t (X ω)‖ ^ 2 ∂P) ≤
          L t (∫ ω, ‖X ω‖ ^ 2 ∂P) := Iff.rfl

/-- **Mean-square difference bound** on $[0, T]$ for scalar-noise coefficients. -/
def IsScalarMomentDiffBoundOn (P : Measure Ω) (T : ℝ) (f σ : ℝ → H → H) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ X Y : Ω → H, MemLp X 2 P → MemLp Y 2 P →
    Integrable (fun ω ↦ ‖f t (X ω) - f t (Y ω)‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖σ t (X ω) - σ t (Y ω)‖ ^ 2) P ∧
      (∫ ω, ‖f t (X ω) - f t (Y ω)‖ ^ 2 ∂P) + (∫ ω, ‖σ t (X ω) - σ t (Y ω)‖ ^ 2 ∂P) ≤
        K t (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P)

/-- Definitional expansion of `IsScalarMomentDiffBoundOn`. -/
theorem isScalarMomentDiffBoundOn_def (P : Measure Ω) (T : ℝ) (f σ : ℝ → H → H)
    (K : ℝ → ℝ → ℝ) :
    IsScalarMomentDiffBoundOn P T f σ K = (∀ t ∈ Icc 0 T, ∀ X Y : Ω → H, MemLp X 2 P → MemLp Y 2 P →
      Integrable (fun ω ↦ ‖f t (X ω) - f t (Y ω)‖ ^ 2) P ∧
        Integrable (fun ω ↦ ‖σ t (X ω) - σ t (Y ω)‖ ^ 2) P ∧
        (∫ ω, ‖f t (X ω) - f t (Y ω)‖ ^ 2 ∂P) + (∫ ω, ‖σ t (X ω) - σ t (Y ω)‖ ^ 2 ∂P) ≤
          K t (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P)) := rfl

/-- Characterization of `IsScalarMomentDiffBoundOn`. -/
@[simp, grind =]
theorem isScalarMomentDiffBoundOn_iff {P : Measure Ω} {T : ℝ} {f σ : ℝ → H → H}
    {K : ℝ → ℝ → ℝ} :
    IsScalarMomentDiffBoundOn P T f σ K ↔ ∀ t ∈ Icc 0 T, ∀ X Y : Ω → H, MemLp X 2 P → MemLp Y 2 P →
      Integrable (fun ω ↦ ‖f t (X ω) - f t (Y ω)‖ ^ 2) P ∧
        Integrable (fun ω ↦ ‖σ t (X ω) - σ t (Y ω)‖ ^ 2) P ∧
        (∫ ω, ‖f t (X ω) - f t (Y ω)‖ ^ 2 ∂P) + (∫ ω, ‖σ t (X ω) - σ t (Y ω)‖ ^ 2 ∂P) ≤
          K t (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) := Iff.rfl

end ScalarPredicates

/-! ### Lipschitz equivalence and concave Jensen transfer -/

section LipschitzAndConcaveJensen

variable {Ω U H : Type*} {mΩ : MeasurableSpace Ω}

private lemma continuous_finset_sum_ennreal {E ι : Type*} [TopologicalSpace E]
    (s : Finset ι) {f : ι → E → ℝ≥0∞} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aestronglyMeasurable_norm_sub_sq [NormedAddCommGroup H] {P : Measure Ω}
    {g : H → H} (hg : Continuous g) {X Y : Ω → H}
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) :
    AEStronglyMeasurable (fun ω ↦ ‖g (X ω) - g (Y ω)‖ ^ 2) P :=
  (((hg.comp_aestronglyMeasurable hX).sub (hg.comp_aestronglyMeasurable hY)).norm).pow 2

private lemma aestronglyMeasurable_hilbertSchmidtNorm_sq
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} {Ψ : Ω → U →L[ℝ] H} (hΨ : AEStronglyMeasurable Ψ P) :
    AEStronglyMeasurable (fun ω ↦ (Ψ ω).hilbertSchmidtNorm ^ 2) P := by
  let b₀ := (exists_hilbertBasis ℝ U).choose_spec.choose
  let _ : MeasurableSpace (U →L[ℝ] H) := borel (U →L[ℝ] H)
  have _ : OpensMeasurableSpace (U →L[ℝ] H) := ⟨le_rfl⟩
  have hlsc : LowerSemicontinuous (fun T : U →L[ℝ] H ↦ T.hilbertSchmidtEnergy b₀) := by
    rw [show (fun T : U →L[ℝ] H ↦ T.hilbertSchmidtEnergy b₀) =
      fun T ↦ ⨆ s : Finset _, ∑ i ∈ s, ENNReal.ofReal (‖T (b₀ i)‖ ^ 2) by
      ext T; rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
      congr 1; ext s; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]]
    refine lowerSemicontinuous_iSup fun s ↦ (continuous_finset_sum_ennreal s fun i _ ↦ ?_)
      |>.lowerSemicontinuous
    exact ENNReal.continuous_ofReal.comp (((continuous_pow 2).comp continuous_norm).comp
      (ContinuousLinearMap.apply ℝ H (b₀ i)).continuous)
  have hmeasE : Measurable (fun T : U →L[ℝ] H ↦ T.hilbertSchmidtNorm ^ 2) := by
    rw [show (fun T : U →L[ℝ] H ↦ T.hilbertSchmidtNorm ^ 2) =
      fun T ↦ (T.hilbertSchmidtEnergy b₀).toReal from funext fun T ↦ T.sq_hilbertSchmidtNorm b₀]
    exact ENNReal.measurable_toReal.comp hlsc.measurable
  exact (hmeasE.comp hΨ.stronglyMeasurable_mk.measurable).aestronglyMeasurable.congr
    (hΨ.ae_eq_mk.mono fun ω hω ↦ by simp [hω])

private lemma concave_monotone_affine_upper {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Ici 0) g) (hg_mono : MonotoneOn g (Ici 0)) {u : ℝ} (hu : 0 ≤ u) :
    g u ≤ g 1 + (g 1 - g 0) * u := by
  have hg01 : 0 ≤ g 1 - g 0 := sub_nonneg.mpr (hg_mono self_mem_Ici zero_le_one zero_le_one)
  rcases le_or_gt u 1 with hu1 | hu1
  · nlinarith [hg_mono hu zero_le_one hu1]
  · have hu_pos : 0 < u := zero_lt_one.trans hu1
    have hjen := hg_conc.2 self_mem_Ici hu (sub_nonneg.mpr (inv_le_one_of_one_le₀ hu1.le))
      (inv_nonneg.mpr hu_pos.le) (sub_add_cancel 1 u⁻¹)
    rw [show (1 - u⁻¹) • (0 : ℝ) + u⁻¹ • u = 1 by
      simp [smul_eq_mul, inv_mul_cancel₀ hu_pos.ne']] at hjen
    simp only [smul_eq_mul] at hjen
    have hmul := mul_le_mul_of_nonneg_left hjen hu_pos.le
    rw [show u * ((1 - u⁻¹) * g 0 + u⁻¹ * g u) = (u - 1) * g 0 + g u by
      field_simp [hu_pos.ne']] at hmul
    linarith

private lemma moment_pair_of_concaveOn {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] (φ ψ : H → H → ℝ) (g : ℝ → ℝ)
    (hφ_nn : ∀ x y, 0 ≤ φ x y) (hψ_nn : ∀ x y, 0 ≤ ψ x y)
    (hφ_meas : ∀ X Y : Ω → H, AEStronglyMeasurable X P → AEStronglyMeasurable Y P →
      AEStronglyMeasurable (fun ω ↦ φ (X ω) (Y ω)) P)
    (hψ_meas : ∀ X Y : Ω → H, AEStronglyMeasurable X P → AEStronglyMeasurable Y P →
      AEStronglyMeasurable (fun ω ↦ ψ (X ω) (Y ω)) P)
    (hg_conc : ConcaveOn ℝ (Ici 0) g) (hg_cont : ContinuousOn g (Ici 0))
    (hg_mono : MonotoneOn g (Ici 0)) (hpt : ∀ x y : H, φ x y + ψ x y ≤ g (‖x - y‖ ^ 2))
    {X Y : Ω → H} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ φ (X ω) (Y ω)) P ∧ Integrable (fun ω ↦ ψ (X ω) (Y ω)) P ∧
      (∫ ω, φ (X ω) (Y ω) ∂P) + (∫ ω, ψ (X ω) (Y ω) ∂P) ≤
        g (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) := by
  have hg0 : 0 ≤ g 0 := by simpa using (add_nonneg (hφ_nn 0 0) (hψ_nn 0 0)).trans (hpt 0 0)
  have hsq_int : Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hX.sub hY).aestronglyMeasurable).mp (hX.sub hY)
  have hg_meas : AEStronglyMeasurable (fun ω ↦ g (‖X ω - Y ω‖ ^ 2)) P :=
    ((hg_cont.comp_continuous (continuous_id.max continuous_const)
      fun u ↦ le_max_right u 0).comp_aestronglyMeasurable hsq_int.aestronglyMeasurable).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have hg_int : Integrable (fun ω ↦ g (‖X ω - Y ω‖ ^ 2)) P :=
    ((integrable_const (g 1)).add (hsq_int.const_mul (g 1 - g 0))).mono' hg_meas
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hg0.trans (hg_mono self_mem_Ici (sq_nonneg _) (sq_nonneg _)))]
        exact concave_monotone_affine_upper hg_conc hg_mono (sq_nonneg _))
  have hφ_int : Integrable (fun ω ↦ φ (X ω) (Y ω)) P :=
    hg_int.mono' (hφ_meas X Y hX.aestronglyMeasurable hY.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hφ_nn (X ω) (Y ω))]; linarith [hpt (X ω) (Y ω), hψ_nn (X ω) (Y ω)])
  have hψ_int : Integrable (fun ω ↦ ψ (X ω) (Y ω)) P :=
    hg_int.mono' (hψ_meas X Y hX.aestronglyMeasurable hY.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hψ_nn (X ω) (Y ω))]; linarith [hpt (X ω) (Y ω), hφ_nn (X ω) (Y ω)])
  refine ⟨hφ_int, hψ_int, ?_⟩
  rw [← integral_add hφ_int hψ_int]
  exact (integral_mono (hφ_int.add hψ_int) hg_int fun ω ↦ hpt (X ω) (Y ω)).trans
    (hg_conc.le_map_integral hg_cont isClosed_Ici
      (Eventually.of_forall fun ω ↦ sq_nonneg ‖X ω - Y ω‖) hsq_int hg_int)

/-- **Jensen transfer from spatial concave moduli to $L^2$ moment difference bounds** (cylindrical
Hilbert–Schmidt coefficients). -/
theorem isMomentDiffBoundOn_of_concaveOn
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
    {f : ℝ → H → H} {σ : ℝ → H → (U →L[ℝ] H)} {K : ℝ → ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, Continuous (f t)) (hσ : ∀ t ∈ Icc 0 T, Continuous (σ t))
    (hK_conc : ∀ t ∈ Icc 0 T, ConcaveOn ℝ (Ici 0) (K t))
    (hK_cont : ∀ t ∈ Icc 0 T, ContinuousOn (K t) (Ici 0))
    (hK_mono : ∀ t ∈ Icc 0 T, MonotoneOn (K t) (Ici 0))
    (hpt : ∀ t ∈ Icc 0 T, ∀ x y : H,
      ‖f t x - f t y‖ ^ 2 + (σ t x - σ t y).hilbertSchmidtNorm ^ 2 ≤ K t (‖x - y‖ ^ 2)) :
    IsMomentDiffBoundOn P T f σ K := fun t ht _ _ hX hY ↦
  moment_pair_of_concaveOn
    (fun x y ↦ ‖f t x - f t y‖ ^ 2) (fun x y ↦ (σ t x - σ t y).hilbertSchmidtNorm ^ 2) (K t)
    (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ sq_nonneg _)
    (fun _ _ ↦ aestronglyMeasurable_norm_sub_sq (hf t ht))
    (fun _ _ hX' hY' ↦ aestronglyMeasurable_hilbertSchmidtNorm_sq
      (((hσ t ht).comp_aestronglyMeasurable hX').sub ((hσ t ht).comp_aestronglyMeasurable hY')))
    (hK_conc t ht) (hK_cont t ht) (hK_mono t ht) (hpt t ht) hX hY

/-- **Jensen transfer from spatial concave moduli to $L^2$ moment difference bounds** (scalar-noise
coefficients). -/
theorem isScalarMomentDiffBoundOn_of_concaveOn [NormedAddCommGroup H]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {f σ : ℝ → H → H} {K : ℝ → ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, Continuous (f t)) (hσ : ∀ t ∈ Icc 0 T, Continuous (σ t))
    (hK_conc : ∀ t ∈ Icc 0 T, ConcaveOn ℝ (Ici 0) (K t))
    (hK_cont : ∀ t ∈ Icc 0 T, ContinuousOn (K t) (Ici 0))
    (hK_mono : ∀ t ∈ Icc 0 T, MonotoneOn (K t) (Ici 0))
    (hpt : ∀ t ∈ Icc 0 T, ∀ x y : H,
      ‖f t x - f t y‖ ^ 2 + ‖σ t x - σ t y‖ ^ 2 ≤ K t (‖x - y‖ ^ 2)) :
    IsScalarMomentDiffBoundOn P T f σ K := fun t ht _ _ hX hY ↦
  moment_pair_of_concaveOn (fun x y ↦ ‖f t x - f t y‖ ^ 2) (fun x y ↦ ‖σ t x - σ t y‖ ^ 2) (K t)
    (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ sq_nonneg _)
    (fun _ _ ↦ aestronglyMeasurable_norm_sub_sq (hf t ht))
    (fun _ _ ↦ aestronglyMeasurable_norm_sub_sq (hσ t ht))
    (hK_conc t ht) (hK_cont t ht) (hK_mono t ht) (hpt t ht) hX hY

/-- **Equivalence of linear $L^2$ difference bounds and spatial Lipschitz bounds** (cylindrical
Hilbert–Schmidt coefficients). -/
theorem isMomentDiffBoundOn_linear_iff_lipschitz
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {T M : ℝ}
    {f : ℝ → H → H} {σ : ℝ → H → (U →L[ℝ] H)}
    (hf : ∀ t ∈ Icc 0 T, Continuous (f t)) (hσ : ∀ t ∈ Icc 0 T, Continuous (σ t)) :
    IsMomentDiffBoundOn P T f σ (fun _ u ↦ M * u) ↔
      ∀ t ∈ Icc 0 T, ∀ x y : H,
        ‖f t x - f t y‖ ^ 2 + (σ t x - σ t y).hilbertSchmidtNorm ^ 2 ≤ M * ‖x - y‖ ^ 2 := by
  refine ⟨fun h t ht x y ↦ by
    simpa [integral_const, probReal_univ] using
      (h t ht (fun _ ↦ x) (fun _ ↦ y) (memLp_const x) (memLp_const y)).2.2, fun hpt ↦ ?_⟩
  by_cases hM : 0 ≤ M
  · exact isMomentDiffBoundOn_of_concaveOn hf hσ (fun _ _ ↦ (concaveOn_id (convex_Ici 0)).smul hM)
      (fun _ _ ↦ (continuous_const.mul continuous_id).continuousOn)
      (fun _ _ _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hM) hpt
  · push Not at hM; intro t ht X Y _ _
    have hsub : ∀ x y : H, x = y := fun x y ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [hpt t ht x y, sq_nonneg ‖f t x - f t y‖,
        sq_nonneg (σ t x - σ t y).hilbertSchmidtNorm, sq_nonneg ‖x - y‖])))
    simp [fun ω ↦ hsub (X ω) (Y ω)]

/-- **Equivalence of linear $L^2$ difference bounds and spatial Lipschitz bounds** (scalar-noise
coefficients). -/
theorem isScalarMomentDiffBoundOn_linear_iff_lipschitz [NormedAddCommGroup H]
    {P : Measure Ω} [IsProbabilityMeasure P] {T M : ℝ} {f σ : ℝ → H → H}
    (hf : ∀ t ∈ Icc 0 T, Continuous (f t)) (hσ : ∀ t ∈ Icc 0 T, Continuous (σ t)) :
    IsScalarMomentDiffBoundOn P T f σ (fun _ u ↦ M * u) ↔
      ∀ t ∈ Icc 0 T, ∀ x y : H,
        ‖f t x - f t y‖ ^ 2 + ‖σ t x - σ t y‖ ^ 2 ≤ M * ‖x - y‖ ^ 2 := by
  refine ⟨fun h t ht x y ↦ by
    simpa [integral_const, probReal_univ] using
      (h t ht (fun _ ↦ x) (fun _ ↦ y) (memLp_const x) (memLp_const y)).2.2, fun hpt ↦ ?_⟩
  by_cases hM : 0 ≤ M
  · exact isScalarMomentDiffBoundOn_of_concaveOn hf hσ
      (fun _ _ ↦ (concaveOn_id (convex_Ici 0)).smul hM)
      (fun _ _ ↦ (continuous_const.mul continuous_id).continuousOn)
      (fun _ _ _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hM) hpt
  · push Not at hM; intro t ht X Y _ _
    have hsub : ∀ x y : H, x = y := fun x y ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [hpt t ht x y, sq_nonneg ‖f t x - f t y‖, sq_nonneg ‖σ t x - σ t y‖,
        sq_nonneg ‖x - y‖])))
    simp [fun ω ↦ hsub (X ω) (Y ω)]

/-- **Separable concave Osgood modulus transfer** (cylindrical Hilbert–Schmidt coefficients). -/
theorem isMomentDiffBoundOn_mul_of_concaveOn_osgood
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
    {f : ℝ → H → H} {σ : ℝ → H → (U →L[ℝ] H)} {m ρ : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, Continuous (f t)) (hσ : ∀ t ∈ Icc 0 T, Continuous (σ t))
    (hm₀ : ∀ t ∈ Icc 0 T, 0 ≤ m t) (hρ_osg : ODE.IsOsgoodModulus ρ)
    (hρ_conc : ConcaveOn ℝ (Ici 0) ρ)
    (hpt : ∀ t ∈ Icc 0 T, ∀ x y : H,
      ‖f t x - f t y‖ ^ 2 + (σ t x - σ t y).hilbertSchmidtNorm ^ 2 ≤ m t * ρ (‖x - y‖ ^ 2)) :
    IsMomentDiffBoundOn P T f σ (fun t u ↦ m t * ρ u) :=
  isMomentDiffBoundOn_of_concaveOn hf hσ
    (fun t ht ↦ hρ_conc.smul (hm₀ t ht)) (fun _ _ ↦ continuousOn_const.mul hρ_osg.1)
    (fun t ht _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left (hρ_osg.2.1 ha hb hab) (hm₀ t ht)) hpt

/-- **Separable concave Osgood modulus transfer** (scalar-noise coefficients). -/
theorem isScalarMomentDiffBoundOn_mul_of_concaveOn_osgood [NormedAddCommGroup H]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} {f σ : ℝ → H → H} {m ρ : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 T, Continuous (f t)) (hσ : ∀ t ∈ Icc 0 T, Continuous (σ t))
    (hm₀ : ∀ t ∈ Icc 0 T, 0 ≤ m t) (hρ_osg : ODE.IsOsgoodModulus ρ)
    (hρ_conc : ConcaveOn ℝ (Ici 0) ρ)
    (hpt : ∀ t ∈ Icc 0 T, ∀ x y : H,
      ‖f t x - f t y‖ ^ 2 + ‖σ t x - σ t y‖ ^ 2 ≤ m t * ρ (‖x - y‖ ^ 2)) :
    IsScalarMomentDiffBoundOn P T f σ (fun t u ↦ m t * ρ u) :=
  isScalarMomentDiffBoundOn_of_concaveOn hf hσ
    (fun t ht ↦ hρ_conc.smul (hm₀ t ht)) (fun _ _ ↦ continuousOn_const.mul hρ_osg.1)
    (fun t ht _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left (hρ_osg.2.1 ha hb hab) (hm₀ t ht)) hpt

end LipschitzAndConcaveJensen

/-! ### Clamped logarithmic-power Osgood moduli -/

section LogPowModulus

/-- The **clamped logarithmic-power modulus** of exponent $\theta \in \mathbb{R}$, equal to $0$ on
$(-\infty, 0]$, $u (-\log u)^\theta$ on $(0, e^{-1})$, and $e^{-1}$ on $[e^{-1}, \infty)$. -/
noncomputable def logPowModulus (θ u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u < Real.exp (-1) then u * (-Real.log u) ^ θ else Real.exp (-1)

/-- Definitional formula for `logPowModulus`. -/
theorem logPowModulus_def (θ u : ℝ) :
    logPowModulus θ u =
      (if u ≤ 0 then 0 else if u < Real.exp (-1) then u * (-Real.log u) ^ θ else Real.exp (-1)) :=
  rfl

/-- Evaluation of `logPowModulus` at $0$. -/
@[simp, grind =]
theorem logPowModulus_zero (θ : ℝ) : logPowModulus θ 0 = 0 := by simp [logPowModulus]

/-- On $(-\infty, 0]$, `logPowModulus` vanishes identically. -/
theorem logPowModulus_of_nonpos {θ u : ℝ} (hu : u ≤ 0) : logPowModulus θ u = 0 := by
  simp [logPowModulus, hu]

/-- On $(0, e^{-1})$, `logPowModulus θ u = u * (-Real.log u) ^ θ`. -/
theorem logPowModulus_of_Ioo {θ u : ℝ} (hu₀ : 0 < u) (hu₁ : u < Real.exp (-1)) :
    logPowModulus θ u = u * (-Real.log u) ^ θ := by
  rw [logPowModulus_def]; split_ifs <;> linarith

/-- On $[e^{-1}, \infty)$, `logPowModulus` is clamped at $e^{-1}$. -/
theorem logPowModulus_of_ge_exp_neg_one {θ u : ℝ} (hu : Real.exp (-1) ≤ u) :
    logPowModulus θ u = Real.exp (-1) := by
  have hc : 0 < Real.exp (-1) := Real.exp_pos (-1)
  rw [logPowModulus_def]; split_ifs <;> linarith

private lemma neg_log_gt_one_of_lt_exp_neg_one {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < Real.exp (-1)) :
    1 < -Real.log u := by
  have hlog : Real.log u < -1 := by simpa [Real.log_exp] using Real.log_lt_log hu₀ hu₁
  linarith

private lemma logPowModulus_eq_min_clamped (θ u : ℝ) :
    logPowModulus θ u = logPowModulus θ (min u (Real.exp (-1))) := by
  rcases le_or_gt u (Real.exp (-1)) with hle | hgt
  · rw [min_eq_left hle]
  · rw [min_eq_right hgt.le, logPowModulus_of_ge_exp_neg_one hgt.le,
      logPowModulus_of_ge_exp_neg_one le_rfl]

/-- Nonnegativity of `logPowModulus θ u` for all $\theta, u \in \mathbb{R}$. -/
theorem logPowModulus_nonneg (θ u : ℝ) : 0 ≤ logPowModulus θ u := by
  rw [logPowModulus_def]; split_ifs with h₁ h₂
  · exact le_rfl
  · have hu₀ : 0 < u := lt_of_not_ge h₁
    exact mul_nonneg hu₀.le
      (Real.rpow_pos_of_pos (zero_lt_one.trans (neg_log_gt_one_of_lt_exp_neg_one hu₀ h₂)) θ).le
  · exact (Real.exp_pos (-1)).le

/-- Strict positivity of `logPowModulus θ u` for every $u > 0$. -/
theorem logPowModulus_pos {θ u : ℝ} (hu : 0 < u) : 0 < logPowModulus θ u := by
  rw [logPowModulus_def]; split_ifs with h₁ h₂
  · linarith
  · exact mul_pos hu
      (Real.rpow_pos_of_pos (zero_lt_one.trans (neg_log_gt_one_of_lt_exp_neg_one hu h₂)) θ)
  · exact Real.exp_pos (-1)

/-- Uniform upper bound `logPowModulus θ u ≤ e⁻¹` whenever $\theta \le 1$. -/
theorem logPowModulus_le_exp_neg_one {θ : ℝ} (hθ : θ ≤ 1) (u : ℝ) :
    logPowModulus θ u ≤ Real.exp (-1) := by
  rw [logPowModulus_def]; split_ifs with h₁ h₂
  · exact (Real.exp_pos (-1)).le
  · have hu₀ : 0 < u := lt_of_not_ge h₁
    let x : ℝ := -Real.log u
    have hx₁ : 1 < x := neg_log_gt_one_of_lt_exp_neg_one hu₀ h₂
    have hrpow : x ^ θ ≤ x := by simpa using Real.rpow_le_rpow_of_exponent_le hx₁.le hθ
    calc u * x ^ θ ≤ u * x := mul_le_mul_of_nonneg_left hrpow hu₀.le
      _ = Real.exp (-x) * x := by simp [x, Real.exp_log hu₀]
      _ ≤ Real.exp (-x) * Real.exp (x - 1) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x - 1)]) (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  · exact le_rfl

/-- Global continuity of `logPowModulus θ` on $\mathbb{R}$ for $\theta \le 1$. -/
theorem continuous_logPowModulus {θ : ℝ} (hθ : θ ≤ 1) : Continuous (logPowModulus θ) := by
  let c : ℝ := Real.exp (-1)
  have hc_pos : 0 < c := Real.exp_pos (-1)
  have hlim_zero : Tendsto (logPowModulus θ) (𝓝 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ : ℝ := min c (Real.exp (-(4 / ε + 1)))
    filter_upwards [Metric.ball_mem_nhds 0 (lt_min hc_pos (Real.exp_pos _))] with u hu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (logPowModulus_nonneg θ u)]
    rcases le_or_gt u 0 with hu₀ | hu₀
    · rw [logPowModulus_of_nonpos hu₀]; exact hε
    · have hu_lt_δ : u < δ := by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu₀] at hu
      rw [logPowModulus_of_Ioo hu₀ (hu_lt_δ.trans_le (min_le_left _ _))]
      let x : ℝ := -Real.log u
      have hx_gt : 4 / ε + 1 < x := by
        have hlog := Real.log_lt_log hu₀ (hu_lt_δ.trans_le (min_le_right _ _))
        rw [Real.log_exp] at hlog; dsimp only [x]; linarith
      have hx₁ : 1 < x := by have hpos : 0 < 4 / ε := div_pos (by norm_num) hε; linarith
      have hx_pos : 0 < x := zero_lt_one.trans hx₁
      have hrpow : x ^ θ ≤ x := by simpa using Real.rpow_le_rpow_of_exponent_le hx₁.le hθ
      have hsq : x ^ 2 / 4 ≤ Real.exp x := by
        have h2 : (x / 2 + 1) ^ 2 ≤ Real.exp x := by
          calc (x / 2 + 1) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (x / 2)) 2
            _ = Real.exp x := by rw [sq, ← Real.exp_add]; ring_nf
        nlinarith [sq_nonneg x]
      have hu_le : u * x ≤ 4 / x := by
        have hu_exp : u * Real.exp x = 1 := by
          have : Real.exp x = u⁻¹ := by dsimp only [x]; rw [Real.exp_neg, Real.exp_log hu₀]
          rw [this, mul_inv_cancel₀ hu₀.ne']
        rw [le_div_iff₀ hx_pos]; nlinarith [mul_le_mul_of_nonneg_left hsq hu₀.le]
      have h4_lt : 4 / x < ε := by
        rw [div_lt_iff₀ hx_pos]
        have h4 : 4 < ε * (4 / ε + 1) := by field_simp [hε.ne']; linarith
        nlinarith [mul_lt_mul_of_pos_left hx_gt hε]
      exact (mul_le_mul_of_nonneg_left hrpow hu₀.le).trans_lt (hu_le.trans_lt h4_lt)
  rw [continuous_iff_continuousAt]; intro u₀
  rcases lt_trichotomy u₀ 0 with hu₀ | rfl | hu₀
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hu₀] with u hu; exact (logPowModulus_of_nonpos hu.le).symm
  · simpa [ContinuousAt] using hlim_zero
  · have hmin_cont : ContinuousAt (fun u : ℝ ↦ min u c) u₀ := continuousAt_id.min continuousAt_const
    have hmin_pos : 0 < min u₀ c := lt_min hu₀ hc_pos
    have hneg_log_pos : 0 < -Real.log (min u₀ c) := by
      have hle : Real.log (min u₀ c) ≤ -1 := by
        simpa [c] using Real.log_le_log hmin_pos (min_le_right u₀ c)
      linarith
    have hlog_cont : ContinuousAt (fun u : ℝ ↦ -Real.log (min u c)) u₀ :=
      (ContinuousAt.comp (f := fun u : ℝ ↦ min u c)
        (Real.continuousAt_log hmin_pos.ne') hmin_cont).neg
    refine (hmin_cont.mul (hlog_cont.rpow_const (p := θ) (Or.inl hneg_log_pos.ne'))).congr ?_
    filter_upwards [Ioi_mem_nhds hu₀] with u hu
    dsimp only [Pi.mul_apply]
    rcases lt_or_ge u c with hlt | hge
    · rw [logPowModulus_of_Ioo hu hlt, min_eq_left hlt.le]
    · rw [logPowModulus_of_ge_exp_neg_one hge, min_eq_right hge]; simp [c]

private lemma deriv_logPowModulus_Ioo_props {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    DifferentiableOn ℝ (logPowModulus θ) (Ioo 0 (Real.exp (-1))) ∧
      (∀ u ∈ Ioo 0 (Real.exp (-1)), 0 ≤ deriv (logPowModulus θ) u) ∧
      AntitoneOn (deriv (logPowModulus θ)) (Ioo 0 (Real.exp (-1))) := by
  let φ : ℝ → ℝ := fun x ↦ x ^ θ - θ * x ^ (θ - 1)
  have hhas : ∀ u ∈ Ioo 0 (Real.exp (-1)),
      HasDerivAt (logPowModulus θ) (φ (-Real.log u)) u := fun u hu ↦ by
    have hx_pos : 0 < -Real.log u := zero_lt_one.trans (neg_log_gt_one_of_lt_exp_neg_one hu.1 hu.2)
    have hd_rpow : HasDerivAt (fun r : ℝ ↦ (-Real.log r) ^ θ)
        ((-u⁻¹) * θ * (-Real.log u) ^ (θ - 1)) u :=
      ((Real.hasDerivAt_log hu.1.ne').neg).rpow_const (Or.inl hx_pos.ne')
    refine (((hasDerivAt_id u).mul hd_rpow).congr_deriv
      (by dsimp only [id_eq, φ]; field_simp [hu.1.ne']; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with r hr; exact logPowModulus_of_Ioo hr.1 hr.2
  have hφ_cont : ContinuousOn φ (Ici 1) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦
      Or.inl (by dsimp; linarith [mem_Ici.mp hx])).sub
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦
        Or.inl (by dsimp; linarith [mem_Ici.mp hx])))
  have hφ_deriv : ∀ x ∈ Ioi (1 : ℝ),
      HasDerivAt φ (θ * x ^ (θ - 1) - θ * ((θ - 1) * x ^ (θ - 1 - 1))) x := fun x hx ↦
    (Real.hasDerivAt_rpow_const (p := θ) (Or.inl (zero_lt_one.trans hx).ne')).sub
      ((Real.hasDerivAt_rpow_const (p := θ - 1) (Or.inl (zero_lt_one.trans hx).ne')).const_mul θ)
  have hφ_mono : MonotoneOn φ (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hφ_cont
      (fun x hx ↦ (hφ_deriv x (by simpa using hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx; have hx₁ : 1 < x := by simpa using hx
    have hx_pos : 0 < x := zero_lt_one.trans hx₁
    rw [(hφ_deriv x hx₁).deriv, show x ^ (θ - 1) = x ^ (θ - 1 - 1) * x by
      rw [← Real.rpow_add_one hx_pos.ne']; ring_nf,
      show θ * (x ^ (θ - 1 - 1) * x) - θ * ((θ - 1) * x ^ (θ - 1 - 1)) =
        θ * x ^ (θ - 1 - 1) * (x + (1 - θ)) by ring]
    have hp_pos : 0 < x ^ (θ - 1 - 1) := Real.rpow_pos_of_pos hx_pos _
    have h1 : 0 < x + (1 - θ) := by linarith
    positivity
  have hφ_one : 0 ≤ φ 1 := by dsimp only [φ]; simp [hθ₁]
  refine ⟨fun u hu ↦ (hhas u hu).differentiableAt.differentiableWithinAt, fun u hu ↦ ?_,
    fun u₁ hu₁ u₂ hu₂ hu₁₂ ↦ ?_⟩
  · rw [(hhas u hu).deriv]
    have hx₁ := (neg_log_gt_one_of_lt_exp_neg_one hu.1 hu.2).le
    exact hφ_one.trans (hφ_mono self_mem_Ici hx₁ hx₁)
  · rw [(hhas u₁ hu₁).deriv, (hhas u₂ hu₂).deriv]
    exact hφ_mono (neg_log_gt_one_of_lt_exp_neg_one hu₂.1 hu₂.2).le
      (neg_log_gt_one_of_lt_exp_neg_one hu₁.1 hu₁.2).le (neg_le_neg (Real.log_le_log hu₁.1 hu₁₂))

/-- Monotonicity of `logPowModulus θ` on $[0, \infty)$ for $\theta \in (0, 1]$. -/
theorem monotoneOn_logPowModulus {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    MonotoneOn (logPowModulus θ) (Ici 0) := by
  obtain ⟨hdiff, hd_nn, _⟩ := deriv_logPowModulus_Ioo_props hθ₀ hθ₁
  have hmono_Icc : MonotoneOn (logPowModulus θ) (Icc 0 (Real.exp (-1))) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp (-1)))
      (continuous_logPowModulus hθ₁).continuousOn (by rwa [interior_Icc]) (by rwa [interior_Icc])
  intro x hx y hy hxy
  rw [logPowModulus_eq_min_clamped θ x, logPowModulus_eq_min_clamped θ y]
  exact hmono_Icc ⟨le_min hx (Real.exp_pos (-1)).le, min_le_right _ _⟩
    ⟨le_min hy (Real.exp_pos (-1)).le, min_le_right _ _⟩ (min_le_min_right _ hxy)

/-- Concavity of `logPowModulus θ` on $[0, \infty)$ for $\theta \in (0, 1]$. -/
theorem concaveOn_logPowModulus {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    ConcaveOn ℝ (Ici 0) (logPowModulus θ) := by
  obtain ⟨hdiff, _, hd_anti⟩ := deriv_logPowModulus_Ioo_props hθ₀ hθ₁
  let c : ℝ := Real.exp (-1)
  have hc_pos : 0 < c := Real.exp_pos (-1)
  have hconc_Icc : ConcaveOn ℝ (Icc 0 c) (logPowModulus θ) :=
    AntitoneOn.concaveOn_of_deriv (convex_Icc 0 c) (continuous_logPowModulus hθ₁).continuousOn
      (by rwa [interior_Icc]) (by rwa [interior_Icc])
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [logPowModulus_eq_min_clamped θ x, logPowModulus_eq_min_clamped θ y,
    logPowModulus_eq_min_clamped θ (a * x + b * y)]
  have hjen := hconc_Icc.2 ⟨le_min hx hc_pos.le, min_le_right x c⟩
    ⟨le_min hy hc_pos.le, min_le_right y c⟩ ha hb hab
  simp only [smul_eq_mul] at hjen
  refine hjen.trans (monotoneOn_logPowModulus hθ₀ hθ₁
    (add_nonneg (mul_nonneg ha (le_min hx hc_pos.le)) (mul_nonneg hb (le_min hy hc_pos.le)))
    (le_min (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) hc_pos.le)
    (le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left x c) ha)
      (mul_le_mul_of_nonneg_left (min_le_left y c) hb)) ?_))
  calc a * min x c + b * min y c ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_right x c) ha)
          (mul_le_mul_of_nonneg_left (min_le_right y c) hb)
    _ = c := by rw [← add_mul, hab, one_mul]

/-- For every $\theta \in (0, 1]$, `logPowModulus θ` is an Osgood modulus of continuity. -/
theorem isOsgoodModulus_logPowModulus {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    ODE.IsOsgoodModulus (logPowModulus θ) := by
  have hosg_one : ODE.IsOsgoodModulus (logPowModulus 1) := by
    refine ⟨(continuous_logPowModulus le_rfl).continuousOn,
      monotoneOn_logPowModulus zero_lt_one le_rfl, logPowModulus_zero 1,
      fun _ hr ↦ logPowModulus_pos hr, fun δ hδ ↦ ?_⟩
    let η : ℝ := min δ (Real.exp (-2))
    have hη_pos : 0 < η := lt_min hδ (Real.exp_pos (-2))
    have hη_lt_c : η < Real.exp (-1) :=
      (min_le_right δ (Real.exp (-2))).trans_lt (Real.exp_lt_exp.mpr (by norm_num))
    let P : ℝ → ℝ := fun r ↦ -Real.log (-Real.log r)
    have hdiv_η : Tendsto (fun ε ↦ ∫ r in ε..η, (logPowModulus 1 r)⁻¹) (𝓝[>] 0) atTop := by
      have hneg_log := Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      refine ((Real.tendsto_log_atTop.comp hneg_log).atTop_add
        (tendsto_const_nhds (x := P η))).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hη_pos] with ε hε
      have hsub_c : ∀ r ∈ uIcc ε η, r ∈ Ioo 0 (Real.exp (-1)) := fun r hr ↦ by
        rw [uIcc_of_le hε.2.le] at hr; exact ⟨hε.1.trans_le hr.1, hr.2.trans_lt hη_lt_c⟩
      have hdP : ∀ r ∈ uIcc ε η, HasDerivAt P ((logPowModulus 1 r)⁻¹) r := fun r hr ↦ by
        obtain ⟨hr₀, hrc⟩ := hsub_c r hr
        have hx_pos : 0 < -Real.log r :=
          zero_lt_one.trans (neg_log_gt_one_of_lt_exp_neg_one hr₀ hrc)
        have hd1 : HasDerivAt (fun s : ℝ ↦ -Real.log s) (-r⁻¹) r :=
          (Real.hasDerivAt_log hr₀.ne').neg
        exact ((hd1.log hx_pos.ne').neg).congr_deriv (by
          rw [logPowModulus_of_Ioo hr₀ hrc, Real.rpow_one]; field_simp [hr₀.ne', hx_pos.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdP
        (((continuous_logPowModulus le_rfl).continuousOn.inv₀ fun r hr ↦
          (logPowModulus_pos (hsub_c r hr).1).ne').intervalIntegrable)]
      dsimp only [P, Function.comp_apply]; ring
    refine (hdiv_η.atTop_add
      (tendsto_const_nhds (x := ∫ r in η..δ, (logPowModulus 1 r)⁻¹))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simpa only [ODE.bihariPrimitive_def] using ODE.bihariPrimitive_add_adjacent
      (continuous_logPowModulus le_rfl).continuousOn (fun _ hr ↦ logPowModulus_pos hr) hε hη_pos hδ
  refine ODE.IsOsgoodModulus.of_le_on_Ioi
    (continuous_logPowModulus hθ₁).continuousOn (monotoneOn_logPowModulus hθ₀ hθ₁)
    (logPowModulus_zero θ) (fun _ hr ↦ logPowModulus_pos hr)
    hosg_one (Real.exp_pos (-1)) fun r hr ↦ ?_
  rcases hr.2.eq_or_lt with rfl | hlt
  · simp [logPowModulus_of_ge_exp_neg_one le_rfl]
  · rw [logPowModulus_of_Ioo hr.1 hlt, logPowModulus_of_Ioo hr.1 hlt]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (neg_log_gt_one_of_lt_exp_neg_one hr.1 hlt).le hθ₁) hr.1.le

/-- `logPowModulus θ` ($\theta > 0$) is strictly non-Lipschitz at $0$. -/
theorem not_lipschitz_logPowModulus {θ : ℝ} (hθ : 0 < θ) (M : ℝ) :
    ∃ u > 0, M * u < logPowModulus θ u := by
  let B : ℝ := (max M 0 + 1) ^ (1 / θ)
  let N : ℝ := max 2 B
  let u : ℝ := Real.exp (-N)
  have hu_pos : 0 < u := Real.exp_pos (-N)
  refine ⟨u, hu_pos, ?_⟩
  rw [logPowModulus_of_Ioo hu_pos (Real.exp_lt_exp.mpr (by linarith [le_max_left 2 B])),
    show -Real.log u = N by simp [u]]
  have hbase_pos : 0 < max M 0 + 1 := by positivity
  have hpow : max M 0 + 1 ≤ N ^ θ := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le (1 / θ)) (le_max_right 2 B) hθ.le
    dsimp only [B] at h1
    rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hθ.ne', Real.rpow_one] at h1
  nlinarith [mul_lt_mul_of_pos_right
    (lt_of_lt_of_le (by linarith [le_max_left M 0] : M < max M 0 + 1) hpow) hu_pos]

/-- **Exact $L^q$ power transformation bound for `logPowModulus`**. -/
theorem rpow_logPowModulus_rpow_le {θ q w : ℝ} (hθ : 0 < θ) (hq : 1 ≤ q) (hθq : θ * q ≤ 1)
    (hw : 0 ≤ w) : (logPowModulus θ (w ^ (1 / q))) ^ q ≤ logPowModulus (θ * q) w := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hθ_le_one : θ ≤ 1 := by nlinarith
  have hθq_pos : 0 < θ * q := mul_pos hθ hq_pos
  rcases hw.eq_or_lt with rfl | hw_pos
  · rw [Real.zero_rpow (one_div_ne_zero hq_pos.ne'), logPowModulus_zero,
      Real.zero_rpow hq_pos.ne', logPowModulus_zero]
  · rcases lt_or_ge w (Real.exp (-q)) with hw_lt | hw_ge
    · let u : ℝ := w ^ (1 / q)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hw_pos _
      have hu_lt : u < Real.exp (-1) := by
        have hlt := Real.rpow_lt_rpow hw_pos.le hw_lt (one_div_pos.mpr hq_pos)
        rwa [show (Real.exp (-q)) ^ (1 / q) = Real.exp (-1) by
          rw [← Real.exp_mul]; congr 1; field_simp [hq_pos.ne']] at hlt
      have hw_lt_c : w < Real.exp (-1) := hw_lt.trans_le (Real.exp_le_exp.mpr (by linarith))
      rw [logPowModulus_of_Ioo hu_pos hu_lt, logPowModulus_of_Ioo hw_pos hw_lt_c]
      have hx_pos : 0 < -Real.log w :=
        zero_lt_one.trans (neg_log_gt_one_of_lt_exp_neg_one hw_pos hw_lt_c)
      have hlog_u : -Real.log u = (1 / q) * (-Real.log w) := by
        dsimp only [u]; rw [Real.log_rpow hw_pos]; ring
      have hu_q : u ^ q = w := by
        dsimp only [u]; rw [← Real.rpow_mul hw_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hrpow_u : ((-Real.log u) ^ θ) ^ q = (1 / q) ^ (θ * q) * (-Real.log w) ^ (θ * q) := by
        have hlu_pos : 0 < -Real.log u := by rw [hlog_u]; positivity
        rw [← Real.rpow_mul hlu_pos.le, hlog_u, Real.mul_rpow (by positivity) hx_pos.le]
      rw [Real.mul_rpow hu_pos.le
        (Real.rpow_nonneg (zero_lt_one.trans (neg_log_gt_one_of_lt_exp_neg_one hu_pos hu_lt)).le θ),
        hu_q, hrpow_u]
      calc w * ((1 / q) ^ (θ * q) * (-Real.log w) ^ (θ * q))
          = (1 / q) ^ (θ * q) * (w * (-Real.log w) ^ (θ * q)) := by ring
        _ ≤ 1 * (w * (-Real.log w) ^ (θ * q)) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one (by positivity) (div_le_one_of_le₀ hq hq_pos.le) hθq_pos.le)
            (mul_nonneg hw_pos.le (Real.rpow_nonneg hx_pos.le _))
        _ = w * (-Real.log w) ^ (θ * q) := one_mul _
    · have hlhs : (logPowModulus θ (w ^ (1 / q))) ^ q ≤ Real.exp (-q) := by
        have h1 := Real.rpow_le_rpow (logPowModulus_nonneg θ (w ^ (1 / q)))
          (logPowModulus_le_exp_neg_one hθ_le_one (w ^ (1 / q))) hq_pos.le
        rwa [show (Real.exp (-1)) ^ q = Real.exp (-q) by rw [← Real.exp_mul]; ring_nf] at h1
      have hrhs_at : Real.exp (-q) ≤ logPowModulus (θ * q) (Real.exp (-q)) := by
        rcases hq.eq_or_lt with rfl | hq_gt
        · simp [logPowModulus_of_ge_exp_neg_one le_rfl]
        · rw [logPowModulus_of_Ioo (Real.exp_pos (-q)) (Real.exp_lt_exp.mpr (by linarith)),
            Real.log_exp, neg_neg]
          nlinarith [Real.one_le_rpow hq hθq_pos.le, Real.exp_pos (-q)]
      exact hlhs.trans (hrhs_at.trans
        (monotoneOn_logPowModulus hθq_pos hθq (Real.exp_pos (-q)).le hw hw_ge))

/-- **Power-transformed Osgood domination for `logPowModulus`**. -/
theorem exists_osgood_bound_rpow_logPowModulus {θ q : ℝ} (hθ : 0 < θ) (hq : 1 ≤ q)
    (hθq : θ * q ≤ 1) :
    ∃ C > 0, ∀ w ≥ 0, (logPowModulus θ (w ^ (1 / q))) ^ q ≤ C * logPowModulus (θ * q) w :=
  ⟨1, one_pos, fun w hw ↦ by simpa using rpow_logPowModulus_rpow_le hθ hq hθq hw⟩

end LogPowModulus

end Papers.arxiv_1611_07618
