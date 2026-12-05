module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr neighborhoods in
   three-fold difference sets", arXiv:1608.02111 (v1), https://arxiv.org/abs/1608.02111. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_1608_02111.Defs
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Harmonic Analysis and Three-Fold Convolutions on Compact Abelian Groups

This module formalizes the harmonic-analytic identities and quantitative three-fold convolution
estimates on compact abelian groups from John T. Griesmer, *Bohr neighborhoods in three-fold
difference sets* (`arXiv:1608.02111v1`, Section 3.2). Working on an arbitrary additive compact
topological abelian group $Z$ without second-countability assumptions, we transport
`TauCeti.haarProb` and `PontryaginDual.hilbertBasis` from `Multiplicative Z` to $Z$, define
convolutions via Mathlib's `MeasureTheory.convolution`, prove Plancherel's identity, Parseval's
isometry, the convolution formula, associativity and continuity of $L^2$ convolutions, uniform
Fourier series convergence for $h = f * g * g_-$, and prove the quantitative Bohr-neighborhood
lemma (Lemma 3.6).

## Main declarations

- `Papers.arxiv_1608_02111.haarAddProb`, `Papers.arxiv_1608_02111.eq_haarAddProb`: normalized
  additive Haar probability measure on $Z$ and uniqueness.
- `Papers.arxiv_1608_02111.compactFourier`, `Papers.arxiv_1608_02111.compactConv`,
  `Papers.arxiv_1608_02111.compactRealConv`, `Papers.arxiv_1608_02111.negReflect`,
  `Papers.arxiv_1608_02111.compactThreefoldConv`: Fourier transform, convolutions, reflection,
  and three-fold convolution $f * g * g_-$.
- `Papers.arxiv_1608_02111.eqnPlancherel`, `Papers.arxiv_1608_02111.eqnIsometry`,
  `Papers.arxiv_1608_02111.eqnConvolution`, `Papers.arxiv_1608_02111.eqnMinus`,
  `Papers.arxiv_1608_02111.compactConv_assoc`,
  `Papers.arxiv_1608_02111.hasSum_compactThreefoldConv_uniform`: Fourier and convolution API.
- `Papers.arxiv_1608_02111.eqnS1Bound`, `Papers.arxiv_1608_02111.eqnhBound`,
  `Papers.arxiv_1608_02111.eqnRemainderEstimate`,
  `Papers.arxiv_1608_02111.convBohrDim`, `Papers.arxiv_1608_02111.convBohrRadius`,
  `Papers.arxiv_1608_02111.charNhds_compactThreefoldConv_pos_of_integral_ge`,
  `Papers.arxiv_1608_02111.exists_isTopBohrNhds_threefold_conv_pos`: quantitative spectrum,
  supremum, tail, and Bohr-neighborhood bounds for $f * g * g_-$.

## Source correspondence

In `ThreefoldDifferences.tex` (`arXiv:1608.02111v1`, Section 3.2):
lines 149–166 (`haarAddProb`, `compactFourier`, `compactConv`, `compactRealConv`, `negReflect`,
`compactThreefoldConv`, `compactConv_assoc`, `hasSum_compactThreefoldConv_uniform`),
Equation (3.1) (`eqnPlancherel`), Equation (3.2) (`eqnIsometry`),
Equation (3.3) (`eqnConvolution`), Equation (3.4) (`eqnMinus`),
Equation (3.5) (`eqnS1Bound`), Equation (3.6) (`eqnhBound`),
Equation (3.7) (`eqnRemainderEstimate`), and Lemma 3.6
(`convBohrDim`, `convBohrRadius`, `charNhds_compactThreefoldConv_pos_of_integral_ge`,
`exists_uniform_charNhds_compactThreefoldConv_pos`, `exists_isTopBohrNhds_threefold_conv_pos`).

## Formalization notes

In `arXiv:1608.02111v1`, Section 3.2, Equation (3.4) (line 163) writes
$\widehat{g_-} = \overline{\hat{g}}$ for $g_-(z) = g(-z)$ after introducing $f, g \in L^2(m)$ with
complex conjugation in Equation (3.1). For general complex-valued $g \in L^2(m)$,
$\widehat{g_-}(\chi) = \hat{g}(\chi^{-1})$ (`compactFourier_negReflect`) and
$\widehat{\overline{g_-}}(\chi) = \overline{\hat{g}(\chi)}$ (`compactFourier_star_negReflect`),
while $\widehat{g_-} = \overline{\hat{g}}$ fails on `AddCircle (1 : ℝ)` for non-real functions
(`compactFourier_negReflect_ne_star_counterexample`). For real-valued $g$—as in Lemma 3.6
(`g : Z → [0, 1]`)—$\widehat{g_-} = \overline{\hat{g}}$ holds verbatim (`eqnMinus`).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Papers.arxiv_1608_02111

universe u

/-! ### 1. Normalized Additive Haar Probability Measure -/

private def measurableEquivToAdd (Z : Type*) [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] : Multiplicative Z ≃ᵐ Z where
  toEquiv := Multiplicative.toAdd
  measurable_toFun := continuous_toAdd.measurable
  measurable_invFun := continuous_ofAdd.measurable

section HaarAddProb

variable {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

variable (Z) in
/-- Normalized additive Haar probability measure on a compact topological abelian group `Z`. -/
def haarAddProb : Measure Z := (TauCeti.haarProb (Multiplicative Z)).map Multiplicative.toAdd

variable (Z) in
/-- Unfolding lemma for `haarAddProb`. -/
theorem haarAddProb_def :
    haarAddProb Z = (TauCeti.haarProb (Multiplicative Z)).map Multiplicative.toAdd := by rfl

/-- `Multiplicative.toAdd` preserves normalized Haar measure from `Multiplicative Z` to `Z`. -/
theorem measurePreserving_toAdd_haarProb :
    MeasurePreserving Multiplicative.toAdd (TauCeti.haarProb (Multiplicative Z)) (haarAddProb Z) :=
  by exact ⟨continuous_toAdd.measurable, rfl⟩

/-- `Multiplicative.ofAdd` preserves normalized Haar measure from `Z` to `Multiplicative Z`. -/
theorem measurePreserving_ofAdd_haarAddProb :
    MeasurePreserving Multiplicative.ofAdd (haarAddProb Z)
      (TauCeti.haarProb (Multiplicative Z)) := by
  refine ⟨continuous_ofAdd.measurable, ?_⟩
  rw [haarAddProb_def, Measure.map_map continuous_ofAdd.measurable continuous_toAdd.measurable]
  have hid : (Multiplicative.ofAdd : Z → Multiplicative Z) ∘ Multiplicative.toAdd = id := rfl
  rw [hid, Measure.map_id]

instance isProbabilityMeasure_haarAddProb : IsProbabilityMeasure (haarAddProb Z) where
  measure_univ := by
    rw [haarAddProb_def, Measure.map_apply continuous_toAdd.measurable .univ, Set.preimage_univ,
      measure_univ]

instance isAddLeftInvariant_haarAddProb : (haarAddProb Z).IsAddLeftInvariant where
  map_add_left_eq_self z := by
    rw [haarAddProb_def, Measure.map_map (measurable_const_add z) continuous_toAdd.measurable]
    have hcomp : ((z + ·) ∘ (Multiplicative.toAdd : Multiplicative Z → Z)) =
        (Multiplicative.toAdd : Multiplicative Z → Z) ∘ (Multiplicative.ofAdd z * ·) := rfl
    rw [hcomp, ← Measure.map_map continuous_toAdd.measurable
      (measurable_const_mul (Multiplicative.ofAdd z)), map_mul_left_eq_self]

instance isOpenPosMeasure_haarAddProb : (haarAddProb Z).IsOpenPosMeasure where
  open_pos U hU := fun ⟨z, hz⟩ ↦ by
    rw [haarAddProb_def, Measure.map_apply continuous_toAdd.measurable hU.measurableSet]
    exact ((hU.preimage continuous_toAdd).measure_pos (TauCeti.haarProb (Multiplicative Z))
      ⟨Multiplicative.ofAdd z, hz⟩).ne'

instance isAddHaarMeasure_haarAddProb : (haarAddProb Z).IsAddHaarMeasure where
instance isAddRightInvariant_haarAddProb : (haarAddProb Z).IsAddRightInvariant :=
  Measure.isAddRightInvariant_of_isAddHaarMeasure_of_isFiniteMeasure _
instance isNegInvariant_haarAddProb : (haarAddProb Z).IsNegInvariant :=
  Measure.isNegInvariant_of_isAddHaarMeasure_of_isFiniteMeasure _

/-- Every additive Haar probability measure on `Z` coincides with `haarAddProb Z`. -/
theorem eq_haarAddProb (m : Measure Z) [m.IsAddHaarMeasure] [IsProbabilityMeasure m] :
    m = haarAddProb Z :=
  Measure.isAddLeftInvariant_eq_of_measure_univ_eq m (haarAddProb Z) (by simp)

/-- Bochner integrals against `haarAddProb Z` agree with integrals on `Multiplicative Z`. -/
theorem integral_haarAddProb_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Z → E) :
    ∫ z : Z, f z ∂haarAddProb Z =
      ∫ x : Multiplicative Z, f (Multiplicative.toAdd x) ∂TauCeti.haarProb (Multiplicative Z) := by
  exact integral_map_equiv (measurableEquivToAdd Z) f

private lemma integral_complex_ofReal (f : Z → ℝ) :
    ∫ z : Z, (f z : ℂ) ∂haarAddProb Z = ((∫ z : Z, f z ∂haarAddProb Z : ℝ) : ℂ) := integral_ofReal

/-- For every `z : Z`, the reflection-translation `t ↦ z - t` preserves `haarAddProb Z`. -/
theorem measurePreserving_sub_left_haarAddProb (z : Z) :
    MeasurePreserving (fun t : Z ↦ z - t) (haarAddProb Z) (haarAddProb Z) := by
  have heq : (fun t : Z ↦ z - t) = (z + ·) ∘ Neg.neg := funext fun t ↦ sub_eq_add_neg z t
  exact heq ▸ (measurePreserving_add_left (haarAddProb Z) z).comp
    (Measure.measurePreserving_neg (haarAddProb Z))

/-- Negation `z ↦ -z` preserves `haarAddProb Z`. -/
theorem measurePreserving_neg_haarAddProb :
    MeasurePreserving (Neg.neg : Z → Z) (haarAddProb Z) (haarAddProb Z) :=
  Measure.measurePreserving_neg (haarAddProb Z)

/-- Orthogonality of continuous characters under `haarAddProb Z`. -/
theorem integral_haarAddProb_char_eq_ite
    (χ : PontryaginDual (Multiplicative Z)) [Decidable (χ = 1)] :
    ∫ z : Z, (χ (Multiplicative.ofAdd z) : ℂ) ∂haarAddProb Z = if χ = 1 then 1 else 0 := by
  have hcont : Continuous fun z : Z ↦ (χ (Multiplicative.ofAdd z) : ℂ) :=
    continuous_subtype_val.comp ((map_continuous χ).comp continuous_ofAdd)
  rw [haarAddProb_def, integral_map continuous_toAdd.aemeasurable hcont.aestronglyMeasurable]
  exact PontryaginDual.integral_eq_ite χ

private lemma memLp_two_of_continuous {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {f : Z → E} (hf : Continuous f) : MemLp f 2 (haarAddProb Z) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun z ↦ hC z (Set.mem_univ z))

end HaarAddProb

/-! ### 2. Fourier Transform, Convolution, Reflection, and Three-Fold Convolution -/

section CharacterAndReflect

section CharMap
variable {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z]

/-- Continuous complex-valued additive character `z ↦ (χ (Multiplicative.ofAdd z) : ℂ)` on `Z`. -/
def charContinuousMap (χ : PontryaginDual (Multiplicative Z)) : C(Z, ℂ) :=
  (PontryaginDual.toContinuousMap χ).comp ⟨Multiplicative.ofAdd, continuous_ofAdd⟩

/-- Unfolding lemma for `charContinuousMap`. -/
theorem charContinuousMap_def (χ : PontryaginDual (Multiplicative Z)) : charContinuousMap χ =
    (PontryaginDual.toContinuousMap χ).comp ⟨Multiplicative.ofAdd, continuous_ofAdd⟩ := by rfl

/-- Evaluation of `charContinuousMap` at `z : Z`. -/
@[simp, grind =]
theorem charContinuousMap_apply (χ : PontryaginDual (Multiplicative Z)) (z : Z) :
    charContinuousMap χ z = (χ (Multiplicative.ofAdd z) : ℂ) := by
  rw [charContinuousMap_def, ContinuousMap.comp_apply, PontryaginDual.toContinuousMap_apply]; rfl

@[simp]
theorem charContinuousMap_one : charContinuousMap (1 : PontryaginDual (Multiplicative Z)) = 1 := by
  ext z; simp

theorem norm_charContinuousMap_apply (χ : PontryaginDual (Multiplicative Z)) (z : Z) :
    ‖charContinuousMap χ z‖ = 1 := by rw [charContinuousMap_apply]; exact Circle.norm_coe _

theorem norm_charContinuousMap [CompactSpace Z] (χ : PontryaginDual (Multiplicative Z)) :
    ‖charContinuousMap χ‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun z ↦
    (norm_charContinuousMap_apply χ z).le) ?_
  simpa [norm_charContinuousMap_apply] using ContinuousMap.norm_coe_le_norm (charContinuousMap χ) 0
end CharMap

/-- Negation reflection $g_-(z) = g(-z)$. -/
def negReflect {Z α : Type*} [Neg Z] (g : Z → α) (z : Z) : α := g (-z)
/-- Unfolding lemma for `negReflect`. -/
theorem negReflect_def {Z α : Type*} [Neg Z] (g : Z → α) : negReflect g = fun z ↦ g (-z) := by rfl
/-- Pointwise evaluation of `negReflect`. -/
@[simp, grind =]
theorem negReflect_apply {Z α : Type*} [Neg Z] (g : Z → α) (z : Z) : negReflect g z = g (-z) := by
  rfl
@[simp]
theorem negReflect_negReflect {Z α : Type*} [InvolutiveNeg Z] (g : Z → α) :
    negReflect (negReflect g) = g := by ext z; simp

end CharacterAndReflect

section Definitions

variable {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Scalar Fourier transform $\hat{f}(\chi) = \int_Z f(z)\,\overline{\chi(z)}\,dm(z)$ on `Z`. -/
def compactFourier (f : Z → ℂ) (χ : PontryaginDual (Multiplicative Z)) : ℂ :=
  ∫ z : Z, f z * star (χ (Multiplicative.ofAdd z) : ℂ) ∂haarAddProb Z
/-- Unfolding lemma for `compactFourier`. -/
theorem compactFourier_def (f : Z → ℂ) (χ : PontryaginDual (Multiplicative Z)) :
    compactFourier f χ =
      ∫ z : Z, f z * star (χ (Multiplicative.ofAdd z) : ℂ) ∂haarAddProb Z := by rfl

/-- Identification of `compactFourier` with `PontryaginDual.fourierCoeff` on `Multiplicative Z`. -/
theorem compactFourier_eq_fourierCoeff (f : Z → ℂ) (χ : PontryaginDual (Multiplicative Z)) :
    compactFourier f χ = PontryaginDual.fourierCoeff (f ∘ Multiplicative.toAdd) χ := by
  rw [compactFourier_def, integral_haarAddProb_eq, PontryaginDual.fourierCoeff_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

@[simp, grind =]
theorem compactFourier_zero (χ : PontryaginDual (Multiplicative Z)) :
    compactFourier (0 : Z → ℂ) χ = 0 := by simp [compactFourier_def]
@[simp, grind =]
theorem compactFourier_one_apply (f : Z → ℂ) :
    compactFourier f 1 = ∫ z : Z, f z ∂haarAddProb Z := by simp [compactFourier_def]
@[simp]
theorem compactFourier_const_mul (c : ℂ) (f : Z → ℂ) (χ : PontryaginDual (Multiplicative Z)) :
    compactFourier (fun z ↦ c * f z) χ = c * compactFourier f χ := by
  simp only [compactFourier_def, mul_assoc, integral_const_mul]

theorem compactFourier_add {f₁ f₂ : Z → ℂ} (hf₁ : Integrable f₁ (haarAddProb Z))
    (hf₂ : Integrable f₂ (haarAddProb Z)) (χ : PontryaginDual (Multiplicative Z)) :
    compactFourier (f₁ + f₂) χ = compactFourier f₁ χ + compactFourier f₂ χ := by
  rw [compactFourier_eq_fourierCoeff, compactFourier_eq_fourierCoeff,
    compactFourier_eq_fourierCoeff]
  exact PontryaginDual.fourierCoeff_add
    (measurePreserving_toAdd_haarProb.integrable_comp_of_integrable hf₁)
    (measurePreserving_toAdd_haarProb.integrable_comp_of_integrable hf₂) χ

@[simp, grind =]
theorem compactFourier_charContinuousMap (ψ χ : PontryaginDual (Multiplicative Z))
    [Decidable (χ = ψ)] : compactFourier (charContinuousMap ψ) χ = if χ = ψ then 1 else 0 := by
  rw [compactFourier_eq_fourierCoeff]
  have heq : (charContinuousMap ψ : Z → ℂ) ∘ Multiplicative.toAdd =
      PontryaginDual.toContinuousMap ψ := by
    ext x; rw [Function.comp_apply, charContinuousMap_apply, PontryaginDual.toContinuousMap_apply]
    rfl
  rw [heq]; exact PontryaginDual.fourierCoeff_toContinuousMap ψ χ

/-- Every Fourier coefficient of `f` has norm at most `∫ z, ‖f z‖ ∂haarAddProb Z`. -/
theorem norm_compactFourier_le_integral_norm (f : Z → ℂ) (χ : PontryaginDual (Multiplicative Z)) :
    ‖compactFourier f χ‖ ≤ ∫ z : Z, ‖f z‖ ∂haarAddProb Z := by
  rw [compactFourier_def]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
    (Eventually.of_forall fun z ↦ ?_))
  dsimp only; rw [norm_mul, norm_star, Circle.norm_coe, mul_one]

omit [CompactSpace Z] in
private def subLeftMeasEquiv (z : Z) : Z ≃ᵐ Z where
  toFun t := z - t
  invFun t := z - t
  left_inv t := sub_sub_cancel z t
  right_inv t := sub_sub_cancel z t
  measurable_toFun := (continuous_const.sub continuous_id).measurable
  measurable_invFun := (continuous_const.sub continuous_id).measurable

/-- Complex convolution $(f * g)(z) = \int_Z f(t)\,g(z - t)\,dm(t)$ via
`MeasureTheory.convolution` on `Z`. -/
def compactConv (f g : Z → ℂ) : Z → ℂ :=
  MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) (haarAddProb Z)
/-- Unfolding lemma for `compactConv`. -/
theorem compactConv_def (f g : Z → ℂ) :
    compactConv f g =
      MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) (haarAddProb Z) := by rfl
/-- Direct convolution integral formula $(f * g)(z) = \int_Z f(t)\,g(z - t)\,dm(t)$. -/
theorem compactConv_mul_apply (f g : Z → ℂ) (z : Z) :
    compactConv f g z = ∫ t : Z, f t * g (z - t) ∂haarAddProb Z := by rfl
/-- Swapped evaluation of `compactConv`: $(f * g)(z) = \int_Z f(z - t)\,g(t)\,dm(t)$. -/
@[simp, grind =]
theorem compactConv_apply (f g : Z → ℂ) (z : Z) :
    compactConv f g z = ∫ t : Z, f (z - t) * g t ∂haarAddProb Z := by
  rw [compactConv_mul_apply]
  have hmap : (haarAddProb Z).map (subLeftMeasEquiv z) = haarAddProb Z :=
    (measurePreserving_sub_left_haarAddProb z).map_eq
  calc ∫ t : Z, f t * g (z - t) ∂haarAddProb Z
      = ∫ t : Z, f t * g (z - t) ∂((haarAddProb Z).map (subLeftMeasEquiv z)) := by rw [hmap]
    _ = ∫ t : Z, f (z - t) * g (z - (z - t)) ∂haarAddProb Z :=
        integral_map_equiv (subLeftMeasEquiv z) (fun u ↦ f u * g (z - u))
    _ = ∫ t : Z, f (z - t) * g t ∂haarAddProb Z :=
        integral_congr_ae (Eventually.of_forall fun t ↦ by simp)

/-- Real convolution $(f * g)(z) = \int_Z f(t)\,g(z - t)\,dm(t)$ via
`MeasureTheory.convolution` on `Z`. -/
def compactRealConv (f g : Z → ℝ) : Z → ℝ :=
  MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) (haarAddProb Z)
/-- Unfolding lemma for `compactRealConv`. -/
theorem compactRealConv_def (f g : Z → ℝ) :
    compactRealConv f g =
      MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) (haarAddProb Z) := by rfl
/-- Direct convolution integral formula $(f * g)(z) = \int_Z f(t)\,g(z - t)\,dm(t)$. -/
theorem compactRealConv_mul_apply (f g : Z → ℝ) (z : Z) :
    compactRealConv f g z = ∫ t : Z, f t * g (z - t) ∂haarAddProb Z := by rfl
/-- Swapped evaluation of `compactRealConv`: $(f * g)(z) = \int_Z f(z - t)\,g(t)\,dm(t)$. -/
@[simp, grind =]
theorem compactRealConv_apply (f g : Z → ℝ) (z : Z) :
    compactRealConv f g z = ∫ t : Z, f (z - t) * g t ∂haarAddProb Z := by
  rw [compactRealConv_mul_apply]
  have hmap : (haarAddProb Z).map (subLeftMeasEquiv z) = haarAddProb Z :=
    (measurePreserving_sub_left_haarAddProb z).map_eq
  calc ∫ t : Z, f t * g (z - t) ∂haarAddProb Z
      = ∫ t : Z, f t * g (z - t) ∂((haarAddProb Z).map (subLeftMeasEquiv z)) := by rw [hmap]
    _ = ∫ t : Z, f (z - t) * g (z - (z - t)) ∂haarAddProb Z :=
        integral_map_equiv (subLeftMeasEquiv z) (fun u ↦ f u * g (z - u))
    _ = ∫ t : Z, f (z - t) * g t ∂haarAddProb Z :=
        integral_congr_ae (Eventually.of_forall fun t ↦ by simp)

/-- Coercing `compactRealConv f g z` to `ℂ` agrees with `compactConv` of complexified functions. -/
theorem ofReal_compactRealConv (f g : Z → ℝ) (z : Z) : ((compactRealConv f g z : ℝ) : ℂ) =
      compactConv (fun x ↦ (f x : ℂ)) (fun x ↦ (g x : ℂ)) z := by
  rw [compactRealConv_apply, compactConv_apply,
    ← integral_complex_ofReal fun t ↦ f (z - t) * g t]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ Complex.ofReal_mul (f (z - t)) (g t))

/-- Three-fold convolution $h = (f * g) * g_-$ of real-valued functions on `Z`. -/
def compactThreefoldConv (f g : Z → ℝ) (z : Z) : ℝ :=
  compactRealConv (compactRealConv f g) (negReflect g) z
/-- Unfolding lemma for `compactThreefoldConv`. -/
theorem compactThreefoldConv_def (f g : Z → ℝ) :
    compactThreefoldConv f g = compactRealConv (compactRealConv f g) (negReflect g) := by rfl
/-- Pointwise evaluation of `compactThreefoldConv`. -/
@[simp, grind =]
theorem compactThreefoldConv_apply (f g : Z → ℝ) (z : Z) :
    compactThreefoldConv f g z = compactRealConv (compactRealConv f g) (negReflect g) z := by rfl

/-- Coercing `compactThreefoldConv f g z` to `ℂ` agrees with iterated `compactConv`. -/
theorem ofReal_compactThreefoldConv (f g : Z → ℝ) (z : Z) :
    ((compactThreefoldConv f g z : ℝ) : ℂ) = compactConv
      (compactConv (fun x ↦ (f x : ℂ)) (fun x ↦ (g x : ℂ))) (negReflect fun x ↦ (g x : ℂ)) z := by
  rw [compactThreefoldConv_apply, ofReal_compactRealConv]
  congr 1; ext x; exact ofReal_compactRealConv f g x

/-- On any compact abelian group $Z$, `MeasureTheory.convolution` wrt an arbitrary normalized Haar
probability measure `m` agrees with `compactRealConv`. -/
theorem convolution_mul_eq_compactRealConv (m : Measure Z) [m.IsAddHaarMeasure]
    [IsProbabilityMeasure m] (f g : Z → ℝ) :
    MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) m = compactRealConv f g := by
  rw [eq_haarAddProb m]; rfl

/-- On any compact abelian group $Z$, the iterated three-fold `MeasureTheory.convolution` wrt an
arbitrary normalized Haar probability measure `m` agrees with `compactThreefoldConv`. -/
theorem threefold_convolution_mul_eq_compactThreefoldConv (m : Measure Z) [m.IsAddHaarMeasure]
    [IsProbabilityMeasure m] (f g : Z → ℝ) :
    MeasureTheory.convolution
      (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) m)
      (negReflect g) (ContinuousLinearMap.mul ℝ ℝ) m = compactThreefoldConv f g := by
  rw [eq_haarAddProb m]; rfl

end Definitions

/-! ### 3. Plancherel, Parseval, Convolution, Reflection, and Uniform Fourier Series -/

section FourierIdentities

variable {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

private lemma hilbertBasis_inner_toLp {f : Z → ℂ} (hf : MemLp f 2 (haarAddProb Z))
    (χ : PontryaginDual (Multiplicative Z)) :
    ⟪PontryaginDual.hilbertBasis (Multiplicative Z) χ,
      (hf.comp_measurePreserving measurePreserving_toAdd_haarProb).toLp
        (f ∘ Multiplicative.toAdd)⟫_ℂ = compactFourier f χ := by
  let hf' := hf.comp_measurePreserving measurePreserving_toAdd_haarProb
  rw [← HilbertBasis.repr_apply_apply, PontryaginDual.hilbertBasis_repr_apply,
    compactFourier_eq_fourierCoeff, PontryaginDual.fourierCoeff_def,
    PontryaginDual.fourierCoeff_def]
  refine integral_congr_ae ?_; filter_upwards [hf'.coeFn_toLp] with x hx; rw [hx]

/-- **Plancherel's identity (`HasSum` form)**: for $f, g \in L^2(Z)$,
$\sum_{\chi \in \widehat{Z}} \hat{f}(\chi)\,\overline{\hat{g}(\chi)} =
\int_Z f \cdot \bar{g}\,dm$. -/
theorem eqnPlancherel {f g : Z → ℂ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) :
    HasSum (fun χ : PontryaginDual (Multiplicative Z) ↦
        compactFourier f χ * star (compactFourier g χ))
      (∫ z : Z, f z * star (g z) ∂haarAddProb Z) := by
  let hf' := hf.comp_measurePreserving measurePreserving_toAdd_haarProb
  let hg' := hg.comp_measurePreserving measurePreserving_toAdd_haarProb
  let F := hf'.toLp (f ∘ Multiplicative.toAdd); let G := hg'.toLp (g ∘ Multiplicative.toAdd)
  have hparseval := (PontryaginDual.hilbertBasis (Multiplicative Z)).hasSum_inner_mul_inner G F
  have hinner : ⟪G, F⟫_ℂ = ∫ z : Z, f z * star (g z) ∂haarAddProb Z := by
    rw [L2.inner_def, integral_haarAddProb_eq]; refine integral_congr_ae ?_
    filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with x hxF hxG
    rw [hxF, hxG, RCLike.inner_apply, Function.comp_apply, Function.comp_apply,
      ← Complex.star_def, mul_comm]
  have hterm : ∀ χ : PontryaginDual (Multiplicative Z),
      ⟪G, PontryaginDual.hilbertBasis (Multiplicative Z) χ⟫_ℂ *
        ⟪PontryaginDual.hilbertBasis (Multiplicative Z) χ, F⟫_ℂ =
      compactFourier f χ * star (compactFourier g χ) := fun χ ↦ by
    rw [← inner_conj_symm, hilbertBasis_inner_toLp hf χ, hilbertBasis_inner_toLp hg χ,
      Complex.star_def, mul_comm]
  rw [hinner] at hparseval; simpa only [hterm] using hparseval

/-- **Plancherel's identity (`tsum` form)** on $L^2(Z)$. -/
theorem tsum_compactFourier_mul_star {f g : Z → ℂ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) :
    (∑' χ : PontryaginDual (Multiplicative Z), compactFourier f χ * star (compactFourier g χ)) =
      ∫ z : Z, f z * star (g z) ∂haarAddProb Z := (eqnPlancherel hf hg).tsum_eq

/-- **Parseval's isometry (`HasSum` form)**: for $f \in L^2(Z)$,
$\sum_{\chi \in \widehat{Z}} \|\hat{f}(\chi)\|^2 = \int_Z \|f(z)\|^2\,dm(z)$. -/
theorem eqnIsometry {f : Z → ℂ} (hf : MemLp f 2 (haarAddProb Z)) :
    HasSum (fun χ : PontryaginDual (Multiplicative Z) ↦ ‖compactFourier f χ‖ ^ 2)
      (∫ z : Z, ‖f z‖ ^ 2 ∂haarAddProb Z) := by
  have hplan := eqnPlancherel hf hf
  have hint : ∫ z : Z, f z * star (f z) ∂haarAddProb Z =
      ((∫ z : Z, ‖f z‖ ^ 2 ∂haarAddProb Z : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal fun z ↦ ‖f z‖ ^ 2]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hterm : ∀ χ : PontryaginDual (Multiplicative Z),
      compactFourier f χ * star (compactFourier f χ) =
        ((‖compactFourier f χ‖ ^ 2 : ℝ) : ℂ) := fun χ ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hint] at hplan; simp_rw [hterm] at hplan; exact Complex.hasSum_ofReal.mp hplan

/-- Square-summability of the Fourier transform of any $f \in L^2(Z)$. -/
theorem summable_norm_sq_compactFourier {f : Z → ℂ} (hf : MemLp f 2 (haarAddProb Z)) :
    Summable fun χ : PontryaginDual (Multiplicative Z) ↦ ‖compactFourier f χ‖ ^ 2 :=
  (eqnIsometry hf).summable

/-- **Parseval's isometry (`tsum` form)** on $L^2(Z)$. -/
theorem tsum_norm_sq_compactFourier {f : Z → ℂ} (hf : MemLp f 2 (haarAddProb Z)) :
    (∑' χ : PontryaginDual (Multiplicative Z), ‖compactFourier f χ‖ ^ 2) =
      ∫ z : Z, ‖f z‖ ^ 2 ∂haarAddProb Z := (eqnIsometry hf).tsum_eq

private lemma integrable_and_norm_compactConv_le {u g : Z → ℂ}
    (hu : MemLp u 2 (haarAddProb Z)) (hg : MemLp g 2 (haarAddProb Z)) (z : Z) :
    Integrable (fun t : Z ↦ u (z - t) * g t) (haarAddProb Z) ∧ ‖compactConv u g z‖ ≤
      (eLpNorm u 2 (haarAddProb Z)).toReal * (eLpNorm g 2 (haarAddProb Z)).toReal := by
  have hu_sub : MemLp (fun t : Z ↦ star (u (z - t))) 2 (haarAddProb Z) :=
    hu.star.comp_measurePreserving (measurePreserving_sub_left_haarAddProb z)
  let U := hu_sub.toLp (fun t ↦ star (u (z - t))); let G := hg.toLp g
  have hae_eq : (fun t : Z ↦ ⟪(U : Z → ℂ) t, (G : Z → ℂ) t⟫_ℂ) =ᵐ[haarAddProb Z]
      fun t : Z ↦ u (z - t) * g t := by
    filter_upwards [hu_sub.coeFn_toLp, hg.coeFn_toLp] with t htU htG
    rw [htU, htG, RCLike.inner_apply, ← Complex.star_def, star_star, mul_comm]
  have hinner : ⟪U, G⟫_ℂ = compactConv u g z := by
    rw [L2.inner_def, compactConv_apply]; exact integral_congr_ae hae_eq
  have hU_norm : ‖U‖ = (eLpNorm u 2 (haarAddProb Z)).toReal := by
    rw [Lp.norm_toLp]; congr 1
    exact (eLpNorm_comp_measurePreserving hu.star.aestronglyMeasurable
      (measurePreserving_sub_left_haarAddProb z)).trans
      (eLpNorm_congr_norm_ae hu.star.aestronglyMeasurable hu.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ norm_star (u t)))
  have hG_norm : ‖G‖ = (eLpNorm g 2 (haarAddProb Z)).toReal := Lp.norm_toLp g hg
  refine ⟨(L2.integrable_inner U G).congr hae_eq, ?_⟩
  rw [← hinner, ← hU_norm, ← hG_norm]; exact norm_inner_le_norm U G

/-- Convolving `charContinuousMap ψ` against `g` scales it by `compactFourier g ψ`. -/
theorem compactConv_charContinuousMap_left (ψ : PontryaginDual (Multiplicative Z))
    (g : Z → ℂ) (z : Z) :
    compactConv (charContinuousMap ψ) g z = compactFourier g ψ * charContinuousMap ψ z := by
  rw [compactConv_apply, compactFourier_def, charContinuousMap_apply, mul_comm,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
  have hsub : Multiplicative.ofAdd (z - t) =
      Multiplicative.ofAdd z * (Multiplicative.ofAdd t)⁻¹ := by
    rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg]
  rw [charContinuousMap_apply, hsub, MulHomClass.map_mul, map_inv, Circle.coe_mul,
    Circle.coe_inv_eq_conj, ← Complex.star_def]; ring

/-- Absolute summability of `χ ↦ ‖compactFourier f χ * compactFourier g χ‖` for
$f, g \in L^2(Z)$. -/
theorem summable_norm_compactFourier_mul {f g : Z → ℂ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) :
    Summable fun χ : PontryaginDual (Multiplicative Z) ↦
      ‖compactFourier f χ * compactFourier g χ‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun χ ↦ ?_)
    (((summable_norm_sq_compactFourier hf).add (summable_norm_sq_compactFourier hg)).div_const 2)
  rw [norm_mul]; nlinarith [sq_nonneg (‖compactFourier f χ‖ - ‖compactFourier g χ‖)]

private def compactFourierCLM (χ : PontryaginDual (Multiplicative Z)) : C(Z, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ compactFourier u χ
      map_add' := fun u v ↦ compactFourier_add
        (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) χ
      map_smul' := fun c u ↦ compactFourier_const_mul c u χ }
    1 (fun u ↦ by
      change ‖compactFourier u χ‖ ≤ 1 * ‖u‖; rw [one_mul, compactFourier_eq_fourierCoeff]
      refine (PontryaginDual.norm_fourierCoeff_continuousMap_le
        (u.comp ⟨Multiplicative.toAdd, continuous_toAdd⟩) χ).trans ?_
      exact (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun x ↦
        ContinuousMap.norm_coe_le_norm u (Multiplicative.toAdd x))

private lemma finset_sum_memLp_and_conv (A : Finset (PontryaginDual (Multiplicative Z)))
    (c : PontryaginDual (Multiplicative Z) → ℂ) {g : Z → ℂ}
    (hg : MemLp g 2 (haarAddProb Z)) (z : Z) :
    MemLp (fun w : Z ↦ ∑ ψ ∈ A, c ψ * charContinuousMap ψ w) 2 (haarAddProb Z) ∧
      compactConv (fun w : Z ↦ ∑ ψ ∈ A, c ψ * charContinuousMap ψ w) g z =
        ∑ ψ ∈ A, (c ψ * compactFourier g ψ) * charContinuousMap ψ z := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [compactConv_apply]⟩
  | @insert ψ₀ B hψ₀ ih =>
    have hψ₀_lp : MemLp (fun w : Z ↦ c ψ₀ * charContinuousMap ψ₀ w) 2 (haarAddProb Z) :=
      (memLp_two_of_continuous (charContinuousMap ψ₀).continuous).const_mul (c ψ₀)
    have hsum_eq : (fun w : Z ↦ ∑ ψ ∈ insert ψ₀ B, c ψ * charContinuousMap ψ w) =
        (fun w : Z ↦ c ψ₀ * charContinuousMap ψ₀ w) +
          fun w : Z ↦ ∑ ψ ∈ B, c ψ * charContinuousMap ψ w := by
      ext w; simp [Finset.sum_insert hψ₀]
    refine ⟨hsum_eq ▸ hψ₀_lp.add ih.1, ?_⟩
    rw [Finset.sum_insert hψ₀, ← ih.2, compactConv_apply]
    have hadd_int : (fun t : Z ↦ (∑ ψ ∈ insert ψ₀ B, c ψ * charContinuousMap ψ (z - t)) * g t) =
        fun t : Z ↦ (c ψ₀ * charContinuousMap ψ₀ (z - t)) * g t +
          (∑ ψ ∈ B, c ψ * charContinuousMap ψ (z - t)) * g t := by
      ext t; simp [Finset.sum_insert hψ₀, add_mul]
    rw [hadd_int, integral_add (integrable_and_norm_compactConv_le hψ₀_lp hg z).1
      (integrable_and_norm_compactConv_le ih.1 hg z).1]
    congr 1
    · have hsc : (∫ t : Z, c ψ₀ * charContinuousMap ψ₀ (z - t) * g t ∂haarAddProb Z) =
          c ψ₀ * compactConv (charContinuousMap ψ₀) g z := by
        rw [compactConv_apply, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      rw [hsc, compactConv_charContinuousMap_left, mul_assoc]
    · exact (compactConv_apply (fun w ↦ ∑ ψ ∈ B, c ψ * charContinuousMap ψ w) g z).symm

private lemma exists_continuousMap_compactConv {f g : Z → ℂ}
    (hf : MemLp f 2 (haarAddProb Z)) (hg : MemLp g 2 (haarAddProb Z)) :
    ∃ S : C(Z, ℂ), (∀ z : Z, compactConv f g z = S z) ∧
      HasSum (fun χ : PontryaginDual (Multiplicative Z) ↦
        (compactFourier f χ * compactFourier g χ) • charContinuousMap χ) S := by
  have hsum_C : Summable fun χ : PontryaginDual (Multiplicative Z) ↦
      (compactFourier f χ * compactFourier g χ) • charContinuousMap (Z := Z) χ := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun χ ↦ ?_)
      (summable_norm_compactFourier_mul hf hg))
    rw [norm_smul, norm_charContinuousMap (Z := Z) χ, mul_one]
  refine ⟨∑' χ, (compactFourier f χ * compactFourier g χ) • charContinuousMap χ, ?_, hsum_C.hasSum⟩
  intro z
  have heval_S : HasSum (fun χ : PontryaginDual (Multiplicative Z) ↦
      (compactFourier f χ * compactFourier g χ) * charContinuousMap χ z)
      ((∑' χ, (compactFourier f χ * compactFourier g χ) • charContinuousMap χ : C(Z, ℂ)) z) := by
    simpa [ContinuousMap.evalCLM_apply] using (ContinuousMap.evalCLM ℂ z).hasSum hsum_C.hasSum
  suffices hconv_z : HasSum (fun χ : PontryaginDual (Multiplicative Z) ↦
      (compactFourier f χ * compactFourier g χ) * charContinuousMap χ z)
      (compactConv f g z) from hconv_z.unique heval_S
  let hf' := hf.comp_measurePreserving measurePreserving_toAdd_haarProb
  let F_lp := hf'.toLp (f ∘ Multiplicative.toAdd)
  have hF_coeff : ∀ ψ : PontryaginDual (Multiplicative Z),
      PontryaginDual.fourierCoeff F_lp ψ = compactFourier f ψ := fun ψ ↦ by
    rw [← PontryaginDual.hilbertBasis_repr_apply, HilbertBasis.repr_apply_apply]
    exact hilbertBasis_inner_toLp hf ψ
  have hL2_tendsto : Tendsto (fun A : Finset (PontryaginDual (Multiplicative Z)) ↦
      ‖F_lp - ∑ ψ ∈ A, compactFourier f ψ • PontryaginDual.toLp ψ‖) atTop (nhds 0) := by
    have hhas := PontryaginDual.hasSum_fourierCoeff_toLp F_lp; simp_rw [hF_coeff] at hhas
    rw [HasSum, tendsto_iff_norm_sub_tendsto_zero] at hhas; simpa [norm_sub_rev] using hhas
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun A ↦ ?_)
    ((hL2_tendsto.mul_const (eLpNorm g 2 (haarAddProb Z)).toReal).trans (by simp))
  have hsum_ae : ((∑ ψ ∈ A, compactFourier f ψ • PontryaginDual.toLp ψ :
      Lp ℂ 2 (TauCeti.haarProb (Multiplicative Z))) : Multiplicative Z → ℂ) =ᵐ[
      TauCeti.haarProb (Multiplicative Z)] fun x : Multiplicative Z ↦ ∑ ψ ∈ A,
        compactFourier f ψ * charContinuousMap ψ (Multiplicative.toAdd x) := by
    classical
    induction A using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (TauCeti.haarProb (Multiplicative Z))] with x hx
      rw [Finset.sum_empty, Finset.sum_empty, hx]; rfl
    | @insert ψ₀ B hψ₀ ih =>
      rw [Finset.sum_insert hψ₀]
      filter_upwards [Lp.coeFn_add (compactFourier f ψ₀ • PontryaginDual.toLp ψ₀)
        (∑ ψ ∈ B, compactFourier f ψ • PontryaginDual.toLp ψ),
        Lp.coeFn_smul (compactFourier f ψ₀) (PontryaginDual.toLp ψ₀),
        PontryaginDual.coeFn_toLp ψ₀, ih] with x hx_add hx_smul hx_ψ₀ hx_B
      dsimp only [Pi.add_apply, Pi.smul_apply] at hx_add hx_smul ⊢
      rw [hx_add, hx_smul, smul_eq_mul, hx_ψ₀, hx_B, Finset.sum_insert hψ₀,
        charContinuousMap_apply, ofAdd_toAdd]
  let P_A : Z → ℂ := fun w ↦ ∑ ψ ∈ A, compactFourier f ψ * charContinuousMap ψ w
  obtain ⟨hP_memLp, hP_conv⟩ := finset_sum_memLp_and_conv A (compactFourier f) hg z
  have hsub_conv : ∑ ψ ∈ A, (compactFourier f ψ * compactFourier g ψ) * charContinuousMap ψ z -
      compactConv f g z = -compactConv (f - P_A) g z := by
    rw [← hP_conv, compactConv_apply, compactConv_apply, compactConv_apply, ← neg_sub,
      ← integral_sub (integrable_and_norm_compactConv_le hf hg z).1
        (integrable_and_norm_compactConv_le hP_memLp hg z).1]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [hsub_conv, norm_neg]
  have hcs := (integrable_and_norm_compactConv_le (hf.sub hP_memLp) hg z).2
  suffices hnorm_eq : (eLpNorm (f - P_A) 2 (haarAddProb Z)).toReal =
      ‖F_lp - ∑ ψ ∈ A, compactFourier f ψ • PontryaginDual.toLp ψ‖ from hnorm_eq ▸ hcs
  have hdiff_mp : eLpNorm (f - P_A) 2 (haarAddProb Z) =
      eLpNorm ((f - P_A) ∘ Multiplicative.toAdd) 2 (TauCeti.haarProb (Multiplicative Z)) :=
    (eLpNorm_comp_measurePreserving (hf.sub hP_memLp).aestronglyMeasurable
      measurePreserving_toAdd_haarProb).symm
  have hae_diff : ((F_lp - ∑ ψ ∈ A, compactFourier f ψ • PontryaginDual.toLp ψ :
      Lp ℂ 2 (TauCeti.haarProb (Multiplicative Z))) : Multiplicative Z → ℂ) =ᵐ[
      TauCeti.haarProb (Multiplicative Z)] (f - P_A) ∘ Multiplicative.toAdd := by
    filter_upwards [Lp.coeFn_sub F_lp (∑ ψ ∈ A, compactFourier f ψ • PontryaginDual.toLp ψ),
      hf'.coeFn_toLp, hsum_ae] with x hx_sub hxF hxS
    rw [Pi.sub_apply] at hx_sub; rw [hx_sub, hxF, hxS]; rfl
  rw [hdiff_mp, Lp.norm_def, eLpNorm_congr_ae hae_diff]

/-- **Continuity of $L^2$ convolution**: for any $f, g \in L^2(Z)$, `compactConv f g` is continuous
everywhere on `Z` (with no second-countability assumption on `Z`). -/
theorem continuous_compactConv {f g : Z → ℂ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) : Continuous (compactConv f g) := by
  obtain ⟨S, hS_eq, -⟩ := exists_continuousMap_compactConv hf hg
  exact funext hS_eq ▸ S.continuous

/-- **Uniform Fourier expansion of $L^2$ convolution** in `C(Z, ℂ)`. -/
theorem hasSum_compactConv_uniform {f g : Z → ℂ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) :
    HasSum (fun χ : PontryaginDual (Multiplicative Z) ↦
        (compactFourier f χ * compactFourier g χ) • charContinuousMap χ)
      ⟨compactConv f g, continuous_compactConv hf hg⟩ := by
  obtain ⟨S, hS_eq, hS_sum⟩ := exists_continuousMap_compactConv hf hg
  have heq : (⟨compactConv f g, continuous_compactConv hf hg⟩ : C(Z, ℂ)) = S := by
    ext z; exact hS_eq z
  exact heq ▸ hS_sum

/-- **Convolution-multiplication identity**: for $f, g \in L^2(Z)$ and $\chi \in \widehat{Z}$,
$\widehat{f * g}(\chi) = \hat{f}(\chi)\,\hat{g}(\chi)$. -/
theorem eqnConvolution {f g : Z → ℂ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) (χ : PontryaginDual (Multiplicative Z)) :
    compactFourier (compactConv f g) χ = compactFourier f χ * compactFourier g χ := by
  classical
  have hclm := (compactFourierCLM χ).hasSum (hasSum_compactConv_uniform hf hg)
  have hterm : ∀ ψ : PontryaginDual (Multiplicative Z),
      compactFourierCLM χ ((compactFourier f ψ * compactFourier g ψ) • charContinuousMap ψ) =
        if ψ = χ then compactFourier f χ * compactFourier g χ else 0 := fun ψ ↦ by
    rw [map_smul, smul_eq_mul]
    change (compactFourier f ψ * compactFourier g ψ) * compactFourier (charContinuousMap ψ) χ = _
    rw [compactFourier_charContinuousMap]
    by_cases h : ψ = χ
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm] at hclm
  exact hclm.unique (hasSum_ite_eq χ (compactFourier f χ * compactFourier g χ))

/-- Fourier transform of `negReflect g` for complex-valued `g`:
$\widehat{g_-}(\chi) = \hat{g}(\chi^{-1})$. -/
theorem compactFourier_negReflect (g : Z → ℂ) (χ : PontryaginDual (Multiplicative Z)) :
    compactFourier (negReflect g) χ = compactFourier g χ⁻¹ := by
  rw [compactFourier_def, compactFourier_def, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [negReflect_apply, neg_neg, ofAdd_neg, map_inv, PontryaginDual.inv_apply]

/-- Fourier transform of the conjugate-reflection $z \mapsto \overline{g(-z)}$:
$\widehat{\overline{g_-}}(\chi) = \overline{\hat{g}(\chi)}$. -/
theorem compactFourier_star_negReflect (g : Z → ℂ) (χ : PontryaginDual (Multiplicative Z)) :
    compactFourier (fun z ↦ star (negReflect g z)) χ = star (compactFourier g χ) := by
  rw [compactFourier_def, compactFourier_def, ← integral_neg_eq_self, Complex.star_def,
    ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
  rw [negReflect_apply, neg_neg, ofAdd_neg, map_inv, Circle.coe_inv_eq_conj, map_mul]

/-- **Reflection identity for real-valued functions**:
$\widehat{g_-}(\chi) = \overline{\hat{g}(\chi)}$. -/
theorem eqnMinus (g : Z → ℝ) (χ : PontryaginDual (Multiplicative Z)) :
    compactFourier (fun z : Z ↦ Complex.ofReal (negReflect g z)) χ =
      star (compactFourier (fun z : Z ↦ (g z : ℂ)) χ) := by
  simpa [negReflect_def] using compactFourier_star_negReflect (fun z : Z ↦ (g z : ℂ)) χ

/-- Counterexample on `AddCircle (1 : ℝ)` showing that $\widehat{g_-} = \overline{\hat{g}}$ fails
for non-real complex-valued $g \in L^2$. -/
theorem compactFourier_negReflect_ne_star_counterexample :
    ∃ (g : AddCircle (1 : ℝ) → ℂ) (χ : PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))),
      MemLp g 2 (haarAddProb (AddCircle (1 : ℝ))) ∧
        compactFourier (negReflect g) χ ≠ star (compactFourier g χ) := by
  refine ⟨fun _ ↦ Complex.I, 1, memLp_const Complex.I, ?_⟩
  have h1 : compactFourier (negReflect fun _ : AddCircle (1 : ℝ) ↦ Complex.I) 1 = Complex.I := by
    simp [negReflect_def]
  have h2 : star (compactFourier (fun _ : AddCircle (1 : ℝ) ↦ Complex.I) 1) = -Complex.I := by simp
  rw [h1, h2]; intro hEq; have hIm := congrArg Complex.im hEq; norm_num at hIm

/-- Fourier uniqueness for continuous functions on `Z`. -/
theorem eq_of_forall_compactFourier_eq {f₁ f₂ : Z → ℂ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : ∀ χ : PontryaginDual (Multiplicative Z), compactFourier f₁ χ = compactFourier f₂ χ) :
    f₁ = f₂ := by
  let F₁ : C(Multiplicative Z, ℂ) := ⟨f₁ ∘ Multiplicative.toAdd, hf₁.comp continuous_toAdd⟩
  let F₂ : C(Multiplicative Z, ℂ) := ⟨f₂ ∘ Multiplicative.toAdd, hf₂.comp continuous_toAdd⟩
  have hF : F₁ = F₂ := PontryaginDual.eq_of_forall_fourierCoeff_eq fun χ ↦ by
    change PontryaginDual.fourierCoeff (f₁ ∘ Multiplicative.toAdd) χ =
      PontryaginDual.fourierCoeff (f₂ ∘ Multiplicative.toAdd) χ
    rw [← compactFourier_eq_fourierCoeff, ← compactFourier_eq_fourierCoeff, h χ]
  ext z; exact congrArg (fun F : C(Multiplicative Z, ℂ) ↦ F (Multiplicative.ofAdd z)) hF

/-- **Associativity of $L^2$ convolution**: `(f * g) * k = f * (g * k)` everywhere on `Z`. -/
theorem compactConv_assoc {f g k : Z → ℂ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) (hk : MemLp k 2 (haarAddProb Z)) :
    compactConv (compactConv f g) k = compactConv f (compactConv g k) := by
  have hfg := memLp_two_of_continuous (continuous_compactConv hf hg)
  have hgk := memLp_two_of_continuous (continuous_compactConv hg hk)
  refine eq_of_forall_compactFourier_eq
    (continuous_compactConv hfg hk) (continuous_compactConv hf hgk) fun χ ↦ ?_
  rw [eqnConvolution hfg hk, eqnConvolution hf hg, eqnConvolution hf hgk,
    eqnConvolution hg hk, mul_assoc]

/-- **Associativity of real $L^2$ convolution** everywhere on `Z`. -/
theorem compactRealConv_assoc {f g k : Z → ℝ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) (hk : MemLp k 2 (haarAddProb Z)) :
    compactRealConv (compactRealConv f g) k = compactRealConv f (compactRealConv g k) := by
  ext z; apply Complex.ofReal_injective; simp only [ofReal_compactRealConv]
  have hfℂ : MemLp (fun x ↦ (f x : ℂ)) 2 (haarAddProb Z) := hf.ofReal
  have hgℂ : MemLp (fun x ↦ (g x : ℂ)) 2 (haarAddProb Z) := hg.ofReal
  have hkℂ : MemLp (fun x ↦ (k x : ℂ)) 2 (haarAddProb Z) := hk.ofReal
  exact congrFun (compactConv_assoc hfℂ hgℂ hkℂ) z

/-- Continuity of `compactRealConv f g` for $f, g \in L^2(Z)$. -/
theorem continuous_compactRealConv {f g : Z → ℝ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) : Continuous (compactRealConv f g) := by
  have heq : compactRealConv f g =
      fun z ↦ (compactConv (fun x ↦ (f x : ℂ)) (fun x ↦ (g x : ℂ)) z).re := by
    ext z; rw [← ofReal_compactRealConv, Complex.ofReal_re]
  have hfℂ : MemLp (fun x ↦ (f x : ℂ)) 2 (haarAddProb Z) := hf.ofReal
  have hgℂ : MemLp (fun x ↦ (g x : ℂ)) 2 (haarAddProb Z) := hg.ofReal
  exact heq ▸ Complex.continuous_re.comp (continuous_compactConv hfℂ hgℂ)

/-- **Continuity of the three-fold convolution** $h = f * g * g_-$ for $f, g \in L^2(Z)$. -/
theorem continuous_compactThreefoldConv {f g : Z → ℝ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) : Continuous (compactThreefoldConv f g) :=
  continuous_compactRealConv (memLp_two_of_continuous (continuous_compactRealConv hf hg))
    (hg.comp_measurePreserving measurePreserving_neg_haarAddProb)

private lemma threefoldConv_memLp_parts {f g : Z → ℝ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) :
    MemLp (compactConv (fun z ↦ (f z : ℂ)) (fun z ↦ (g z : ℂ))) 2 (haarAddProb Z) ∧
      MemLp (negReflect fun z : Z ↦ (g z : ℂ)) 2 (haarAddProb Z) := by
  have hfℂ : MemLp (fun z ↦ (f z : ℂ)) 2 (haarAddProb Z) := hf.ofReal
  have hgℂ : MemLp (fun z ↦ (g z : ℂ)) 2 (haarAddProb Z) := hg.ofReal
  exact ⟨memLp_two_of_continuous (continuous_compactConv hfℂ hgℂ),
    hgℂ.comp_measurePreserving measurePreserving_neg_haarAddProb⟩

/-- **Fourier formula for the three-fold convolution**:
$\widehat{f * g * g_-}(\chi) = \hat{f}(\chi)\,\|\hat{g}(\chi)\|^2$. -/
theorem compactFourier_compactThreefoldConv {f g : Z → ℝ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) (χ : PontryaginDual (Multiplicative Z)) :
    compactFourier (fun z ↦ (compactThreefoldConv f g z : ℂ)) χ =
      compactFourier (fun z ↦ (f z : ℂ)) χ *
        ((‖compactFourier (fun z ↦ (g z : ℂ)) χ‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hfgℂ, hgnℂ⟩ := threefoldConv_memLp_parts hf hg
  have hfℂ : MemLp (fun z ↦ (f z : ℂ)) 2 (haarAddProb Z) := hf.ofReal
  have hgℂ : MemLp (fun z ↦ (g z : ℂ)) 2 (haarAddProb Z) := hg.ofReal
  have hfun : (fun z : Z ↦ (compactThreefoldConv f g z : ℂ)) =
      compactConv (compactConv (fun z ↦ (f z : ℂ)) (fun z ↦ (g z : ℂ)))
        (negReflect fun z ↦ (g z : ℂ)) := funext fun z ↦ ofReal_compactThreefoldConv f g z
  rw [hfun, eqnConvolution hfgℂ hgnℂ, eqnConvolution hfℂ hgℂ]
  have hneg : (negReflect fun z : Z ↦ (g z : ℂ)) =
      fun z : Z ↦ Complex.ofReal (negReflect g z) := rfl
  rw [hneg, eqnMinus, mul_assoc, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- $\ell^1$ summability of the Fourier coefficients of $h = f * g * g_-$ for $f, g \in L^2(Z)$. -/
theorem summable_norm_compactFourier_compactThreefoldConv {f g : Z → ℝ}
    (hf : MemLp f 2 (haarAddProb Z)) (hg : MemLp g 2 (haarAddProb Z)) :
    Summable fun χ : PontryaginDual (Multiplicative Z) ↦
      ‖compactFourier (fun z ↦ (compactThreefoldConv f g z : ℂ)) χ‖ := by
  obtain ⟨hfgℂ, hgnℂ⟩ := threefoldConv_memLp_parts hf hg
  refine (summable_norm_compactFourier_mul hfgℂ hgnℂ).congr fun χ ↦ ?_
  rw [← eqnConvolution hfgℂ hgnℂ]; congr 2; ext z; exact (ofReal_compactThreefoldConv f g z).symm

/-- **Uniform convergence of the Fourier series of $h = f * g * g_-$** in `C(Z, ℂ)`. -/
theorem hasSum_compactThreefoldConv_uniform {f g : Z → ℝ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) :
    HasSum (fun χ : PontryaginDual (Multiplicative Z) ↦
        compactFourier (fun z ↦ (compactThreefoldConv f g z : ℂ)) χ • charContinuousMap χ)
      ⟨fun z ↦ (compactThreefoldConv f g z : ℂ),
        Complex.continuous_ofReal.comp (continuous_compactThreefoldConv hf hg)⟩ := by
  obtain ⟨hfgℂ, hgnℂ⟩ := threefoldConv_memLp_parts hf hg
  have hunif := hasSum_compactConv_uniform hfgℂ hgnℂ
  have htarget : (⟨compactConv (compactConv (fun z ↦ (f z : ℂ)) (fun z ↦ (g z : ℂ)))
      (negReflect fun z ↦ (g z : ℂ)), continuous_compactConv hfgℂ hgnℂ⟩ : C(Z, ℂ)) =
      ⟨fun z ↦ (compactThreefoldConv f g z : ℂ),
        Complex.continuous_ofReal.comp (continuous_compactThreefoldConv hf hg)⟩ := by
    ext z; exact (ofReal_compactThreefoldConv f g z).symm
  have hterm : ∀ χ : PontryaginDual (Multiplicative Z),
      (compactFourier (compactConv (fun z ↦ (f z : ℂ)) (fun z ↦ (g z : ℂ))) χ *
        compactFourier (negReflect fun z ↦ (g z : ℂ)) χ) • charContinuousMap χ =
      compactFourier (fun z ↦ (compactThreefoldConv f g z : ℂ)) χ • charContinuousMap χ := by
    intro χ; congr 1; rw [← eqnConvolution hfgℂ hgnℂ]
    congr 1; ext z; exact (ofReal_compactThreefoldConv f g z).symm
  rw [htarget] at hunif; simpa only [hterm] using hunif

/-- Pointwise convergence of the Fourier series of $h = f * g * g_-$ at every $x \in Z$. -/
theorem hasSum_compactThreefoldConv_apply {f g : Z → ℝ} (hf : MemLp f 2 (haarAddProb Z))
    (hg : MemLp g 2 (haarAddProb Z)) (x : Z) :
    HasSum (fun χ : PontryaginDual (Multiplicative Z) ↦
        compactFourier (fun z ↦ (compactThreefoldConv f g z : ℂ)) χ *
          (χ (Multiplicative.ofAdd x) : ℂ)) (compactThreefoldConv f g x : ℂ) := by
  simpa [ContinuousMap.evalCLM_apply] using
    (ContinuousMap.evalCLM ℂ x).hasSum (hasSum_compactThreefoldConv_uniform hf hg)

end FourierIdentities

/-! ### 4. Quantitative Spectrum, Supremum, Tail, and Character-Neighborhood Bounds -/

section QuantitativeBounds

variable {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Measurable `[0, 1]`-valued functions on `Z` belong to $L^2(\text{haarAddProb } Z)$. -/
theorem memLp_two_of_mem_Icc {f : Z → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1) : MemLp f 2 (haarAddProb Z) :=
  MemLp.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_bdd z).1]; exact (hf_bdd z).2)

/-- Measurable `[0, 1]`-valued functions on `Z` are integrable under `haarAddProb Z`. -/
theorem integrable_of_mem_Icc {f : Z → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1) : Integrable f (haarAddProb Z) :=
  (memLp_two_of_mem_Icc hf_meas hf_bdd).integrable one_le_two

private lemma le_one_of_integral_eq {f : Z → ℝ} {δ : ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1) (hf_int : ∫ z : Z, f z ∂haarAddProb Z = δ) : δ ≤ 1 := by
  rw [← hf_int]
  refine (integral_mono (integrable_of_mem_Icc hf_meas hf_bdd) (integrable_const 1)
    fun z ↦ (hf_bdd z).2).trans_eq (by simp)

private lemma integral_norm_sq_ofReal_le {f : Z → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1) :
    ∫ z : Z, ‖(f z : ℂ)‖ ^ 2 ∂haarAddProb Z ≤ ∫ z : Z, f z ∂haarAddProb Z := by
  have hsq_eq : (fun z : Z ↦ ‖(f z : ℂ)‖ ^ 2) = fun z : Z ↦ (f z) ^ 2 := by
    ext z; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsq_eq]
  have hsq_bdd : ∀ z : Z, (f z) ^ 2 ∈ Set.Icc 0 1 := fun z ↦
    ⟨sq_nonneg _, by nlinarith [(hf_bdd z).1, (hf_bdd z).2]⟩
  exact integral_mono (integrable_of_mem_Icc (hf_meas.pow_const 2) hsq_bdd)
    (integrable_of_mem_Icc hf_meas hf_bdd) fun z ↦ by nlinarith [(hf_bdd z).1, (hf_bdd z).2]

/-- Real convolution of `[0, 1]`-valued measurable functions takes values in `[0, 1]`. -/
theorem compactRealConv_mem_Icc {f g : Z → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1) (hg_bdd : ∀ z : Z, g z ∈ Set.Icc 0 1) (z : Z) :
    compactRealConv f g z ∈ Set.Icc 0 1 := by
  rw [compactRealConv_apply]
  refine ⟨integral_nonneg fun t ↦ mul_nonneg (hf_bdd (z - t)).1 (hg_bdd t).1, ?_⟩
  have hprod_meas : Measurable fun t : Z ↦ f (z - t) * g t :=
    (hf_meas.comp (continuous_const.sub continuous_id).measurable).mul hg_meas
  have hprod_bdd : ∀ t : Z, f (z - t) * g t ∈ Set.Icc 0 1 := fun t ↦
    ⟨mul_nonneg (hf_bdd (z - t)).1 (hg_bdd t).1,
      by nlinarith [(hf_bdd (z - t)).1, (hf_bdd (z - t)).2, (hg_bdd t).1, (hg_bdd t).2]⟩
  exact (integral_mono (integrable_of_mem_Icc hprod_meas hprod_bdd) (integrable_const 1)
    fun t ↦ (hprod_bdd t).2).trans_eq (by simp)

/-- Three-fold convolution $h = f * g * g_-$ of `[0, 1]`-valued measurable functions takes values
in `[0, 1]`. -/
theorem compactThreefoldConv_mem_Icc {f g : Z → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1) (hg_bdd : ∀ z : Z, g z ∈ Set.Icc 0 1) (z : Z) :
    compactThreefoldConv f g z ∈ Set.Icc 0 1 := by
  have hfg_cont := continuous_compactRealConv (memLp_two_of_mem_Icc hf_meas hf_bdd)
    (memLp_two_of_mem_Icc hg_meas hg_bdd)
  exact compactRealConv_mem_Icc hfg_cont.measurable (hg_meas.comp measurable_neg)
    (compactRealConv_mem_Icc hf_meas hg_meas hf_bdd hg_bdd) (fun w ↦ hg_bdd (-w)) z

private lemma card_subset_largeSpectrum_le {f : Z → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf_meas : Measurable f) (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1)
    (hf_int : ∫ z : Z, f z ∂haarAddProb Z = δ)
    (F : Finset (PontryaginDual (Multiplicative Z)))
    (hF : (F : Set (PontryaginDual (Multiplicative Z))) ⊆
      {χ | δ ^ 3 / 4 ≤ ‖compactFourier (fun z ↦ (f z : ℂ)) χ‖}) :
    (F.card : ℝ) ≤ 16 * δ⁻¹ ^ 5 := by
  have hf_memLp : MemLp (fun z ↦ (f z : ℂ)) 2 (haarAddProb Z) :=
    (memLp_two_of_mem_Icc hf_meas hf_bdd).ofReal
  have hlow : (F.card : ℝ) * (δ ^ 6 / 16) ≤
      ∑ χ ∈ F, ‖compactFourier (fun z ↦ (f z : ℂ)) χ‖ ^ 2 := by
    calc (F.card : ℝ) * (δ ^ 6 / 16)
        = ∑ _χ ∈ F, (δ ^ 3 / 4) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ χ ∈ F, ‖compactFourier (fun z ↦ (f z : ℂ)) χ‖ ^ 2 :=
          Finset.sum_le_sum fun χ hχ ↦ pow_le_pow_left₀ (by positivity) (hF hχ) 2
  have hup : ∑ χ ∈ F, ‖compactFourier (fun z ↦ (f z : ℂ)) χ‖ ^ 2 ≤ δ := by
    calc ∑ χ ∈ F, ‖compactFourier (fun z ↦ (f z : ℂ)) χ‖ ^ 2
        ≤ ∑' χ, ‖compactFourier (fun z ↦ (f z : ℂ)) χ‖ ^ 2 :=
          (summable_norm_sq_compactFourier hf_memLp).sum_le_tsum F fun _ _ ↦ sq_nonneg _
      _ = ∫ z : Z, ‖(f z : ℂ)‖ ^ 2 ∂haarAddProb Z := tsum_norm_sq_compactFourier hf_memLp
      _ ≤ ∫ z : Z, f z ∂haarAddProb Z := integral_norm_sq_ofReal_le hf_meas hf_bdd
      _ = δ := hf_int
  refine ((le_div_iff₀ (by positivity : 0 < δ ^ 6 / 16)).mpr (hlow.trans hup)).trans_eq ?_
  field_simp [hδ.ne']

/-- For measurable $f : Z \to [0, 1]$ with $\int_Z f\,dm = \delta > 0$, the large-spectrum set
$\{\chi \in \widehat{Z} : \|\hat{f}(\chi)\| \ge \delta^3 / 4\}$ is finite. -/
theorem finite_largeSpectrum {f : Z → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf_meas : Measurable f)
    (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1) (hf_int : ∫ z : Z, f z ∂haarAddProb Z = δ) :
    {χ : PontryaginDual (Multiplicative Z) |
      δ ^ 3 / 4 ≤ ‖compactFourier (fun z ↦ (f z : ℂ)) χ‖}.Finite := by
  by_contra hinf; change Set.Infinite _ at hinf
  obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq (Nat.floor (16 * δ⁻¹ ^ 5) + 1)
  have h1 := card_subset_largeSpectrum_le hδ hf_meas hf_bdd hf_int F hFsub
  have h2 : 16 * δ⁻¹ ^ 5 < (F.card : ℝ) := by
    rw [hFcard, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (16 * δ⁻¹ ^ 5)
  linarith

/-- The large-spectrum finite set
$S_1 = \{\chi \in \widehat{Z} : \|\hat{f}(\chi)\| \ge \delta^3 / 4\}$. -/
def largeSpectrumFinset {f : Z → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf_meas : Measurable f)
    (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1) (hf_int : ∫ z : Z, f z ∂haarAddProb Z = δ) :
    Finset (PontryaginDual (Multiplicative Z)) :=
  (finite_largeSpectrum hδ hf_meas hf_bdd hf_int).toFinset

@[simp, grind =]
theorem mem_largeSpectrumFinset {f : Z → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf_meas : Measurable f)
    (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1) (hf_int : ∫ z : Z, f z ∂haarAddProb Z = δ)
    (χ : PontryaginDual (Multiplicative Z)) :
    χ ∈ largeSpectrumFinset hδ hf_meas hf_bdd hf_int ↔
      δ ^ 3 / 4 ≤ ‖compactFourier (fun z ↦ (f z : ℂ)) χ‖ := Set.Finite.mem_toFinset _

/-- The trivial character `1` always lies in `largeSpectrumFinset`. -/
theorem one_mem_largeSpectrumFinset {f : Z → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf_meas : Measurable f)
    (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1) (hf_int : ∫ z : Z, f z ∂haarAddProb Z = δ) :
    1 ∈ largeSpectrumFinset hδ hf_meas hf_bdd hf_int := by
  rw [mem_largeSpectrumFinset, compactFourier_one_apply, integral_complex_ofReal, hf_int,
    Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hδ1 := le_one_of_integral_eq hf_meas hf_bdd hf_int; nlinarith [sq_nonneg δ]

/-- **Large-spectrum cardinality bound**: $|S_1| \le 16 \delta^{-5}$ (stated both as
`16 * δ⁻¹ ^ 5` and `16 * δ ^ (-5 : ℝ)`). -/
theorem eqnS1Bound {f : Z → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf_meas : Measurable f)
    (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1) (hf_int : ∫ z : Z, f z ∂haarAddProb Z = δ) :
    ((largeSpectrumFinset hδ hf_meas hf_bdd hf_int).card : ℝ) ≤ 16 * δ⁻¹ ^ 5 ∧
      ((largeSpectrumFinset hδ hf_meas hf_bdd hf_int).card : ℝ) ≤ 16 * δ ^ (-5 : ℝ) := by
  have h1 : ((largeSpectrumFinset hδ hf_meas hf_bdd hf_int).card : ℝ) ≤ 16 * δ⁻¹ ^ 5 :=
    card_subset_largeSpectrum_le hδ hf_meas hf_bdd hf_int _ fun χ hχ ↦
      (mem_largeSpectrumFinset hδ hf_meas hf_bdd hf_int χ).mp hχ
  have hrpow : δ ^ (-5 : ℝ) = δ⁻¹ ^ 5 := by
    rw [show (-5 : ℝ) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
    exact (inv_pow δ 5).symm
  exact ⟨h1, hrpow ▸ h1⟩

/-- **Lower bound on $h = f * g * g_-$ at a point where $f > 0$**: if $f, g : Z \to [0, 1]$ are
measurable with $\int_Z f\,dm = \int_Z g\,dm = \delta > 0$, then $\int_Z h \cdot f\,dm \ge \delta^4$
and there exists $a \in Z$ such that $f(a) > 0$ and $h(a) \ge \delta^4$. -/
theorem eqnhBound {f g : Z → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf_meas : Measurable f)
    (hg_meas : Measurable g) (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1)
    (hg_bdd : ∀ z : Z, g z ∈ Set.Icc 0 1) (hf_int : ∫ z : Z, f z ∂haarAddProb Z = δ)
    (hg_int : ∫ z : Z, g z ∂haarAddProb Z = δ) :
    δ ^ 4 ≤ ∫ z : Z, compactThreefoldConv f g z * f z ∂haarAddProb Z ∧
      ∃ a : Z, 0 < f a ∧ δ ^ 4 ≤ compactThreefoldConv f g a := by
  let h := compactThreefoldConv f g
  have hf_memLp := memLp_two_of_mem_Icc hf_meas hf_bdd
  have hg_memLp := memLp_two_of_mem_Icc hg_meas hg_bdd
  have hfℂ : MemLp (fun z ↦ (f z : ℂ)) 2 (haarAddProb Z) := hf_memLp.ofReal
  have hgℂ : MemLp (fun z ↦ (g z : ℂ)) 2 (haarAddProb Z) := hg_memLp.ofReal
  have hh_cont := continuous_compactThreefoldConv hf_memLp hg_memLp
  have hhℂ : MemLp (fun z ↦ (h z : ℂ)) 2 (haarAddProb Z) := (memLp_two_of_continuous hh_cont).ofReal
  have hfg_cont := continuous_compactRealConv hf_memLp hg_memLp
  have hfgℂ : MemLp (fun z ↦ (compactRealConv f g z : ℂ)) 2 (haarAddProb Z) :=
    (memLp_two_of_continuous hfg_cont).ofReal
  have hfg_eq : (fun z : Z ↦ (compactRealConv f g z : ℂ)) =
      compactConv (fun z ↦ (f z : ℂ)) (fun z ↦ (g z : ℂ)) :=
    funext fun z ↦ ofReal_compactRealConv f g z
  have hplan := eqnPlancherel hhℂ hfℂ
  have hterm_eq : ∀ χ : PontryaginDual (Multiplicative Z),
      compactFourier (fun z ↦ (h z : ℂ)) χ * star (compactFourier (fun z ↦ (f z : ℂ)) χ) =
        ((‖compactFourier (fun z ↦ (compactRealConv f g z : ℂ)) χ‖ ^ 2 : ℝ) : ℂ) := fun χ ↦ by
    rw [compactFourier_compactThreefoldConv hf_memLp hg_memLp χ, hfg_eq,
      eqnConvolution hfℂ hgℂ χ, norm_mul, mul_pow, Complex.ofReal_mul]
    have hff : compactFourier (fun z ↦ (f z : ℂ)) χ *
        star (compactFourier (fun z ↦ (f z : ℂ)) χ) =
        ((‖compactFourier (fun z ↦ (f z : ℂ)) χ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    linear_combination ((‖compactFourier (fun z ↦ (g z : ℂ)) χ‖ ^ 2 : ℝ) : ℂ) * hff
  simp_rw [hterm_eq] at hplan
  have hint_eq_complex := hplan.unique (Complex.hasSum_ofReal.mpr (eqnIsometry hfgℂ))
  have hint_hf_eq : ∫ z : Z, h z * f z ∂haarAddProb Z =
      ∫ z : Z, (compactRealConv f g z) ^ 2 ∂haarAddProb Z := by
    apply Complex.ofReal_injective
    have hlhs : ((∫ z : Z, h z * f z ∂haarAddProb Z : ℝ) : ℂ) =
        ∫ z : Z, (h z : ℂ) * star (f z : ℂ) ∂haarAddProb Z := by
      rw [← integral_complex_ofReal fun z ↦ h z * f z]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; simp)
    have hrhs : ((∫ z : Z, ‖(compactRealConv f g z : ℂ)‖ ^ 2 ∂haarAddProb Z : ℝ) : ℂ) =
        ((∫ z : Z, (compactRealConv f g z) ^ 2 ∂haarAddProb Z : ℝ) : ℂ) := by
      congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact hlhs.trans (hint_eq_complex.trans hrhs)
  have hint_fg : ∫ z : Z, compactRealConv f g z ∂haarAddProb Z = δ ^ 2 := by
    apply Complex.ofReal_injective; rw [← integral_complex_ofReal]
    have h1 : ∫ z : Z, (compactRealConv f g z : ℂ) ∂haarAddProb Z =
        compactFourier (compactConv (fun z ↦ (f z : ℂ)) (fun z ↦ (g z : ℂ))) 1 := by
      rw [← hfg_eq, compactFourier_one_apply]
    rw [h1, eqnConvolution hfℂ hgℂ 1, compactFourier_one_apply, compactFourier_one_apply,
      integral_complex_ofReal, integral_complex_ofReal, hf_int, hg_int, Complex.ofReal_pow, sq]
  let u := compactRealConv f g
  have hu_int : Integrable u (haarAddProb Z) :=
    (memLp_two_of_continuous hfg_cont).integrable one_le_two
  have hu2_int : Integrable (fun z ↦ (u z) ^ 2) (haarAddProb Z) :=
    (memLp_two_of_continuous (hfg_cont.pow 2)).integrable one_le_two
  have hvar_nonneg : 0 ≤ ∫ z : Z, (u z - δ ^ 2) ^ 2 ∂haarAddProb Z :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_expand : ∫ z : Z, (u z - δ ^ 2) ^ 2 ∂haarAddProb Z =
      ∫ z : Z, (u z) ^ 2 ∂haarAddProb Z - δ ^ 4 := by
    have heq : ∀ z : Z, (u z - δ ^ 2) ^ 2 = ((u z) ^ 2 - 2 * δ ^ 2 * u z) + δ ^ 4 := fun _ ↦ by ring
    have hsub_int : Integrable (fun z : Z ↦ (u z) ^ 2 - 2 * δ ^ 2 * u z) (haarAddProb Z) :=
      hu2_int.sub (hu_int.const_mul (2 * δ ^ 2))
    simp_rw [heq]; rw [integral_add hsub_int (integrable_const (δ ^ 4)),
      integral_sub hu2_int (hu_int.const_mul (2 * δ ^ 2)), integral_const_mul, hint_fg,
      integral_const]; simp only [probReal_univ, smul_eq_mul, one_mul]; ring
  have hint_ge : δ ^ 4 ≤ ∫ z : Z, h z * f z ∂haarAddProb Z := by
    linarith [hint_hf_eq, hvar_nonneg, hvar_expand]
  refine ⟨hint_ge, ?_⟩
  by_contra! hall
  have hδ_le_one := le_one_of_integral_eq hf_meas hf_bdd hf_int
  have hδ5_le : δ ^ 4 * δ ≤ δ ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hδ_le_one (by positivity : 0 ≤ δ ^ 4)]
  let w : Z → ℝ := fun z ↦ (δ ^ 4 - h z) * f z
  have hw_nonneg : ∀ z : Z, 0 ≤ w z := fun z ↦ by
    rcases eq_or_lt_of_le (hf_bdd z).1 with hf0 | hfpos
    · simp [w, ← hf0]
    · exact mul_nonneg (sub_nonneg.mpr (hall z hfpos).le) hfpos.le
  have hhf_int : Integrable (fun z ↦ h z * f z) (haarAddProb Z) := by
    refine Integrable.mono' (integrable_const 1)
      (hh_cont.aestronglyMeasurable.mul hf_meas.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    have hh_bdd := compactThreefoldConv_mem_Icc hf_meas hg_meas hf_bdd hg_bdd z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hh_bdd.1 (hf_bdd z).1)]
    nlinarith [hh_bdd.1, hh_bdd.2, (hf_bdd z).1, (hf_bdd z).2]
  have hw_eq : ∀ z : Z, w z = δ ^ 4 * f z - h z * f z := fun _ ↦ by dsimp [w]; ring
  have hw_int : Integrable w (haarAddProb Z) :=
    (funext hw_eq) ▸ ((integrable_of_mem_Icc hf_meas hf_bdd).const_mul (δ ^ 4)).sub hhf_int
  have hw_int_le : ∫ z : Z, w z ∂haarAddProb Z ≤ 0 := by
    simp_rw [hw_eq]
    rw [integral_sub ((integrable_of_mem_Icc hf_meas hf_bdd).const_mul (δ ^ 4)) hhf_int,
      integral_const_mul, hf_int]; linarith
  have hw_ae_zero : w =ᵐ[haarAddProb Z] 0 := (integral_eq_zero_iff_of_nonneg hw_nonneg hw_int).mp
    (le_antisymm hw_int_le (integral_nonneg hw_nonneg))
  have hf_ae_zero : f =ᵐ[haarAddProb Z] 0 := by
    filter_upwards [hw_ae_zero] with z hz
    change (δ ^ 4 - h z) * f z = 0 at hz
    rcases eq_or_lt_of_le (hf_bdd z).1 with hf0 | hfpos
    · exact hf0.symm
    · exact ((mul_pos (sub_pos.mpr (hall z hfpos)) hfpos).ne' hz).elim
  linarith [integral_eq_zero_of_ae hf_ae_zero]

/-- **Fourier tail bound** outside $S_1$: for measurable $f, g : Z \to [0, 1]$ with
$\int_Z f\,dm = \int_Z g\,dm = \delta > 0$,
$\|h(x) - \sum_{\chi \in S_1} \hat{h}(\chi)\,\chi(x)\| \le \delta^4 / 4$ for all $x \in Z$. -/
theorem eqnRemainderEstimate {f g : Z → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf_meas : Measurable f)
    (hg_meas : Measurable g) (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1)
    (hg_bdd : ∀ z : Z, g z ∈ Set.Icc 0 1) (hf_int : ∫ z : Z, f z ∂haarAddProb Z = δ)
    (hg_int : ∫ z : Z, g z ∂haarAddProb Z = δ) (x : Z) :
    let S₁ := largeSpectrumFinset hδ hf_meas hf_bdd hf_int
    let p : Z → ℂ := fun y ↦ ∑ χ ∈ S₁,
      compactFourier (fun z ↦ (compactThreefoldConv f g z : ℂ)) χ *
        (χ (Multiplicative.ofAdd y) : ℂ)
    ‖(compactThreefoldConv f g x : ℂ) - p x‖ ≤ δ ^ 4 / 4 := by
  classical
  intro S₁ p
  have hf_memLp := memLp_two_of_mem_Icc hf_meas hf_bdd
  have hg_memLp := memLp_two_of_mem_Icc hg_meas hg_bdd
  have hgℂ : MemLp (fun z ↦ (g z : ℂ)) 2 (haarAddProb Z) := hg_memLp.ofReal
  let term : PontryaginDual (Multiplicative Z) → ℂ := fun χ ↦ if χ ∈ S₁ then 0 else
    compactFourier (fun z ↦ (compactThreefoldConv f g z : ℂ)) χ * (χ (Multiplicative.ofAdd x) : ℂ)
  let finTerm : PontryaginDual (Multiplicative Z) → ℂ := fun χ ↦ if χ ∈ S₁ then
    compactFourier (fun z ↦ (compactThreefoldConv f g z : ℂ)) χ * (χ (Multiplicative.ofAdd x) : ℂ)
    else 0
  have hfull := hasSum_compactThreefoldConv_apply hf_memLp hg_memLp x
  have hfin_raw : HasSum finTerm (∑ χ ∈ S₁, finTerm χ) :=
    hasSum_sum_of_ne_finset_zero fun χ hχ ↦ ite_eq_right_iff.mpr fun h ↦ (hχ h).elim
  have hfin_sum : ∑ χ ∈ S₁, finTerm χ = p x :=
    Finset.sum_congr rfl fun χ hχ ↦ ite_eq_left_iff.mpr fun h ↦ (h hχ).elim
  have hfin : HasSum finTerm (p x) := hfin_sum ▸ hfin_raw
  have hrem_eq : (compactThreefoldConv f g x : ℂ) - p x = ∑' χ, term χ :=
    ((by simpa only [term, finTerm, sub_ite, sub_self, sub_zero] using hfull.sub hfin :
      HasSum term _)).tsum_eq.symm
  have hterm_norm_le : ∀ χ : PontryaginDual (Multiplicative Z),
      ‖term χ‖ ≤ (δ ^ 3 / 4) * ‖compactFourier (fun z ↦ (g z : ℂ)) χ‖ ^ 2 := fun χ ↦ by
    dsimp only [term]; split_ifs with hχ
    · rw [norm_zero]; positivity
    · have hlt : ‖compactFourier (fun z ↦ (f z : ℂ)) χ‖ < δ ^ 3 / 4 := by
        by_contra hge; push Not at hge
        exact hχ ((mem_largeSpectrumFinset hδ hf_meas hf_bdd hf_int χ).mpr hge)
      rw [compactFourier_compactThreefoldConv hf_memLp hg_memLp χ, norm_mul, norm_mul,
        Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
  have hsum_rhs := (summable_norm_sq_compactFourier hgℂ).mul_left (δ ^ 3 / 4)
  have hsum_term := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm_le hsum_rhs
  rw [hrem_eq]
  calc ‖∑' χ, term χ‖
      ≤ ∑' χ, ‖term χ‖ := norm_tsum_le_tsum_norm hsum_term
    _ ≤ ∑' χ, (δ ^ 3 / 4) * ‖compactFourier (fun z ↦ (g z : ℂ)) χ‖ ^ 2 :=
        hsum_term.tsum_le_tsum hterm_norm_le hsum_rhs
    _ = (δ ^ 3 / 4) * ∫ z : Z, ‖(g z : ℂ)‖ ^ 2 ∂haarAddProb Z := by
        rw [tsum_mul_left, tsum_norm_sq_compactFourier hgℂ]
    _ ≤ (δ ^ 3 / 4) * ∫ z : Z, g z ∂haarAddProb Z :=
        mul_le_mul_of_nonneg_left (integral_norm_sq_ofReal_le hg_meas hg_bdd) (by positivity)
    _ = δ ^ 4 / 4 := by rw [hg_int]; ring

private lemma norm_compactFourier_ofReal_le_one {u : Z → ℝ} {δ : ℝ} (hu_meas : Measurable u)
    (hu_bdd : ∀ z : Z, u z ∈ Set.Icc 0 1) (hu_int : ∫ z : Z, u z ∂haarAddProb Z = δ)
    (χ : PontryaginDual (Multiplicative Z)) : ‖compactFourier (fun z ↦ (u z : ℂ)) χ‖ ≤ 1 := by
  refine (norm_compactFourier_le_integral_norm _ χ).trans ?_
  have heq : (fun z : Z ↦ ‖(u z : ℂ)‖) = u := by
    ext z; rw [Complex.norm_real, Real.norm_of_nonneg (hu_bdd z).1]
  rw [heq, hu_int]; exact le_one_of_integral_eq hu_meas hu_bdd hu_int

private lemma charNhds_compactThreefoldConv_pos_of_integral_eq {f g : Z → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1)
    (hg_bdd : ∀ z : Z, g z ∈ Set.Icc 0 1) (hf_int : ∫ z : Z, f z ∂haarAddProb Z = δ)
    (hg_int : ∫ z : Z, g z ∂haarAddProb Z = δ) :
    let S₁ := largeSpectrumFinset hδ hf_meas hf_bdd hf_int
    1 ∈ S₁ ∧ (S₁.card : ℝ) ≤ 16 * δ⁻¹ ^ 5 ∧ ∃ a : Z, 0 < f a ∧ δ ^ 4 ≤ compactThreefoldConv f g a ∧
      ∀ x : Z, (∀ χ ∈ S₁, ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖ < (δ ^ 4 / 2) / (S₁.card : ℝ)) →
        0 < compactThreefoldConv f g (a + x) := by
  intro S₁
  have h1_mem := one_mem_largeSpectrumFinset hδ hf_meas hf_bdd hf_int
  obtain ⟨a, hfa_pos, hha_ge⟩ := (eqnhBound hδ hf_meas hg_meas hf_bdd hg_bdd hf_int hg_int).2
  refine ⟨h1_mem, (eqnS1Bound hδ hf_meas hf_bdd hf_int).1, a, hfa_pos, hha_ge, fun x hx ↦ ?_⟩
  let h := compactThreefoldConv f g
  let p : Z → ℂ := fun y ↦ ∑ χ ∈ S₁,
    compactFourier (fun z ↦ (h z : ℂ)) χ * (χ (Multiplicative.ofAdd y) : ℂ)
  have hrem_a := eqnRemainderEstimate hδ hf_meas hg_meas hf_bdd hg_bdd hf_int hg_int a
  have hrem_ax := eqnRemainderEstimate hδ hf_meas hg_meas hf_bdd hg_bdd hf_int hg_int (a + x)
  have hcoeff_le_one : ∀ χ : PontryaginDual (Multiplicative Z),
      ‖compactFourier (fun z ↦ (h z : ℂ)) χ‖ ≤ 1 := fun χ ↦ by
    have hf_le := norm_compactFourier_ofReal_le_one hf_meas hf_bdd hf_int χ
    have hg_le := norm_compactFourier_ofReal_le_one hg_meas hg_bdd hg_int χ
    rw [compactFourier_compactThreefoldConv (memLp_two_of_mem_Icc hf_meas hf_bdd)
      (memLp_two_of_mem_Icc hg_meas hg_bdd) χ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (compactFourier (fun z ↦ (f z : ℂ)) χ),
      norm_nonneg (compactFourier (fun z ↦ (g z : ℂ)) χ)]
  have hp_diff : ‖p (a + x) - p a‖ < δ ^ 4 / 2 := by
    have hsub : p (a + x) - p a = ∑ χ ∈ S₁, compactFourier (fun z ↦ (h z : ℂ)) χ *
        ((χ (Multiplicative.ofAdd a) : ℂ) * ((χ (Multiplicative.ofAdd x) : ℂ) - 1)) := by
      dsimp only [p]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [ofAdd_add, MulHomClass.map_mul, Circle.coe_mul]; ring
    have hS₁_ne : S₁.Nonempty := ⟨1, h1_mem⟩
    have hS₁_pos : (0 : ℝ) < S₁.card := Nat.cast_pos.mpr hS₁_ne.card_pos
    rw [hsub]
    calc ‖∑ χ ∈ S₁, compactFourier (fun z ↦ (h z : ℂ)) χ *
            ((χ (Multiplicative.ofAdd a) : ℂ) * ((χ (Multiplicative.ofAdd x) : ℂ) - 1))‖
        ≤ ∑ χ ∈ S₁, ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖ :=
          (norm_sum_le S₁ _).trans (Finset.sum_le_sum fun χ _ ↦ by
            rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hcoeff_le_one χ))
      _ < ∑ _χ ∈ S₁, (δ ^ 4 / 2) / (S₁.card : ℝ) := Finset.sum_lt_sum_of_nonempty hS₁_ne hx
      _ = δ ^ 4 / 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hS₁_pos.ne']
  have h1 := Complex.re_le_norm ((h a : ℂ) - p a)
  have h2 := Complex.re_le_norm (p a - p (a + x))
  have h3 := Complex.re_le_norm (p (a + x) - (h (a + x) : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at h1 h2 h3; rw [norm_sub_rev] at h2 h3; linarith

/-- **Quantitative character-neighborhood theorem for three-fold convolutions** on an arbitrary
compact abelian group `Z` with normalized additive Haar measure `m`. -/
theorem charNhds_compactThreefoldConv_pos_of_integral_ge
    (m : Measure Z) [m.IsAddHaarMeasure] [IsProbabilityMeasure m] {f g : Z → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hf_bdd : ∀ z : Z, f z ∈ Set.Icc 0 1)
    (hg_bdd : ∀ z : Z, g z ∈ Set.Icc 0 1) (hf_int : δ ≤ ∫ z : Z, f z ∂m)
    (hg_int : δ ≤ ∫ z : Z, g z ∂m) :
    ∃ (a : Z) (S₁ : Finset (PontryaginDual (Multiplicative Z))),
      0 < f a ∧ 1 ∈ S₁ ∧ (S₁.card : ℝ) ≤ 16 * δ⁻¹ ^ 5 ∧ S₁.card ≤ Nat.floor (16 * δ⁻¹ ^ 5) ∧
        (∀ x : Z,
          (∀ χ ∈ S₁, ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖ < (δ ^ 4 / 2) / (S₁.card : ℝ)) →
          0 < compactThreefoldConv f g (a + x)) ∧
        (∀ x : Z,
          (∀ χ ∈ S₁, ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖ < (δ ^ 4 / 2) / (16 * δ⁻¹ ^ 5)) →
          0 < compactThreefoldConv f g (a + x)) := by
  rw [eq_haarAddProb m] at hf_int hg_int
  set If : ℝ := ∫ z : Z, f z ∂haarAddProb Z; set Ig : ℝ := ∫ z : Z, g z ∂haarAddProb Z
  have hIf_pos : 0 < If := lt_of_lt_of_le hδ hf_int
  have hIg_pos : 0 < Ig := lt_of_lt_of_le hδ hg_int
  have hcf_pos : 0 < δ / If := div_pos hδ hIf_pos; have hcg_pos : 0 < δ / Ig := div_pos hδ hIg_pos
  have hcf_le : δ / If ≤ 1 := (div_le_one hIf_pos).mpr hf_int
  have hcg_le : δ / Ig ≤ 1 := (div_le_one hIg_pos).mpr hg_int
  let f₀ : Z → ℝ := fun z ↦ (δ / If) * f z; let g₀ : Z → ℝ := fun z ↦ (δ / Ig) * g z
  have hf₀_meas : Measurable f₀ := hf_meas.const_mul (δ / If)
  have hg₀_meas : Measurable g₀ := hg_meas.const_mul (δ / Ig)
  have hf₀_bdd : ∀ z : Z, f₀ z ∈ Set.Icc 0 1 := fun z ↦ ⟨mul_nonneg hcf_pos.le (hf_bdd z).1,
    by nlinarith [hcf_pos.le, hcf_le, (hf_bdd z).1, (hf_bdd z).2]⟩
  have hg₀_bdd : ∀ z : Z, g₀ z ∈ Set.Icc 0 1 := fun z ↦ ⟨mul_nonneg hcg_pos.le (hg_bdd z).1,
    by nlinarith [hcg_pos.le, hcg_le, (hg_bdd z).1, (hg_bdd z).2]⟩
  have hf₀_int : ∫ z : Z, f₀ z ∂haarAddProb Z = δ := by
    change ∫ z : Z, (δ / If) * f z ∂haarAddProb Z = δ
    rw [integral_const_mul]; exact div_mul_cancel₀ δ hIf_pos.ne'
  have hg₀_int : ∫ z : Z, g₀ z ∂haarAddProb Z = δ := by
    change ∫ z : Z, (δ / Ig) * g z ∂haarAddProb Z = δ
    rw [integral_const_mul]; exact div_mul_cancel₀ δ hIg_pos.ne'
  have hconv_scale : ∀ z : Z, compactThreefoldConv f₀ g₀ z =
      ((δ / If) * (δ / Ig) ^ 2) * compactThreefoldConv f g z := fun z ↦ by
    have hfg_scale : compactRealConv f₀ g₀ =
        fun u : Z ↦ ((δ / If) * (δ / Ig)) * compactRealConv f g u := by
      ext u; rw [compactRealConv_apply, compactRealConv_apply, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [f₀, g₀]; ring)
    rw [compactThreefoldConv_apply, hfg_scale, compactRealConv_apply, compactThreefoldConv_apply,
      compactRealConv_apply, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [g₀, negReflect]; ring)
  obtain ⟨h1_mem, hS₁_le, a, hf₀a_pos, -, hchar⟩ :=
    charNhds_compactThreefoldConv_pos_of_integral_eq hδ hf₀_meas hg₀_meas hf₀_bdd hg₀_bdd
      hf₀_int hg₀_int
  let S₁ := largeSpectrumFinset hδ hf₀_meas hf₀_bdd hf₀_int
  have hscale_pos : 0 < (δ / If) * (δ / Ig) ^ 2 := by positivity
  have hsharp : ∀ x : Z,
      (∀ χ ∈ S₁, ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖ < (δ ^ 4 / 2) / (S₁.card : ℝ)) →
      0 < compactThreefoldConv f g (a + x) := fun x hx ↦ by
    have hpos₀ := hchar x hx
    rw [hconv_scale] at hpos₀; exact (mul_pos_iff_of_pos_left hscale_pos).mp hpos₀
  have hunif : ∀ x : Z,
      (∀ χ ∈ S₁, ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖ < (δ ^ 4 / 2) / (16 * δ⁻¹ ^ 5)) →
      0 < compactThreefoldConv f g (a + x) := fun x hx ↦ by
    have hS₁_pos : (0 : ℝ) < S₁.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1_mem⟩)
    have hrad_le := div_le_div_of_nonneg_left (by positivity : 0 ≤ δ ^ 4 / 2) hS₁_pos hS₁_le
    exact hsharp x fun χ hχ ↦ (hx χ hχ).trans_le hrad_le
  exact ⟨a, S₁, (mul_pos_iff_of_pos_left hcf_pos).mp hf₀a_pos, h1_mem, hS₁_le,
    Nat.le_floor hS₁_le, hsharp, hunif⟩

/-- **Uniform character-neighborhood form of the compact convolution lemma** with constants `k` and
`η` depending solely on `δ` (independent of `Z`). -/
theorem exists_uniform_charNhds_compactThreefoldConv_pos {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {Z : Type u} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
        [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
        (m : Measure Z) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
        {f g : Z → ℝ}, Measurable f → Measurable g →
        (∀ z, f z ∈ Set.Icc 0 1) → (∀ z, g z ∈ Set.Icc 0 1) →
        δ ≤ ∫ z, f z ∂m → δ ≤ ∫ z, g z ∂m →
        ∃ (a : Z) (S₁ : Finset (PontryaginDual (Multiplicative Z))),
          0 < f a ∧ 1 ∈ S₁ ∧ S₁.card ≤ k ∧
            ∀ x : Z, (∀ χ ∈ S₁, ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖ < η) →
              0 < compactThreefoldConv f g (a + x) := by
  refine ⟨Nat.floor (16 * δ⁻¹ ^ 5), (δ ^ 4 / 2) / (16 * δ⁻¹ ^ 5), by positivity, ?_⟩
  intro Z _ _ _ _ _ _ m _ _ f g hf_meas hg_meas hf_bdd hg_bdd hf_int hg_int
  obtain ⟨a, S₁, hfa, h1, -, hcard, -, hunif⟩ :=
    charNhds_compactThreefoldConv_pos_of_integral_ge m hδ hf_meas hg_meas hf_bdd hg_bdd
      hf_int hg_int
  exact ⟨a, S₁, hfa, h1, hcard, hunif⟩

/-- Explicit Bohr dimension bound $k(\delta) = \lfloor 16 \delta^{-5} \rfloor$ in
Lemma 3.6 and Equation (3.5). -/
def convBohrDim (δ : ℝ) : ℕ := Nat.floor (16 * δ⁻¹ ^ 5)

/-- Explicit Bohr radius bound $\eta(\delta) = \frac{\delta^4}{4\pi \max(\lfloor 16 \delta^{-5}
\rfloor, 1)}$ in Lemma 3.6. -/
def convBohrRadius (δ : ℝ) : ℝ := δ ^ 4 / (4 * Real.pi * (max (convBohrDim δ) 1 : ℕ))

/-- `convBohrRadius δ > 0` whenever $\delta > 0$. -/
theorem convBohrRadius_pos {δ : ℝ} (hδ : 0 < δ) : 0 < convBohrRadius δ := by
  rw [convBohrRadius]
  have hmax : (0 : ℝ) < ((max (convBohrDim δ) 1 : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  positivity

/-- **Bohr neighborhood in three-fold convolution $f * g * g_-$** (Lemma 3.6): let
$\delta > 0$. For the constants $k = \mathrm{convBohrDim}(\delta) \in \mathbb{N}$ and $\eta =
\mathrm{convBohrRadius}(\delta) > 0$ depending **only on $\delta$** (independent of $Z$), whenever
$Z$ is a compact topological abelian group with normalized additive Haar probability measure $m$ and
$f, g : Z \to [0, 1]$ are measurable functions with $\int f\,dm \ge \delta$ and $\int g\,dm \ge
\delta$, there exists $a \in Z$ with $f(a) > 0$ such that $\{z \in Z : ((f * g) * g_-)(z) > 0\}$
contains a topological Bohr-$(k, \eta)$ neighborhood of $a$. -/
theorem exists_isTopBohrNhds_threefold_conv_pos {δ : ℝ} (hδ : 0 < δ)
    (m : Measure Z) [m.IsAddHaarMeasure] [IsProbabilityMeasure m]
    {f g : Z → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ z, f z ∈ Set.Icc 0 1) (hg_bdd : ∀ z, g z ∈ Set.Icc 0 1)
    (hf_int_ge : δ ≤ ∫ z, f z ∂m) (hg_int_ge : δ ≤ ∫ z, g z ∂m) :
    ∃ a : Z, 0 < f a ∧
      ∃ V : Set Z, IsTopBohrNhds Z (convBohrDim δ) (convBohrRadius δ) a V ∧
        V ⊆ {z : Z | 0 < MeasureTheory.convolution
          (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) m)
          (negReflect g) (ContinuousLinearMap.mul ℝ ℝ) m z} := by
  obtain ⟨a, S₁, hfa, h1_mem, _, hS₁_floor, hsharp, _⟩ :=
    charNhds_compactThreefoldConv_pos_of_integral_ge m hδ hf_meas hg_meas hf_bdd hg_bdd
      hf_int_ge hg_int_ge
  have hS₁_pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨1, h1_mem⟩
  have hdim_ge : 1 ≤ convBohrDim δ := hS₁_pos.trans hS₁_floor
  have hS₁_posR : (0 : ℝ) < S₁.card := by exact_mod_cast hS₁_pos
  obtain ⟨U₁, hU₁, hU₁_sub⟩ := topBohrSet_subset_character_sub_one_lt (Z := Z) (S := S₁)
    (η := (δ ^ 4 / 2) / (S₁.card : ℝ)) le_rfl (div_pos (by positivity) hS₁_posR)
  have hrad_le : convBohrRadius δ ≤ ((δ ^ 4 / 2) / (S₁.card : ℝ)) / (2 * Real.pi) := by
    rw [convBohrRadius, max_eq_left hdim_ge]
    have heq : ((δ ^ 4 / 2) / (S₁.card : ℝ)) / (2 * Real.pi) =
        δ ^ 4 / (4 * Real.pi * (S₁.card : ℝ)) := by ring
    rw [heq]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS₁_floor) (by positivity)
  obtain ⟨U₂, hU₂, hU₂_sub⟩ := hU₁.mono_params hS₁_floor (convBohrRadius_pos hδ) hrad_le
  refine ⟨a, hfa, (a + ·) '' U₂, ⟨U₂, hU₂, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [Set.mem_ofPred_eq, threefold_convolution_mul_eq_compactThreefoldConv m]
  exact hsharp u (hU₁_sub (hU₂_sub hu))

/-- Joint hypothesis non-vacuity witness on the infinite compact abelian group `AddCircle (1 : ℝ)`
using the non-constant function $f(z) = (1 + \Re e^{2\pi i z}) / 2$. -/
theorem nonvacuity_addCircle_compactThreefoldConv :
    ∃ (f : AddCircle (1 : ℝ) → ℝ),
      Measurable f ∧ (∃ z₁ z₂, f z₁ ≠ f z₂) ∧ (∀ z, f z ∈ Set.Icc 0 1) ∧
        ∫ z, f z ∂haarAddProb (AddCircle (1 : ℝ)) = 1 / 2 ∧
        ∃ (a : AddCircle (1 : ℝ))
          (S₁ : Finset (PontryaginDual (Multiplicative (AddCircle (1 : ℝ))))),
          0 < f a ∧ 1 ∈ S₁ ∧ S₁.card ≤ Nat.floor (16 * ((1 / 2 : ℝ)⁻¹) ^ 5) ∧
            ∀ x : AddCircle (1 : ℝ),
              (∀ χ ∈ S₁, ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖ <
                ((1 / 2 : ℝ) ^ 4 / 2) / (16 * ((1 / 2 : ℝ)⁻¹) ^ 5)) →
              0 < compactThreefoldConv f f (a + x) := by
  let χ₀ : PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) :=
    { toFun := fun x ↦ AddCircle.toCircle (Multiplicative.toAdd x)
      map_one' := by simp [toAdd_one]
      map_mul' := fun x y ↦ by simp [toAdd_mul, AddCircle.toCircle_add]
      continuous_toFun := AddCircle.continuous_toCircle.comp continuous_toAdd }
  let f : AddCircle (1 : ℝ) → ℝ := fun z ↦ (1 + (AddCircle.toCircle z : ℂ).re) / 2
  have hf_cont : Continuous f := (continuous_const.add (Complex.continuous_re.comp
    (continuous_subtype_val.comp AddCircle.continuous_toCircle))).div_const 2
  have hf_bdd : ∀ z : AddCircle (1 : ℝ), f z ∈ Set.Icc 0 1 := fun z ↦ by
    have hre_abs : |(AddCircle.toCircle z : ℂ).re| ≤ 1 := by
      simpa [Circle.norm_coe] using Complex.abs_re_le_norm (AddCircle.toCircle z : ℂ)
    exact ⟨by dsimp [f]; linarith [(abs_le.mp hre_abs).1],
      by dsimp [f]; linarith [(abs_le.mp hre_abs).2]⟩
  have htoCircle_half : (AddCircle.toCircle ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = -1 := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
      show (2 * Real.pi / (1 : ℝ) * (1 / 2 : ℝ) : ℝ) = Real.pi by ring]
    simp [Complex.exp_pi_mul_I]
  have hχ₀_ne : χ₀ ≠ 1 := fun hEq ↦ by
    have hval := congrArg (fun χ : PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) ↦
      (χ (Multiplicative.ofAdd ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) : ℂ)) hEq
    change (AddCircle.toCircle ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = 1 at hval
    rw [htoCircle_half] at hval; have hre := congrArg Complex.re hval; norm_num at hre
  have hi_c : Integrable (fun z : AddCircle (1 : ℝ) ↦ (AddCircle.toCircle z : ℂ))
      (haarAddProb (AddCircle (1 : ℝ))) :=
    (memLp_two_of_continuous (continuous_subtype_val.comp
      (AddCircle.continuous_toCircle (T := (1 : ℝ))))).integrable one_le_two
  have hint_χ₀ : ∫ z : AddCircle (1 : ℝ), (AddCircle.toCircle z : ℂ).re
      ∂haarAddProb (AddCircle (1 : ℝ)) = 0 := by
    have hc : ∫ x : Multiplicative (AddCircle (1 : ℝ)), (χ₀ x : ℂ)
        ∂TauCeti.haarProb (Multiplicative (AddCircle (1 : ℝ))) = 0 := by
      classical simpa [hχ₀_ne] using PontryaginDual.integral_eq_ite χ₀
    have hc' : ∫ z : AddCircle (1 : ℝ), (AddCircle.toCircle z : ℂ)
        ∂haarAddProb (AddCircle (1 : ℝ)) = 0 := by rw [integral_haarAddProb_eq]; exact hc
    have hre_eq := Complex.reCLM.integral_comp_comm hi_c
    change ∫ z : AddCircle (1 : ℝ), (AddCircle.toCircle z : ℂ).re ∂_ = _ at hre_eq
    rw [hre_eq, hc', map_zero]
  have hf_int : ∫ z : AddCircle (1 : ℝ), f z ∂haarAddProb (AddCircle (1 : ℝ)) = 1 / 2 := by
    have hi : Integrable (fun z : AddCircle (1 : ℝ) ↦ (AddCircle.toCircle z : ℂ).re)
        (haarAddProb (AddCircle (1 : ℝ))) :=
      (memLp_two_of_continuous (Complex.continuous_re.comp (continuous_subtype_val.comp
        (AddCircle.continuous_toCircle (T := (1 : ℝ)))))).integrable one_le_two
    have heq : f = fun z ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * (AddCircle.toCircle z : ℂ).re := by
      ext z; dsimp [f]; ring
    rw [heq, integral_add (integrable_const (1 / 2)) (hi.const_mul (1 / 2)),
      integral_const_mul, hint_χ₀]; simp
  have hf_nonconst : ∃ z₁ z₂ : AddCircle (1 : ℝ), f z₁ ≠ f z₂ := ⟨0, (1 / 2 : ℝ), by
    have hf0 : f 0 = 1 := by simp [f]
    have hfhalf : f ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      dsimp only [f]; rw [htoCircle_half]; norm_num
    rw [hf0, hfhalf]; norm_num⟩
  obtain ⟨a, S₁, hfa, h1, -, hcard, -, hunif⟩ :=
    charNhds_compactThreefoldConv_pos_of_integral_ge (haarAddProb (AddCircle (1 : ℝ)))
      (by norm_num : (0 : ℝ) < 1 / 2) hf_cont.measurable hf_cont.measurable hf_bdd hf_bdd
      hf_int.symm.le hf_int.symm.le
  exact ⟨f, hf_cont.measurable, hf_nonconst, hf_bdd, hf_int, a, S₁, hfa, h1, hcard, hunif⟩

end QuantitativeBounds

end Papers.arxiv_1608_02111
