module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Mete Taştan, "Biwarped product
   submanifolds of a K\"{a}hler manifold", arXiv:1611.08469, https://arxiv.org/abs/1611.08469.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Biwarped Product Riemannian Manifolds and Covariant Derivative Formulas

Riemannian geometry of biwarped product manifolds `M₀ ×_{f₁} M₁ ×_{f₂} M₂` (modeled on
`M₀ × (M₁ × M₂)`) with smooth positive warping functions `f₁, f₂ : M₀ → ℝ`: metric
characterization, constructive `RiemannianMetric` realization, local triviality, factor vector
field lifts, Koszul formula decomposition, and the Levi-Civita covariant derivative identities.

## Main declarations

- `Papers.arxiv_1611_08469.IsBiwarpedProduct`: predicate stating that a Riemannian metric on
  `M₀ × (M₁ × M₂)` is the biwarped product of `M₀`, `M₁`, `M₂` with warping functions `f₁, f₂`.
- `Papers.arxiv_1611_08469.biwarpedProdRiemannianMetric`: constructive `RiemannianMetric` on
  `M₀ × (M₁ × M₂)` for nowhere-vanishing `f₁, f₂ : M₀ → ℝ`.
- `Papers.arxiv_1611_08469.IsTrivialBiwarpedProduct`: local constancy (`df₁ = 0` and `df₂ = 0`)
  of both warping functions.
- `Papers.arxiv_1611_08469.biwarpedProdVectorField`, `Papers.arxiv_1611_08469.liftBase`,
  `Papers.arxiv_1611_08469.liftFiber₁`, `Papers.arxiv_1611_08469.liftFiber₂`: horizontal
  and vertical lifts of factor vector fields.
- `Papers.arxiv_1611_08469.IsBiwarpedProduct.leviCivitaConnection_liftBase_liftBase`,
  `Papers.arxiv_1611_08469.IsBiwarpedProduct.leviCivitaConnection_liftBase_liftFiber₁`,
  `Papers.arxiv_1611_08469.IsBiwarpedProduct.leviCivitaConnection_liftFiber₁_liftBase`,
  `Papers.arxiv_1611_08469.IsBiwarpedProduct.leviCivitaConnection_liftBase_liftFiber₂`,
  `Papers.arxiv_1611_08469.IsBiwarpedProduct.leviCivitaConnection_liftFiber₂_liftBase`,
  `Papers.arxiv_1611_08469.IsBiwarpedProduct.leviCivitaConnection_liftFiber₁_liftFiber₂`,
  `Papers.arxiv_1611_08469.IsBiwarpedProduct.leviCivitaConnection_liftFiber₂_liftFiber₁`,
  `Papers.arxiv_1611_08469.IsBiwarpedProduct.leviCivitaConnection_liftFiber₁_liftFiber₁`,
  `Papers.arxiv_1611_08469.IsBiwarpedProduct.leviCivitaConnection_liftFiber₂_liftFiber₂`:
  covariant derivative formulas for biwarped products.

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 2.1):

- Definition of multiply/biwarped product metric and triviality: `IsBiwarpedProduct`,
  `biwarpedProdRiemannianMetric`, `IsTrivialBiwarpedProduct`.
- Lemma 2.1 (Eqs. (2.1)–(2.3)):
  `IsBiwarpedProduct.leviCivitaConnection_liftBase_liftBase`,
  `IsBiwarpedProduct.leviCivitaConnection_liftBase_liftFiber₁`,
  `IsBiwarpedProduct.leviCivitaConnection_liftFiber₁_liftBase`,
  `IsBiwarpedProduct.leviCivitaConnection_liftBase_liftFiber₂`,
  `IsBiwarpedProduct.leviCivitaConnection_liftFiber₂_liftBase`,
  `IsBiwarpedProduct.leviCivitaConnection_liftFiber₁_liftFiber₂`,
  `IsBiwarpedProduct.leviCivitaConnection_liftFiber₂_liftFiber₁`,
  `IsBiwarpedProduct.leviCivitaConnection_liftFiber₁_liftFiber₁`,
  `IsBiwarpedProduct.leviCivitaConnection_liftFiber₂_liftFiber₂`.

-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_1611_08469

section MetricAndDefinition

variable
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Decomposition of a tangent vector on `M₀ × (M₁ × M₂)` into its three factor components. -/
def tripleTangentEquiv (p : M₀ × (M₁ × M₂)) :
    TangentSpace (I₀.prod (I₁.prod I₂)) p ≃L[ℝ]
      TangentSpace I₀ p.1 × (TangentSpace I₁ p.2.1 × TangentSpace I₂ p.2.2) :=
  (tangentSpaceProdEquiv (I := I₀) (J := I₁.prod I₂) p).trans
    ((ContinuousLinearEquiv.refl ℝ (TangentSpace I₀ p.1)).prodCongr
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) p.2))

@[simp]
theorem tripleTangentEquiv_apply (p : M₀ × (M₁ × M₂))
    (v : TangentSpace (I₀.prod (I₁.prod I₂)) p) :
    tripleTangentEquiv p v =
      ((tangentSpaceProdEquiv (I := I₀) (J := I₁.prod I₂) p v).1,
        ((tangentSpaceProdEquiv (I := I₁) (J := I₂) p.2
            (tangentSpaceProdEquiv (I := I₀) (J := I₁.prod I₂) p v).2).1,
          (tangentSpaceProdEquiv (I := I₁) (J := I₂) p.2
            (tangentSpaceProdEquiv (I := I₀) (J := I₁.prod I₂) p v).2).2)) := by
  simp only [tripleTangentEquiv, ContinuousLinearEquiv.trans_apply, tangentSpaceProdEquiv_apply]
  exact Prod.ext rfl (tangentSpaceProdEquiv_apply p.2 v.2)

@[simp]
theorem tripleTangentEquiv_symm_apply (p : M₀ × (M₁ × M₂))
    (u : TangentSpace I₀ p.1 × (TangentSpace I₁ p.2.1 × TangentSpace I₂ p.2.2)) :
    (tripleTangentEquiv p).symm u =
      (tangentSpaceProdEquiv (I := I₀) (J := I₁.prod I₂) p).symm
        (u.1, (tangentSpaceProdEquiv (I := I₁) (J := I₂) p.2).symm u.2) := by
  simp [tripleTangentEquiv, ContinuousLinearEquiv.prodCongr_apply]; rfl

private def biwarpedProdTangentInner
    (g₀ : RiemannianMetric (fun x₀ : M₀ ↦ TangentSpace I₀ x₀))
    (f₁ f₂ : M₀ → ℝ)
    (g₁ : RiemannianMetric (fun x₁ : M₁ ↦ TangentSpace I₁ x₁))
    (g₂ : RiemannianMetric (fun x₂ : M₂ ↦ TangentSpace I₂ x₂))
    (p : M₀ × (M₁ × M₂)) :
    TangentSpace (I₀.prod (I₁.prod I₂)) p →L[ℝ]
      TangentSpace (I₀.prod (I₁.prod I₂)) p →L[ℝ] ℝ :=
  let e := tripleTangentEquiv (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    ((ContinuousLinearMap.coprodEquivL (S := ℝ)).toContinuousLinearMap.comp
      ((g₀.inner p.1).prodMap
        ((ContinuousLinearMap.coprodEquivL (S := ℝ)).toContinuousLinearMap.comp
          ((f₁ p.1 ^ 2 • g₁.inner p.2.1).prodMap (f₂ p.1 ^ 2 • g₂.inner p.2.2)))))

private theorem biwarpedProdTangentInner_apply
    (g₀ : RiemannianMetric (fun x₀ : M₀ ↦ TangentSpace I₀ x₀))
    (f₁ f₂ : M₀ → ℝ)
    (g₁ : RiemannianMetric (fun x₁ : M₁ ↦ TangentSpace I₁ x₁))
    (g₂ : RiemannianMetric (fun x₂ : M₂ ↦ TangentSpace I₂ x₂))
    (p : M₀ × (M₁ × M₂)) (v w : TangentSpace (I₀.prod (I₁.prod I₂)) p) :
    biwarpedProdTangentInner g₀ f₁ f₂ g₁ g₂ p v w =
      g₀.inner p.1 (tripleTangentEquiv p v).1 (tripleTangentEquiv p w).1 +
        f₁ p.1 ^ 2 * g₁.inner p.2.1 (tripleTangentEquiv p v).2.1 (tripleTangentEquiv p w).2.1 +
        f₂ p.1 ^ 2 * g₂.inner p.2.2 (tripleTangentEquiv p v).2.2 (tripleTangentEquiv p w).2.2 := by
  change (g₀.inner p.1 (tripleTangentEquiv p v).1 (tripleTangentEquiv p w).1 +
      (f₁ p.1 ^ 2 * g₁.inner p.2.1 (tripleTangentEquiv p v).2.1 (tripleTangentEquiv p w).2.1 +
        f₂ p.1 ^ 2 * g₂.inner p.2.2 (tripleTangentEquiv p v).2.2 (tripleTangentEquiv p w).2.2)) = _
  ring

/-- The biwarped product Riemannian metric on `M₀ × (M₁ × M₂)` with base metric `g₀`, fiber
metrics `g₁, g₂`, and nowhere-vanishing warping functions `f₁, f₂ : M₀ → ℝ`. -/
def biwarpedProdRiemannianMetric
    (g₀ : RiemannianMetric (fun x₀ : M₀ ↦ TangentSpace I₀ x₀))
    (f₁ f₂ : M₀ → ℝ) (hf₁ : ∀ x₀, f₁ x₀ ≠ 0) (hf₂ : ∀ x₀, f₂ x₀ ≠ 0)
    (g₁ : RiemannianMetric (fun x₁ : M₁ ↦ TangentSpace I₁ x₁))
    (g₂ : RiemannianMetric (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)) :
    RiemannianMetric (fun p : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) p) where
  inner := biwarpedProdTangentInner g₀ f₁ f₂ g₁ g₂
  symm p v w := by
    rw [biwarpedProdTangentInner_apply, biwarpedProdTangentInner_apply,
      g₀.symm, g₁.symm, g₂.symm]
  pos p v hv := by
    set e := tripleTangentEquiv (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p
    rw [biwarpedProdTangentInner_apply]
    have hev : e v ≠ 0 := e.toLinearEquiv.map_ne_zero_iff.mpr hv
    have hs₁ : 0 < f₁ p.1 ^ 2 := sq_pos_of_ne_zero (hf₁ p.1)
    have hs₂ : 0 < f₂ p.1 ^ 2 := sq_pos_of_ne_zero (hf₂ p.1)
    have hnn₀ : 0 ≤ g₀.inner p.1 (e v).1 (e v).1 := (g₀.toCore p.1).re_inner_nonneg _
    have hnn₁ : 0 ≤ f₁ p.1 ^ 2 * g₁.inner p.2.1 (e v).2.1 (e v).2.1 :=
      mul_nonneg hs₁.le ((g₁.toCore p.2.1).re_inner_nonneg _)
    have hnn₂ : 0 ≤ f₂ p.1 ^ 2 * g₂.inner p.2.2 (e v).2.2 (e v).2.2 :=
      mul_nonneg hs₂.le ((g₂.toCore p.2.2).re_inner_nonneg _)
    rcases eq_or_ne (e v).1 0 with h₀ | h₀
    · rcases eq_or_ne (e v).2.1 0 with h₁ | h₁
      · have h₂ : (e v).2.2 ≠ 0 := fun h₂ ↦ hev (Prod.ext h₀ (Prod.ext h₁ h₂))
        rw [h₀, h₁, map_zero, map_zero, mul_zero, add_zero, zero_add]
        exact mul_pos hs₂ (g₂.pos p.2.2 _ h₂)
      · have hpos₁ : 0 < f₁ p.1 ^ 2 * g₁.inner p.2.1 (e v).2.1 (e v).2.1 :=
          mul_pos hs₁ (g₁.pos p.2.1 _ h₁)
        linarith
    · have hpos₀ : 0 < g₀.inner p.1 (e v).1 (e v).1 := g₀.pos p.1 _ h₀
      linarith
  continuousAt p := by
    set e := tripleTangentEquiv (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p
    have h₀ : ContinuousAt (fun v ↦ g₀.inner p.1 (e v).1 (e v).1) 0 :=
      (g₀.continuousAt p.1).comp_of_eq (continuous_fst.comp e.continuous).continuousAt (by simp)
    have h₁ : ContinuousAt (fun v ↦ g₁.inner p.2.1 (e v).2.1 (e v).2.1) 0 :=
      (g₁.continuousAt p.2.1).comp_of_eq
        ((continuous_fst.comp continuous_snd).comp e.continuous).continuousAt (by simp)
    have h₂ : ContinuousAt (fun v ↦ g₂.inner p.2.2 (e v).2.2 (e v).2.2) 0 :=
      (g₂.continuousAt p.2.2).comp_of_eq
        ((continuous_snd.comp continuous_snd).comp e.continuous).continuousAt (by simp)
    have heq : (fun v ↦ biwarpedProdTangentInner g₀ f₁ f₂ g₁ g₂ p v v) =
        fun v ↦ g₀.inner p.1 (e v).1 (e v).1 +
          f₁ p.1 ^ 2 * g₁.inner p.2.1 (e v).2.1 (e v).2.1 +
          f₂ p.1 ^ 2 * g₂.inner p.2.2 (e v).2.2 (e v).2.2 :=
      funext fun v ↦ biwarpedProdTangentInner_apply g₀ f₁ f₂ g₁ g₂ p v v
    rw [heq]
    exact (h₀.add (continuousAt_const.mul h₁)).add (continuousAt_const.mul h₂)
  isVonNBounded p := by
    set e := tripleTangentEquiv (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p
    set c₁ := |f₁ p.1|
    set c₂ := |f₂ p.1|
    have hc₁ : 0 < c₁ := abs_pos.mpr (hf₁ p.1)
    have hc₂ : 0 < c₂ := abs_pos.mpr (hf₂ p.1)
    let scale : TangentSpace I₀ p.1 × (TangentSpace I₁ p.2.1 × TangentSpace I₂ p.2.2) →L[ℝ]
        TangentSpace I₀ p.1 × (TangentSpace I₁ p.2.1 × TangentSpace I₂ p.2.2) :=
      (ContinuousLinearMap.id ℝ _).prodMap
        ((c₁⁻¹ • ContinuousLinearMap.id ℝ _).prodMap (c₂⁻¹ • ContinuousLinearMap.id ℝ _))
    refine (((g₀.isVonNBounded p.1).prod
      ((g₁.isVonNBounded p.2.1).prod (g₂.isVonNBounded p.2.2))).image
      (e.symm.toContinuousLinearMap.comp scale)).subset ?_
    intro v hv
    rw [mem_ofPred_eq, biwarpedProdTangentInner_apply] at hv
    have hnn₀ : 0 ≤ g₀.inner p.1 (e v).1 (e v).1 := (g₀.toCore p.1).re_inner_nonneg _
    have hnn₁ : 0 ≤ f₁ p.1 ^ 2 * g₁.inner p.2.1 (e v).2.1 (e v).2.1 :=
      mul_nonneg (sq_nonneg _) ((g₁.toCore p.2.1).re_inner_nonneg _)
    have hnn₂ : 0 ≤ f₂ p.1 ^ 2 * g₂.inner p.2.2 (e v).2.2 (e v).2.2 :=
      mul_nonneg (sq_nonneg _) ((g₂.toCore p.2.2).re_inner_nonneg _)
    have hc₁_sq : c₁ * c₁ = f₁ p.1 ^ 2 := by rw [← sq, sq_abs]
    have hc₂_sq : c₂ * c₂ = f₂ p.1 ^ 2 := by rw [← sq, sq_abs]
    refine ⟨((e v).1, (c₁ • (e v).2.1, c₂ • (e v).2.2)), ⟨?_, ⟨?_, ?_⟩⟩, ?_⟩
    · change g₀.inner p.1 (e v).1 (e v).1 < 1; linarith
    · change g₁.inner p.2.1 (c₁ • (e v).2.1) (c₁ • (e v).2.1) < 1
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, hc₁_sq]; linarith
    · change g₂.inner p.2.2 (c₂ • (e v).2.2) (c₂ • (e v).2.2) < 1
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, hc₂_sq]; linarith
    · simp [scale, smul_smul, inv_mul_cancel₀ hc₁.ne', inv_mul_cancel₀ hc₂.ne']

@[simp]
theorem biwarpedProdRiemannianMetric_inner
    (g₀ : RiemannianMetric (fun x₀ : M₀ ↦ TangentSpace I₀ x₀))
    (f₁ f₂ : M₀ → ℝ) (hf₁ : ∀ x₀, f₁ x₀ ≠ 0) (hf₂ : ∀ x₀, f₂ x₀ ≠ 0)
    (g₁ : RiemannianMetric (fun x₁ : M₁ ↦ TangentSpace I₁ x₁))
    (g₂ : RiemannianMetric (fun x₂ : M₂ ↦ TangentSpace I₂ x₂))
    (p : M₀ × (M₁ × M₂)) (v w : TangentSpace (I₀.prod (I₁.prod I₂)) p) :
    (biwarpedProdRiemannianMetric g₀ f₁ f₂ hf₁ hf₂ g₁ g₂).inner p v w =
      g₀.inner p.1 (tripleTangentEquiv p v).1 (tripleTangentEquiv p w).1 +
        f₁ p.1 ^ 2 * g₁.inner p.2.1 (tripleTangentEquiv p v).2.1 (tripleTangentEquiv p w).2.1 +
        f₂ p.1 ^ 2 * g₂.inner p.2.2 (tripleTangentEquiv p v).2.2 (tripleTangentEquiv p w).2.2 :=
  biwarpedProdTangentInner_apply g₀ f₁ f₂ g₁ g₂ p v w

/-- A biwarped product `M₀ ×_{f₁} M₁ ×_{f₂} M₂` is **trivial** when both warping functions `f₁`
and `f₂` have vanishing differential on the base `M₀` (i.e., are locally constant). -/
@[expose] def IsTrivialBiwarpedProduct (f₁ f₂ : M₀ → ℝ) : Prop :=
  ∀ (x₀ : M₀) (v₀ : TangentSpace I₀ x₀),
    mvfderiv I₀ f₁ x₀ v₀ = 0 ∧ mvfderiv I₀ f₂ x₀ v₀ = 0

theorem isTrivialBiwarpedProduct_def (f₁ f₂ : M₀ → ℝ) :
    IsTrivialBiwarpedProduct (I₀ := I₀) f₁ f₂ ↔
      ∀ (x₀ : M₀) (v₀ : TangentSpace I₀ x₀),
        mvfderiv I₀ f₁ x₀ v₀ = 0 ∧ mvfderiv I₀ f₂ x₀ v₀ = 0 :=
  Iff.rfl

end MetricAndDefinition

/-- Predicate stating that the Riemannian metric installed on `M₀ × (M₁ × M₂)` is the
**biwarped product** `M₀ ×_{f₁} M₁ ×_{f₂} M₂` with warping functions `f₁, f₂ : M₀ → ℝ`:
`⟪(u₀, u₁, u₂), (v₀, v₁, v₂)⟫ = ⟪u₀, v₀⟫ + f₁(x₀)² ⟪u₁, v₁⟫ + f₂(x₀)² ⟪u₂, v₂⟫`. -/
structure IsBiwarpedProduct
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] (I₀ : ModelWithCorners ℝ E₀ H₀)
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    (M₀ : Type*) [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
    (M₁ : Type*) [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
    (M₂ : Type*) [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
    [RiemannianBundle (fun p : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) p)]
    (f₁ f₂ : M₀ → ℝ) : Prop where
  /-- Inner product formula on `M₀ ×_{f₁} M₁ ×_{f₂} M₂`. -/
  inner_eq (p : M₀ × (M₁ × M₂)) (v w : TangentSpace (I₀.prod (I₁.prod I₂)) p) :
    inner ℝ v w =
      inner ℝ (tripleTangentEquiv p v).1 (tripleTangentEquiv p w).1 +
        f₁ p.1 ^ 2 * inner ℝ (tripleTangentEquiv p v).2.1 (tripleTangentEquiv p w).2.1 +
        f₂ p.1 ^ 2 * inner ℝ (tripleTangentEquiv p v).2.2 (tripleTangentEquiv p w).2.2

section VectorFields

variable
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Assemble three factor vector fields `X₀` on `M₀`, `X₁` on `M₁`, `X₂` on `M₂` into a vector
field on `M₀ × (M₁ × M₂)`. -/
def biwarpedProdVectorField
    (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀)
    (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁)
    (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂) :
    Π p : M₀ × (M₁ × M₂), TangentSpace (I₀.prod (I₁.prod I₂)) p :=
  prodVectorField X₀ (prodVectorField X₁ X₂)

theorem biwarpedProdVectorField_def
    (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀)
    (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁)
    (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂) :
    biwarpedProdVectorField X₀ X₁ X₂ = prodVectorField X₀ (prodVectorField X₁ X₂) := by
  rfl

@[simp]
theorem biwarpedProdVectorField_fst
    (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀)
    (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁)
    (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂) (p : M₀ × (M₁ × M₂)) :
    (biwarpedProdVectorField X₀ X₁ X₂ p).1 = X₀ p.1 := by
  rw [biwarpedProdVectorField, prodVectorField_fst]

@[simp]
theorem biwarpedProdVectorField_snd_fst
    (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀)
    (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁)
    (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂) (p : M₀ × (M₁ × M₂)) :
    (biwarpedProdVectorField X₀ X₁ X₂ p).2.1 = X₁ p.2.1 := by
  rw [biwarpedProdVectorField, prodVectorField_snd, prodVectorField_fst]

@[simp]
theorem biwarpedProdVectorField_snd_snd
    (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀)
    (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁)
    (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂) (p : M₀ × (M₁ × M₂)) :
    (biwarpedProdVectorField X₀ X₁ X₂ p).2.2 = X₂ p.2.2 := by
  rw [biwarpedProdVectorField, prodVectorField_snd, prodVectorField_snd]

theorem tripleTangentEquiv_biwarpedProdVectorField
    (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀)
    (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁)
    (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂) (p : M₀ × (M₁ × M₂)) :
    tripleTangentEquiv p (biwarpedProdVectorField X₀ X₁ X₂ p) = (X₀ p.1, (X₁ p.2.1, X₂ p.2.2)) := by
  simp

/-- Horizontal lift of a vector field `X₀` on the base `M₀` to `M₀ × (M₁ × M₂)`. -/
def liftBase (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀) :
    Π p : M₀ × (M₁ × M₂), TangentSpace (I₀.prod (I₁.prod I₂)) p :=
  biwarpedProdVectorField X₀ 0 0

theorem liftBase_def (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀) :
    liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) X₀ = biwarpedProdVectorField X₀ 0 0 := by
  rfl

@[simp]
theorem liftBase_fst (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀) (p : M₀ × (M₁ × M₂)) :
    (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) X₀ p).1 = X₀ p.1 := by
  rw [liftBase, biwarpedProdVectorField_fst]

@[simp]
theorem liftBase_snd_fst (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀) (p : M₀ × (M₁ × M₂)) :
    (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) X₀ p).2.1 =
      (0 : TangentSpace I₁ p.2.1) := by
  rw [liftBase, biwarpedProdVectorField_snd_fst, Pi.zero_apply]

@[simp]
theorem liftBase_snd_snd (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀) (p : M₀ × (M₁ × M₂)) :
    (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) X₀ p).2.2 =
      (0 : TangentSpace I₂ p.2.2) := by
  rw [liftBase, biwarpedProdVectorField_snd_snd, Pi.zero_apply]

theorem tripleTangentEquiv_liftBase
    (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀) (p : M₀ × (M₁ × M₂)) :
    tripleTangentEquiv p (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) X₀ p) =
      (X₀ p.1, (0, 0)) := by
  simp

/-- Vertical lift of a vector field `X₁` on the first fiber `M₁` to `M₀ × (M₁ × M₂)`. -/
def liftFiber₁ (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁) :
    Π p : M₀ × (M₁ × M₂), TangentSpace (I₀.prod (I₁.prod I₂)) p :=
  biwarpedProdVectorField 0 X₁ 0

theorem liftFiber₁_def (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁) :
    liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁ = biwarpedProdVectorField 0 X₁ 0 := by
  rfl

@[simp]
theorem liftFiber₁_fst (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁) (p : M₀ × (M₁ × M₂)) :
    (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁ p).1 =
      (0 : TangentSpace I₀ p.1) := by
  rw [liftFiber₁, biwarpedProdVectorField_fst, Pi.zero_apply]

@[simp]
theorem liftFiber₁_snd_fst (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁) (p : M₀ × (M₁ × M₂)) :
    (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁ p).2.1 = X₁ p.2.1 := by
  rw [liftFiber₁, biwarpedProdVectorField_snd_fst]

@[simp]
theorem liftFiber₁_snd_snd (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁) (p : M₀ × (M₁ × M₂)) :
    (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁ p).2.2 =
      (0 : TangentSpace I₂ p.2.2) := by
  rw [liftFiber₁, biwarpedProdVectorField_snd_snd, Pi.zero_apply]

theorem tripleTangentEquiv_liftFiber₁
    (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁) (p : M₀ × (M₁ × M₂)) :
    tripleTangentEquiv p (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁ p) =
      (0, (X₁ p.2.1, 0)) := by
  simp

/-- Vertical lift of a vector field `X₂` on the second fiber `M₂` to `M₀ × (M₁ × M₂)`. -/
def liftFiber₂ (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂) :
    Π p : M₀ × (M₁ × M₂), TangentSpace (I₀.prod (I₁.prod I₂)) p :=
  biwarpedProdVectorField 0 0 X₂

theorem liftFiber₂_def (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂) :
    liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) X₂ = biwarpedProdVectorField 0 0 X₂ := by
  rfl

@[simp]
theorem liftFiber₂_fst (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂) (p : M₀ × (M₁ × M₂)) :
    (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) X₂ p).1 =
      (0 : TangentSpace I₀ p.1) := by
  rw [liftFiber₂, biwarpedProdVectorField_fst, Pi.zero_apply]

@[simp]
theorem liftFiber₂_snd_fst (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂) (p : M₀ × (M₁ × M₂)) :
    (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) X₂ p).2.1 =
      (0 : TangentSpace I₁ p.2.1) := by
  rw [liftFiber₂, biwarpedProdVectorField_snd_fst, Pi.zero_apply]

@[simp]
theorem liftFiber₂_snd_snd (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂) (p : M₀ × (M₁ × M₂)) :
    (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) X₂ p).2.2 = X₂ p.2.2 := by
  rw [liftFiber₂, biwarpedProdVectorField_snd_snd]

theorem tripleTangentEquiv_liftFiber₂
    (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂) (p : M₀ × (M₁ × M₂)) :
    tripleTangentEquiv p (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) X₂ p) =
      (0, (0, X₂ p.2.2)) := by
  simp

/-- The lifted base distribution `ℒ(M₀)` on `M₀ × (M₁ × M₂)`. -/
@[expose] def baseDistribution (p : M₀ × (M₁ × M₂)) :
    Submodule ℝ (TangentSpace (I₀.prod (I₁.prod I₂)) p) where
  carrier := {v | (tripleTangentEquiv p v).2.1 = 0 ∧ (tripleTangentEquiv p v).2.2 = 0}
  zero_mem' := by
    change (tripleTangentEquiv p 0).2.1 = 0 ∧ (tripleTangentEquiv p 0).2.2 = 0
    simp only [map_zero, Prod.fst_zero, Prod.snd_zero, and_self]
  add_mem' := by
    intro a b ha hb
    change (tripleTangentEquiv p (a + b)).2.1 = 0 ∧ (tripleTangentEquiv p (a + b)).2.2 = 0
    simp only [map_add, Prod.fst_add, Prod.snd_add, ha.1, hb.1, ha.2, hb.2, add_zero, and_self]
  smul_mem' := by
    intro c a ha
    change (tripleTangentEquiv p (c • a)).2.1 = 0 ∧ (tripleTangentEquiv p (c • a)).2.2 = 0
    have hsm : tripleTangentEquiv p (c • a) = c • tripleTangentEquiv p a :=
      map_smul (tripleTangentEquiv p) c a
    rw [hsm]
    change c • (tripleTangentEquiv p a).2.1 = 0 ∧ c • (tripleTangentEquiv p a).2.2 = 0
    rw [ha.1, ha.2, smul_zero, smul_zero]
    exact ⟨rfl, rfl⟩

/-- The lifted first fiber distribution `ℒ(M₁)` on `M₀ × (M₁ × M₂)`. -/
@[expose] def fiber₁Distribution (p : M₀ × (M₁ × M₂)) :
    Submodule ℝ (TangentSpace (I₀.prod (I₁.prod I₂)) p) where
  carrier := {v | (tripleTangentEquiv p v).1 = 0 ∧ (tripleTangentEquiv p v).2.2 = 0}
  zero_mem' := by
    change (tripleTangentEquiv p 0).1 = 0 ∧ (tripleTangentEquiv p 0).2.2 = 0
    simp only [map_zero, Prod.fst_zero, Prod.snd_zero, and_self]
  add_mem' := by
    intro a b ha hb
    change (tripleTangentEquiv p (a + b)).1 = 0 ∧ (tripleTangentEquiv p (a + b)).2.2 = 0
    simp only [map_add, Prod.fst_add, Prod.snd_add, ha.1, hb.1, ha.2, hb.2, add_zero, and_self]
  smul_mem' := by
    intro c a ha
    change (tripleTangentEquiv p (c • a)).1 = 0 ∧ (tripleTangentEquiv p (c • a)).2.2 = 0
    have hsm : tripleTangentEquiv p (c • a) = c • tripleTangentEquiv p a :=
      map_smul (tripleTangentEquiv p) c a
    rw [hsm]
    change c • (tripleTangentEquiv p a).1 = 0 ∧ c • (tripleTangentEquiv p a).2.2 = 0
    rw [ha.1, ha.2, smul_zero, smul_zero]
    exact ⟨rfl, rfl⟩

/-- The lifted second fiber distribution `ℒ(M₂)` on `M₀ × (M₁ × M₂)`. -/
@[expose] def fiber₂Distribution (p : M₀ × (M₁ × M₂)) :
    Submodule ℝ (TangentSpace (I₀.prod (I₁.prod I₂)) p) where
  carrier := {v | (tripleTangentEquiv p v).1 = 0 ∧ (tripleTangentEquiv p v).2.1 = 0}
  zero_mem' := by
    change (tripleTangentEquiv p 0).1 = 0 ∧ (tripleTangentEquiv p 0).2.1 = 0
    simp only [map_zero, Prod.fst_zero, Prod.snd_zero, and_self]
  add_mem' := by
    intro a b ha hb
    change (tripleTangentEquiv p (a + b)).1 = 0 ∧ (tripleTangentEquiv p (a + b)).2.1 = 0
    simp only [map_add, Prod.fst_add, Prod.snd_add, ha.1, hb.1, ha.2, hb.2, add_zero, and_self]
  smul_mem' := by
    intro c a ha
    change (tripleTangentEquiv p (c • a)).1 = 0 ∧ (tripleTangentEquiv p (c • a)).2.1 = 0
    have hsm : tripleTangentEquiv p (c • a) = c • tripleTangentEquiv p a :=
      map_smul (tripleTangentEquiv p) c a
    rw [hsm]
    change c • (tripleTangentEquiv p a).1 = 0 ∧ c • (tripleTangentEquiv p a).2.1 = 0
    rw [ha.1, ha.2, smul_zero, smul_zero]
    exact ⟨rfl, rfl⟩

theorem liftBase_mem_baseDistribution (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀) (p : M₀ × (M₁ × M₂)) :
    liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) X₀ p ∈ baseDistribution p := by
  change (tripleTangentEquiv p (liftBase X₀ p)).2.1 = 0 ∧
    (tripleTangentEquiv p (liftBase X₀ p)).2.2 = 0
  simp

theorem liftFiber₁_mem_fiber₁Distribution (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁)
    (p : M₀ × (M₁ × M₂)) :
    liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁ p ∈ fiber₁Distribution p := by
  change (tripleTangentEquiv p (liftFiber₁ X₁ p)).1 = 0 ∧
    (tripleTangentEquiv p (liftFiber₁ X₁ p)).2.2 = 0
  simp

theorem liftFiber₂_mem_fiber₂Distribution (X₂ : Π x₂ : M₂, TangentSpace I₂ x₂)
    (p : M₀ × (M₁ × M₂)) :
    liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) X₂ p ∈ fiber₂Distribution p := by
  change (tripleTangentEquiv p (liftFiber₂ X₂ p)).1 = 0 ∧
    (tripleTangentEquiv p (liftFiber₂ X₂ p)).2.1 = 0
  simp

section LieBracket

variable
  [FiniteDimensional ℝ E₀] [IsManifold I₀ 2 M₀]
  [FiniteDimensional ℝ E₁] [IsManifold I₁ 2 M₁]
  [FiniteDimensional ℝ E₂] [IsManifold I₂ 2 M₂]

omit [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
theorem mdifferentiableAt_biwarpedProdVectorField
    {X₀ : Π x₀ : M₀, TangentSpace I₀ x₀} {X₁ : Π x₁ : M₁, TangentSpace I₁ x₁}
    {X₂ : Π x₂ : M₂, TangentSpace I₂ x₂} {p : M₀ × (M₁ × M₂)}
    (hX₀ : MDiffAt (T% X₀) p.1) (hX₁ : MDiffAt (T% X₁) p.2.1) (hX₂ : MDiffAt (T% X₂) p.2.2) :
    MDiffAt (T% (biwarpedProdVectorField X₀ X₁ X₂)) p :=
  mdifferentiableAt_prodVectorField hX₀ (mdifferentiableAt_prodVectorField hX₁ hX₂)

omit [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
theorem mdiffAt_liftBase {X₀ : Π x₀ : M₀, TangentSpace I₀ x₀} {p : M₀ × (M₁ × M₂)}
    (hX₀ : MDiffAt (T% X₀) p.1) :
    MDiffAt (T% (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) X₀)) p :=
  mdifferentiableAt_biwarpedProdVectorField hX₀
    ((contMDiff_zeroSection ℝ (TangentSpace I₁)).mdifferentiableAt one_ne_zero)
    ((contMDiff_zeroSection ℝ (TangentSpace I₂)).mdifferentiableAt one_ne_zero)

omit [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
theorem mdiffAt_liftFiber₁ {X₁ : Π x₁ : M₁, TangentSpace I₁ x₁} {p : M₀ × (M₁ × M₂)}
    (hX₁ : MDiffAt (T% X₁) p.2.1) :
    MDiffAt (T% (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁)) p :=
  mdifferentiableAt_biwarpedProdVectorField
    ((contMDiff_zeroSection ℝ (TangentSpace I₀)).mdifferentiableAt one_ne_zero) hX₁
    ((contMDiff_zeroSection ℝ (TangentSpace I₂)).mdifferentiableAt one_ne_zero)

omit [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
theorem mdiffAt_liftFiber₂ {X₂ : Π x₂ : M₂, TangentSpace I₂ x₂} {p : M₀ × (M₁ × M₂)}
    (hX₂ : MDiffAt (T% X₂) p.2.2) :
    MDiffAt (T% (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) X₂)) p :=
  mdifferentiableAt_biwarpedProdVectorField
    ((contMDiff_zeroSection ℝ (TangentSpace I₀)).mdifferentiableAt one_ne_zero)
    ((contMDiff_zeroSection ℝ (TangentSpace I₁)).mdifferentiableAt one_ne_zero) hX₂

private theorem mlieBracket_biwarpedProdVectorField
    {X₀ Y₀ : Π x₀ : M₀, TangentSpace I₀ x₀}
    {X₁ Y₁ : Π x₁ : M₁, TangentSpace I₁ x₁}
    {X₂ Y₂ : Π x₂ : M₂, TangentSpace I₂ x₂} {p : M₀ × (M₁ × M₂)}
    (hX₀ : MDiffAt (T% X₀) p.1) (hY₀ : MDiffAt (T% Y₀) p.1)
    (hX₁ : MDiffAt (T% X₁) p.2.1) (hY₁ : MDiffAt (T% Y₁) p.2.1)
    (hX₂ : MDiffAt (T% X₂) p.2.2) (hY₂ : MDiffAt (T% Y₂) p.2.2) :
    mlieBracket (I₀.prod (I₁.prod I₂))
        (biwarpedProdVectorField X₀ X₁ X₂) (biwarpedProdVectorField Y₀ Y₁ Y₂) p =
      biwarpedProdVectorField
        (mlieBracket I₀ X₀ Y₀) (mlieBracket I₁ X₁ Y₁) (mlieBracket I₂ X₂ Y₂) p := by
  have : IsManifold I₀ (minSmoothness ℝ 2) M₀ := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold I₁ (minSmoothness ℝ 2) M₁ := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold I₂ (minSmoothness ℝ 2) M₂ := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  rw [biwarpedProdVectorField, biwarpedProdVectorField,
    mlieBracket_prodVectorField hX₀ hY₀
      (mdifferentiableAt_prodVectorField hX₁ hX₂) (mdifferentiableAt_prodVectorField hY₁ hY₂)]
  refine Prod.ext ?_ ?_
  · rw [prodVectorField_fst, biwarpedProdVectorField, prodVectorField_fst]
  · rw [prodVectorField_snd, biwarpedProdVectorField, prodVectorField_snd]
    exact mlieBracket_prodVectorField (I := I₁) (J := I₂) hX₁ hY₁ hX₂ hY₂

end LieBracket

section Orthogonality

variable
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  {instRP : RiemannianBundle (fun p : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) p)}

theorem IsBiwarpedProduct.inner_eq_zero_of_base_fiber₁ {f₁ f₂ : M₀ → ℝ}
    (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂) {p : M₀ × (M₁ × M₂)}
    {u v : TangentSpace (I₀.prod (I₁.prod I₂)) p}
    (hu : u ∈ baseDistribution p) (hv : v ∈ fiber₁Distribution p) :
    let _ := instRP; inner ℝ u v = 0 := by
  intro _
  rw [h.inner_eq, hu.1, hu.2, hv.1, inner_zero_right, inner_zero_left, inner_zero_left]
  ring

theorem IsBiwarpedProduct.inner_eq_zero_of_base_fiber₂ {f₁ f₂ : M₀ → ℝ}
    (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂) {p : M₀ × (M₁ × M₂)}
    {u v : TangentSpace (I₀.prod (I₁.prod I₂)) p}
    (hu : u ∈ baseDistribution p) (hv : v ∈ fiber₂Distribution p) :
    let _ := instRP; inner ℝ u v = 0 := by
  intro _
  rw [h.inner_eq, hu.1, hu.2, hv.1, inner_zero_right, inner_zero_left, inner_zero_left]
  ring

theorem IsBiwarpedProduct.inner_eq_zero_of_fiber₁_fiber₂ {f₁ f₂ : M₀ → ℝ}
    (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂) {p : M₀ × (M₁ × M₂)}
    {u v : TangentSpace (I₀.prod (I₁.prod I₂)) p}
    (hu : u ∈ fiber₁Distribution p) (hv : v ∈ fiber₂Distribution p) :
    let _ := instRP; inner ℝ u v = 0 := by
  intro _
  rw [h.inner_eq, hu.1, hu.2, hv.2, inner_zero_left, inner_zero_right, inner_zero_left]
  ring

private theorem IsBiwarpedProduct.inner_biwarpedProdVectorField_eq {f₁ f₂ : M₀ → ℝ}
    (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (Y₀ Z₀ : Π x₀ : M₀, TangentSpace I₀ x₀)
    (Y₁ Z₁ : Π x₁ : M₁, TangentSpace I₁ x₁)
    (Y₂ Z₂ : Π x₂ : M₂, TangentSpace I₂ x₂) :
    let _ := instRP
    (fun q : M₀ × (M₁ × M₂) ↦
      inner ℝ (biwarpedProdVectorField Y₀ Y₁ Y₂ q) (biwarpedProdVectorField Z₀ Z₁ Z₂ q)) =
      (fun x₀ ↦ inner ℝ (Y₀ x₀) (Z₀ x₀)) ∘ Prod.fst +
        ((fun x₀ ↦ f₁ x₀ ^ 2) ∘ Prod.fst) *
          (((fun x₁ ↦ inner ℝ (Y₁ x₁) (Z₁ x₁)) ∘ Prod.fst) ∘ Prod.snd) +
        ((fun x₀ ↦ f₂ x₀ ^ 2) ∘ Prod.fst) *
          (((fun x₂ ↦ inner ℝ (Y₂ x₂) (Z₂ x₂)) ∘ Prod.snd) ∘ Prod.snd) := by
  intro _
  funext q
  rw [h.inner_eq, tripleTangentEquiv_biwarpedProdVectorField,
    tripleTangentEquiv_biwarpedProdVectorField]
  rfl

end Orthogonality

end VectorFields

section Connection

variable
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 2 M₀]
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₀ 1 E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  {instRP : RiemannianBundle (fun p : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) p)}

private theorem IsBiwarpedProduct.mvfderiv_inner_biwarpedProdVectorField {f₁ f₂ : M₀ → ℝ}
    (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂) {p : M₀ × (M₁ × M₂)}
    (hf₁ : MDiffAt f₁ p.1) (hf₂ : MDiffAt f₂ p.1)
    {X₀ Y₀ Z₀ : Π x₀ : M₀, TangentSpace I₀ x₀}
    {X₁ Y₁ Z₁ : Π x₁ : M₁, TangentSpace I₁ x₁}
    {X₂ Y₂ Z₂ : Π x₂ : M₂, TangentSpace I₂ x₂}
    (hY₀ : MDiffAt (T% Y₀) p.1) (hZ₀ : MDiffAt (T% Z₀) p.1)
    (hY₁ : MDiffAt (T% Y₁) p.2.1) (hZ₁ : MDiffAt (T% Z₁) p.2.1)
    (hY₂ : MDiffAt (T% Y₂) p.2.2) (hZ₂ : MDiffAt (T% Z₂) p.2.2) :
    let _ := instRP
    mvfderiv (I₀.prod (I₁.prod I₂))
        (fun q ↦ inner ℝ (biwarpedProdVectorField Y₀ Y₁ Y₂ q) (biwarpedProdVectorField Z₀ Z₁ Z₂ q))
        p (biwarpedProdVectorField X₀ X₁ X₂ p) =
      mvfderiv I₀ (fun x₀ ↦ inner ℝ (Y₀ x₀) (Z₀ x₀)) p.1 (X₀ p.1) +
        2 * f₁ p.1 * mvfderiv I₀ f₁ p.1 (X₀ p.1) * inner ℝ (Y₁ p.2.1) (Z₁ p.2.1) +
        f₁ p.1 ^ 2 * mvfderiv I₁ (fun x₁ ↦ inner ℝ (Y₁ x₁) (Z₁ x₁)) p.2.1 (X₁ p.2.1) +
        2 * f₂ p.1 * mvfderiv I₀ f₂ p.1 (X₀ p.1) * inner ℝ (Y₂ p.2.2) (Z₂ p.2.2) +
        f₂ p.1 ^ 2 * mvfderiv I₂ (fun x₂ ↦ inner ℝ (Y₂ x₂) (Z₂ x₂)) p.2.2 (X₂ p.2.2) := by
  intro _
  have ha₀ : MDifferentiableAt (I₀.prod (I₁.prod I₂)) 𝓘(ℝ)
      ((fun x₀ ↦ inner ℝ (Y₀ x₀) (Z₀ x₀)) ∘ Prod.fst) p :=
    (mdifferentiableAt_inner hY₀ hZ₀).comp p mdifferentiableAt_fst
  have ha₁ : MDifferentiableAt (I₀.prod (I₁.prod I₂)) 𝓘(ℝ)
      ((fun x₀ ↦ f₁ x₀ ^ 2) ∘ Prod.fst) p :=
    (hf₁.pow 2).comp p mdifferentiableAt_fst
  have ha₂ : MDifferentiableAt (I₀.prod (I₁.prod I₂)) 𝓘(ℝ)
      ((fun x₀ ↦ f₂ x₀ ^ 2) ∘ Prod.fst) p :=
    (hf₂.pow 2).comp p mdifferentiableAt_fst
  have hb₁ : MDifferentiableAt (I₀.prod (I₁.prod I₂)) 𝓘(ℝ)
      (((fun x₁ ↦ inner ℝ (Y₁ x₁) (Z₁ x₁)) ∘ Prod.fst) ∘ Prod.snd) p :=
    ((mdifferentiableAt_inner hY₁ hZ₁).comp p.2 mdifferentiableAt_fst).comp p mdifferentiableAt_snd
  have hb₂ : MDifferentiableAt (I₀.prod (I₁.prod I₂)) 𝓘(ℝ)
      (((fun x₂ ↦ inner ℝ (Y₂ x₂) (Z₂ x₂)) ∘ Prod.snd) ∘ Prod.snd) p :=
    ((mdifferentiableAt_inner hY₂ hZ₂).comp p.2 mdifferentiableAt_snd).comp p mdifferentiableAt_snd
  have hsq₁ : mvfderiv I₀ (fun x₀ ↦ f₁ x₀ ^ 2) p.1 (X₀ p.1) =
      2 * f₁ p.1 * mvfderiv I₀ f₁ p.1 (X₀ p.1) := by
    simp only [pow_two, mvfderiv_fun_mul hf₁ hf₁, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]; ring
  have hsq₂ : mvfderiv I₀ (fun x₀ ↦ f₂ x₀ ^ 2) p.1 (X₀ p.1) =
      2 * f₂ p.1 * mvfderiv I₀ f₂ p.1 (X₀ p.1) := by
    simp only [pow_two, mvfderiv_fun_mul hf₂ hf₂, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]; ring
  rw [h.inner_biwarpedProdVectorField_eq, mvfderiv_add (ha₀.add (ha₁.mul hb₁)) (ha₂.mul hb₂),
    mvfderiv_add ha₀ (ha₁.mul hb₁), mvfderiv_mul ha₁ hb₁, mvfderiv_mul ha₂ hb₂]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply, biwarpedProdVectorField,
    prodVectorField_fst, prodVectorField_snd, Function.comp_apply, hsq₁, hsq₂]
  ring

variable
  [FiniteDimensional ℝ E₀]
  [FiniteDimensional ℝ E₁]
  [FiniteDimensional ℝ E₂]

/-- Koszul expression of a biwarped product `M₀ ×_{f₁} M₁ ×_{f₂} M₂` evaluated on triple product
vector fields. -/
theorem IsBiwarpedProduct.koszul_biwarpedProdVectorField {f₁ f₂ : M₀ → ℝ}
    (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂) {p : M₀ × (M₁ × M₂)}
    (hf₁ : MDiffAt f₁ p.1) (hf₂ : MDiffAt f₂ p.1)
    {X₀ Y₀ Z₀ : Π x₀ : M₀, TangentSpace I₀ x₀}
    {X₁ Y₁ Z₁ : Π x₁ : M₁, TangentSpace I₁ x₁}
    {X₂ Y₂ Z₂ : Π x₂ : M₂, TangentSpace I₂ x₂}
    (hX₀ : MDiffAt (T% X₀) p.1) (hY₀ : MDiffAt (T% Y₀) p.1) (hZ₀ : MDiffAt (T% Z₀) p.1)
    (hX₁ : MDiffAt (T% X₁) p.2.1) (hY₁ : MDiffAt (T% Y₁) p.2.1) (hZ₁ : MDiffAt (T% Z₁) p.2.1)
    (hX₂ : MDiffAt (T% X₂) p.2.2) (hY₂ : MDiffAt (T% Y₂) p.2.2) (hZ₂ : MDiffAt (T% Z₂) p.2.2) :
    let _ := instRP
    koszul (I₀.prod (I₁.prod I₂))
        (biwarpedProdVectorField X₀ X₁ X₂) (biwarpedProdVectorField Y₀ Y₁ Y₂)
        (biwarpedProdVectorField Z₀ Z₁ Z₂) p =
      koszul I₀ X₀ Y₀ Z₀ p.1 + f₁ p.1 ^ 2 * koszul I₁ X₁ Y₁ Z₁ p.2.1 +
        f₂ p.1 ^ 2 * koszul I₂ X₂ Y₂ Z₂ p.2.2 +
        2 * f₁ p.1 * (mvfderiv I₀ f₁ p.1 (X₀ p.1) * inner ℝ (Y₁ p.2.1) (Z₁ p.2.1) +
          mvfderiv I₀ f₁ p.1 (Y₀ p.1) * inner ℝ (Z₁ p.2.1) (X₁ p.2.1) -
          mvfderiv I₀ f₁ p.1 (Z₀ p.1) * inner ℝ (X₁ p.2.1) (Y₁ p.2.1)) +
        2 * f₂ p.1 * (mvfderiv I₀ f₂ p.1 (X₀ p.1) * inner ℝ (Y₂ p.2.2) (Z₂ p.2.2) +
          mvfderiv I₀ f₂ p.1 (Y₀ p.1) * inner ℝ (Z₂ p.2.2) (X₂ p.2.2) -
          mvfderiv I₀ f₂ p.1 (Z₀ p.1) * inner ℝ (X₂ p.2.2) (Y₂ p.2.2)) := by
  intro _
  have : IsManifold I₀ (minSmoothness ℝ 2) M₀ := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold I₁ (minSmoothness ℝ 2) M₁ := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold I₂ (minSmoothness ℝ 2) M₂ := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  rw [koszul_apply, koszul_apply, koszul_apply, koszul_apply,
    h.mvfderiv_inner_biwarpedProdVectorField hf₁ hf₂ hY₀ hZ₀ hY₁ hZ₁ hY₂ hZ₂,
    h.mvfderiv_inner_biwarpedProdVectorField hf₁ hf₂ hZ₀ hX₀ hZ₁ hX₁ hZ₂ hX₂,
    h.mvfderiv_inner_biwarpedProdVectorField hf₁ hf₂ hX₀ hY₀ hX₁ hY₁ hX₂ hY₂,
    mlieBracket_biwarpedProdVectorField hX₀ hY₀ hX₁ hY₁ hX₂ hY₂,
    mlieBracket_biwarpedProdVectorField hX₀ hZ₀ hX₁ hZ₁ hX₂ hZ₂,
    mlieBracket_biwarpedProdVectorField hY₀ hZ₀ hY₁ hZ₁ hY₂ hZ₂]
  simp only [h.inner_eq, tripleTangentEquiv_biwarpedProdVectorField]
  ring

variable
  [instCRP : let _ := instRP;
    IsContMDiffRiemannianBundle (I₀.prod (I₁.prod I₂)) 1 (E₀ × (E₁ × E₂))
      (fun p : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) p)]

/-- General Levi-Civita covariant derivative of a triple product vector field `(Y₀, Y₁, Y₂)` on a
biwarped product `M₀ ×_{f₁} M₁ ×_{f₂} M₂` in the direction `v = (v₀, v₁, v₂)`. -/
theorem IsBiwarpedProduct.tripleTangentEquiv_leviCivitaConnection_biwarpedProdVectorField
    {f₁ f₂ : M₀ → ℝ} (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {p : M₀ × (M₁ × M₂)} (hf₁ : MDiffAt f₁ p.1) (hf₂ : MDiffAt f₂ p.1)
    {Y₀ : Π x₀ : M₀, TangentSpace I₀ x₀}
    {Y₁ : Π x₁ : M₁, TangentSpace I₁ x₁}
    {Y₂ : Π x₂ : M₂, TangentSpace I₂ x₂}
    (hY₀ : MDiffAt (T% Y₀) p.1) (hY₁ : MDiffAt (T% Y₁) p.2.1) (hY₂ : MDiffAt (T% Y₂) p.2.2)
    (v : TangentSpace (I₀.prod (I₁.prod I₂)) p) :
    let _ := instRP
    tripleTangentEquiv p
        (leviCivitaConnection (I₀.prod (I₁.prod I₂)) (M₀ × (M₁ × M₂))
          (biwarpedProdVectorField Y₀ Y₁ Y₂) p v) =
      (leviCivitaConnection I₀ M₀ Y₀ p.1 (tripleTangentEquiv p v).1 -
          (f₁ p.1 * inner ℝ (tripleTangentEquiv p v).2.1 (Y₁ p.2.1)) • mgradient I₀ f₁ p.1 -
          (f₂ p.1 * inner ℝ (tripleTangentEquiv p v).2.2 (Y₂ p.2.2)) • mgradient I₀ f₂ p.1,
        (leviCivitaConnection I₁ M₁ Y₁ p.2.1 (tripleTangentEquiv p v).2.1 +
            (mvfderiv I₀ f₁ p.1 (tripleTangentEquiv p v).1 / f₁ p.1) • Y₁ p.2.1 +
            (mvfderiv I₀ f₁ p.1 (Y₀ p.1) / f₁ p.1) • (tripleTangentEquiv p v).2.1,
          leviCivitaConnection I₂ M₂ Y₂ p.2.2 (tripleTangentEquiv p v).2.2 +
            (mvfderiv I₀ f₂ p.1 (tripleTangentEquiv p v).1 / f₂ p.1) • Y₂ p.2.2 +
            (mvfderiv I₀ f₂ p.1 (Y₀ p.1) / f₂ p.1) • (tripleTangentEquiv p v).2.2)) := by
  intro _
  set e := tripleTangentEquiv (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p
  have hX₀ := mdifferentiableAt_extend I₀ E₀ (V := TangentSpace I₀) (e v).1
  have hX₁ := mdifferentiableAt_extend I₁ E₁ (V := TangentSpace I₁) (e v).2.1
  have hX₂ := mdifferentiableAt_extend I₂ E₂ (V := TangentSpace I₂) (e v).2.2
  have hXp : biwarpedProdVectorField
      (extend E₀ (e v).1 : Π x₀ : M₀, TangentSpace I₀ x₀)
      (extend E₁ (e v).2.1 : Π x₁ : M₁, TangentSpace I₁ x₁)
      (extend E₂ (e v).2.2 : Π x₂ : M₂, TangentSpace I₂ x₂) p = v := by
    apply e.injective
    rw [tripleTangentEquiv_biwarpedProdVectorField, extend_apply_self, extend_apply_self,
      extend_apply_self]
  apply e.symm.injective
  apply ext_inner_right ℝ
  intro w
  have hZ₀ := mdifferentiableAt_extend I₀ E₀ (V := TangentSpace I₀) (e w).1
  have hZ₁ := mdifferentiableAt_extend I₁ E₁ (V := TangentSpace I₁) (e w).2.1
  have hZ₂ := mdifferentiableAt_extend I₂ E₂ (V := TangentSpace I₂) (e w).2.2
  have hZp : biwarpedProdVectorField
      (extend E₀ (e w).1 : Π x₀ : M₀, TangentSpace I₀ x₀)
      (extend E₁ (e w).2.1 : Π x₁ : M₁, TangentSpace I₁ x₁)
      (extend E₂ (e w).2.2 : Π x₂ : M₂, TangentSpace I₂ x₂) p = w := by
    apply e.injective
    rw [tripleTangentEquiv_biwarpedProdVectorField, extend_apply_self, extend_apply_self,
      extend_apply_self]
  have hkoszul := two_inner_leviCivitaConnection_eq_koszul
    (I := I₀.prod (I₁.prod I₂)) (M := M₀ × (M₁ × M₂))
    (mdifferentiableAt_biwarpedProdVectorField hX₀ hX₁ hX₂)
    (mdifferentiableAt_biwarpedProdVectorField hY₀ hY₁ hY₂)
    (mdifferentiableAt_biwarpedProdVectorField hZ₀ hZ₁ hZ₂)
  rw [h.koszul_biwarpedProdVectorField hf₁ hf₂ hX₀ hY₀ hZ₀ hX₁ hY₁ hZ₁ hX₂ hY₂ hZ₂,
    ← two_inner_leviCivitaConnection_eq_koszul hX₀ hY₀ hZ₀,
    ← two_inner_leviCivitaConnection_eq_koszul hX₁ hY₁ hZ₁,
    ← two_inner_leviCivitaConnection_eq_koszul hX₂ hY₂ hZ₂, hXp, hZp,
    extend_apply_self, extend_apply_self, extend_apply_self,
    extend_apply_self, extend_apply_self, extend_apply_self] at hkoszul
  rw [e.symm_apply_apply, h.inner_eq p (e.symm _) w, e.apply_symm_apply]
  simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_mgradient,
    RCLike.conj_to_real] at hkoszul ⊢
  have hdiv₁ (a b : ℝ) : f₁ p.1 ^ 2 * (a / f₁ p.1 * b) = f₁ p.1 * a * b := by
    rcases eq_or_ne (f₁ p.1) 0 with h0 | h0
    · simp [h0]
    · field_simp
  have hdiv₂ (a b : ℝ) : f₂ p.1 ^ 2 * (a / f₂ p.1 * b) = f₂ p.1 * a * b := by
    rcases eq_or_ne (f₂ p.1) 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [real_inner_comm (e v).2.1 (e w).2.1, real_inner_comm (e v).2.2 (e w).2.2] at hkoszul
  simp only [mul_add, hdiv₁, hdiv₂]
  linear_combination hkoszul / 2

omit [FiniteDimensional ℝ E₀] [IsManifold I₀ 2 M₀]
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₀ 1 E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)] in
private theorem mvfderiv_log_comp {f : M₀ → ℝ} {x₀ : M₀} (hf : MDiffAt f x₀) (hfpos : 0 < f x₀)
    (v₀ : TangentSpace I₀ x₀) :
    mvfderiv I₀ (fun y ↦ Real.log (f y)) x₀ v₀ = mvfderiv I₀ f x₀ v₀ / f x₀ := by
  have hlog : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.log (f x₀) :=
    (Real.differentiableAt_log hfpos.ne').mdifferentiableAt
  have hcomp : mvfderiv I₀ (Real.log ∘ f) x₀ v₀ =
      mvfderiv 𝓘(ℝ, ℝ) Real.log (f x₀) (mfderiv I₀ 𝓘(ℝ, ℝ) f x₀ v₀) :=
    mfderiv_comp_apply x₀ hlog hf v₀
  change mvfderiv I₀ (Real.log ∘ f) x₀ v₀ = mvfderiv I₀ f x₀ v₀ / f x₀
  rw [hcomp, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul,
    Real.deriv_log]
  exact (div_eq_mul_inv _ _).symm

omit [IsContMDiffRiemannianBundle I₀ 1 E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)] in
private theorem mgradient_log_comp {f : M₀ → ℝ} {x₀ : M₀} (hf : MDiffAt f x₀) (hfpos : 0 < f x₀) :
    mgradient I₀ (fun y ↦ Real.log (f y)) x₀ = (f x₀)⁻¹ • mgradient I₀ f x₀ := by
  apply ext_inner_right ℝ
  intro v₀
  rw [inner_mgradient, mvfderiv_log_comp hf hfpos, inner_smul_left, inner_mgradient,
    RCLike.conj_to_real, div_eq_inv_mul]

private theorem mdiffAt_zeroSection {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M'] (q : M') :
    MDiffAt (T% (0 : Π y : M', TangentSpace I' y)) q :=
  (contMDiff_zeroSection ℝ (TangentSpace I')).mdifferentiableAt one_ne_zero

/-- Covariant derivative formula (2.1) for two horizontal lifts `U, V ∈ ℒ(M₀)`:
`∇̄_U V = ⁰∇_U V`. -/
theorem IsBiwarpedProduct.leviCivitaConnection_liftBase_liftBase
    {f₁ f₂ : M₀ → ℝ} (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {p : M₀ × (M₁ × M₂)} (hf₁ : MDiffAt f₁ p.1) (hf₂ : MDiffAt f₂ p.1)
    {U V : Π x₀ : M₀, TangentSpace I₀ x₀} (hV : MDiffAt (T% V) p.1) :
    let _ := instRP
    leviCivitaConnection (I₀.prod (I₁.prod I₂)) (M₀ × (M₁ × M₂)) (liftBase V) p (liftBase U p) =
      liftBase (fun x₀ ↦ leviCivitaConnection I₀ M₀ V x₀ (U x₀)) p := by
  intro _
  apply (tripleTangentEquiv p).injective
  rw [liftBase, h.tripleTangentEquiv_leviCivitaConnection_biwarpedProdVectorField hf₁ hf₂ hV
    (mdiffAt_zeroSection I₁ p.2.1) (mdiffAt_zeroSection I₂ p.2.2)]
  simp

/-- Covariant derivative formula (2.2) along `V ∈ ℒ(M₀)` and `X ∈ ℒ(M₁)`:
`∇̄_V X = V(ln f₁) X`. -/
theorem IsBiwarpedProduct.leviCivitaConnection_liftBase_liftFiber₁
    {f₁ f₂ : M₀ → ℝ} (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {p : M₀ × (M₁ × M₂)} (hf₁ : MDiffAt f₁ p.1) (hf₁_pos : 0 < f₁ p.1) (hf₂ : MDiffAt f₂ p.1)
    (V : Π x₀ : M₀, TangentSpace I₀ x₀)
    {X : Π x₁ : M₁, TangentSpace I₁ x₁} (hX : MDiffAt (T% X) p.2.1) :
    let _ := instRP
    leviCivitaConnection (I₀.prod (I₁.prod I₂)) (M₀ × (M₁ × M₂))
        (liftFiber₁ X) p (liftBase V p) =
      mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) p.1 (V p.1) • liftFiber₁ X p := by
  intro _
  apply (tripleTangentEquiv p).injective
  rw [liftFiber₁, h.tripleTangentEquiv_leviCivitaConnection_biwarpedProdVectorField hf₁ hf₂
    (mdiffAt_zeroSection I₀ p.1) hX (mdiffAt_zeroSection I₂ p.2.2),
    mvfderiv_log_comp hf₁ hf₁_pos, map_smul]
  simp [biwarpedProdVectorField]

/-- Symmetric covariant derivative formula (2.2) along `X ∈ ℒ(M₁)` and `V ∈ ℒ(M₀)`:
`∇̄_X V = V(ln f₁) X`. -/
theorem IsBiwarpedProduct.leviCivitaConnection_liftFiber₁_liftBase
    {f₁ f₂ : M₀ → ℝ} (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {p : M₀ × (M₁ × M₂)} (hf₁ : MDiffAt f₁ p.1) (hf₁_pos : 0 < f₁ p.1) (hf₂ : MDiffAt f₂ p.1)
    {V : Π x₀ : M₀, TangentSpace I₀ x₀} (hV : MDiffAt (T% V) p.1)
    (X : Π x₁ : M₁, TangentSpace I₁ x₁) :
    let _ := instRP
    leviCivitaConnection (I₀.prod (I₁.prod I₂)) (M₀ × (M₁ × M₂))
        (liftBase V) p (liftFiber₁ X p) =
      mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) p.1 (V p.1) • liftFiber₁ X p := by
  intro _
  apply (tripleTangentEquiv p).injective
  rw [liftBase, h.tripleTangentEquiv_leviCivitaConnection_biwarpedProdVectorField hf₁ hf₂ hV
    (mdiffAt_zeroSection I₁ p.2.1) (mdiffAt_zeroSection I₂ p.2.2),
    mvfderiv_log_comp hf₁ hf₁_pos, map_smul]
  simp

/-- Covariant derivative formula (2.2) along `V ∈ ℒ(M₀)` and `X ∈ ℒ(M₂)`:
`∇̄_V X = V(ln f₂) X`. -/
theorem IsBiwarpedProduct.leviCivitaConnection_liftBase_liftFiber₂
    {f₁ f₂ : M₀ → ℝ} (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {p : M₀ × (M₁ × M₂)} (hf₁ : MDiffAt f₁ p.1) (hf₂ : MDiffAt f₂ p.1) (hf₂_pos : 0 < f₂ p.1)
    (V : Π x₀ : M₀, TangentSpace I₀ x₀)
    {X : Π x₂ : M₂, TangentSpace I₂ x₂} (hX : MDiffAt (T% X) p.2.2) :
    let _ := instRP
    leviCivitaConnection (I₀.prod (I₁.prod I₂)) (M₀ × (M₁ × M₂))
        (liftFiber₂ X) p (liftBase V p) =
      mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1 (V p.1) • liftFiber₂ X p := by
  intro _
  apply (tripleTangentEquiv p).injective
  rw [liftFiber₂, h.tripleTangentEquiv_leviCivitaConnection_biwarpedProdVectorField hf₁ hf₂
    (mdiffAt_zeroSection I₀ p.1) (mdiffAt_zeroSection I₁ p.2.1) hX,
    mvfderiv_log_comp hf₂ hf₂_pos, map_smul]
  simp [biwarpedProdVectorField]

/-- Symmetric covariant derivative formula (2.2) along `X ∈ ℒ(M₂)` and `V ∈ ℒ(M₀)`:
`∇̄_X V = V(ln f₂) X`. -/
theorem IsBiwarpedProduct.leviCivitaConnection_liftFiber₂_liftBase
    {f₁ f₂ : M₀ → ℝ} (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {p : M₀ × (M₁ × M₂)} (hf₁ : MDiffAt f₁ p.1) (hf₂ : MDiffAt f₂ p.1) (hf₂_pos : 0 < f₂ p.1)
    {V : Π x₀ : M₀, TangentSpace I₀ x₀} (hV : MDiffAt (T% V) p.1)
    (X : Π x₂ : M₂, TangentSpace I₂ x₂) :
    let _ := instRP
    leviCivitaConnection (I₀.prod (I₁.prod I₂)) (M₀ × (M₁ × M₂))
        (liftBase V) p (liftFiber₂ X p) =
      mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1 (V p.1) • liftFiber₂ X p := by
  intro _
  apply (tripleTangentEquiv p).injective
  rw [liftBase, h.tripleTangentEquiv_leviCivitaConnection_biwarpedProdVectorField hf₁ hf₂ hV
    (mdiffAt_zeroSection I₁ p.2.1) (mdiffAt_zeroSection I₂ p.2.2),
    mvfderiv_log_comp hf₂ hf₂_pos, map_smul]
  simp

/-- Covariant derivative formula (2.3) for distinct fibers (`i = 1, j = 2`):
`∇̄_X Z = 0` for `X ∈ ℒ(M₁)` and `Z ∈ ℒ(M₂)`. -/
theorem IsBiwarpedProduct.leviCivitaConnection_liftFiber₁_liftFiber₂
    {f₁ f₂ : M₀ → ℝ} (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {p : M₀ × (M₁ × M₂)} (hf₁ : MDiffAt f₁ p.1) (hf₂ : MDiffAt f₂ p.1)
    (X : Π x₁ : M₁, TangentSpace I₁ x₁)
    {Z : Π x₂ : M₂, TangentSpace I₂ x₂} (hZ : MDiffAt (T% Z) p.2.2) :
    let _ := instRP
    leviCivitaConnection (I₀.prod (I₁.prod I₂)) (M₀ × (M₁ × M₂))
      (liftFiber₂ Z) p (liftFiber₁ X p) = 0 := by
  intro _
  apply (tripleTangentEquiv p).injective
  rw [liftFiber₁, liftFiber₂,
    h.tripleTangentEquiv_leviCivitaConnection_biwarpedProdVectorField hf₁ hf₂
      (mdiffAt_zeroSection I₀ p.1) (mdiffAt_zeroSection I₁ p.2.1) hZ,
    map_zero]
  simp only [tripleTangentEquiv_biwarpedProdVectorField, Pi.zero_apply, map_zero,
    inner_zero_left, inner_zero_right, mul_zero, zero_smul, sub_zero, zero_div, add_zero,
    Prod.mk_eq_zero]
  exact ⟨trivial, by simp, trivial⟩

/-- Covariant derivative formula (2.3) for distinct fibers (`i = 2, j = 1`):
`∇̄_Z X = 0` for `Z ∈ ℒ(M₂)` and `X ∈ ℒ(M₁)`. -/
theorem IsBiwarpedProduct.leviCivitaConnection_liftFiber₂_liftFiber₁
    {f₁ f₂ : M₀ → ℝ} (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {p : M₀ × (M₁ × M₂)} (hf₁ : MDiffAt f₁ p.1) (hf₂ : MDiffAt f₂ p.1)
    (Z : Π x₂ : M₂, TangentSpace I₂ x₂)
    {X : Π x₁ : M₁, TangentSpace I₁ x₁} (hX : MDiffAt (T% X) p.2.1) :
    let _ := instRP
    leviCivitaConnection (I₀.prod (I₁.prod I₂)) (M₀ × (M₁ × M₂))
      (liftFiber₁ X) p (liftFiber₂ Z p) = 0 := by
  intro _
  apply (tripleTangentEquiv p).injective
  rw [liftFiber₁, liftFiber₂,
    h.tripleTangentEquiv_leviCivitaConnection_biwarpedProdVectorField hf₁ hf₂
      (mdiffAt_zeroSection I₀ p.1) hX (mdiffAt_zeroSection I₂ p.2.2),
    map_zero]
  simp only [tripleTangentEquiv_biwarpedProdVectorField, Pi.zero_apply, map_zero,
    inner_zero_left, inner_zero_right, mul_zero, zero_smul, sub_zero, zero_div, add_zero,
    Prod.mk_eq_zero]
  exact ⟨trivial, trivial, by simp⟩

/-- Covariant derivative formula (2.3) for the first fiber (`i = j = 1`):
`∇̄_X Z = ¹∇_X Z - g(X, Z) grad(ln f₁)`. -/
theorem IsBiwarpedProduct.leviCivitaConnection_liftFiber₁_liftFiber₁
    {f₁ f₂ : M₀ → ℝ} (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {p : M₀ × (M₁ × M₂)} (hf₁ : MDiffAt f₁ p.1) (hf₁_pos : 0 < f₁ p.1) (hf₂ : MDiffAt f₂ p.1)
    (X : Π x₁ : M₁, TangentSpace I₁ x₁)
    {Z : Π x₁ : M₁, TangentSpace I₁ x₁} (hZ : MDiffAt (T% Z) p.2.1) :
    let _ := instRP
    leviCivitaConnection (I₀.prod (I₁.prod I₂)) (M₀ × (M₁ × M₂))
        (liftFiber₁ Z) p (liftFiber₁ X p) =
      liftFiber₁ (fun x₁ ↦ leviCivitaConnection I₁ M₁ Z x₁ (X x₁)) p -
        inner ℝ (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X p)
            (liftFiber₁ Z p) •
          liftBase (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
            (mgradient I₀ (fun y ↦ Real.log (f₁ y))) p := by
  intro _
  have hinner : inner ℝ
      (biwarpedProdVectorField (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) 0 X 0 p)
      (biwarpedProdVectorField 0 Z 0 p) = f₁ p.1 ^ 2 * inner ℝ (X p.2.1) (Z p.2.1) := by
    rw [h.inner_eq]; simp [biwarpedProdVectorField]
  apply (tripleTangentEquiv p).injective
  simp only [liftFiber₁, liftBase]
  rw [h.tripleTangentEquiv_leviCivitaConnection_biwarpedProdVectorField hf₁ hf₂
    (mdiffAt_zeroSection I₀ p.1) hZ (mdiffAt_zeroSection I₂ p.2.2),
    hinner, map_sub, map_smul, tripleTangentEquiv_biwarpedProdVectorField,
    tripleTangentEquiv_biwarpedProdVectorField, tripleTangentEquiv_biwarpedProdVectorField,
    mgradient_log_comp hf₁ hf₁_pos]
  simp only [Pi.zero_apply, map_zero, inner_zero_right, mul_zero, zero_smul, sub_zero,
    zero_div, add_zero, Prod.smul_mk, zero_sub, smul_smul, Prod.mk_sub_mk]
  refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
  have hscal : f₁ p.1 ^ 2 * inner ℝ (X p.2.1) (Z p.2.1) * (f₁ p.1)⁻¹ =
      f₁ p.1 * inner ℝ (X p.2.1) (Z p.2.1) := by
    field_simp [hf₁_pos.ne']
  rw [hscal]

/-- Covariant derivative formula (2.3) for the second fiber (`i = j = 2`):
`∇̄_X Z = ²∇_X Z - g(X, Z) grad(ln f₂)`. -/
theorem IsBiwarpedProduct.leviCivitaConnection_liftFiber₂_liftFiber₂
    {f₁ f₂ : M₀ → ℝ} (h : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {p : M₀ × (M₁ × M₂)} (hf₁ : MDiffAt f₁ p.1) (hf₂ : MDiffAt f₂ p.1) (hf₂_pos : 0 < f₂ p.1)
    (X : Π x₂ : M₂, TangentSpace I₂ x₂)
    {Z : Π x₂ : M₂, TangentSpace I₂ x₂} (hZ : MDiffAt (T% Z) p.2.2) :
    let _ := instRP
    leviCivitaConnection (I₀.prod (I₁.prod I₂)) (M₀ × (M₁ × M₂))
        (liftFiber₂ Z) p (liftFiber₂ X p) =
      liftFiber₂ (fun x₂ ↦ leviCivitaConnection I₂ M₂ Z x₂ (X x₂)) p -
        inner ℝ (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) X p)
            (liftFiber₂ Z p) •
          liftBase (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
            (mgradient I₀ (fun y ↦ Real.log (f₂ y))) p := by
  intro _
  have hinner : inner ℝ
      (biwarpedProdVectorField (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (M₀ := M₀) (M₁ := M₁) 0 0 X p)
      (biwarpedProdVectorField 0 0 Z p) = f₂ p.1 ^ 2 * inner ℝ (X p.2.2) (Z p.2.2) := by
    rw [h.inner_eq]; simp [biwarpedProdVectorField]
  apply (tripleTangentEquiv p).injective
  simp only [liftFiber₂, liftBase]
  rw [h.tripleTangentEquiv_leviCivitaConnection_biwarpedProdVectorField hf₁ hf₂
    (mdiffAt_zeroSection I₀ p.1) (mdiffAt_zeroSection I₁ p.2.1) hZ,
    hinner, map_sub, map_smul, tripleTangentEquiv_biwarpedProdVectorField,
    tripleTangentEquiv_biwarpedProdVectorField, tripleTangentEquiv_biwarpedProdVectorField,
    mgradient_log_comp hf₂ hf₂_pos]
  simp only [Pi.zero_apply, map_zero, inner_zero_right, mul_zero, zero_smul, zero_div, add_zero,
    Prod.smul_mk, zero_sub, smul_smul, Prod.mk_sub_mk]
  refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
  have hscal : f₂ p.1 ^ 2 * inner ℝ (X p.2.2) (Z p.2.2) * (f₂ p.1)⁻¹ =
      f₂ p.1 * inner ℝ (X p.2.2) (Z p.2.2) := by
    field_simp [hf₂_pos.ne']
  simp [hscal]

end Connection

end Papers.arxiv_1611_08469

end
