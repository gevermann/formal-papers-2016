module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Mete Taştan, "Biwarped product
   submanifolds of a K\"{a}hler manifold", arXiv:1611.08469, https://arxiv.org/abs/1611.08469.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import PaperLib.Geometry.Riemannian.SecondFundamentalForm
public import TauCeti.Geometry.Manifold.Distribution

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Submanifolds of Kähler Manifolds and Pointwise Slant Distributions

Foundational submanifold geometry in Kähler manifolds `(M̄, J, g)` from Sections 2.2–2.3 of
Taştan (`arXiv:1611.08469v1`): the Weingarten shape operator, totally geodesic/minimal/totally
umbilical/spherical submanifolds and distributions, tangential and normal components `T` and `F`
of `J` along an isometric immersion, pointwise slant and slant submanifolds and distributions, and
differentiability and along-curve covariant identities for `T` and `F`.

## Main declarations

- `Papers.arxiv_1611_08469.tangentRange`, `Papers.arxiv_1611_08469.normalSpace`,
  `Papers.arxiv_1611_08469.shapeOperator`, `Papers.arxiv_1611_08469.shapeOperator_inner`:
  normal bundle fiber and Weingarten shape operator `A_ξ` satisfying `⟪A_ξ u, v⟫ = ⟪h(u, v), ξ⟫`.
- `Papers.arxiv_1611_08469.IsTotallyGeodesicSubmanifold`,
  `Papers.arxiv_1611_08469.meanCurvatureVector`,
  `Papers.arxiv_1611_08469.IsMinimalSubmanifold`,
  `Papers.arxiv_1611_08469.IsTotallyUmbilicalSubmanifold`,
  `Papers.arxiv_1611_08469.IsSphericalSubmanifold`,
  `Papers.arxiv_1611_08469.IsDistGeodesic`,
  `Papers.arxiv_1611_08469.IsMixedGeodesic`,
  `Papers.arxiv_1611_08469.IsDistParallel`,
  `Papers.arxiv_1611_08469.IsAutoparallel`: submanifold and distribution curvature predicates.
- `Papers.arxiv_1611_08469.slantTanOp`, `Papers.arxiv_1611_08469.slantNormOp`,
  `Papers.arxiv_1611_08469.IsPointwiseSlant`, `Papers.arxiv_1611_08469.IsSlant`,
  `Papers.arxiv_1611_08469.IsPointwiseSlantDist`, `Papers.arxiv_1611_08469.IsSlantDist`,
  `Papers.arxiv_1611_08469.IsHolomorphicDist`, `Papers.arxiv_1611_08469.IsTotallyRealDist`:
  tangential/normal decomposition `JV = TV + FV`, pointwise slant and slant conditions
  `T² V = -cos² θ V`, and holomorphic / totally real distributions.

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Sections 2.2–2.3):

- Gauss/Weingarten formulas and submanifold predicates (Eqs. (2.4)–(2.6)):
  `normalSpace`, `shapeOperator`, `shapeOperator_inner`, `weingarten_inner_mfderiv`,
  `IsTotallyGeodesicSubmanifold`, `meanCurvatureVector`, `IsMinimalSubmanifold`,
  `IsTotallyUmbilicalSubmanifold`, `IsSphericalSubmanifold`, `IsDistGeodesic`,
  `IsMixedGeodesic`, `IsDistParallel`, `IsAutoparallel`.
- Kähler manifolds, pointwise slant and slant submanifolds (Eqs. (2.7)–(2.12)):
  `slantTanOp`, `slantNormOp`, `IsPointwiseSlant`, `IsSlant`, `IsPointwiseSlantDist`, `IsSlantDist`,
  `inner_slantTanOp_slantTanOp`, `inner_slantNormOp_slantNormOp`.

-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

section SubmanifoldSpaces

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]

/-- The pushed-forward tangent subspace `dφ_x(T_x M) ⊆ T_{φ(x)} N`. -/
@[expose] def tangentRange (φ : M → N) (x : M) : Submodule ℝ (TangentSpace I_N (φ x)) :=
  LinearMap.range (mfderiv I_M I_N φ x).toLinearMap

theorem mem_tangentRange_mfderiv (φ : M → N) (x : M) (v : TangentSpace I_M x) :
    mfderiv I_M I_N φ x v ∈ tangentRange I_M I_N φ x :=
  LinearMap.mem_range_self _ v

theorem mem_tangentRange_iff (φ : M → N) (x : M) (w : TangentSpace I_N (φ x)) :
    w ∈ tangentRange I_M I_N φ x ↔ ∃ v, mfderiv I_M I_N φ x v = w :=
  Iff.rfl

/-- The normal space `T^⊥_x M = (dφ_x(T_x M))^⊥ ⊆ T_{φ(x)} N` at `x ∈ M`. -/
@[expose] def normalSpace [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
    (φ : M → N) (x : M) : Submodule ℝ (TangentSpace I_N (φ x)) :=
  (tangentRange I_M I_N φ x)ᗮ

theorem mem_normalSpace_iff [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
    (φ : M → N) (x : M) (ξ : TangentSpace I_N (φ x)) :
    ξ ∈ normalSpace I_M I_N φ x ↔ ∀ v, inner ℝ (mfderiv I_M I_N φ x v) ξ = 0 := by
  change ξ ∈ (tangentRange I_M I_N φ x)ᗮ ↔ _
  rw [Submodule.mem_orthogonal]
  exact ⟨fun h v ↦ h _ (LinearMap.mem_range_self _ v), by rintro h _ ⟨v, rfl⟩; exact h v⟩

end SubmanifoldSpaces

section SubmanifoldFoundations

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- The Weingarten **shape operator** `A_ξ : T_x M →ₗ[ℝ] T_x M` associated with a vector
`ξ ∈ T_{φ(x)} N`, uniquely determined by `⟪A_ξ u, v⟫ = ⟪h(u, v), ξ⟫`. -/
def shapeOperator [I_M.Boundaryless] [T2Space M] {φ : M → N} {x : M}
    (hφ : ContMDiffAt I_M I_N 2 φ x) (ξ : TangentSpace I_N (φ x)) :
    TangentSpace I_M x →ₗ[ℝ] TangentSpace I_M x :=
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    (tangentSpaceCastModel I_M x).toLinearEquiv.finiteDimensional
  let _ : CompleteSpace (TangentSpace I_M x) := FiniteDimensional.completeSpace ℝ _
  let B := manifoldSecondFundamentalFormBilin I_M I_N hφ
  { toFun := fun u ↦
      (InnerProductSpace.toDual ℝ (TangentSpace I_M x)).symm
        ((innerSL ℝ (E := TangentSpace I_N (φ x)) ξ).comp (B u).toContinuousLinearMap)
    map_add' := fun u₁ u₂ ↦ by
      apply ext_inner_right ℝ; intro v
      simp [B, map_add, real_inner_comm]
    map_smul' := fun a u ↦ by
      apply ext_inner_right ℝ; intro v
      simp [B, map_smul, real_inner_comm] }

/-- Defining identity (2.6) of the shape operator: `⟪A_ξ u, v⟫ = ⟪h(u, v), ξ⟫`. -/
@[simp]
theorem shapeOperator_inner [I_M.Boundaryless] [T2Space M] {φ : M → N} {x : M}
    (hφ : ContMDiffAt I_M I_N 2 φ x) (ξ : TangentSpace I_N (φ x))
    (u v : TangentSpace I_M x) :
    inner ℝ (shapeOperator I_M I_N hφ ξ u) v =
      inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x u v) ξ := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    (tangentSpaceCastModel I_M x).toLinearEquiv.finiteDimensional
  let _ : CompleteSpace (TangentSpace I_M x) := FiniteDimensional.completeSpace ℝ _
  have h1 : inner ℝ (shapeOperator I_M I_N hφ ξ u) v =
      inner ℝ ξ ((manifoldSecondFundamentalFormBilin I_M I_N hφ u) v) := by
    change ((InnerProductSpace.toDual ℝ (TangentSpace I_M x))
      (shapeOperator I_M I_N hφ ξ u)) v = _
    dsimp only [shapeOperator]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.apply_symm_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rfl
  rw [h1, manifoldSecondFundamentalFormBilin_apply, real_inner_comm]

/-- Self-adjointness of the shape operator `A_ξ` with respect to the induced metric. -/
theorem shapeOperator_selfAdjoint [I_M.Boundaryless] [T2Space M] {φ : M → N} {x : M}
    (hφ : ContMDiffAt I_M I_N 2 φ x) (ξ : TangentSpace I_N (φ x))
    (u v : TangentSpace I_M x) :
    inner ℝ (shapeOperator I_M I_N hφ ξ u) v = inner ℝ u (shapeOperator I_M I_N hφ ξ v) := by
  rw [shapeOperator_inner, real_inner_comm _ u, shapeOperator_inner,
    manifoldSecondFundamentalForm_symm hφ]

/-- Weingarten formula (2.5) paired with a tangent vector `dφ(v)`: along a curve `γ` in `M`,
`⟪D^N_t(ξ ∘ γ), dφ(v)⟫ = -⟪A_{ξ(γ t)} γ'(t), v⟫` for any differentiable normal field `ξ`. -/
theorem weingarten_inner_mfderiv [I_M.Boundaryless] [T2Space M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {ξ : Π y : M, TangentSpace I_N (φ y)} (hξ_norm : ∀ y, ξ y ∈ normalSpace I_M I_N φ y)
    {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ t)
    (hξ : DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (φ ∘ γ) (fun r ↦ ξ (γ r)) (φ (γ t))) t)
    (v : TangentSpace I_M (γ t)) :
    inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ) (fun r ↦ ξ (γ r)) t)
        (mfderiv I_M I_N φ (γ t) v) =
      -inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt) (ξ (γ t))
          (curveVelocity I_M γ t)) v := by
  let V : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M v
  have hV : MDiffAt (T% V) (γ t) := FiberBundle.mdifferentiableAt_extend I_M E_M v
  have hV_M : DifferentiableAt ℝ (sectionCoord ℝ (F := E_M) γ (fun r ↦ V (γ r)) (γ t)) t :=
    differentiableAt_sectionCoord γ _ (hV.comp t hγ)
      (FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I_M) (γ t))
  have hV_N := (hφ.contMDiff.contMDiffAt (x := γ t)).differentiableAt_sectionCoord_mfderiv
    le_rfl hγ hV_M
  have hφγ : MDifferentiableAt 𝓘(ℝ, ℝ) I_N (φ ∘ γ) t :=
    (hφ.mdifferentiableAt (by norm_num) (γ t)).comp t hγ
  have hd := (isMetricCompatible_leviCivitaConnection I_N).hasDerivAt_inner_alongCurve
    hφγ hξ hV_N
  have h0 : (fun r ↦ inner ℝ (ξ (γ r)) (mfderiv I_M I_N φ (γ r) (V (γ r)))) = fun _ ↦ 0 :=
    funext fun r ↦ Submodule.inner_left_of_mem_orthogonal
      (LinearMap.mem_range_self _ _) (hξ_norm (γ r))
  rw [h0] at hd
  have huniq := hd.unique (hasDerivAt_const t (0 : ℝ))
  have hmid : inner ℝ (ξ (γ t))
      (mfderiv I_M I_N φ (γ t)
        (alongCurve (leviCivitaConnection I_M M) γ (fun r ↦ V (γ r)) t)) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) (hξ_norm (γ t))
  rw [alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm hφ hγ hV_M,
    inner_add_right, hmid, zero_add] at huniq
  dsimp only [V] at huniq
  rw [FiberBundle.extend_apply_self, real_inner_comm _ (ξ (γ t)),
    ← shapeOperator_inner I_M I_N (hφ.contMDiff.contMDiffAt)] at huniq
  linarith

/-- A submanifold `φ : M → N` is **totally geodesic** if its second fundamental form vanishes. -/
@[expose] def IsTotallyGeodesicSubmanifold (φ : M → N) : Prop :=
  ∀ (x : M) (u v : TangentSpace I_M x), manifoldSecondFundamentalForm I_M I_N φ x u v = 0

/-- The **mean curvature vector** `H(x) = (1 / dim M) ∑_i h(e_i, e_i)` with respect to an
orthonormal basis `b` of `T_x M`. -/
@[expose] def meanCurvatureVector (φ : M → N) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x)) : TangentSpace I_N (φ x) :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i)

/-- A submanifold `φ : M → N` is **minimal** if its mean curvature vector vanishes at every point
for every orthonormal frame. -/
@[expose] def IsMinimalSubmanifold (φ : M → N) : Prop :=
  ∀ (x : M) (ι : Type) [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I_M x)),
    meanCurvatureVector I_M I_N φ x b = 0

/-- A submanifold `φ : M → N` is **totally umbilical** with normal vector field `H` if
`h(u, v) = ⟪u, v⟫ H(x)` for all `u, v ∈ T_x M`. -/
@[expose] def IsTotallyUmbilicalSubmanifold (φ : M → N)
    (H : Π x : M, TangentSpace I_N (φ x)) : Prop :=
  (∀ x, H x ∈ normalSpace I_M I_N φ x) ∧
    ∀ (x : M) (u v : TangentSpace I_M x),
      manifoldSecondFundamentalForm I_M I_N φ x u v = inner ℝ u v • H x

/-- A submanifold `φ : M → N` is **spherical** (an extrinsic sphere) if it is totally umbilical
with parallel normal mean curvature vector field `H`. -/
@[expose] def IsSphericalSubmanifold (φ : M → N) (H : Π x : M, TangentSpace I_N (φ x)) : Prop :=
  IsTotallyUmbilicalSubmanifold I_M I_N φ H ∧
    ∀ {γ : ℝ → M} {t : ℝ}, MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ t →
      DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (φ ∘ γ) (fun r ↦ H (γ r)) (φ (γ t))) t →
      ∀ ξ ∈ normalSpace I_M I_N φ (γ t),
        inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ) (fun r ↦ H (γ r)) t) ξ = 0

/-- `M` is **𝒟¹-geodesic** if `h(u, v) = 0` for all `u, v ∈ 𝒟¹_x`. -/
@[expose] def IsDistGeodesic (φ : M → N) (D : Π x : M, Submodule ℝ (TangentSpace I_M x)) : Prop :=
  ∀ (x : M) (u v : TangentSpace I_M x), u ∈ D x → v ∈ D x →
    manifoldSecondFundamentalForm I_M I_N φ x u v = 0

/-- `M` is **(𝒟¹, 𝒟²)-mixed geodesic** if `h(u, v) = 0` for all `u ∈ 𝒟¹_x` and `v ∈ 𝒟²_x`. -/
@[expose] def IsMixedGeodesic (φ : M → N)
    (D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I_M x)) : Prop :=
  ∀ (x : M) (u v : TangentSpace I_M x), u ∈ D₁ x → v ∈ D₂ x →
    manifoldSecondFundamentalForm I_M I_N φ x u v = 0

/-- A distribution `𝒟¹` is **𝒟²-parallel** if `∇_u V ∈ 𝒟¹_x` whenever `V` is a local differentiable
section of `𝒟¹` on an open set `U` and `u ∈ 𝒟²_x`. -/
@[expose] def IsDistParallel (D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I_M x)) : Prop :=
  ∀ ⦃U : Set M⦄, IsOpen U → ∀ (V : Π y : M, TangentSpace I_M y), (∀ y ∈ U, V y ∈ D₁ y) →
    ∀ x ∈ U, MDiff[U] (T% V) → ∀ u ∈ D₂ x,
      leviCivitaConnection I_M M V x u ∈ D₁ x

/-- A distribution `𝒟` is **autoparallel** (or **totally geodesic** as a distribution on `M`) if
it is `𝒟`-parallel. -/
@[expose] def IsAutoparallel (D : Π x : M, Submodule ℝ (TangentSpace I_M x)) : Prop :=
  IsDistParallel I_M D D

theorem isAutoparallel_iff (D : Π x : M, Submodule ℝ (TangentSpace I_M x)) :
    IsAutoparallel I_M D ↔
      ∀ ⦃U : Set M⦄, IsOpen U → ∀ (V : Π y : M, TangentSpace I_M y), (∀ y ∈ U, V y ∈ D y) →
        ∀ x ∈ U, MDiff[U] (T% V) → ∀ u ∈ D x,
          leviCivitaConnection I_M M V x u ∈ D x :=
  Iff.rfl

/-- An autoparallel distribution is involutive (since the Levi-Civita connection is
torsion-free). -/
theorem IsAutoparallel.isInvolutiveDistribution
    {D : Π x : M, Submodule ℝ (TangentSpace I_M x)} (hD : IsAutoparallel I_M D) :
    IsInvolutiveDistribution I_M D := by
  have : IsManifold I_M (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  rw [TauCeti.isInvolutiveDistribution_iff]
  intro U hU V W hV hW hVD hWD x hx
  have htor := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero
    (leviCivitaConnection I_M M)).2 (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I_M)
  rw [CovariantDerivative.isTorsionFree_iff] at htor
  have hWV := hD hU W hWD x hx hW (V x) (hVD x hx)
  have hVW := hD hU V hVD x hx hV (W x) (hWD x hx)
  rw [← htor ((hV x hx).mdifferentiableAt (hU.mem_nhds hx))
    ((hW x hx).mdifferentiableAt (hU.mem_nhds hx))]
  exact (D x).sub_mem hWV hVW

end SubmanifoldFoundations

section SlantSubmanifolds

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- Tangential operator `T_x : T_x M →ₗ[ℝ] T_x M` of `J` along an isometric immersion `φ : M → N`,
characterized by `dφ_x(T_x V) = proj_{dφ_x(T_x M)}(J_{φ(x)} dφ_x(V))` in Eq. (2.9). -/
def slantTanOp {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) (x : M) :
    TangentSpace I_M x →ₗ[ℝ] TangentSpace I_M x :=
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    (tangentSpaceCastModel I_M x).toLinearEquiv.finiteDimensional
  let e := LinearEquiv.ofInjective (mfderiv I_M I_N φ x).toLinearMap (hφ.mfderiv_injective x)
  { toFun := fun v ↦ e.symm ⟨(tangentRange I_M I_N φ x).starProjection
      (J (φ x) (mfderiv I_M I_N φ x v)), Submodule.starProjection_apply_mem _ _⟩
    map_add' := fun u v ↦ by
      apply e.injective; ext; simp [e, map_add]
    map_smul' := fun c v ↦ by
      apply e.injective; ext; simp [e, map_smul] }

/-- Normal operator `F_x : T_x M →ₗ[ℝ] T_{φ(x)} N` of `J` along an isometric immersion `φ : M → N`,
defined by `F_x V = J_{φ(x)}(dφ_x V) - dφ_x(T_x V)` in Eq. (2.9). -/
@[expose] def slantNormOp {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) (x : M) :
    TangentSpace I_M x →ₗ[ℝ] TangentSpace I_N (φ x) :=
  { toFun := fun v ↦
      J (φ x) (mfderiv I_M I_N φ x v) -
        mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x v)
    map_add' := fun u v ↦ by simp [map_add]; abel
    map_smul' := fun c v ↦ by simp [map_smul, smul_sub] }

/-- Action of `dφ_x` on `T_x v`: `dφ_x(T_x v) = proj_{dφ_x(T_x M)}(J_{φ(x)} dφ_x(v))`. -/
theorem mfderiv_slantTanOp {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) (x : M) (v : TangentSpace I_M x) :
    mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x v) =
      (tangentRange I_M I_N φ x).starProjection (J (φ x) (mfderiv I_M I_N φ x v)) := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    (tangentSpaceCastModel I_M x).toLinearEquiv.finiteDimensional
  let e := LinearEquiv.ofInjective (mfderiv I_M I_N φ x).toLinearMap (hφ.mfderiv_injective x)
  exact congrArg Subtype.val (e.apply_symm_apply _)

/-- Eq. (2.9): `dφ_x(T_x V) + F_x V = J_{φ(x)}(dφ_x V)`. -/
theorem mfderiv_slantTanOp_add_slantNormOp {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) (x : M) (v : TangentSpace I_M x) :
    mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x v) + slantNormOp I_M I_N hφ J x v =
      J (φ x) (mfderiv I_M I_N φ x v) :=
  add_sub_cancel _ _

/-- `F_x V` lies in the normal space `T^⊥_x M`. -/
theorem slantNormOp_mem_normalSpace {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) (x : M) (v : TangentSpace I_M x) :
    slantNormOp I_M I_N hφ J x v ∈ normalSpace I_M I_N φ x := by
  change J (φ x) (mfderiv I_M I_N φ x v) - mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x v) ∈
    (tangentRange I_M I_N φ x)ᗮ
  rw [mfderiv_slantTanOp]
  exact Submodule.sub_starProjection_mem_orthogonal _

@[simp]
theorem inner_slantNormOp_mfderiv_eq_zero {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) (x : M) (u v : TangentSpace I_M x) :
    inner ℝ (slantNormOp I_M I_N hφ J x u) (mfderiv I_M I_N φ x v) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ v)
    (slantNormOp_mem_normalSpace I_M I_N hφ J x u)

/-- Skew-symmetry of `T_x` when `(N, J, g)` is Riemannian-Hermitian: `⟪T_x u, v⟫ = -⟪u, T_x v⟫`. -/
theorem inner_slantTanOp_left {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N} (hJ : J.IsRiemannianHermitian)
    (x : M) (u v : TangentSpace I_M x) :
    inner ℝ (slantTanOp I_M I_N hφ J x u) v = -inner ℝ u (slantTanOp I_M I_N hφ J x v) := by
  rw [← hφ.inner_mfderiv x, ← hφ.inner_mfderiv x]
  have hu : mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x u) =
      J (φ x) (mfderiv I_M I_N φ x u) - slantNormOp I_M I_N hφ J x u :=
    eq_sub_of_add_eq (mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J x u)
  have horth : inner ℝ (mfderiv I_M I_N φ x u) (slantNormOp I_M I_N hφ J x v) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (K := tangentRange I_M I_N φ x)
      ⟨u, rfl⟩ (slantNormOp_mem_normalSpace I_M I_N hφ J x v)
  rw [hu, inner_sub_left, inner_slantNormOp_mfderiv_eq_zero, sub_zero,
    hJ.inner_apply_left, ← mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J x v,
    inner_add_right, horth, add_zero]

/-- Identity `J(F_x Z) = dφ_x(-T_x² Z - Z) - F_x(T_x Z)` obtained by applying `J` to Eq. (2.9). -/
theorem J_slantNormOp {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) (x : M) (v : TangentSpace I_M x) :
    J (φ x) (slantNormOp I_M I_N hφ J x v) =
      -mfderiv I_M I_N φ x v -
        mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x v)) -
        slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x v) := by
  have h1 : slantNormOp I_M I_N hφ J x v =
      J (φ x) (mfderiv I_M I_N φ x v) - mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x v) := rfl
  have h2 := mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x v)
  rw [h1]
  change (J.toEndomorphism (φ x))
      (J (φ x) (mfderiv I_M I_N φ x v) -
        mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x v)) = _
  rw [map_sub (J.toEndomorphism (φ x))]
  have hJJ : J (φ x) (J (φ x) (mfderiv I_M I_N φ x v)) = -mfderiv I_M I_N φ x v :=
    J.apply_apply (φ x) (mfderiv I_M I_N φ x v)
  change J (φ x) (J (φ x) (mfderiv I_M I_N φ x v)) -
      J (φ x) (mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x v)) = _
  rw [hJJ, ← h2]
  abel

/-- A submanifold `φ : M → N` is **pointwise slant** with slant function `θ : M → ℝ` if
`T_x² V = -cos²(θ x) V` for all `x ∈ M` and `V ∈ T_x M` (Eq. (2.10)). -/
def IsPointwiseSlant {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) (θ : M → ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace I_M x),
    slantTanOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x v) = -(Real.cos (θ x) ^ 2) • v

/-- A distribution `𝒟` on `M` is **pointwise slant** with slant function `θ : M → ℝ` if
`T_x² V = -cos²(θ x) V` for all `x ∈ M` and `V ∈ 𝒟_x`. -/
def IsPointwiseSlantDist {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N)
    (D : Π x : M, Submodule ℝ (TangentSpace I_M x)) (θ : M → ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace I_M x), v ∈ D x →
    slantTanOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x v) = -(Real.cos (θ x) ^ 2) • v

theorem isPointwiseSlantDist_iff {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N)
    (D : Π x : M, Submodule ℝ (TangentSpace I_M x)) (θ : M → ℝ) :
    IsPointwiseSlantDist I_M I_N hφ J D θ ↔
      ∀ (x : M) (v : TangentSpace I_M x), v ∈ D x →
        slantTanOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x v) = -(Real.cos (θ x) ^ 2) • v :=
  Iff.rfl

/-- A submanifold `φ : M → N` is **slant** with constant slant angle `θ₀ : ℝ` if
`T_x² V = -cos²(θ₀) V` for all `x ∈ M` and `V ∈ T_x M` (`main.tex` lines 243–245). -/
def IsSlant {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) (θ₀ : ℝ) : Prop :=
  IsPointwiseSlant I_M I_N hφ J (fun _ ↦ θ₀)

theorem isSlant_iff {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) (θ₀ : ℝ) :
    IsSlant I_M I_N hφ J θ₀ ↔
      ∀ (x : M) (v : TangentSpace I_M x),
        slantTanOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x v) = -(Real.cos θ₀ ^ 2) • v :=
  Iff.rfl

/-- A distribution `𝒟` on `M` is **slant** with constant slant angle `θ₀ : ℝ` if
`T_x² V = -cos²(θ₀) V` for all `x ∈ M` and `V ∈ 𝒟_x` (`main.tex` lines 243–245, 270–271). -/
def IsSlantDist {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N)
    (D : Π x : M, Submodule ℝ (TangentSpace I_M x)) (θ₀ : ℝ) : Prop :=
  IsPointwiseSlantDist I_M I_N hφ J D (fun _ ↦ θ₀)

theorem isSlantDist_iff {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N)
    (D : Π x : M, Submodule ℝ (TangentSpace I_M x)) (θ₀ : ℝ) :
    IsSlantDist I_M I_N hφ J D θ₀ ↔
      ∀ (x : M) (v : TangentSpace I_M x), v ∈ D x →
        slantTanOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x v) = -(Real.cos θ₀ ^ 2) • v :=
  Iff.rfl

theorem isSlantDist_iff_pointwiseSlantDist {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N)
    (D : Π x : M, Submodule ℝ (TangentSpace I_M x)) (θ₀ : ℝ) :
    IsSlantDist I_M I_N hφ J D θ₀ ↔ IsPointwiseSlantDist I_M I_N hφ J D (fun _ ↦ θ₀) :=
  Iff.rfl

/-- A distribution `𝒟` on `M` is **holomorphic** if `J_{φ(x)}(dφ_x(𝒟_x)) ⊆ dφ_x(𝒟_x)`. -/
def IsHolomorphicDist (φ : M → N) (J : SmoothAlmostComplexStructure I_N N)
    (D : Π x : M, Submodule ℝ (TangentSpace I_M x)) : Prop :=
  ∀ (x : M) (v : TangentSpace I_M x), v ∈ D x →
    ∃ w ∈ D x, J (φ x) (mfderiv I_M I_N φ x v) = mfderiv I_M I_N φ x w

omit [FiniteDimensional ℝ E_M] [RiemannianBundle fun x : M ↦ TangentSpace I_M x]
  [FiniteDimensional ℝ E_N] [RiemannianBundle fun y : N ↦ TangentSpace I_N y] in
theorem isHolomorphicDist_iff (φ : M → N) (J : SmoothAlmostComplexStructure I_N N)
    (D : Π x : M, Submodule ℝ (TangentSpace I_M x)) :
    IsHolomorphicDist I_M I_N φ J D ↔
      ∀ (x : M) (v : TangentSpace I_M x), v ∈ D x →
        ∃ w ∈ D x, J (φ x) (mfderiv I_M I_N φ x v) = mfderiv I_M I_N φ x w :=
  Iff.rfl

/-- A distribution `𝒟` on `M` is **totally real** (anti-invariant) if
`J_{φ(x)}(dφ_x(𝒟_x)) ⊆ T^⊥_x M`. -/
def IsTotallyRealDist (φ : M → N) (J : SmoothAlmostComplexStructure I_N N)
    (D : Π x : M, Submodule ℝ (TangentSpace I_M x)) : Prop :=
  ∀ (x : M) (v : TangentSpace I_M x), v ∈ D x →
    J (φ x) (mfderiv I_M I_N φ x v) ∈ normalSpace I_M I_N φ x

omit [FiniteDimensional ℝ E_M] [RiemannianBundle fun x : M ↦ TangentSpace I_M x]
  [FiniteDimensional ℝ E_N] in
theorem isTotallyRealDist_iff (φ : M → N) (J : SmoothAlmostComplexStructure I_N N)
    (D : Π x : M, Submodule ℝ (TangentSpace I_M x)) :
    IsTotallyRealDist I_M I_N φ J D ↔
      ∀ (x : M) (v : TangentSpace I_M x), v ∈ D x →
        J (φ x) (mfderiv I_M I_N φ x v) ∈ normalSpace I_M I_N φ x :=
  Iff.rfl

/-- Eq. (2.11): `⟪T_x u, T_x v⟫ = cos²(θ x) ⟪u, v⟫` on a pointwise slant distribution. -/
theorem inner_slantTanOp_slantTanOp {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N} (hJ : J.IsRiemannianHermitian)
    {D : Π x : M, Submodule ℝ (TangentSpace I_M x)} {θ : M → ℝ}
    (hD : IsPointwiseSlantDist I_M I_N hφ J D θ)
    {x : M} {u v : TangentSpace I_M x} (hv : v ∈ D x) :
    inner ℝ (slantTanOp I_M I_N hφ J x u) (slantTanOp I_M I_N hφ J x v) =
      Real.cos (θ x) ^ 2 * inner ℝ u v := by
  rw [inner_slantTanOp_left I_M I_N hφ hJ, hD x v hv, inner_smul_right]
  ring

/-- Eq. (2.12): `⟪F_x u, F_x v⟫ = sin²(θ x) ⟪u, v⟫` on a pointwise slant distribution. -/
theorem inner_slantNormOp_slantNormOp {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N} (hJ : J.IsRiemannianHermitian)
    {D : Π x : M, Submodule ℝ (TangentSpace I_M x)} {θ : M → ℝ}
    (hD : IsPointwiseSlantDist I_M I_N hφ J D θ)
    {x : M} {u v : TangentSpace I_M x} (hv : v ∈ D x) :
    inner ℝ (slantNormOp I_M I_N hφ J x u) (slantNormOp I_M I_N hφ J x v) =
      Real.sin (θ x) ^ 2 * inner ℝ u v := by
  have hu : slantNormOp I_M I_N hφ J x u =
      J (φ x) (mfderiv I_M I_N φ x u) - mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x u) := rfl
  have hv_eq : slantNormOp I_M I_N hφ J x v =
      J (φ x) (mfderiv I_M I_N φ x v) - mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x v) := rfl
  have h1 : inner ℝ (slantNormOp I_M I_N hφ J x u) (slantNormOp I_M I_N hφ J x v) =
      inner ℝ (slantNormOp I_M I_N hφ J x u) (J (φ x) (mfderiv I_M I_N φ x v)) := by
    rw [hv_eq, inner_sub_right, inner_slantNormOp_mfderiv_eq_zero, sub_zero]
  have horth : inner ℝ (mfderiv I_M I_N φ x (slantTanOp I_M I_N hφ J x u))
      (slantNormOp I_M I_N hφ J x v) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (K := tangentRange I_M I_N φ x)
      ⟨slantTanOp I_M I_N hφ J x u, rfl⟩ (slantNormOp_mem_normalSpace I_M I_N hφ J x v)
  rw [h1, hu, inner_sub_left, hJ.inner_apply (φ x), hφ.inner_mfderiv,
    ← mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J x v, inner_add_right,
    horth, add_zero, hφ.inner_mfderiv, inner_slantTanOp_slantTanOp I_M I_N hφ hJ hD hv]
  have hsc : Real.sin (θ x) ^ 2 = 1 - Real.cos (θ x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ x)]
  rw [hsc]
  ring

end SlantSubmanifolds

section TotalSpaceMfderiv

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

lemma mdifferentiableAt_totalSpace_mfderiv {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {x : M} {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' E_N (φ y) (mfderiv I_M I_N φ y (V y))) x := by
  have : IsManifold I_M (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let e_N := trivializationAt E_N (TangentSpace I_N) (φ x)
  let ψ : M → E_N := extChartAt I_N (φ x) ∘ φ
  have hmem : φ x ∈ (chartAt H_N (φ x)).source := mem_chart_source H_N (φ x)
  have hψ : ContMDiffAt I_M 𝓘(ℝ, E_N) 2 ψ x :=
    (contMDiffAt_extChartAt' (I := I_N) (n := 2) hmem).comp x (hφ.contMDiff.contMDiffAt)
  have hφ_diff : MDiffAt φ x := hφ.mdifferentiableAt (by norm_num) x
  have h1 : ∀ᶠ y in 𝓝 x, φ y ∈ (chartAt H_N (φ x)).source :=
    hφ_diff.continuousAt.preimage_mem_nhds ((chartAt H_N (φ x)).open_source.mem_nhds hmem)
  have h2 : ∀ᶠ y in 𝓝 x, MDiffAt φ y :=
    (hφ.contMDiff.contMDiffAt (x := x)).eventually_mdifferentiableAt (by norm_num)
  have h3 : ∀ᶠ y in 𝓝 x, φ y ∈ e_N.baseSet :=
    hφ_diff.continuousAt.preimage_mem_nhds
      (e_N.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (φ x)))
  have heq : (fun y ↦ (e_N (TotalSpace.mk' E_N (φ y) (mfderiv I_M I_N φ y (V y)))).2) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I_M ψ y (V y) := by
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    rw [← e_N.continuousLinearMapAt_apply_of_mem (R := ℝ) hy3,
      TangentBundle.continuousLinearMapAt_trivializationAt hy1]
    exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hy1) hy2 (V y)).symm
  rw [mdifferentiableAt_totalSpace]
  refine ⟨hφ_diff, ?_⟩
  exact (TauCeti.mdifferentiableAt_mvfderiv_apply hψ le_rfl hV).congr_of_eventuallyEq heq

end TotalSpaceMfderiv

section SmoothnessAndAlongCurve

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

lemma alongCurve_J_apply
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    {η : ℝ → N} {W : Π t : ℝ, TangentSpace I_N (η t)} {t : ℝ}
    (hW : MDifferentiableAt 𝓘(ℝ, ℝ) I_N.tangent
      (fun r ↦ TotalSpace.mk' E_N (η r) (W r)) t) :
    alongCurve (leviCivitaConnection I_N N) η (fun r ↦ J (η r) (W r)) t =
      J (η t) (alongCurve (leviCivitaConnection I_N N) η W t) := by
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := η t) (by simp)
  have hclm := CovariantDerivative.alongCurve_clm_apply (leviCivitaConnection I_N N) η W
    (fun y ↦ J.toEndomorphism y) hJm hW
  rw [hK.leviCivita_hom_eq_zero, zero_add] at hclm
  exact hclm

omit [FiniteDimensional ℝ E_M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [FiniteDimensional ℝ E_N] in
lemma mdifferentiableAt_inner_sections
    {f : M → N} {x : M} (hf : MDiffAt f x)
    {V W : Π y : M, TangentSpace I_N (f y)}
    (hV : MDiffAt (fun y ↦ TotalSpace.mk' E_N (f y) (V y)) x)
    (hW : MDiffAt (fun y ↦ TotalSpace.mk' E_N (f y) (W y)) x) :
    MDifferentiableAt I_M 𝓘(ℝ, ℝ) (fun y ↦ inner ℝ (V y) (W y)) x := by
  let g : Bundle.ContMDiffRiemannianMetric I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let G_loc : M → (E_N →L[ℝ] E_N →L[ℝ] ℝ) := fun y ↦
    (trivializationAt (E_N →L[ℝ] E_N →L[ℝ] ℝ)
      (fun z : N ↦ TangentSpace I_N z →L[ℝ] TangentSpace I_N z →L[ℝ] ℝ) (f x)
      (@TotalSpace.mk' N
        (fun z : N ↦ TangentSpace I_N z →L[ℝ] TangentSpace I_N z →L[ℝ] ℝ)
        (E_N →L[ℝ] E_N →L[ℝ] ℝ) (f y) (g.inner (f y)))).2
  let e_N := trivializationAt E_N (TangentSpace I_N) (f x)
  have hfx : f x ∈ e_N.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f x)
  have hnhds : ∀ᶠ y in 𝓝 x, f y ∈ e_N.baseSet :=
    hf.continuousAt.preimage_mem_nhds (e_N.open_baseSet.mem_nhds hfx)
  let v_loc : M → E_N := fun y ↦ (e_N (TotalSpace.mk' E_N (f y) (V y))).2
  let w_loc : M → E_N := fun y ↦ (e_N (TotalSpace.mk' E_N (f y) (W y))).2
  have hg_f : MDifferentiableAt I_M (I_N.prod 𝓘(ℝ, E_N →L[ℝ] E_N →L[ℝ] ℝ))
      (fun y ↦ @TotalSpace.mk' N
        (fun z : N ↦ TangentSpace I_N z →L[ℝ] TangentSpace I_N z →L[ℝ] ℝ)
        (E_N →L[ℝ] E_N →L[ℝ] ℝ) (f y) (g.inner (f y))) x := by
    change MDiffAt ((fun b ↦ TotalSpace.mk' (E_N →L[ℝ] E_N →L[ℝ] ℝ) b (g.inner b)) ∘ f) x
    exact (g.contMDiff.mdifferentiable (by simp) (f x)).comp x hf
  have hG_diff : MDifferentiableAt I_M 𝓘(ℝ, E_N →L[ℝ] E_N →L[ℝ] ℝ) G_loc x :=
    MDifferentiableAt.comp
      (g := fun v ↦ (trivializationAt (E_N →L[ℝ] E_N →L[ℝ] ℝ)
        (fun z : N ↦ TangentSpace I_N z →L[ℝ] TangentSpace I_N z →L[ℝ] ℝ) (f x) v).2)
      (f := fun y ↦ @TotalSpace.mk' N
        (fun z : N ↦ TangentSpace I_N z →L[ℝ] TangentSpace I_N z →L[ℝ] ℝ)
        (E_N →L[ℝ] E_N →L[ℝ] ℝ) (f y) (g.inner (f y)))
      x
      ((Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := ∞)
        (@TotalSpace.mk' N
          (fun z : N ↦ TangentSpace I_N z →L[ℝ] TangentSpace I_N z →L[ℝ] ℝ)
          (E_N →L[ℝ] E_N →L[ℝ] ℝ) (f x) (g.inner (f x)))).mdifferentiableAt (by simp))
      hg_f
  have hv_diff : MDifferentiableAt I_M 𝓘(ℝ, E_N) v_loc x :=
    MDifferentiableAt.comp (f := fun y ↦ TotalSpace.mk' E_N (f y) (V y)) x
      ((Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := ∞)
        (TotalSpace.mk' E_N (f x) (V x))).mdifferentiableAt (by simp))
      hV
  have hw_diff : MDifferentiableAt I_M 𝓘(ℝ, E_N) w_loc x :=
    MDifferentiableAt.comp (f := fun y ↦ TotalSpace.mk' E_N (f y) (W y)) x
      ((Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := ∞)
        (TotalSpace.mk' E_N (f x) (W x))).mdifferentiableAt (by simp))
      hW
  refine ((hG_diff.clm_apply hv_diff).clm_apply hw_diff).congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with y hy
  have hy' : f y ∈ (chartAt H_N (f x)).source := hy
  have h_eq :
      (G_loc y) (v_loc y) (w_loc y) =
        (g.inner (f y)) (e_N.symmL ℝ (f y) (e_N ⟨f y, V y⟩).2)
          (e_N.symmL ℝ (f y) (e_N ⟨f y, W y⟩).2) := by
    simp [G_loc, v_loc, w_loc, hom_trivializationAt,
      Bundle.Trivialization.continuousLinearMap_apply,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, hy']
    rfl
  change inner ℝ (V y) (W y) = (G_loc y) (v_loc y) (w_loc y)
  rw [h_eq, e_N.symmL_apply (R := ℝ) hy, e_N.symmL_apply (R := ℝ) hy,
    e_N.symm_apply_apply_mk hy, e_N.symm_apply_apply_mk hy,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

lemma mdifferentiableAt_slantTanOp_apply {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) {x : M}
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x) :
    MDiffAt (T% (fun y ↦ slantTanOp I_M I_N hφ J y (V y))) x := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    (tangentSpaceCastModel I_M x).toLinearEquiv.finiteDimensional
  let d := Module.finrank ℝ E_M
  let b : Basis (Fin d) ℝ E_M := Module.finBasis ℝ E_M
  let e_M := trivializationAt E_M (TangentSpace I_M) x
  have hx_mem : x ∈ e_M.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let vFrame : Fin d → Π y : M, TangentSpace I_M y := fun i y ↦ e_M.symmL ℝ y (b i)
  have hvFrame : ∀ i, MDiffAt (T% (vFrame i)) x := fun i ↦ by
    have hsec := (e_M.contMDiffOn_section_symm (IB := I_M) (n := ∞) e_M.open_baseSet Subset.rfl
      (contMDiffOn_const (c := b i))).mdifferentiableOn (by simp) _ hx_mem
      |>.mdifferentiableAt (e_M.open_baseSet.mem_nhds hx_mem)
    refine hsec.congr_of_eventuallyEq ?_
    filter_upwards [e_M.open_baseSet.mem_nhds hx_mem] with y hy
    exact TotalSpace.ext rfl (heq_of_eq (e_M.symmL_apply (R := ℝ) hy (b i)))
  let basisOp : Fin d → Fin d → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := fun i j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).smulRight
      (Pi.single i (1 : ℝ) : Fin d → ℝ)
  let G_op : M → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := fun y ↦
    ∑ i, ∑ j, (inner ℝ (vFrame j y) (vFrame i y)) • basisOp i j
  have hG_diff : MDifferentiableAt I_M 𝓘(ℝ, (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) G_op x := by
    have hsum : G_op = ∑ i : Fin d, ∑ j : Fin d,
        (fun y ↦ inner ℝ (vFrame j y) (vFrame i y)) • fun _ : M ↦ basisOp i j := by
      ext y v k; simp [G_op, sum_apply]
    rw [hsum]
    exact MDifferentiableAt.sum fun i _ ↦ MDifferentiableAt.sum fun j _ ↦
      (mdifferentiableAt_inner_sections (mdifferentiableAt_id (I := I_M)) (hvFrame j)
        (hvFrame i)).smul
        ((contMDiffAt_const (I := I_M)
          (I' := 𝓘(ℝ, (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) (n := ∞)).mdifferentiableAt (by simp))
  have hG_unit : ∀ y ∈ e_M.baseSet, IsUnit (G_op y) := fun y hy ↦ by
    have hinj : Function.Injective (G_op y).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hG_apply (i : Fin d) : G_op y c i = ∑ j, inner ℝ (vFrame j y) (vFrame i y) * c j := by
        simp [G_op, basisOp, sum_apply, Pi.single_apply]
      have hsum_zero : ∑ j, c j • vFrame j y = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        have h1 : inner ℝ (∑ j, c j • vFrame j y) (∑ i, c i • vFrame i y) =
            ∑ i, c i * (G_op y c i) := by
          simp only [hG_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_comm]
          ring
        have h2 : ∑ i, c i * (G_op y c i) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hci : G_op y c i = 0 := congrFun hc i
          simp [hci]
        rw [h1, h2]
      let L : E_M →L[ℝ] TangentSpace I_M y := e_M.symmL ℝ y
      have hc_eq : L (∑ j, c j • b j) = 0 := by
        rw [map_sum]
        simp only [map_smul]
        exact hsum_zero
      have hb_zero : ∑ j, c j • b j = 0 := by
        have hinv := e_M.continuousLinearMapAt_symmL (R := ℝ) hy (∑ j, c j • b j)
        rw [hc_eq, map_zero] at hinv
        exact hinv.symm
      ext i
      have hci := congrArg (fun u ↦ b.repr u i) hb_zero
      simpa [b.repr_self, Finsupp.single_apply] using hci
    let eqv : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      LinearEquiv.ofBijective (G_op y).toLinearMap
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let ceqv : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
      { eqv with
        continuous_toFun := (G_op y).continuous
        continuous_invFun := eqv.symm.toLinearMap.continuous_of_finiteDimensional }
    refine ⟨⟨G_op y, (ceqv.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)), ?_, ?_⟩, rfl⟩
    · ext v i; exact congrFun (ceqv.apply_symm_apply v) i
    · ext v i; exact congrFun (ceqv.symm_apply_apply v) i
  have hG_inv_diff : MDiffAt (fun y ↦ Ring.inverse (G_op y)) x :=
    (differentiableAt_inverse (hG_unit x hx_mem)).mdifferentiableAt.comp x hG_diff
  let rhs : M → (Fin d → ℝ) := fun y i ↦
    inner ℝ (J.toEndomorphism (φ y) (mfderiv I_M I_N φ y (V y))) (mfderiv I_M I_N φ y (vFrame i y))
  have hrhs_diff : MDifferentiableAt I_M 𝓘(ℝ, Fin d → ℝ) rhs x := by
    have hcomp : ∀ i : Fin d, MDifferentiableAt I_M 𝓘(ℝ, ℝ) (fun y ↦ rhs y i) x := fun i ↦ by
      have hφ_diff : MDiffAt φ x := hφ.mdifferentiableAt (by norm_num) x
      have hdφV := mdifferentiableAt_totalSpace_mfderiv hφ hV
      have hJdφV : MDiffAt (fun y ↦ TotalSpace.mk' E_N (φ y)
          (J.toEndomorphism (φ y) (mfderiv I_M I_N φ y (V y)))) x :=
        (J.toEndomorphism.contMDiff.mdifferentiableAt (x := φ x) (by simp)).comp x hφ_diff
          |>.clm_bundle_apply hdφV
      have hdφv := mdifferentiableAt_totalSpace_mfderiv hφ (hvFrame i)
      exact mdifferentiableAt_inner_sections hφ_diff hJdφV hdφv
    have hrhs_sum : rhs = ∑ i : Fin d,
        (fun y ↦ rhs y i) • fun _ : M ↦ (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
      ext y j; simp [Pi.single_apply]
    rw [hrhs_sum]
    exact MDifferentiableAt.sum fun i _ ↦ (hcomp i).smul
      ((contMDiffAt_const (I := I_M) (I' := 𝓘(ℝ, Fin d → ℝ)) (n := ∞)).mdifferentiableAt (by simp))
  let W : Π y : M, TangentSpace I_M y := fun y ↦ slantTanOp I_M I_N hφ J y (V y)
  have hW_eq : (fun y ↦ (e_M (TotalSpace.mk' E_M y (W y))).2) =ᶠ[𝓝 x]
      fun y ↦ ∑ j, (Ring.inverse (G_op y) (rhs y) j) • b j := by
    filter_upwards [e_M.open_baseSet.mem_nhds hx_mem] with y hy
    set c : Fin d → ℝ := fun j ↦ b.repr (e_M.continuousLinearMapAt ℝ y (W y)) j
    have hWy : W y = ∑ j, c j • vFrame j y := by
      have h1 : e_M.continuousLinearMapAt ℝ y (W y) = ∑ j, c j • b j :=
        (b.sum_repr _).symm
      calc W y = e_M.symmL ℝ y (e_M.continuousLinearMapAt ℝ y (W y)) :=
            (e_M.symmL_continuousLinearMapAt hy _).symm
        _ = ∑ j, c j • vFrame j y := by rw [h1, map_sum]; simp [vFrame, map_smul]
    have hmul : G_op y c = rhs y := by
      ext i
      have hG_apply : G_op y c i = ∑ j, inner ℝ (vFrame j y) (vFrame i y) * c j := by
        simp [G_op, basisOp, sum_apply, Pi.single_apply]
      rw [hG_apply]
      have h_in : inner ℝ (W y) (vFrame i y) = rhs y i := by
        rw [← hφ.inner_mfderiv y]
        have hdecomp := mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J y (V y)
        have hW_dφ : mfderiv I_M I_N φ y (W y) =
            J (φ y) (mfderiv I_M I_N φ y (V y)) - slantNormOp I_M I_N hφ J y (V y) :=
          eq_sub_of_add_eq hdecomp
        rw [hW_dφ, inner_sub_left, inner_slantNormOp_mfderiv_eq_zero, sub_zero]
      rw [← h_in, hWy, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, mul_comm]
    obtain ⟨u_op, hu_op⟩ := hG_unit y hy
    have hc_sol : c = Ring.inverse (G_op y) (rhs y) := by
      rw [← hmul, ← hu_op, Ring.inverse_unit]
      exact (DFunLike.congr_fun (Units.inv_mul u_op) c).symm
    rw [← e_M.continuousLinearMapAt_apply_of_mem (R := ℝ) hy (W y)]
    calc e_M.continuousLinearMapAt ℝ y (W y) = ∑ j, c j • b j := (b.sum_repr _).symm
      _ = ∑ j, (Ring.inverse (G_op y) (rhs y) j) • b j := by rw [hc_sol]
  rw [mdifferentiableAt_totalSpace]
  refine ⟨mdifferentiableAt_id, ?_⟩
  refine MDifferentiableAt.congr_of_eventuallyEq ?_ hW_eq
  have happ : MDifferentiableAt I_M 𝓘(ℝ, Fin d → ℝ) (fun y ↦ Ring.inverse (G_op y) (rhs y)) x :=
    hG_inv_diff.clm_apply hrhs_diff
  have hsum : (fun y ↦ ∑ j : Fin d, (Ring.inverse (G_op y) (rhs y) j) • b j) =
      ∑ j : Fin d, (fun y ↦ Ring.inverse (G_op y) (rhs y) j) • fun _ : M ↦ b j := by
    ext y; simp only [Finset.sum_apply]; rfl
  rw [hsum]
  exact MDifferentiableAt.sum fun j _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).mdifferentiableAt.comp x
      happ).smul ((contMDiffAt_const (I := I_M) (I' := 𝓘(ℝ, E_M)) (n := ∞)).mdifferentiableAt
        (by simp))

lemma mdifferentiableAt_slantNormOp_apply {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N) {x : M}
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' E_N (φ y) (slantNormOp I_M I_N hφ J y (V y))) x := by
  have hφ_diff : MDiffAt φ x := hφ.mdifferentiableAt (by norm_num) x
  have hdφV := mdifferentiableAt_totalSpace_mfderiv hφ hV
  have hJdφV : MDiffAt (fun y ↦ TotalSpace.mk' E_N (φ y)
      (J (φ y) (mfderiv I_M I_N φ y (V y)))) x :=
    (J.toEndomorphism.contMDiff.mdifferentiableAt (x := φ x) (by simp)).comp x hφ_diff
      |>.clm_bundle_apply hdφV
  have hTV := mdifferentiableAt_slantTanOp_apply hφ J hV
  have hdφTV := mdifferentiableAt_totalSpace_mfderiv hφ hTV
  exact hJdφV.sub_sectionAlong hdφTV

private lemma alongCurve_mfderiv_maximalGeodesic_eq [I_M.Boundaryless] [T2Space M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {W : Π y : M, TangentSpace I_M y} {x : M} (hW : MDiffAt (T% W) x)
    (u : TangentSpace I_M x) :
    ∃ (γ : ℝ → M) (_hγ0 : γ 0 = x),
      γ = maximalGeodesic I_M M x u ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 ∧
      HEq (curveVelocity I_M γ 0) u ∧
      HEq (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_M I_N φ (γ r) (W (γ r))) 0)
        (mfderiv I_M I_N φ x (leviCivitaConnection I_M M W x u) +
          manifoldSecondFundamentalForm I_M I_N φ x u (W x)) := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x u
  have hs_nhds : geodesicInterval I_M M x u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  refine ⟨maximalGeodesic I_M M x u, maximalGeodesic_zero x u, rfl,
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt, ?_, ?_⟩
  · rw [← curveVelocityWithin_of_mem_nhds hs_nhds]; exact hgeo.velocity_heq
  · rw [← ambientCovDerivAlong_def]
    exact heq_of_eq (ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm hφ hW u)

lemma inner_leviCivitaConnection_eq_inner_alongCurve_J [I_M.Boundaryless] [T2Space M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    {V : Π y : M, TangentSpace I_M y} {x : M} (hV : MDiffAt (T% V) x)
    (u w : TangentSpace I_M x) {γ : ℝ → M} (hγ : γ = maximalGeodesic I_M M x u) :
    inner ℝ (leviCivitaConnection I_M M V x u) w =
      inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (V (γ r)))) 0)
        (J (φ x) (mfderiv I_M I_N φ x w)) := by
  subst hγ
  have hdφV0 := mdifferentiableAt_totalSpace_mfderiv hφ hV
  obtain ⟨γ, hγ0, hγ_eq, hγ_diff, _, hgauss⟩ := alongCurve_mfderiv_maximalGeodesic_eq hφ hV u
  rw [← hγ_eq]
  clear hγ_eq
  rcases hγ0 with rfl
  rcases heq_iff_eq.mp hgauss with hgauss_eq
  have hdφV : MDifferentiableAt 𝓘(ℝ, ℝ) I_N.tangent
      (fun r ↦ TotalSpace.mk' E_N (φ (γ r)) (mfderiv I_M I_N φ (γ r) (V (γ r)))) 0 :=
    hdφV0.comp 0 hγ_diff
  have hJal := alongCurve_J_apply (I_N := I_N) hK hdφV
  calc inner ℝ (leviCivitaConnection I_M M V (γ 0) u) w
      = inner ℝ (mfderiv I_M I_N φ (γ 0) (leviCivitaConnection I_M M V (γ 0) u))
          (mfderiv I_M I_N φ (γ 0) w) := (hφ.inner_mfderiv (γ 0) _ _).symm
    _ = inner ℝ (mfderiv I_M I_N φ (γ 0) (leviCivitaConnection I_M M V (γ 0) u) +
          manifoldSecondFundamentalForm I_M I_N φ (γ 0) u (V (γ 0)))
          (mfderiv I_M I_N φ (γ 0) w) := by
        rw [inner_add_left, inner_manifoldSecondFundamentalForm_mfderiv_eq_zero, add_zero]
    _ = inner ℝ (alongCurve (leviCivitaConnection I_N N) (fun r ↦ φ (γ r))
          (fun r ↦ mfderiv I_M I_N φ (γ r) (V (γ r))) 0)
          (mfderiv I_M I_N φ (γ 0) w) := by
        change inner ℝ (mfderiv I_M I_N φ (γ 0) (leviCivitaConnection I_M M V (γ 0) u) +
          manifoldSecondFundamentalForm I_M I_N φ (γ 0) u (V (γ 0)))
          (mfderiv I_M I_N φ (γ 0) w) =
          inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
            (fun r ↦ mfderiv I_M I_N φ (γ r) (V (γ r))) 0)
            (mfderiv I_M I_N φ (γ 0) w)
        rw [← hgauss_eq]
    _ = inner ℝ (J (φ (γ 0)) (alongCurve (leviCivitaConnection I_N N) (fun r ↦ φ (γ r))
          (fun r ↦ mfderiv I_M I_N φ (γ r) (V (γ r))) 0))
          (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) w)) :=
        (hK.isRiemannianHermitian.inner_apply (φ (γ 0)) _ _).symm
    _ = inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (V (γ r)))) 0)
          (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) w)) := by
        change inner ℝ (J (φ (γ 0)) (alongCurve (leviCivitaConnection I_N N) (fun r ↦ φ (γ r))
            (fun r ↦ mfderiv I_M I_N φ (γ r) (V (γ r))) 0))
            (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) w)) =
          inner ℝ (alongCurve (leviCivitaConnection I_N N) (fun r ↦ φ (γ r))
            (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (V (γ r)))) 0)
            (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) w))
        rw [hJal]

lemma inner_alongCurve_mfderiv_tangent [I_M.Boundaryless] [T2Space M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {W : Π y : M, TangentSpace I_M y} {x : M} (hW : MDiffAt (T% W) x)
    (u w : TangentSpace I_M x) {γ : ℝ → M} (hγ : γ = maximalGeodesic I_M M x u) :
    inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_M I_N φ (γ r) (W (γ r))) 0) (mfderiv I_M I_N φ x w) =
      inner ℝ (leviCivitaConnection I_M M W x u) w := by
  subst hγ
  obtain ⟨γ, hγ0, hγ_eq, _, _, hgauss⟩ := alongCurve_mfderiv_maximalGeodesic_eq hφ hW u
  rw [← hγ_eq]
  clear hγ_eq
  rcases hγ0 with rfl
  rcases heq_iff_eq.mp hgauss with hgauss_eq
  rw [hgauss_eq, inner_add_left, hφ.inner_mfderiv (γ 0),
    inner_manifoldSecondFundamentalForm_mfderiv_eq_zero, add_zero]

lemma inner_alongCurve_mfderiv_normal [I_M.Boundaryless] [T2Space M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    {W : Π y : M, TangentSpace I_M y} {x : M} (hW : MDiffAt (T% W) x)
    (u : TangentSpace I_M x) {ξ : TangentSpace I_N (φ x)} (hξ : ξ ∈ normalSpace I_M I_N φ x)
    {γ : ℝ → M} (hγ : γ = maximalGeodesic I_M M x u) :
    inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_M I_N φ (γ r) (W (γ r))) 0) ξ =
      inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt) ξ u) (W x) := by
  subst hγ
  obtain ⟨γ, hγ0, hγ_eq, _, _, hgauss⟩ := alongCurve_mfderiv_maximalGeodesic_eq hφ hW u
  rw [← hγ_eq]
  clear hγ_eq
  rcases hγ0 with rfl
  rcases heq_iff_eq.mp hgauss with hgauss_eq
  have hmem : mfderiv I_M I_N φ (γ 0) ((leviCivitaConnection I_M M W (γ 0)) u) ∈
      tangentRange I_M I_N φ (γ 0) := ⟨_, rfl⟩
  rw [hgauss_eq, inner_add_left, Submodule.inner_right_of_mem_orthogonal hmem hξ,
    zero_add, shapeOperator_inner]

lemma inner_alongCurve_slantNormOp_tangent [I_M.Boundaryless] [T2Space M]
    {φ : M → N} (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (J : SmoothAlmostComplexStructure I_N N)
    {W : Π y : M, TangentSpace I_M y} {x : M} (hW : MDiffAt (T% W) x)
    (u w : TangentSpace I_M x) {γ : ℝ → M} (hγ : γ = maximalGeodesic I_M M x u) :
    inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (W (γ r))) 0) (mfderiv I_M I_N φ x w) =
      -inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
        (slantNormOp I_M I_N hφ J x (W x)) u) w := by
  subst hγ
  obtain ⟨γ, hγ0, hγ_eq, hγ_diff, hvel, _⟩ := alongCurve_mfderiv_maximalGeodesic_eq hφ hW u
  rw [← hγ_eq]
  clear hγ_eq
  rcases hγ0 with rfl
  rcases heq_iff_eq.mp hvel with rfl
  let ξ : Π y : M, TangentSpace I_N (φ y) := fun y ↦ slantNormOp I_M I_N hφ J y (W y)
  have hξ_diff : MDiffAt (fun y ↦ TotalSpace.mk' E_N (φ y) (ξ y)) (γ 0) :=
    mdifferentiableAt_slantNormOp_apply hφ J hW
  have hξ_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E_N) (φ ∘ γ) (fun r ↦ ξ (γ r)) (φ (γ 0))) 0 :=
    differentiableAt_sectionCoord (φ ∘ γ) (fun r ↦ ξ (γ r)) (hξ_diff.comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ (γ 0)))
  exact weingarten_inner_mfderiv I_M I_N hφ
    (fun z ↦ slantNormOp_mem_normalSpace I_M I_N hφ J z (W z)) hγ_diff hξ_coord w

end SmoothnessAndAlongCurve

end Papers.arxiv_1611_08469

end
