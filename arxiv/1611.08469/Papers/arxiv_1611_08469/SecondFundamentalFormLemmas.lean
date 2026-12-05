module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Mete Taştan, "Biwarped product
   submanifolds of a K\"{a}hler manifold", arXiv:1611.08469, https://arxiv.org/abs/1611.08469.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1611_08469.BiwarpedProduct
public import Papers.arxiv_1611_08469.GeneralizedJInduced
import PaperLib.Geometry.Riemannian.IsometricEmbedding
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-!
# Second Fundamental Form Identities and Triviality Criterion

Section 5 (Lemmas 5.3–5.4, Corollary 5.6, and Theorem 5.7) of Taştan (`arXiv:1611.08469v1`):
exact formulas for the second fundamental form `h` of a biwarped product generalized `J`-induced
submanifold `M_T ×_f M_⊥ ×_σ M_θ` in the normal subbundles `J(𝒟^⊥)` (Eqs. (5.19)–(5.21))
and `F(𝒟^θ)` (Eqs. (5.22)–(5.24)), `𝒟^T`-geodesicity when `𝒟̄^T = {0}`, and the local
triviality characterization via mixed geodesicity (Theorem 5.7).

## Main declarations

- `Papers.arxiv_1611_08469.secondFundamentalForm_J_perp`:
  Lemma 5.3 (Eqs. (5.19)–(5.21)).
- `Papers.arxiv_1611_08469.secondFundamentalForm_F_theta`:
  Lemma 5.4 (Eqs. (5.22)–(5.24)).
- `Papers.arxiv_1611_08469.isDistGeodesic_distT_of_normalInvSubbundle_eq_bot`:
  Corollary 5.6 (`𝒟^T`-geodesicity when `𝒟̄^T = {0}`).
- `Papers.arxiv_1611_08469.isTrivialBiwarpedProduct_iff_mixedGeodesic`:
  Theorem 5.7 (local triviality iff `(𝒟^T, 𝒟^⊥)`- and `(𝒟^T, 𝒟^θ)`-mixed geodesic).

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 5):

- Lemma 5.3 (Eqs. (5.19)–(5.21)): `secondFundamentalForm_J_perp`.
- Lemma 5.4 (Eqs. (5.22)–(5.24)): `secondFundamentalForm_F_theta`.
- Corollary 5.6: `isDistGeodesic_distT_of_normalInvSubbundle_eq_bot`.
- Theorem 5.7 (Eqs. (5.25)–(5.27)): `isTrivialBiwarpedProduct_iff_mixedGeodesic`.

## Formalization notes

In `main.tex` (`lines 295–296`), *proper* is defined as `𝒟^T ≠ {0}`,
`𝒟^⊥ ≠ {0}`, and `θ ∈ (0, π / 2)` without requiring `𝒟^θ ≠ {0}`. However, Theorem 5.7
(`lines 812–815`) fails when `𝒟^θ = {0}` (see `ErratumThm57.lean` and `README.md`,
`## Formalization Notes`), because `main.tex` line 857 cancels `g(Z, W)` using a nonzero
`Z = W ∈ 𝒟^θ`. Accordingly, `isTrivialBiwarpedProduct_iff_mixedGeodesic` explicitly includes
`hTheta_ne : ∃ x₂ : M₂, Nontrivial (TangentSpace I₂ x₂)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

section SecondFundamentalFormLemmas

variable
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  {instRP : RiemannianBundle (fun p : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) p)}
  [instCRP : let _ := instRP
    IsContMDiffRiemannianBundle (I₀.prod (I₁.prod I₂)) ∞ (E₀ × (E₁ × E₂))
      (fun p : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) p)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

local notation "I_prod" => I₀.prod (I₁.prod I₂)
local notation "M_prod" => M₀ × (M₁ × M₂)

omit [FiniteDimensional ℝ E₀]
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [FiniteDimensional ℝ E₁] [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [FiniteDimensional ℝ E₂] [IsManifold I₂ ∞ M₂]
  [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  instRP instCRP in
private lemma liftBase_tripleTangentEquiv_eq {p : M_prod}
    {V : TangentSpace I_prod p}
    (hV : V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) :
    liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
      (FiberBundle.extend E₀ (tripleTangentEquiv p V).1) p = V := by
  apply (tripleTangentEquiv p).injective
  rw [tripleTangentEquiv_liftBase, FiberBundle.extend_apply_self]
  exact Prod.ext rfl (Prod.ext hV.1.symm hV.2.symm)

omit [FiniteDimensional ℝ E₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [FiniteDimensional ℝ E₁]
  [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [FiniteDimensional ℝ E₂] [IsManifold I₂ ∞ M₂]
  [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  instRP instCRP in
private lemma liftFiber₁_tripleTangentEquiv_eq {p : M_prod}
    {X : TangentSpace I_prod p}
    (hX : X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) :
    liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
      (FiberBundle.extend E₁ (tripleTangentEquiv p X).2.1) p = X := by
  apply (tripleTangentEquiv p).injective
  rw [tripleTangentEquiv_liftFiber₁, FiberBundle.extend_apply_self]
  exact Prod.ext hX.1.symm (Prod.ext rfl hX.2.symm)

omit [FiniteDimensional ℝ E₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [FiniteDimensional ℝ E₁] [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [FiniteDimensional ℝ E₂]
  [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  instRP instCRP in
private lemma liftFiber₂_tripleTangentEquiv_eq {p : M_prod}
    {Z : TangentSpace I_prod p}
    (hZ : Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) :
    liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁)
      (FiberBundle.extend E₂ (tripleTangentEquiv p Z).2.2) p = Z := by
  apply (tripleTangentEquiv p).injective
  rw [tripleTangentEquiv_liftFiber₂, FiberBundle.extend_apply_self]
  exact Prod.ext hZ.1.symm (Prod.ext hZ.2.symm rfl)

omit [FiniteDimensional ℝ E₀]
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [FiniteDimensional ℝ E₁]
  [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [FiniteDimensional ℝ E₂]
  [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  instRP instCRP in
private lemma eq_liftBase_add_liftFiber₁_add_liftFiber₂
    (p : M_prod) (W : TangentSpace I_prod p) :
    W = liftBase (FiberBundle.extend E₀ (tripleTangentEquiv p W).1) p +
      (liftFiber₁ (FiberBundle.extend E₁ (tripleTangentEquiv p W).2.1) p +
        liftFiber₂ (FiberBundle.extend E₂ (tripleTangentEquiv p W).2.2) p) := by
  apply (tripleTangentEquiv p).injective
  rw [map_add, map_add, tripleTangentEquiv_liftBase, tripleTangentEquiv_liftFiber₁,
    tripleTangentEquiv_liftFiber₂]
  ext <;> simp [FiberBundle.extend_apply_self]

omit [FiniteDimensional ℝ E₀] [IsManifold I₀ ∞ M₀]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [FiniteDimensional ℝ E₁] [IsManifold I₁ ∞ M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [FiniteDimensional ℝ E₂] [IsManifold I₂ ∞ M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  instCRP in
private lemma inner_liftBase_liftFiber₁
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (p : M_prod) (V₀ : Π x₀ : M₀, TangentSpace I₀ x₀) (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁) :
    let _ := instRP
    inner ℝ (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) V₀ p)
      (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁ p) = 0 := by
  intro _
  exact hbw.inner_eq_zero_of_base_fiber₁ (liftBase_mem_baseDistribution V₀ p)
    (liftFiber₁_mem_fiber₁Distribution X₁ p)

omit [FiniteDimensional ℝ E₀] [IsManifold I₀ ∞ M₀]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [FiniteDimensional ℝ E₁] [IsManifold I₁ ∞ M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [FiniteDimensional ℝ E₂] [IsManifold I₂ ∞ M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  instCRP in
private lemma inner_liftBase_liftFiber₂
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (p : M_prod) (V₀ : Π x₀ : M₀, TangentSpace I₀ x₀) (Z₂ : Π x₂ : M₂, TangentSpace I₂ x₂) :
    let _ := instRP
    inner ℝ (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) V₀ p)
      (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) Z₂ p) = 0 := by
  intro _
  exact hbw.inner_eq_zero_of_base_fiber₂ (liftBase_mem_baseDistribution V₀ p)
    (liftFiber₂_mem_fiber₂Distribution Z₂ p)

omit [FiniteDimensional ℝ E₀] [IsManifold I₀ ∞ M₀]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [FiniteDimensional ℝ E₁] [IsManifold I₁ ∞ M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [FiniteDimensional ℝ E₂] [IsManifold I₂ ∞ M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  instCRP in
private lemma inner_liftFiber₂_liftBase
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (p : M_prod) (Z₂ : Π x₂ : M₂, TangentSpace I₂ x₂) (V₀ : Π x₀ : M₀, TangentSpace I₀ x₀) :
    let _ := instRP
    inner ℝ (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) Z₂ p)
      (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) V₀ p) = 0 := by
  intro _
  rw [real_inner_comm, inner_liftBase_liftFiber₂ hbw]

omit [FiniteDimensional ℝ E₀] [IsManifold I₀ ∞ M₀]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [FiniteDimensional ℝ E₁] [IsManifold I₁ ∞ M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [FiniteDimensional ℝ E₂] [IsManifold I₂ ∞ M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  instCRP in
private lemma inner_liftFiber₂_liftFiber₁
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (p : M_prod) (Z₂ : Π x₂ : M₂, TangentSpace I₂ x₂) (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁) :
    let _ := instRP
    inner ℝ (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) Z₂ p)
      (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁ p) = 0 := by
  intro _
  rw [real_inner_comm]
  exact hbw.inner_eq_zero_of_fiber₁_fiber₂ (liftFiber₁_mem_fiber₁Distribution X₁ p)
    (liftFiber₂_mem_fiber₂Distribution Z₂ p)

omit
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)] in
private lemma exists_maximalGeodesic_curve (p : M_prod) (Y : TangentSpace I_prod p) :
    let _ := instRP
    ∃ (γ : ℝ → M_prod), γ 0 = p ∧
      maximalGeodesic I_prod M_prod p Y = γ ∧
      MDiffAt γ 0 ∧
      curveVelocity I_prod γ 0 ≍ Y := by
  intro _
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic p Y
  have hs_nhds : geodesicInterval I_prod M_prod p Y ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  refine ⟨maximalGeodesic I_prod M_prod p Y, maximalGeodesic_zero p Y, rfl,
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt, ?_⟩
  rw [← curveVelocityWithin_of_mem_nhds hs_nhds]
  exact hgeo.velocity_heq

omit
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)] in
private lemma inner_leviCivita_add_of_inner_eq_zero
    {p : M_prod} {X U : Π q : M_prod, TangentSpace I_prod q}
    (hX : MDiffAt (T% X) p) (hU : MDiffAt (T% U) p)
    (horth : ∀ q, let _ := instRP; inner ℝ (X q) (U q) = 0)
    (Y : TangentSpace I_prod p) :
    let _ := instRP
    inner ℝ (leviCivitaConnection I_prod M_prod X p Y) (U p) +
      inner ℝ (X p) (leviCivitaConnection I_prod M_prod U p Y) = 0 := by
  intro _
  have : IsContMDiffRiemannianBundle I_prod 1 (E₀ × (E₁ × E₂))
      (fun p : M_prod ↦ TangentSpace I_prod p) :=
    let _ := instCRP; IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨γ, rfl, _, hγ_diff, hvel0⟩ := exists_maximalGeodesic_curve p Y
  have hvel : curveVelocity I_prod γ 0 = Y := heq_iff_eq.mp hvel0
  have hX_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E₀ × (E₁ × E₂)) γ
      (fun r ↦ X (γ r)) (γ 0)) 0 :=
    differentiableAt_sectionCoord γ _ (hX.comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt _ (TangentSpace I_prod) (γ 0))
  have hU_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E₀ × (E₁ × E₂)) γ
      (fun r ↦ U (γ r)) (γ 0)) 0 :=
    differentiableAt_sectionCoord γ _ (hU.comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt _ (TangentSpace I_prod) (γ 0))
  have hd :=
    (isMetricCompatible_leviCivitaConnection (I := I_prod)
      (M := M_prod)).hasDerivAt_inner_alongCurve hγ_diff hX_coord hU_coord
  have hfn : (fun r ↦ inner ℝ (X (γ r)) (U (γ r))) = fun _ ↦ 0 :=
    funext fun r ↦ horth (γ r)
  rw [hfn] at hd
  have huniq := hd.unique (hasDerivAt_const 0 (0 : ℝ))
  have hX_ac := (leviCivitaConnection I_prod M_prod).alongCurve_pullback γ X
    (hasMFDerivAt_curveVelocity hγ_diff) hX
  have hU_ac := (leviCivitaConnection I_prod M_prod).alongCurve_pullback γ U
    (hasMFDerivAt_curveVelocity hγ_diff) hU
  rw [hX_ac, hU_ac, hvel] at huniq
  exact huniq

omit [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)] in
private lemma inner_leviCivita_fiber₂Section_eq_of_eq
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {p : M_prod} {Z₁ Z₂ : Π q : M_prod, TangentSpace I_prod q}
    (hZ₁ : MDiffAt (T% Z₁) p) (hZ₂ : MDiffAt (T% Z₂) p)
    (hZ₁_mem : ∀ q, Z₁ q ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) q)
    (hZ₂_mem : ∀ q, Z₂ q ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) q)
    (hZ_eq : Z₁ p = Z₂ p) (Y : TangentSpace I_prod p)
    {U : TangentSpace I_prod p}
    (hU : U ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) :
    let _ := instRP
    inner ℝ (leviCivitaConnection I_prod M_prod Z₁ p Y) U =
      inner ℝ (leviCivitaConnection I_prod M_prod Z₂ p Y) U := by
  intro _
  let U₀ := FiberBundle.extend E₀ (tripleTangentEquiv p U).1
  let U_ext : Π q : M_prod, TangentSpace I_prod q := liftBase U₀
  have hU_diff : MDiffAt (T% U_ext) p :=
    mdiffAt_liftBase (FiberBundle.mdifferentiableAt_extend I₀ E₀ _)
  have hUp : U_ext p = U := liftBase_tripleTangentEquiv_eq hU
  have hd1 := inner_leviCivita_add_of_inner_eq_zero hZ₁ hU_diff
    (fun q ↦ by
      intro _
      rw [real_inner_comm]
      exact hbw.inner_eq_zero_of_base_fiber₂ (liftBase_mem_baseDistribution U₀ q) (hZ₁_mem q)) Y
  have hd2 := inner_leviCivita_add_of_inner_eq_zero hZ₂ hU_diff
    (fun q ↦ by
      intro _
      rw [real_inner_comm]
      exact hbw.inner_eq_zero_of_base_fiber₂ (liftBase_mem_baseDistribution U₀ q) (hZ₂_mem q)) Y
  rw [hUp, hZ_eq] at hd1
  rw [hUp] at hd2
  linarith

private lemma secondFundamentalForm_J_perp_aux
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂)
    (p : M_prod) (W V X : TangentSpace I_prod p)
    (hV : V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p)
    (hX : X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) :
    let _ := instRP
    inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p W V)
      (J (φ p) (mfderiv I_prod I_N φ p X)) =
      -mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) p.1
          (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p V)).1 *
        inner ℝ X W := by
  intro _
  have : IsContMDiffRiemannianBundle I_prod 1 (E₀ × (E₁ × E₂))
      (fun p : M_prod ↦ TangentSpace I_prod p) :=
    let _ := instCRP; IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hV' : V ∈ gJ.distT p := hdistT ▸ hV
  let X₁ := FiberBundle.extend E₁ (tripleTangentEquiv p X).2.1
  let X_ext : Π q : M_prod, TangentSpace I_prod q := liftFiber₁ X₁
  have hX_diff : MDiffAt (T% X_ext) p :=
    mdiffAt_liftFiber₁ (FiberBundle.mdifferentiableAt_extend I₁ E₁ _)
  have hXp : X_ext p = X := liftFiber₁_tripleTangentEquiv_eq hX
  obtain ⟨γ, rfl, hγ_def, _, _⟩ := exists_maximalGeodesic_curve p W
  have hJ_eq : (fun r ↦ J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (X_ext (γ r)))) =
      fun r ↦ slantNormOp I_prod I_N hφ J (γ r) (X_ext (γ r)) :=
    funext fun r ↦ (gJ.slantNormOp_eq_J_mfderiv_of_mem_distPerp
      (hdistPerp ▸ liftFiber₁_mem_fiber₁Distribution X₁ (γ r))).symm
  have hJ_TV : J (φ (γ 0))
      (mfderiv I_prod I_N φ (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) V)) =
      -mfderiv I_prod I_N φ (γ 0) V := by
    rw [gJ.mfderiv_slantTanOp_of_mem_distT hV', J.apply_apply]
  have h0 := inner_leviCivitaConnection_eq_inner_alongCurve_J hφ hK hX_diff W
    (slantTanOp I_prod I_N hφ J (γ 0) V) hγ_def.symm
  change inner ℝ (leviCivitaConnection I_prod M_prod X_ext (γ 0) W)
      (slantTanOp I_prod I_N hφ J (γ 0) V) =
    inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (X_ext (γ r)))) 0)
      (J (φ (γ 0)) (mfderiv I_prod I_N φ (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) V))) at h0
  rw [hJ_eq, hJ_TV, inner_neg_right,
    inner_alongCurve_slantNormOp_tangent hφ J hX_diff W _ hγ_def.symm,
    gJ.slantNormOp_eq_J_mfderiv_of_mem_distPerp
      (hdistPerp ▸ liftFiber₁_mem_fiber₁Distribution X₁ (γ 0)),
    hXp, shapeOperator_inner] at h0
  have hTV : slantTanOp I_prod I_N hφ J (γ 0) V ∈
      baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (γ 0) :=
    hdistT ▸ gJ.slantTanOp_mem_distT hV'
  let TV₀ := FiberBundle.extend E₀
    (tripleTangentEquiv (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) V)).1
  let TV_ext : Π q : M_prod, TangentSpace I_prod q := liftBase TV₀
  have hTV_diff : MDiffAt (T% TV_ext) (γ 0) :=
    mdiffAt_liftBase (FiberBundle.mdifferentiableAt_extend I₀ E₀ _)
  have hTVp : TV_ext (γ 0) = slantTanOp I_prod I_N hφ J (γ 0) V :=
    liftBase_tripleTangentEquiv_eq hTV
  have huniq := inner_leviCivita_add_of_inner_eq_zero hX_diff hTV_diff
    (fun q ↦ by
      intro _
      rw [real_inner_comm]
      exact inner_liftBase_liftFiber₁ hbw q TV₀ X₁) W
  rw [hXp, hTVp] at huniq
  let W₀ := FiberBundle.extend E₀ (tripleTangentEquiv (γ 0) W).1
  let W₁ := FiberBundle.extend E₁ (tripleTangentEquiv (γ 0) W).2.1
  let W₂ := FiberBundle.extend E₂ (tripleTangentEquiv (γ 0) W).2.2
  have hW_split : W = liftBase W₀ (γ 0) + (liftFiber₁ W₁ (γ 0) + liftFiber₂ W₂ (γ 0)) :=
    eq_liftBase_add_liftFiber₁_add_liftFiber₂ (γ 0) W
  have hlev_W0 : inner ℝ X (leviCivitaConnection I_prod M_prod TV_ext (γ 0) (liftBase W₀ (γ 0))) =
      0 := by
    change inner ℝ X
      (leviCivitaConnection I_prod M_prod (liftBase TV₀) (γ 0) (liftBase W₀ (γ 0))) = 0
    rw [hbw.leviCivitaConnection_liftBase_liftBase (hf₁ (γ 0).1) (hf₂ (γ 0).1)
      (FiberBundle.mdifferentiableAt_extend I₀ E₀ _), real_inner_comm]
    exact hbw.inner_eq_zero_of_base_fiber₁ (liftBase_mem_baseDistribution _ _) hX
  have hlev_W1 :
      inner ℝ X (leviCivitaConnection I_prod M_prod TV_ext (γ 0) (liftFiber₁ W₁ (γ 0))) =
      mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) (γ 0).1
          (tripleTangentEquiv (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) V)).1 *
        inner ℝ X W := by
    have h := hbw.leviCivitaConnection_liftFiber₁_liftBase (p := γ 0) (hf₁ (γ 0).1)
      (hf₁_pos (γ 0).1) (hf₂ (γ 0).1) (V := TV₀) (FiberBundle.mdifferentiableAt_extend I₀ E₀ _) W₁
    change inner ℝ X
      (leviCivitaConnection I_prod M_prod (liftBase TV₀) (γ 0) (liftFiber₁ W₁ (γ 0))) = _
    rw [h, inner_smul_right]
    have hTV₀ : TV₀ (γ 0).1 =
        (tripleTangentEquiv (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) V)).1 :=
      FiberBundle.extend_apply_self E₀ _
    have hXW1 : inner ℝ X (liftFiber₁ W₁ (γ 0)) = inner ℝ X W := by
      rw [hbw.inner_eq, hbw.inner_eq, hX.1, hX.2, tripleTangentEquiv_liftFiber₁]
      simp [W₁, FiberBundle.extend_apply_self]
    rw [hTV₀, hXW1]
  have hlev_W2 :
      inner ℝ X (leviCivitaConnection I_prod M_prod TV_ext (γ 0) (liftFiber₂ W₂ (γ 0))) =
      0 := by
    have h0₁ : MDiffAt (T% (0 : Π x₁ : M₁, TangentSpace I₁ x₁)) (γ 0).2.1 :=
      (contMDiff_zeroSection ℝ (TangentSpace I₁)).mdifferentiableAt one_ne_zero
    have h0₂ : MDiffAt (T% (0 : Π x₂ : M₂, TangentSpace I₂ x₂)) (γ 0).2.2 :=
      (contMDiff_zeroSection ℝ (TangentSpace I₂)).mdifferentiableAt one_ne_zero
    rw [hbw.inner_eq]
    have htri := hbw.tripleTangentEquiv_leviCivitaConnection_biwarpedProdVectorField
      (hf₁ (γ 0).1) (hf₂ (γ 0).1)
      (FiberBundle.mdifferentiableAt_extend I₀ E₀
        (tripleTangentEquiv (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) V)).1)
      h0₁ h0₂ (liftFiber₂ W₂ (γ 0))
    change inner ℝ (tripleTangentEquiv (γ 0) X).1
        (tripleTangentEquiv (γ 0)
          (leviCivitaConnection I_prod M_prod (liftBase TV₀) (γ 0) (liftFiber₂ W₂ (γ 0)))).1 +
      f₁ (γ 0).1 ^ 2 * inner ℝ (tripleTangentEquiv (γ 0) X).2.1
        (tripleTangentEquiv (γ 0)
          (leviCivitaConnection I_prod M_prod (liftBase TV₀) (γ 0) (liftFiber₂ W₂ (γ 0)))).2.1 +
      f₂ (γ 0).1 ^ 2 * inner ℝ (tripleTangentEquiv (γ 0) X).2.2
        (tripleTangentEquiv (γ 0)
          (leviCivitaConnection I_prod M_prod (liftBase TV₀) (γ 0) (liftFiber₂ W₂ (γ 0)))).2.2 = 0
    rw [liftBase_def]
    rw [htri, hX.1, hX.2, tripleTangentEquiv_liftFiber₂]
    simp
  have hlev_W : inner ℝ X (leviCivitaConnection I_prod M_prod TV_ext (γ 0) W) =
      mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) (γ 0).1
          (tripleTangentEquiv (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) V)).1 *
        inner ℝ X W := by
    conv_lhs => rw [hW_split]
    rw [map_add (leviCivitaConnection I_prod M_prod TV_ext (γ 0)),
      map_add (leviCivitaConnection I_prod M_prod TV_ext (γ 0)),
      inner_add_right, inner_add_right, hlev_W0, hlev_W1, hlev_W2, zero_add, add_zero]
  linarith

/-- **Lemma 5.3** (Eqs. (5.19)–(5.21)):
On a biwarped product generalized `J`-induced submanifold `M_T ×_f M_⊥ ×_σ M_θ` of order 1 of a
Kähler manifold `(M̄, J, g)`, the second fundamental form `h` satisfies:
- `g(h(U, V), JX) = 0`,
- `g(h(V, X), JY) = -JV(ln f) g(X, Y)`, and
- `g(h(V, Z), JX) = 0`
for all `U, V ∈ 𝒟^T`, `X, Y ∈ 𝒟^⊥`, and `Z ∈ 𝒟^θ`. -/
theorem secondFundamentalForm_J_perp
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂) (p : M_prod) :
    let _ := instRP
    (∀ U V X : TangentSpace I_prod p,
      U ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p U V)
        (J (φ p) (mfderiv I_prod I_N φ p X)) = 0) ∧
    (∀ V X Y : TangentSpace I_prod p,
      V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      Y ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V X)
        (J (φ p) (mfderiv I_prod I_N φ p Y)) =
        -mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) p.1
            (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p V)).1 *
          inner ℝ X Y) ∧
    (∀ V X Z : TangentSpace I_prod p,
      V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V Z)
        (J (φ p) (mfderiv I_prod I_N φ p X)) = 0) := by
  intro _
  have hkey := secondFundamentalForm_J_perp_aux hbw hK gJ hdistT hdistPerp hf₁ hf₁_pos hf₂ p
  refine ⟨fun U V X hU hV hX ↦ ?_, fun V X Y hV hX hY ↦ ?_, fun V X Z hV hX hZ ↦ ?_⟩
  · rw [hkey U V X hV hX, ← liftBase_tripleTangentEquiv_eq hU,
      ← liftFiber₁_tripleTangentEquiv_eq hX, real_inner_comm,
      inner_liftBase_liftFiber₁ hbw, mul_zero]
  · rw [manifoldSecondFundamentalForm_symm (hφ.contMDiff.contMDiffAt (x := p)) V X,
      hkey X V Y hV hY, real_inner_comm X Y]
  · rw [manifoldSecondFundamentalForm_symm (hφ.contMDiff.contMDiffAt (x := p)) V Z,
      hkey Z V X hV hX, hbw.inner_eq_zero_of_fiber₁_fiber₂ hX hZ, mul_zero]

private lemma inner_leviCivita_liftFiber₂_liftBase
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀)
    (p : M_prod) (Y : TangentSpace I_prod p)
    {U : TangentSpace I_prod p} (hU : U ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p)
    {Z : TangentSpace I_prod p} (hZ : Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) :
    let _ := instRP
    inner ℝ (leviCivitaConnection I_prod M_prod
      (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁)
        (FiberBundle.extend E₂ (tripleTangentEquiv p Z).2.2)) p Y) U =
      -mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1 (tripleTangentEquiv p U).1 * inner ℝ Z Y := by
  intro _
  have : IsContMDiffRiemannianBundle I_prod 1 (E₀ × (E₁ × E₂))
      (fun p : M_prod ↦ TangentSpace I_prod p) :=
    let _ := instCRP; IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let Z₂ := FiberBundle.extend E₂ (tripleTangentEquiv p Z).2.2
  let Z_ext : Π q : M_prod, TangentSpace I_prod q := liftFiber₂ Z₂
  have hZ_diff : MDiffAt (T% Z_ext) p :=
    mdiffAt_liftFiber₂ (FiberBundle.mdifferentiableAt_extend I₂ E₂ _)
  have hZp : Z_ext p = Z := liftFiber₂_tripleTangentEquiv_eq hZ
  let U₀ := FiberBundle.extend E₀ (tripleTangentEquiv p U).1
  let U_ext : Π q : M_prod, TangentSpace I_prod q := liftBase U₀
  have hU_diff : MDiffAt (T% U_ext) p :=
    mdiffAt_liftBase (FiberBundle.mdifferentiableAt_extend I₀ E₀ _)
  have hUp : U_ext p = U := liftBase_tripleTangentEquiv_eq hU
  have huniq := inner_leviCivita_add_of_inner_eq_zero hZ_diff hU_diff
    (fun q ↦ inner_liftFiber₂_liftBase hbw q Z₂ U₀) Y
  rw [hZp, hUp] at huniq
  let Y₀ := FiberBundle.extend E₀ (tripleTangentEquiv p Y).1
  let Y₁ := FiberBundle.extend E₁ (tripleTangentEquiv p Y).2.1
  let Y₂ := FiberBundle.extend E₂ (tripleTangentEquiv p Y).2.2
  have hY_split : Y = liftBase Y₀ p + (liftFiber₁ Y₁ p + liftFiber₂ Y₂ p) :=
    eq_liftBase_add_liftFiber₁_add_liftFiber₂ p Y
  have hlev_Y0 : inner ℝ Z (leviCivitaConnection I_prod M_prod U_ext p (liftBase Y₀ p)) =
      0 := by
    change inner ℝ Z (leviCivitaConnection I_prod M_prod (liftBase U₀) p (liftBase Y₀ p)) = 0
    rw [hbw.leviCivitaConnection_liftBase_liftBase (hf₁ p.1) (hf₂ p.1)
      (FiberBundle.mdifferentiableAt_extend I₀ E₀ _), real_inner_comm]
    exact hbw.inner_eq_zero_of_base_fiber₂ (liftBase_mem_baseDistribution _ _) hZ
  have hlev_Y1 : inner ℝ Z (leviCivitaConnection I_prod M_prod U_ext p (liftFiber₁ Y₁ p)) =
      0 := by
    have h := hbw.leviCivitaConnection_liftFiber₁_liftBase (p := p) (hf₁ p.1)
      (hf₁_pos p.1) (hf₂ p.1)
      (FiberBundle.mdifferentiableAt_extend I₀ E₀ (tripleTangentEquiv p U).1) Y₁
    change inner ℝ Z (leviCivitaConnection I_prod M_prod (liftBase U₀) p (liftFiber₁ Y₁ p)) = _
    rw [h, inner_smul_right, real_inner_comm,
      hbw.inner_eq_zero_of_fiber₁_fiber₂ (liftFiber₁_mem_fiber₁Distribution _ _) hZ, mul_zero]
  have hlev_Y2 : inner ℝ Z (leviCivitaConnection I_prod M_prod U_ext p (liftFiber₂ Y₂ p)) =
      mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1 (tripleTangentEquiv p U).1 *
        inner ℝ Z Y := by
    have h := hbw.leviCivitaConnection_liftFiber₂_liftBase (p := p) (hf₁ p.1)
      (hf₂ p.1) (hf₂_pos p.1)
      (FiberBundle.mdifferentiableAt_extend I₀ E₀ (tripleTangentEquiv p U).1) Y₂
    change inner ℝ Z (leviCivitaConnection I_prod M_prod (liftBase U₀) p (liftFiber₂ Y₂ p)) = _
    rw [h, inner_smul_right]
    have hZY2 : inner ℝ Z (liftFiber₂ Y₂ p) = inner ℝ Z Y := by
      rw [hbw.inner_eq, hbw.inner_eq, hZ.1, hZ.2, tripleTangentEquiv_liftFiber₂]
      simp [Y₂, FiberBundle.extend_apply_self]
    rw [FiberBundle.extend_apply_self E₀ _, hZY2]
  have hlev_Y : inner ℝ Z (leviCivitaConnection I_prod M_prod U_ext p Y) =
      mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1 (tripleTangentEquiv p U).1 *
        inner ℝ Z Y := by
    conv_lhs => rw [hY_split]
    rw [map_add (leviCivitaConnection I_prod M_prod U_ext p),
      map_add (leviCivitaConnection I_prod M_prod U_ext p),
      inner_add_right, inner_add_right, hlev_Y0, hlev_Y1, hlev_Y2, zero_add, zero_add]
  change inner ℝ (leviCivitaConnection I_prod M_prod Z_ext p Y) U =
    -mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1 (tripleTangentEquiv p U).1 * inner ℝ Z Y
  linarith

/-- **Lemma 5.4** (Eqs. (5.22)–(5.24)):
On a biwarped product generalized `J`-induced submanifold `M_T ×_f M_⊥ ×_σ M_θ` of order 1 of a
Kähler manifold `(M̄, J, g)`, the second fundamental form `h` satisfies:
- `g(h(U, V), FZ) = 0`,
- `g(h(V, X), FZ) = 0`, and
- `g(h(V, Z), FW) = -JV(ln σ) g(Z, W) - V(ln σ) g(Z, TW)`
for all `U, V ∈ 𝒟^T`, `X ∈ 𝒟^⊥`, and `Z, W ∈ 𝒟^θ`. -/
theorem secondFundamentalForm_F_theta
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀)
    (p : M_prod) :
    let _ := instRP
    (∀ U V Z : TangentSpace I_prod p,
      U ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p U V)
        (slantNormOp I_prod I_N hφ J p Z) = 0) ∧
    (∀ V X Z : TangentSpace I_prod p,
      V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V X)
        (slantNormOp I_prod I_N hφ J p Z) = 0) ∧
    (∀ V Z W : TangentSpace I_prod p,
      V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      W ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V Z)
        (slantNormOp I_prod I_N hφ J p W) =
        -mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1
            (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p V)).1 *
          inner ℝ Z W -
        mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1 (tripleTangentEquiv p V).1 *
          inner ℝ Z (slantTanOp I_prod I_N hφ J p W)) := by
  intro _
  have hkey : ∀ (Y : TangentSpace I_prod p) (V W : TangentSpace I_prod p),
      V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      W ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p Y V)
        (slantNormOp I_prod I_N hφ J p W) =
        -mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1
            (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p V)).1 *
          inner ℝ W Y -
        mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1 (tripleTangentEquiv p V).1 *
          inner ℝ (slantTanOp I_prod I_N hφ J p W) Y := by
    intro Y V W hV hW
    have hV' : V ∈ gJ.distT p := hdistT ▸ hV
    have hW' : W ∈ gJ.distTheta p := hdistTheta ▸ hW
    let W₂ := FiberBundle.extend E₂ (tripleTangentEquiv p W).2.2
    let W_ext : Π q : M_prod, TangentSpace I_prod q := liftFiber₂ W₂
    have hW_diff : MDiffAt (T% W_ext) p :=
      mdiffAt_liftFiber₂ (FiberBundle.mdifferentiableAt_extend I₂ E₂ _)
    have hWp : W_ext p = W := liftFiber₂_tripleTangentEquiv_eq hW
    have hTW : slantTanOp I_prod I_N hφ J p W ∈
        fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
      hdistTheta ▸ gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian hW'
    let TW₂ := FiberBundle.extend E₂
      (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p W)).2.2
    let TW_ext : Π q : M_prod, TangentSpace I_prod q := liftFiber₂ TW₂
    have hTW_diff : MDiffAt (T% TW_ext) p :=
      mdiffAt_liftFiber₂ (FiberBundle.mdifferentiableAt_extend I₂ E₂ _)
    have hTWp : TW_ext p = slantTanOp I_prod I_N hφ J p W :=
      liftFiber₂_tripleTangentEquiv_eq hTW
    have hTV : slantTanOp I_prod I_N hφ J p V ∈
        baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
      hdistT ▸ gJ.slantTanOp_mem_distT hV'
    obtain ⟨γ, rfl, hγ_def, hγ_diff, _⟩ := exists_maximalGeodesic_curve p Y
    have h0 := inner_leviCivitaConnection_eq_inner_alongCurve_J hφ hK hW_diff Y
      (slantTanOp I_prod I_N hφ J (γ 0) V) hγ_def.symm
    change inner ℝ (leviCivitaConnection I_prod M_prod W_ext (γ 0) Y)
        (slantTanOp I_prod I_N hφ J (γ 0) V) =
      inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (W_ext (γ r)))) 0)
        (J (φ (γ 0)) (mfderiv I_prod I_N φ (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) V))) at h0
    have hJ_TV : J (φ (γ 0))
        (mfderiv I_prod I_N φ (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) V)) =
        -mfderiv I_prod I_N φ (γ 0) V := by
      rw [gJ.mfderiv_slantTanOp_of_mem_distT hV', J.apply_apply]
    have hJW_split : (fun r ↦ J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (W_ext (γ r)))) =
        fun r ↦ mfderiv I_prod I_N φ (γ r) (slantTanOp I_prod I_N hφ J (γ r) (W_ext (γ r))) +
          slantNormOp I_prod I_N hφ J (γ r) (W_ext (γ r)) :=
      funext fun r ↦ (mfderiv_slantTanOp_add_slantNormOp I_prod I_N hφ J (γ r) (W_ext (γ r))).symm
    have hTW_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (φ ∘ γ)
        (fun r ↦ mfderiv I_prod I_N φ (γ r) (slantTanOp I_prod I_N hφ J (γ r) (W_ext (γ r))))
        (φ (γ 0))) 0 :=
      differentiableAt_sectionCoord (φ ∘ γ) _
        ((mdifferentiableAt_totalSpace_mfderiv hφ
          (mdifferentiableAt_slantTanOp_apply hφ J hW_diff)).comp 0 hγ_diff)
        (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ (γ 0)))
    have hFW_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (φ ∘ γ)
        (fun r ↦ slantNormOp I_prod I_N hφ J (γ r) (W_ext (γ r))) (φ (γ 0))) 0 :=
      differentiableAt_sectionCoord (φ ∘ γ) _
        ((mdifferentiableAt_slantNormOp_apply hφ J hW_diff).comp 0 hγ_diff)
        (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ (γ 0)))
    rw [hJ_TV, hJW_split,
      (leviCivitaConnection I_N N).alongCurve_add (φ ∘ γ)
        (fun r ↦ mfderiv I_prod I_N φ (γ r) (slantTanOp I_prod I_N hφ J (γ r) (W_ext (γ r))))
        (fun r ↦ slantNormOp I_prod I_N hφ J (γ r) (W_ext (γ r)))
        hTW_coord hFW_coord,
      inner_neg_right, inner_add_left,
      inner_alongCurve_mfderiv_tangent hφ (mdifferentiableAt_slantTanOp_apply hφ J hW_diff)
        Y V hγ_def.symm,
      inner_alongCurve_slantNormOp_tangent hφ J hW_diff Y V hγ_def.symm,
      shapeOperator_inner, hWp] at h0
    have hsec_eq := inner_leviCivita_fiber₂Section_eq_of_eq hbw
      (mdifferentiableAt_slantTanOp_apply hφ J hW_diff) hTW_diff
      (fun q ↦ hdistTheta ▸ gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian
        (hdistTheta ▸ liftFiber₂_mem_fiber₂Distribution W₂ q))
      (fun q ↦ liftFiber₂_mem_fiber₂Distribution TW₂ q)
      (by rw [hWp, hTWp]) Y hV
    have hterm1 :=
      inner_leviCivita_liftFiber₂_liftBase hbw hf₁ hf₁_pos hf₂ hf₂_pos (γ 0) Y hTV hW
    have hterm2 :=
      inner_leviCivita_liftFiber₂_liftBase hbw hf₁ hf₁_pos hf₂ hf₂_pos (γ 0) Y hV hTW
    change inner ℝ (leviCivitaConnection I_prod M_prod W_ext (γ 0) Y)
        (slantTanOp I_prod I_N hφ J (γ 0) V) =
      -mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) (γ 0).1
          (tripleTangentEquiv (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) V)).1 *
        inner ℝ W Y at hterm1
    change inner ℝ (leviCivitaConnection I_prod M_prod TW_ext (γ 0) Y) V =
      -mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) (γ 0).1 (tripleTangentEquiv (γ 0) V).1 *
        inner ℝ (slantTanOp I_prod I_N hφ J (γ 0) W) Y at hterm2
    linarith
  refine ⟨fun U V Z hU hV hZ ↦ ?_, fun V X Z hV hX hZ ↦ ?_, fun V Z W hV hZ hW ↦ ?_⟩
  · have hTW : slantTanOp I_prod I_N hφ J p
        (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁)
          (FiberBundle.extend E₂ (tripleTangentEquiv p Z).2.2) p) ∈
        fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
      hdistTheta ▸ gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian
        (hdistTheta ▸ liftFiber₂_mem_fiber₂Distribution _ p)
    rw [hkey U V Z hV hZ, ← liftBase_tripleTangentEquiv_eq hU,
      ← liftFiber₂_tripleTangentEquiv_eq hZ, ← liftFiber₂_tripleTangentEquiv_eq hTW,
      inner_liftFiber₂_liftBase hbw, inner_liftFiber₂_liftBase hbw]
    ring
  · have hTW : slantTanOp I_prod I_N hφ J p
        (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁)
          (FiberBundle.extend E₂ (tripleTangentEquiv p Z).2.2) p) ∈
        fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
      hdistTheta ▸ gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian
        (hdistTheta ▸ liftFiber₂_mem_fiber₂Distribution _ p)
    rw [manifoldSecondFundamentalForm_symm (hφ.contMDiff.contMDiffAt (x := p)) V X,
      hkey X V Z hV hZ, ← liftFiber₁_tripleTangentEquiv_eq hX,
      ← liftFiber₂_tripleTangentEquiv_eq hZ, ← liftFiber₂_tripleTangentEquiv_eq hTW,
      inner_liftFiber₂_liftFiber₁ hbw, inner_liftFiber₂_liftFiber₁ hbw]
    ring
  · rw [manifoldSecondFundamentalForm_symm (hφ.contMDiff.contMDiffAt (x := p)) V Z,
      hkey Z V W hV hW, real_inner_comm W Z, real_inner_comm (slantTanOp I_prod I_N hφ J p W) Z]

/-- **Corollary 5.6** (`lines 807–810`):
Let `M = M_T ×_f M_⊥ ×_σ M_θ` be a biwarped product generalized `J`-induced submanifold of order 1
of a Kähler manifold `(M̄, J, g)` such that the invariant normal subbundle `𝒟̄^T = {0}`. Then `M`
is `𝒟^T`-geodesic (`h(U, V) = 0` for all `U, V ∈ 𝒟^T`). -/
theorem isDistGeodesic_distT_of_normalInvSubbundle_eq_bot
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀)
    (hInv : ∀ p : M_prod, gJ.normalInvSubbundle p = ⊥) :
    let _ := instRP
    IsDistGeodesic I_prod I_N φ (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)) := by
  intro _
  change ∀ p U V, U ∈ baseDistribution p → V ∈ baseDistribution p →
    manifoldSecondFundamentalForm I_prod I_N φ p U V = 0
  intro p U V hU hV
  have hmem : manifoldSecondFundamentalForm I_prod I_N φ p U V ∈
      normalSpace I_prod I_N φ p :=
    manifoldSecondFundamentalForm_mem_orthogonal φ p U V
  rw [gJ.normalSpace_eq_sup p, hInv p, sup_bot_eq, hdistPerp, hdistTheta, Submodule.mem_sup] at hmem
  obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ := hmem
  rw [Submodule.mem_map] at hw₁ hw₂
  obtain ⟨X, hX, rfl⟩ := hw₁
  obtain ⟨Z, hZ, rfl⟩ := hw₂
  have he12 := (secondFundamentalForm_J_perp hbw hK gJ hdistT hdistPerp hf₁ hf₁_pos hf₂ p).1
    U V X hU hV hX
  have he15 :=
    (secondFundamentalForm_F_theta hbw hK gJ hdistT hdistTheta hf₁ hf₁_pos hf₂ hf₂_pos p).1
      U V Z hU hV hZ
  have hnorm0 : inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p U V)
      (manifoldSecondFundamentalForm I_prod I_N φ p U V) = 0 := by
    nth_rw 2 [← hw]
    rw [inner_add_right]
    change inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p U V)
        (J (φ p) (mfderiv I_prod I_N φ p X)) +
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p U V)
        (slantNormOp I_prod I_N hφ J p Z) = 0
    rw [he12, he15, add_zero]
  exact inner_self_eq_zero.mp hnorm0

omit [FiniteDimensional ℝ E₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀] in
private lemma mvfderiv_log_apply {f : M₀ → ℝ} {x₀ : M₀} (hf : MDiffAt f x₀) (hpos : 0 < f x₀)
    (v₀ : TangentSpace I₀ x₀) :
    mvfderiv I₀ (fun y ↦ Real.log (f y)) x₀ v₀ = mvfderiv I₀ f x₀ v₀ * (f x₀)⁻¹ := by
  have h1 := ((Real.hasDerivAt_log hpos.ne').hasFDerivAt.hasMFDerivAt).comp x₀ hf.hasMFDerivAt
  exact congrArg (fun L ↦ L v₀) h1.mfderiv

/-- **Theorem 5.7** (`lines 812–815`):
Let `M = M_T ×_f M_⊥ ×_σ M_θ` be a biwarped product proper generalized `J`-induced submanifold of
order 1 of a Kähler manifold `(M̄, J, g)` with `𝒟̄^T = {0}` and nontrivial pointwise slant fiber
`M_θ` (`hTheta_ne`, tacitly required at `main.tex` line 857 because `main.tex` lines 295–296 omit
`𝒟^θ ≠ {0}` in defining `proper`). Then `M` is locally trivial (`df = 0` and `dσ = 0` everywhere on
`M_T`) if and only if `M` is both `(𝒟^T, 𝒟^⊥)`-mixed geodesic and `(𝒟^T, 𝒟^θ)`-mixed geodesic. -/
theorem isTrivialBiwarpedProduct_iff_mixedGeodesic
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hprop : gJ.IsProper)
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀)
    (hInv : ∀ p : M_prod, gJ.normalInvSubbundle p = ⊥)
    (hTheta_ne : ∃ x₂ : M₂, Nontrivial (TangentSpace I₂ x₂)) :
    IsTrivialBiwarpedProduct (I₀ := I₀) f₁ f₂ ↔
      (let _ := instRP
      IsMixedGeodesic I_prod I_N φ
        (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
        (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)) ∧
      IsMixedGeodesic I_prod I_N φ
        (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
        (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))) := by
  change IsTrivialBiwarpedProduct (I₀ := I₀) f₁ f₂ ↔
    (let _ := instRP
    (∀ p V X, V ∈ baseDistribution p → X ∈ fiber₁Distribution p →
      manifoldSecondFundamentalForm I_prod I_N φ p V X = 0) ∧
    (∀ p V Z, V ∈ baseDistribution p → Z ∈ fiber₂Distribution p →
      manifoldSecondFundamentalForm I_prod I_N φ p V Z = 0))
  refine ⟨fun htriv ↦ ?_, fun hmix x₀ ↦ ?_⟩
  · intro _
    refine ⟨fun p V X hV hX ↦ ?_, fun p V Z hV hZ ↦ ?_⟩
    · have hmem : manifoldSecondFundamentalForm I_prod I_N φ p V X ∈
          normalSpace I_prod I_N φ p :=
        manifoldSecondFundamentalForm_mem_orthogonal φ p V X
      rw [gJ.normalSpace_eq_sup p, hInv p, sup_bot_eq, hdistPerp, hdistTheta, Submodule.mem_sup]
        at hmem
      obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ := hmem
      rw [Submodule.mem_map] at hw₁ hw₂
      obtain ⟨Y, hY, rfl⟩ := hw₁
      obtain ⟨Z, hZ, rfl⟩ := hw₂
      have he13 := (secondFundamentalForm_J_perp hbw hK gJ hdistT hdistPerp hf₁ hf₁_pos hf₂ p).2.1
        V X Y hV hX hY
      have he16 :=
        (secondFundamentalForm_F_theta hbw hK gJ hdistT hdistTheta hf₁ hf₁_pos hf₂ hf₂_pos p).2.1
          V X Z hV hX hZ
      have hdf : mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) p.1
          (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p V)).1 = 0 := by
        rw [mvfderiv_log_apply (hf₁ p.1) (hf₁_pos p.1), (htriv p.1 _).1, zero_mul]
      rw [hdf, neg_zero, zero_mul] at he13
      have hnorm0 : inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V X)
          (manifoldSecondFundamentalForm I_prod I_N φ p V X) = 0 := by
        rw [← hw, inner_add_right, hw]
        exact Eq.trans (congrArg₂ (· + ·) he13 he16) (add_zero 0)
      exact inner_self_eq_zero.mp hnorm0
    · have hmem : manifoldSecondFundamentalForm I_prod I_N φ p V Z ∈
          normalSpace I_prod I_N φ p :=
        manifoldSecondFundamentalForm_mem_orthogonal φ p V Z
      rw [gJ.normalSpace_eq_sup p, hInv p, sup_bot_eq, hdistPerp, hdistTheta, Submodule.mem_sup]
        at hmem
      obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ := hmem
      rw [Submodule.mem_map] at hw₁ hw₂
      obtain ⟨X, hX, rfl⟩ := hw₁
      obtain ⟨W, hW, rfl⟩ := hw₂
      have he14 := (secondFundamentalForm_J_perp hbw hK gJ hdistT hdistPerp hf₁ hf₁_pos hf₂ p).2.2
        V X Z hV hX hZ
      have he17 :=
        (secondFundamentalForm_F_theta hbw hK gJ hdistT hdistTheta hf₁ hf₁_pos hf₂ hf₂_pos p).2.2
          V Z W hV hZ hW
      have hdσ₁ : mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1
          (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p V)).1 = 0 := by
        rw [mvfderiv_log_apply (hf₂ p.1) (hf₂_pos p.1), (htriv p.1 _).2, zero_mul]
      have hdσ₂ : mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1 (tripleTangentEquiv p V).1 = 0 := by
        rw [mvfderiv_log_apply (hf₂ p.1) (hf₂_pos p.1), (htriv p.1 _).2, zero_mul]
      rw [hdσ₁, hdσ₂, neg_zero, zero_mul, zero_mul, sub_zero] at he17
      have hnorm0 : inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V Z)
          (manifoldSecondFundamentalForm I_prod I_N φ p V Z) = 0 := by
        rw [← hw, inner_add_right, hw]
        exact Eq.trans (congrArg₂ (· + ·) he14 he17) (add_zero 0)
      exact inner_self_eq_zero.mp hnorm0
  · let _ := instRP
    obtain ⟨hm1, hm2⟩ := hmix
    have hPerp_ne : ∃ x₁ : M₁, Nontrivial (TangentSpace I₁ x₁) := by
      obtain ⟨q, hq⟩ := hprop.2.1
      rw [hdistPerp] at hq
      obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq
      refine ⟨q.2.1, ⟨⟨(tripleTangentEquiv q v).2.1, 0, fun heq ↦ hv0 ?_⟩⟩⟩
      exact (tripleTangentEquiv q).injective
        ((Prod.ext hv_mem.1 (Prod.ext heq hv_mem.2)).trans (tripleTangentEquiv q).map_zero.symm)
    obtain ⟨x₁, _⟩ := hPerp_ne
    obtain ⟨x₂, _⟩ := hTheta_ne
    let p : M_prod := (x₀, (x₁, x₂))
    obtain ⟨X₁, hX₁⟩ := exists_ne (0 : TangentSpace I₁ x₁)
    obtain ⟨Z₂, hZ₂⟩ := exists_ne (0 : TangentSpace I₂ x₂)
    let X : TangentSpace I_prod p := liftFiber₁ (FiberBundle.extend E₁ X₁) p
    have hX : X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
      liftFiber₁_mem_fiber₁Distribution _ p
    have hX_eq : tripleTangentEquiv p X = (0, (X₁, 0)) := by
      rw [tripleTangentEquiv_liftFiber₁]
      exact Prod.ext rfl (Prod.ext (FiberBundle.extend_apply_self E₁ X₁) rfl)
    have hXX : 0 < inner ℝ X X := by
      rw [hbw.inner_eq, hX_eq]
      simp only [inner_zero_left, mul_zero, zero_add, add_zero, real_inner_self_eq_norm_sq]
      exact mul_pos (sq_pos_of_pos (hf₁_pos x₀)) (sq_pos_of_pos (norm_pos_iff.mpr hX₁))
    let Z : TangentSpace I_prod p := liftFiber₂ (FiberBundle.extend E₂ Z₂) p
    have hZ : Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
      liftFiber₂_mem_fiber₂Distribution _ p
    have hZ' : Z ∈ gJ.distTheta p := hdistTheta ▸ hZ
    have hZ_eq : tripleTangentEquiv p Z = (0, (0, Z₂)) := by
      rw [tripleTangentEquiv_liftFiber₂]
      exact Prod.ext rfl (Prod.ext rfl (FiberBundle.extend_apply_self E₂ Z₂))
    have hZZ : 0 < inner ℝ Z Z := by
      rw [hbw.inner_eq, hZ_eq]
      simp only [inner_zero_left, mul_zero, zero_add, real_inner_self_eq_norm_sq]
      exact mul_pos (sq_pos_of_pos (hf₂_pos x₀)) (sq_pos_of_pos (norm_pos_iff.mpr hZ₂))
    have hJV_f1 : ∀ V : TangentSpace I_prod p,
        V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
        mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) x₀
          (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p V)).1 = 0 := by
      intro V hV
      have he13 := (secondFundamentalForm_J_perp hbw hK gJ hdistT hdistPerp hf₁ hf₁_pos hf₂ p).2.1
        V X X hV hX hX
      rw [hm1 p V X hV hX, inner_zero_left] at he13
      have h0 : mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) x₀
          (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p V)).1 * inner ℝ X X = 0 := by
        linarith
      exact (mul_eq_zero.mp h0).resolve_right hXX.ne'
    have hJV_f2 : ∀ V : TangentSpace I_prod p,
        V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
        mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) x₀
          (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p V)).1 = 0 := by
      intro V hV
      have he18 : ∀ (U W : TangentSpace I_prod p),
          U ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          W ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) x₀
              (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p U)).1 * inner ℝ Z W +
            mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) x₀ (tripleTangentEquiv p U).1 *
              inner ℝ Z (slantTanOp I_prod I_N hφ J p W) = 0 := by
        intro U W hU hW
        have h :=
          (secondFundamentalForm_F_theta hbw hK gJ hdistT hdistTheta hf₁ hf₁_pos hf₂ hf₂_pos p).2.2
            U Z W hU hZ hW
        rw [hm2 p U Z hU hZ, inner_zero_left] at h
        linarith
      have hTV : slantTanOp I_prod I_N hφ J p V ∈
          baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
        hdistT ▸ gJ.slantTanOp_mem_distT (hdistT ▸ hV)
      have he18_J := he18 (slantTanOp I_prod I_N hφ J p V) (slantTanOp I_prod I_N hφ J p Z)
        hTV (hdistTheta ▸ gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian hZ')
      have hTTV := gJ.slantTanOp_slantTanOp_of_mem_distT (hdistT ▸ hV)
      have hTTZ : slantTanOp I_prod I_N hφ J p (slantTanOp I_prod I_N hφ J p Z) =
          -(Real.cos (gJ.slantAngle p) ^ 2) • Z :=
        (isPointwiseSlantDist_iff I_prod I_N hφ J _ _).mp gJ.distTheta_pointwiseSlant p Z hZ'
      rw [hTTV, hTTZ, map_neg, Prod.fst_neg, map_neg, inner_smul_right] at he18_J
      have he18_Z := he18 V Z hV hZ
      have he20 : Real.sin (gJ.slantAngle p) ^ 2 *
          mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) x₀
            (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p V)).1 *
          inner ℝ Z Z = 0 := by
        have hsc := Real.sin_sq_add_cos_sq (gJ.slantAngle p)
        have hsin_eq : Real.sin (gJ.slantAngle p) ^ 2 = 1 - Real.cos (gJ.slantAngle p) ^ 2 := by
          linarith
        rw [hsin_eq]
        linear_combination he18_Z + he18_J
      have hsin2 : Real.sin (gJ.slantAngle p) ^ 2 ≠ 0 := pow_ne_zero 2 (hprop.sin_ne_zero p)
      exact ((mul_eq_zero.mp ((mul_eq_zero.mp he20).resolve_right hZZ.ne')).resolve_left hsin2)
    refine fun U₀ ↦ ⟨?_, ?_⟩
    · let U : TangentSpace I_prod p := liftBase (FiberBundle.extend E₀ U₀) p
      have hU : U ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
        liftBase_mem_baseDistribution _ p
      have hTU : slantTanOp I_prod I_N hφ J p U ∈
          baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
        hdistT ▸ gJ.slantTanOp_mem_distT (hdistT ▸ hU)
      have hTTU := gJ.slantTanOp_slantTanOp_of_mem_distT (hdistT ▸ hU)
      have h0 := hJV_f1 (slantTanOp I_prod I_N hφ J p U) hTU
      rw [hTTU, map_neg, Prod.fst_neg, map_neg, neg_eq_zero] at h0
      have hU_eq : (tripleTangentEquiv p U).1 = U₀ := by
        rw [tripleTangentEquiv_liftBase]
        exact FiberBundle.extend_apply_self E₀ U₀
      rw [hU_eq, mvfderiv_log_apply (hf₁ x₀) (hf₁_pos x₀), mul_eq_zero, inv_eq_zero] at h0
      exact h0.resolve_right (hf₁_pos x₀).ne'
    · let U : TangentSpace I_prod p := liftBase (FiberBundle.extend E₀ U₀) p
      have hU : U ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
        liftBase_mem_baseDistribution _ p
      have hTU : slantTanOp I_prod I_N hφ J p U ∈
          baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
        hdistT ▸ gJ.slantTanOp_mem_distT (hdistT ▸ hU)
      have hTTU := gJ.slantTanOp_slantTanOp_of_mem_distT (hdistT ▸ hU)
      have h0 := hJV_f2 (slantTanOp I_prod I_N hφ J p U) hTU
      rw [hTTU, map_neg, Prod.fst_neg, map_neg, neg_eq_zero] at h0
      have hU_eq : (tripleTangentEquiv p U).1 = U₀ := by
        rw [tripleTangentEquiv_liftBase]
        exact FiberBundle.extend_apply_self E₀ U₀
      rw [hU_eq, mvfderiv_log_apply (hf₂ x₀) (hf₂_pos x₀), mul_eq_zero, inv_eq_zero] at h0
      exact h0.resolve_right (hf₂_pos x₀).ne'

end SecondFundamentalFormLemmas

end Papers.arxiv_1611_08469

end
