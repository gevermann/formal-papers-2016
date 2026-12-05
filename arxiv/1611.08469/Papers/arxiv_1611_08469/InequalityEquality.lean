module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Mete Taştan, "Biwarped product
   submanifolds of a K\"{a}hler manifold", arXiv:1611.08469, https://arxiv.org/abs/1611.08469.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1611_08469.Inequality
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

/-!
# Equality Characterization in Theorem 6.2 (`arXiv:1611.08469v1`, Section 6)

Equality characterization of the Chen-type inequality Eq. (6.1) in Theorem 6.2 (
`main.tex` lines 892–898 and 950–989) of Taştan (`arXiv:1611.08469v1`):

- `manifoldSecondFundamentalForm_comp`: second fundamental form composition formula for `φ ∘ ι`;
- `sliceBase`, `sliceFiber₁`, `sliceFiber₂` and their induced slice metric
  `sliceFiberRiemannianBundle` (whose second fundamental form in `M` satisfies Eq. (6.7),
  showing the slices `M_⊥` and `M_θ` are totally umbilical in `M` with mean curvature vectors
  `-∇(ln f₁)` and `-∇(ln f₂)`);
- `biwarped_base_slice_totallyGeodesic_iff`, `biwarped_fiber1_slice_totallyUmbilical_iff`,
  `biwarped_fiber2_slice_totallyUmbilical_iff`: equivalences with Eq. (6.5);
- `biwarped_minimal_of_diag_vanishing`: trace invariance showing Eq. (6.5) implies minimality;
- `chen_biwarped_equality_iff`: exact equivalence of equality in Eq. (6.1) with conditions
  **a)–d)** together with the `𝒟̄^T`-normal mixed vanishing conditions;
- `chen_biwarped_equality_iff_of_normalInvSubbundle_eq_bot`: the printed equivalence with
  **a)–d)** when `𝒟̄^T = {0}` (see `ErratumThm62.lean` and `README.md`, `## Formalization Notes`,
  when `𝒟̄^T ≠ {0}`).

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 6):

- Theorem 6.2 equality **a)–d)** (Eqs. (6.5)–(6.7)):
  `biwarped_base_slice_totallyGeodesic_iff`, `biwarped_fiber1_slice_totallyUmbilical_iff`,
  `biwarped_fiber2_slice_totallyUmbilical_iff`, `biwarped_minimal_of_diag_vanishing`,
  `chen_biwarped_equality_iff`, `chen_biwarped_equality_iff_of_normalInvSubbundle_eq_bot`.

## Formalization notes

In `main.tex` (`lines 892–898, 950–965`), Theorem 6.2 omits the
invariant normal subbundle `𝒟̄^T` orthogonality conditions `g(h(𝒟^T, 𝒟^⊥), 𝒟̄^T) = 0` and
`g(h(𝒟^T, 𝒟^θ), 𝒟̄^T) = 0` from **a)–d)**; when `𝒟̄^T = {0}`, **a)–d)** is exact
(`chen_biwarped_equality_iff_of_normalInvSubbundle_eq_bot`), whereas when `𝒟̄^T ≠ {0}`, **a)–d)**
can hold identically while strict inequality holds in Eq. (6.1) (see `ErratumThm62.lean` and
`README.md` (`## Formalization Notes`)).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped BigOperators Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

section CompositionFormula

/-- Second fundamental form composition formula for `C²` isometric immersions `ι : S → M` and
`φ : M → N`: `h^{φ ∘ ι}(u, v) = dφ(h^ι(u, v)) + h^φ(dι u, dι v)`. -/
theorem manifoldSecondFundamentalForm_comp
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    [RiemannianBundle (fun x : S ↦ TangentSpace I_S x)]
    [IsContMDiffRiemannianBundle I_S ∞ E_S (fun x : S ↦ TangentSpace I_S x)]
    [I_S.Boundaryless] [T2Space S]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)]
    [I_M.Boundaryless] [T2Space M]
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    [RiemannianBundle (fun z : N ↦ TangentSpace I_N z)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun z : N ↦ TangentSpace I_N z)]
    {ι : S → M} {φ : M → N}
    (hι : IsIsometricImmersion I_S I_M 2 ι) (hφ : IsIsometricImmersion I_M I_N 2 φ)
    (x : S) (u v : TangentSpace I_S x) :
    manifoldSecondFundamentalForm I_S I_N (φ ∘ ι) x u v =
      mfderiv I_M I_N φ (ι x) (manifoldSecondFundamentalForm I_S I_M ι x u v) +
        manifoldSecondFundamentalForm I_M I_N φ (ι x)
          (mfderiv I_S I_M ι x u) (mfderiv I_S I_M ι x v) := by
  let V : Π y : S, TangentSpace I_S y := FiberBundle.extend E_S v
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I_S E_S v
  have hV0 : V x = v := FiberBundle.extend_apply_self E_S v
  set γ := maximalGeodesic I_S S x u
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x u
  have hs_nhds : geodesicInterval I_S S x u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ0 : γ 0 = x := maximalGeodesic_zero x u
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_S γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hu_heq : HEq (curveVelocity I_S γ 0) u := by
    rw [← curveVelocityWithin_of_mem_nhds hs_nhds]
    exact hgeo.velocity_heq
  have hV_g0 : MDiffAt (T% V) (γ 0) := by convert hV using 1
  have hV_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E_S) γ (fun r ↦ V (γ r)) (γ 0)) 0 :=
    differentiableAt_sectionCoord γ _ (hV_g0.comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E_S (TangentSpace I_S) (γ 0))
  let W : ∀ r, TangentSpace I_M ((ι ∘ γ) r) := fun r ↦ mfderiv I_S I_M ι (γ r) (V (γ r))
  have hι_c2 : ContMDiffAt I_S I_M 2 ι (γ 0) := hι.contMDiff.contMDiffAt
  have hW_coord :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E_M) (ι ∘ γ) W ((ι ∘ γ) 0)) 0 :=
    hι_c2.differentiableAt_sectionCoord_mfderiv le_rfl hγ_diff hV_coord
  have hιγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M (ι ∘ γ) 0 :=
    (hι.mdifferentiableAt (by norm_num) (γ 0)).comp 0 hγ_diff
  have hgauss := alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm hφ hιγ_diff
    hW_coord
  have hW_amb : alongCurve (leviCivitaConnection I_M M) (ι ∘ γ) W 0 =
      ambientCovDerivAlong I_S I_M ι V (γ 0) (curveVelocity I_S γ 0) :=
    alongCurve_mfderiv_comp_eq_ambientCovDerivAlong hι_c2 hV_g0 hγ_diff
  have hι_gauss := ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm hι hV_g0
    (curveVelocity I_S γ 0)
  have hvel_ι : curveVelocity I_M (ι ∘ γ) 0 =
      mfderiv I_S I_M ι (γ 0) (curveVelocity I_S γ 0) := by
    rw [curveVelocity_apply, curveVelocity_apply]
    exact mfderiv_comp_apply 0 (hι.mdifferentiableAt (by norm_num) (γ 0)) hγ_diff (1 : ℝ)
  have hfun_eq : (fun r ↦ mfderiv I_S I_N (φ ∘ ι) (γ r) (V (γ r))) =
      fun r ↦ mfderiv I_M I_N φ ((ι ∘ γ) r) (W r) := funext fun r ↦
    mfderiv_comp_apply (γ r) (hφ.mdifferentiableAt (by norm_num) (ι (γ r)))
      (hι.mdifferentiableAt (by norm_num) (γ r)) (V (γ r))
  have hamb_raw : alongCurve (leviCivitaConnection I_N N) ((φ ∘ ι) ∘ γ)
        (fun r ↦ mfderiv I_S I_N (φ ∘ ι) (γ r) (V (γ r))) 0 =
      mfderiv I_M I_N φ (ι (γ 0))
          (mfderiv I_S I_M ι (γ 0) (leviCivitaConnection I_S S V (γ 0) (curveVelocity I_S γ 0))) +
        mfderiv I_M I_N φ (ι (γ 0))
          (manifoldSecondFundamentalForm I_S I_M ι (γ 0) (curveVelocity I_S γ 0) (V (γ 0))) +
        manifoldSecondFundamentalForm I_M I_N φ (ι (γ 0))
          (mfderiv I_S I_M ι (γ 0) (curveVelocity I_S γ 0)) (W 0) := by
    change alongCurve (leviCivitaConnection I_N N) (φ ∘ (ι ∘ γ)) _ 0 = _
    rw [hfun_eq, hgauss, hW_amb, hι_gauss, map_add, hvel_ι]
    rfl
  have hcast : ∀ (y : S) (hy : y = x) (u' : TangentSpace I_S y) (_ : HEq u' u)
      (a : TangentSpace I_N ((φ ∘ ι) x))
      (_ : a = alongCurve (leviCivitaConnection I_N N) ((φ ∘ ι) ∘ γ)
        (fun r ↦ mfderiv I_S I_N (φ ∘ ι) (γ r) (V (γ r))) 0),
      alongCurve (leviCivitaConnection I_N N) ((φ ∘ ι) ∘ γ)
          (fun r ↦ mfderiv I_S I_N (φ ∘ ι) (γ r) (V (γ r))) 0 =
        mfderiv I_M I_N φ (ι y)
            (mfderiv I_S I_M ι y (leviCivitaConnection I_S S V y u')) +
          mfderiv I_M I_N φ (ι y) (manifoldSecondFundamentalForm I_S I_M ι y u' (V y)) +
          manifoldSecondFundamentalForm I_M I_N φ (ι y)
            (mfderiv I_S I_M ι y u') (mfderiv I_S I_M ι y (V y)) →
      ambientCovDerivAlong I_S I_N (φ ∘ ι) V x u =
        mfderiv I_M I_N φ (ι x) (mfderiv I_S I_M ι x (leviCivitaConnection I_S S V x u)) +
          mfderiv I_M I_N φ (ι x) (manifoldSecondFundamentalForm I_S I_M ι x u v) +
          manifoldSecondFundamentalForm I_M I_N φ (ι x)
            (mfderiv I_S I_M ι x u) (mfderiv I_S I_M ι x v) := by
    rintro y rfl u' hu' a _ h
    rcases heq_iff_eq.mp hu' with rfl
    rw [← ambientCovDerivAlong_def, hV0] at h
    exact h
  have hamb := hcast (γ 0) hγ0 (curveVelocity I_S γ 0) hu_heq _ rfl hamb_raw
  let K := LinearMap.range (mfderiv I_S I_N (φ ∘ ι) x).toLinearMap
  have hcomp_apply (w : TangentSpace I_S x) :
      mfderiv I_M I_N φ (ι x) (mfderiv I_S I_M ι x w) = mfderiv I_S I_N (φ ∘ ι) x w :=
    (mfderiv_comp_apply x (hφ.mdifferentiableAt (by norm_num) (ι x))
      (hι.mdifferentiableAt (by norm_num) x) w).symm
  have h1_zero : Kᗮ.starProjection
      (mfderiv I_M I_N φ (ι x) (mfderiv I_S I_M ι x (leviCivitaConnection I_S S V x u))) = 0 := by
    rw [hcomp_apply]
    exact Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ _)
  have h2_mem : mfderiv I_M I_N φ (ι x) (manifoldSecondFundamentalForm I_S I_M ι x u v) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    change inner ℝ (mfderiv I_S I_N (φ ∘ ι) x w)
      (mfderiv I_M I_N φ (ι x) (manifoldSecondFundamentalForm I_S I_M ι x u v)) = 0
    rw [← hcomp_apply, hφ.inner_mfderiv, real_inner_comm,
      inner_manifoldSecondFundamentalForm_mfderiv_eq_zero]
  have h3_mem : manifoldSecondFundamentalForm I_M I_N φ (ι x)
      (mfderiv I_S I_M ι x u) (mfderiv I_S I_M ι x v) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    change inner ℝ (mfderiv I_S I_N (φ ∘ ι) x w)
      (manifoldSecondFundamentalForm I_M I_N φ (ι x)
        (mfderiv I_S I_M ι x u) (mfderiv I_S I_M ι x v)) = 0
    rw [← hcomp_apply, real_inner_comm, inner_manifoldSecondFundamentalForm_mfderiv_eq_zero]
  rw [manifoldSecondFundamentalForm_def]
  change Kᗮ.starProjection (ambientCovDerivAlong I_S I_N (φ ∘ ι) V x u) = _
  rw [hamb, map_add, map_add, h1_zero, zero_add,
    Submodule.starProjection_eq_self_iff.mpr h2_mem,
    Submodule.starProjection_eq_self_iff.mpr h3_mem]

end CompositionFormula

section SlicesAndEquality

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

local notation "I_prod" => I₀.prod (I₁.prod I₂)
local notation "M_prod" => M₀ × (M₁ × M₂)

/-- Canonical base slice `x₀ ↦ (x₀, (x₁, x₂))` into `M₀ × (M₁ × M₂)`. -/
@[expose] def sliceBase (x₁ : M₁) (x₂ : M₂) (x₀ : M₀) : M₀ × (M₁ × M₂) := (x₀, (x₁, x₂))

/-- Canonical first-fiber slice `x₁ ↦ (x₀, (x₁, x₂))` into `M₀ × (M₁ × M₂)`. -/
@[expose] def sliceFiber₁ (x₀ : M₀) (x₂ : M₂) (x₁ : M₁) : M₀ × (M₁ × M₂) := (x₀, (x₁, x₂))

/-- Canonical second-fiber slice `x₂ ↦ (x₀, (x₁, x₂))` into `M₀ × (M₁ × M₂)`. -/
@[expose] def sliceFiber₂ (x₀ : M₀) (x₁ : M₁) (x₂ : M₂) : M₀ × (M₁ × M₂) := (x₀, (x₁, x₂))

private def sliceFiberMetric
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (instR : RiemannianBundle (fun x : M' ↦ TangentSpace I' x))
    (instCR : let _ := instR; IsContMDiffRiemannianBundle I' ∞ E'
      (fun x : M' ↦ TangentSpace I' x))
    (c : ℝ) (hc : 0 < c) :
    Bundle.ContMDiffRiemannianMetric I' ∞ E' (fun x : M' ↦ TangentSpace I' x) :=
  let _ := instR
  let _ := instCR
  let g : Bundle.ContMDiffRiemannianMetric I' ∞ E' (fun x : M' ↦ TangentSpace I' x) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  g.rescale (fun _ ↦ c ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hc)

/-- Rescaled Riemannian bundle on `M'` induced by a fiber slice embedding with conformal factor
`c²` (`c = f_i(x₀)`). -/
@[instance_reducible] def sliceFiberRiemannianBundle
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (instR : RiemannianBundle (fun x : M' ↦ TangentSpace I' x))
    (instCR : let _ := instR; IsContMDiffRiemannianBundle I' ∞ E'
      (fun x : M' ↦ TangentSpace I' x))
    (c : ℝ) (hc : 0 < c) : RiemannianBundle (fun x : M' ↦ TangentSpace I' x) :=
  ⟨(sliceFiberMetric I' instR instCR c hc).toRiemannianMetric⟩

theorem sliceFiberRiemannianBundle_isContMDiff
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (instR : RiemannianBundle (fun x : M' ↦ TangentSpace I' x))
    (instCR : let _ := instR; IsContMDiffRiemannianBundle I' ∞ E'
      (fun x : M' ↦ TangentSpace I' x))
    (c : ℝ) (hc : 0 < c) :
    let _ := sliceFiberRiemannianBundle I' instR instCR c hc
    IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x) := by
  let g_res := sliceFiberMetric I' instR instCR c hc
  let _ := sliceFiberRiemannianBundle I' instR instCR c hc
  exact ⟨g_res.inner, g_res.contMDiff, fun _ _ _ ↦ rfl⟩

private lemma sliceFiberRiemannianBundle_inner
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (instR : RiemannianBundle (fun x : M' ↦ TangentSpace I' x))
    (instCR : let _ := instR; IsContMDiffRiemannianBundle I' ∞ E'
      (fun x : M' ↦ TangentSpace I' x))
    (c : ℝ) (hc : 0 < c) (x : M') (v w : TangentSpace I' x) :
    (let _ := sliceFiberRiemannianBundle I' instR instCR c hc; inner ℝ v w) =
      c ^ 2 * (let _ := instR; inner ℝ v w) := by
  change (sliceFiberMetric I' instR instCR c hc).inner x v w =
    c ^ 2 * (let _ := instR; inner ℝ v w)
  dsimp only [sliceFiberMetric]
  rw [Bundle.ContMDiffRiemannianMetric.rescale_inner]
  let _ := instR; let _ := instCR
  rw [Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl

private lemma sliceBase_contMDiff (x₁ : M₁) (x₂ : M₂) :
    ContMDiff I₀ I_prod ∞ (sliceBase (M₀ := M₀) x₁ x₂) :=
  contMDiff_id.prodMk (contMDiff_const.prodMk contMDiff_const)

private lemma sliceFiber₁_contMDiff (x₀ : M₀) (x₂ : M₂) :
    ContMDiff I₁ I_prod ∞ (sliceFiber₁ (M₁ := M₁) x₀ x₂) :=
  contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const)

private lemma sliceFiber₂_contMDiff (x₀ : M₀) (x₁ : M₁) :
    ContMDiff I₂ I_prod ∞ (sliceFiber₂ (M₂ := M₂) x₀ x₁) :=
  contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)

private lemma sliceBase_tripleTangentEquiv_mfderiv (x₁ : M₁) (x₂ : M₂) (x₀ : M₀)
    (v : TangentSpace I₀ x₀) :
    tripleTangentEquiv (sliceBase x₁ x₂ x₀) (mfderiv I₀ I_prod (sliceBase x₁ x₂) x₀ v) =
      (v, (0, 0)) := by
  have hd : HasMFDerivAt I₀ I_prod (sliceBase (M₀ := M₀) x₁ x₂) x₀
      ((ContinuousLinearMap.id ℝ (TangentSpace I₀ x₀)).prod
        ((0 : TangentSpace I₀ x₀ →L[ℝ] TangentSpace I₁ x₁).prod
          (0 : TangentSpace I₀ x₀ →L[ℝ] TangentSpace I₂ x₂))) :=
    (hasMFDerivAt_id (I := I₀) x₀).prodMk
      ((hasMFDerivAt_const (I := I₀) (I' := I₁) x₁ x₀).prodMk
        (hasMFDerivAt_const (I := I₀) (I' := I₂) x₂ x₀))
  rw [hd.mfderiv]; simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]; rfl

private lemma sliceFiber₁_tripleTangentEquiv_mfderiv (x₀ : M₀) (x₂ : M₂) (x₁ : M₁)
    (v : TangentSpace I₁ x₁) :
    tripleTangentEquiv (sliceFiber₁ x₀ x₂ x₁) (mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ v) =
      (0, (v, 0)) := by
  have hd : HasMFDerivAt I₁ I_prod (sliceFiber₁ (M₁ := M₁) x₀ x₂) x₁
      ((0 : TangentSpace I₁ x₁ →L[ℝ] TangentSpace I₀ x₀).prod
        ((ContinuousLinearMap.id ℝ (TangentSpace I₁ x₁)).prod
          (0 : TangentSpace I₁ x₁ →L[ℝ] TangentSpace I₂ x₂))) :=
    (hasMFDerivAt_const (I := I₁) (I' := I₀) x₀ x₁).prodMk
      ((hasMFDerivAt_id (I := I₁) x₁).prodMk
        (hasMFDerivAt_const (I := I₁) (I' := I₂) x₂ x₁))
  rw [hd.mfderiv]; simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]; rfl

private lemma sliceFiber₂_tripleTangentEquiv_mfderiv (x₀ : M₀) (x₁ : M₁) (x₂ : M₂)
    (v : TangentSpace I₂ x₂) :
    tripleTangentEquiv (sliceFiber₂ x₀ x₁ x₂) (mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ v) =
      (0, (0, v)) := by
  have hd : HasMFDerivAt I₂ I_prod (sliceFiber₂ (M₂ := M₂) x₀ x₁) x₂
      ((0 : TangentSpace I₂ x₂ →L[ℝ] TangentSpace I₀ x₀).prod
        ((0 : TangentSpace I₂ x₂ →L[ℝ] TangentSpace I₁ x₁).prod
          (ContinuousLinearMap.id ℝ (TangentSpace I₂ x₂)))) :=
    (hasMFDerivAt_const (I := I₂) (I' := I₀) x₀ x₂).prodMk
      ((hasMFDerivAt_const (I := I₂) (I' := I₁) x₁ x₂).prodMk
        (hasMFDerivAt_id (I := I₂) x₂))
  rw [hd.mfderiv]; simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]; rfl

private lemma mfderiv_sliceBase_eq_liftBase (x₁ : M₁) (x₂ : M₂)
    (V : Π y₀ : M₀, TangentSpace I₀ y₀) (y₀ : M₀) :
    mfderiv I₀ I_prod (sliceBase x₁ x₂) y₀ (V y₀) =
      liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) V (sliceBase x₁ x₂ y₀) := by
  apply (tripleTangentEquiv (sliceBase x₁ x₂ y₀)).injective
  rw [sliceBase_tripleTangentEquiv_mfderiv, tripleTangentEquiv_liftBase]; rfl

private lemma mfderiv_sliceFiber₁_eq_liftFiber₁ (x₀ : M₀) (x₂ : M₂)
    (V : Π y₁ : M₁, TangentSpace I₁ y₁) (y₁ : M₁) :
    mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) y₁ (V y₁) =
      liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) V (sliceFiber₁ x₀ x₂ y₁) := by
  apply (tripleTangentEquiv (sliceFiber₁ x₀ x₂ y₁)).injective
  rw [sliceFiber₁_tripleTangentEquiv_mfderiv, tripleTangentEquiv_liftFiber₁]; rfl

private lemma mfderiv_sliceFiber₂_eq_liftFiber₂ (x₀ : M₀) (x₁ : M₁)
    (V : Π y₂ : M₂, TangentSpace I₂ y₂) (y₂ : M₂) :
    mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) y₂ (V y₂) =
      liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) V (sliceFiber₂ x₀ x₁ y₂) := by
  apply (tripleTangentEquiv (sliceFiber₂ x₀ x₁ y₂)).injective
  rw [sliceFiber₂_tripleTangentEquiv_mfderiv, tripleTangentEquiv_liftFiber₂]; rfl

private lemma ambientCovDerivAlong_eq_leviCivita_of_lift
    {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
    {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
    (instR_S : RiemannianBundle (fun x : S ↦ TangentSpace I_S x))
    (instCR_S : let _ := instR_S; IsContMDiffRiemannianBundle I_S ∞ E_S
      (fun x : S ↦ TangentSpace I_S x))
    [I_S.Boundaryless] [T2Space S]
    {E_P : Type*} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {H_P : Type*} [TopologicalSpace H_P] (I_P : ModelWithCorners ℝ E_P H_P)
    {P : Type*} [TopologicalSpace P] [ChartedSpace H_P P] [IsManifold I_P ∞ P]
    [RiemannianBundle (fun p : P ↦ TangentSpace I_P p)]
    [IsContMDiffRiemannianBundle I_P ∞ E_P (fun p : P ↦ TangentSpace I_P p)]
    {ι : S → P} (hι : ContMDiff I_S I_P ∞ ι)
    (L : Π p : P, TangentSpace I_P p)
    (V : Π y : S, TangentSpace I_S y) (x : S) (hL : MDiffAt (T% L) (ι x))
    (hmap : ∀ y, mfderiv I_S I_P ι y (V y) = L (ι y)) (u : TangentSpace I_S x) :
    let _ := instR_S
    ambientCovDerivAlong I_S I_P ι V x u =
      leviCivitaConnection I_P P L (ι x) (mfderiv I_S I_P ι x u) := by
  let _ := instR_S; let _ := instCR_S
  set γ := maximalGeodesic I_S S x u
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x u
  have hs_nhds : geodesicInterval I_S S x u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ0 : γ 0 = x := maximalGeodesic_zero x u
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_S γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hu_heq : HEq (curveVelocity I_S γ 0) u := by
    rw [← curveVelocityWithin_of_mem_nhds hs_nhds]; exact hgeo.velocity_heq
  have hιγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_P (ι ∘ γ) 0 :=
    (hι.mdifferentiableAt (x := γ 0) (by simp)).comp 0 hγ_diff
  have hvel : curveVelocity I_P (ι ∘ γ) 0 =
      mfderiv I_S I_P ι (γ 0) (curveVelocity I_S γ 0) := by
    rw [curveVelocity_apply, curveVelocity_apply]
    exact mfderiv_comp_apply 0 (hι.mdifferentiableAt (x := γ 0) (by simp)) hγ_diff (1 : ℝ)
  have hιγ_has : HasMFDerivAt 𝓘(ℝ, ℝ) I_P (ι ∘ γ) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (mfderiv I_S I_P ι (γ 0) (curveVelocity I_S γ 0))) := by
    have h := hasMFDerivAt_curveVelocity hιγ_diff
    rw [hvel] at h
    exact h
  have hL0 : MDiffAt (T% L) (ι (γ 0)) := hγ0.symm ▸ hL
  have hfun_eq : (fun r ↦ mfderiv I_S I_P ι (γ r) (V (γ r))) = fun r ↦ L (ι (γ r)) :=
    funext fun r ↦ hmap (γ r)
  have hac_raw : alongCurve (leviCivitaConnection I_P P) (ι ∘ γ)
        (fun r ↦ mfderiv I_S I_P ι (γ r) (V (γ r))) 0 =
      leviCivitaConnection I_P P L (ι (γ 0))
        (mfderiv I_S I_P ι (γ 0) (curveVelocity I_S γ 0)) := by
    rw [hfun_eq]
    exact (leviCivitaConnection I_P P).alongCurve_pullback (ι ∘ γ) L hιγ_has hL0
  have hcast : ∀ (y : S) (hy : y = x) (u' : TangentSpace I_S y) (_ : HEq u' u)
      (a : TangentSpace I_P (ι x))
      (_ : a = alongCurve (leviCivitaConnection I_P P) (ι ∘ γ)
        (fun r ↦ mfderiv I_S I_P ι (γ r) (V (γ r))) 0),
      alongCurve (leviCivitaConnection I_P P) (ι ∘ γ)
          (fun r ↦ mfderiv I_S I_P ι (γ r) (V (γ r))) 0 =
        leviCivitaConnection I_P P L (ι y) (mfderiv I_S I_P ι y u') →
      ambientCovDerivAlong I_S I_P ι V x u =
        leviCivitaConnection I_P P L (ι x) (mfderiv I_S I_P ι x u) := by
    rintro y rfl u' hu' a _ h
    rcases heq_iff_eq.mp hu' with rfl
    rw [← ambientCovDerivAlong_def] at h
    exact h
  exact hcast (γ 0) hγ0 (curveVelocity I_S γ 0) hu_heq _ rfl hac_raw

variable
  [FiniteDimensional ℝ E₀] [IsManifold I₀ ∞ M₀]
  [instR₀ : RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [instCR₀ : IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [FiniteDimensional ℝ E₁] [IsManifold I₁ ∞ M₁]
  [instR₁ : RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [instCR₁ : IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [FiniteDimensional ℝ E₂] [IsManifold I₂ ∞ M₂]
  [instR₂ : RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [instCR₂ : IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  {instRP : RiemannianBundle (fun p : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) p)}
  [instCRP : let _ := instRP
    IsContMDiffRiemannianBundle (I₀.prod (I₁.prod I₂)) ∞ (E₀ × (E₁ × E₂))
      (fun p : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) p)]

omit instCR₀ [T2Space M₀] instCR₁ [T2Space M₁] instCR₂ [T2Space M₂] instCRP in
private lemma sliceBase_isIsometricImmersion
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (x₁ : M₁) (x₂ : M₂) :
    let _ := instRP
    IsIsometricImmersion I₀ I_prod 2 (sliceBase (M₀ := M₀) x₁ x₂) := by
  intro _
  refine (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by norm_num)).mpr
    ⟨(sliceBase_contMDiff x₁ x₂).of_le (by simp), fun x₀ v w ↦ ?_⟩
  have hv := sliceBase_tripleTangentEquiv_mfderiv (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) x₁ x₂ x₀ v
  have hw := sliceBase_tripleTangentEquiv_mfderiv (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) x₁ x₂ x₀ w
  change inner ℝ (mfderiv I₀ I_prod (sliceBase x₁ x₂) x₀ v)
      (mfderiv I₀ I_prod (sliceBase x₁ x₂) x₀ w) = inner ℝ v w
  rw [hbw.inner_eq (sliceBase x₁ x₂ x₀), hv, hw, inner_zero_left, inner_zero_left,
    mul_zero, mul_zero, add_zero, add_zero]; rfl

omit instCR₀ [T2Space M₀] [T2Space M₁] instCR₂ [T2Space M₂] instCRP in
private lemma sliceFiber₁_isIsometricImmersion
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (x₀ : M₀) (hf₁_pos : 0 < f₁ x₀) (x₂ : M₂) :
    let _ := instRP
    let _ := sliceFiberRiemannianBundle I₁ instR₁ instCR₁ (f₁ x₀) hf₁_pos
    IsIsometricImmersion I₁ I_prod 2 (sliceFiber₁ (M₁ := M₁) x₀ x₂) := by
  intro _
  have hbi := fun x₁ ↦ hbw.inner_eq (sliceFiber₁ x₀ x₂ x₁)
  let _ := sliceFiberRiemannianBundle I₁ instR₁ instCR₁ (f₁ x₀) hf₁_pos
  refine (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by norm_num)).mpr
    ⟨(sliceFiber₁_contMDiff x₀ x₂).of_le (by simp), fun x₁ v w ↦ ?_⟩
  have hv := sliceFiber₁_tripleTangentEquiv_mfderiv (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) x₀ x₂ x₁ v
  have hw := sliceFiber₁_tripleTangentEquiv_mfderiv (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) x₀ x₂ x₁ w
  change inner ℝ (mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ v)
      (mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ w) = _
  rw [hbi x₁, hv, hw, sliceFiberRiemannianBundle_inner, inner_zero_left, inner_zero_left,
    mul_zero, add_zero, zero_add]; rfl

omit instCR₀ [T2Space M₀] instCR₁ [T2Space M₁] [T2Space M₂] instCRP in
private lemma sliceFiber₂_isIsometricImmersion
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (x₀ : M₀) (x₁ : M₁) (hf₂_pos : 0 < f₂ x₀) :
    let _ := instRP
    let _ := sliceFiberRiemannianBundle I₂ instR₂ instCR₂ (f₂ x₀) hf₂_pos
    IsIsometricImmersion I₂ I_prod 2 (sliceFiber₂ (M₂ := M₂) x₀ x₁) := by
  intro _
  have hbi := fun x₂ ↦ hbw.inner_eq (sliceFiber₂ x₀ x₁ x₂)
  let _ := sliceFiberRiemannianBundle I₂ instR₂ instCR₂ (f₂ x₀) hf₂_pos
  refine (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by norm_num)).mpr
    ⟨(sliceFiber₂_contMDiff x₀ x₁).of_le (by simp), fun x₂ v w ↦ ?_⟩
  have hv := sliceFiber₂_tripleTangentEquiv_mfderiv (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) x₀ x₁ x₂ v
  have hw := sliceFiber₂_tripleTangentEquiv_mfderiv (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) x₀ x₁ x₂ w
  change inner ℝ (mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ v)
      (mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ w) = _
  rw [hbi x₂, hv, hw, sliceFiberRiemannianBundle_inner, inner_zero_left, inner_zero_left,
    mul_zero, add_zero, zero_add]; rfl

private lemma isContMDiff_one
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
    (instCR : IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)) :
    IsContMDiffRiemannianBundle I' 1 E' (fun x : M' ↦ TangentSpace I' x) :=
  let _ := instCR
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

omit [I₁.Boundaryless] [T2Space M₁] [I₂.Boundaryless] [T2Space M₂] in
private lemma sliceBase_secondFundamentalForm_eq_zero
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (hf₁ : MDiff f₁) (hf₂ : MDiff f₂) (x₁ : M₁) (x₂ : M₂) (x₀ : M₀)
    (u v : TangentSpace I₀ x₀) : let _ := instRP
    manifoldSecondFundamentalForm I₀ I_prod (sliceBase x₁ x₂) x₀ u v = 0 := by
  intro _
  have instCRP_val : IsContMDiffRiemannianBundle I_prod ∞ (E₀ × (E₁ × E₂))
      (fun p : M_prod ↦ TangentSpace I_prod p) := instCRP
  have := isContMDiff_one I₀ instCR₀; have := isContMDiff_one I₁ instCR₁
  have := isContMDiff_one I₂ instCR₂; have := isContMDiff_one I_prod instCRP_val
  let ι₀ := sliceBase (M₀ := M₀) x₁ x₂
  let V : Π y₀ : M₀, TangentSpace I₀ y₀ := FiberBundle.extend E₀ v
  have hV : MDiffAt (T% V) x₀ := FiberBundle.mdifferentiableAt_extend I₀ E₀ v
  have hac := ambientCovDerivAlong_eq_leviCivita_of_lift I₀ instR₀ instCR₀ I_prod
    (sliceBase_contMDiff x₁ x₂) (liftBase V) V x₀ (mdiffAt_liftBase hV)
    (mfderiv_sliceBase_eq_liftBase x₁ x₂ V) u
  let U : Π y₀ : M₀, TangentSpace I₀ y₀ := FiberBundle.extend E₀ u
  have hU0 : U x₀ = u := FiberBundle.extend_apply_self E₀ u
  have hdι₀ : mfderiv I₀ I_prod ι₀ x₀ u = liftBase U (ι₀ x₀) := by
    rw [← hU0]; exact mfderiv_sliceBase_eq_liftBase x₁ x₂ U x₀
  rw [manifoldSecondFundamentalForm_def, hac, hdι₀,
    hbw.leviCivitaConnection_liftBase_liftBase (hf₁ x₀) (hf₂ x₀) hV,
    ← mfderiv_sliceBase_eq_liftBase x₁ x₂ _ x₀]
  exact Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ _)

omit [I₀.Boundaryless] [T2Space M₀] [I₁.Boundaryless] [T2Space M₁]
  [I₂.Boundaryless] [T2Space M₂] in
private lemma sliceFiber₁_leviCivita_eq
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂)
    (x₀ : M₀) (x₂ : M₂) (x₁ : M₁) (U V : Π y₁ : M₁, TangentSpace I₁ y₁)
    (hV : MDiffAt (T% V) x₁) : let _ := instRP
    leviCivitaConnection I_prod M_prod (liftFiber₁ V) (sliceFiber₁ x₀ x₂ x₁)
        (liftFiber₁ U (sliceFiber₁ x₀ x₂ x₁)) =
      liftFiber₁ (fun y₁ ↦ leviCivitaConnection I₁ M₁ V y₁ (U y₁)) (sliceFiber₁ x₀ x₂ x₁) -
        inner ℝ (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) U (sliceFiber₁ x₀ x₂ x₁))
            (liftFiber₁ V (sliceFiber₁ x₀ x₂ x₁)) •
          liftBase (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
            (mgradient I₀ (fun y ↦ Real.log (f₁ y))) (sliceFiber₁ x₀ x₂ x₁) := by
  intro _
  have instCRP_val : IsContMDiffRiemannianBundle I_prod ∞ (E₀ × (E₁ × E₂))
      (fun p : M_prod ↦ TangentSpace I_prod p) := instCRP
  have := isContMDiff_one I₀ instCR₀; have := isContMDiff_one I₁ instCR₁
  have := isContMDiff_one I₂ instCR₂; have := isContMDiff_one I_prod instCRP_val
  exact hbw.leviCivitaConnection_liftFiber₁_liftFiber₁ (p := sliceFiber₁ x₀ x₂ x₁)
    (hf₁ x₀) (hf₁_pos x₀) (hf₂ x₀) U (Z := V) hV

omit [T2Space M₀] [T2Space M₂] in
private lemma sliceFiber₁_secondFundamentalForm_eq
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂)
    (x₀ : M₀) (x₂ : M₂) (x₁ : M₁) (u v : TangentSpace I₁ x₁) :
    let _ := instRP
    let _ := sliceFiberRiemannianBundle I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
    let _ := sliceFiberRiemannianBundle_isContMDiff I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
    manifoldSecondFundamentalForm I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ u v =
      -inner ℝ u v • liftBase (mgradient I₀ (fun y ↦ Real.log (f₁ y)))
        (sliceFiber₁ x₀ x₂ x₁) := by
  intro _
  have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  have hgrad_orth : liftBase (mgradient I₀ (fun y ↦ Real.log (f₁ y)))
        (sliceFiber₁ (M₁ := M₁) x₀ x₂ x₁) ∈
      (LinearMap.range (mfderiv I₁ I_prod (sliceFiber₁ (M₁ := M₁) x₀ x₂) x₁).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    have hw_mem : mfderiv I₁ I_prod (sliceFiber₁ (M₁ := M₁) x₀ x₂) x₁ w ∈
        fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (sliceFiber₁ x₀ x₂ x₁) := by
      let W' := FiberBundle.extend E₁ w
      rw [show w = W' x₁ from (FiberBundle.extend_apply_self E₁ w).symm,
        mfderiv_sliceFiber₁_eq_liftFiber₁]
      exact liftFiber₁_mem_fiber₁Distribution W' (sliceFiber₁ x₀ x₂ x₁)
    rw [real_inner_comm]
    exact hbw.inner_eq_zero_of_base_fiber₁ (liftBase_mem_baseDistribution _ _) hw_mem
  have htan_zero (W : Π y₁ : M₁, TangentSpace I₁ y₁) :
      (LinearMap.range
        (mfderiv I₁ I_prod (sliceFiber₁ (M₁ := M₁) x₀ x₂) x₁).toLinearMap)ᗮ.starProjection
        (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) W
          (sliceFiber₁ (M₁ := M₁) x₀ x₂ x₁)) = 0 := by
    rw [← mfderiv_sliceFiber₁_eq_liftFiber₁ x₀ x₂ W x₁]
    exact Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ _)
  intro instR₁_ind instCR₁_ind
  let V : Π y₁ : M₁, TangentSpace I₁ y₁ := FiberBundle.extend E₁ v
  have hV : MDiffAt (T% V) x₁ := FiberBundle.mdifferentiableAt_extend I₁ E₁ v
  have hV0 : V x₁ = v := FiberBundle.extend_apply_self E₁ v
  have hac := ambientCovDerivAlong_eq_leviCivita_of_lift I₁ instR₁_ind instCR₁_ind I_prod
    (sliceFiber₁_contMDiff x₀ x₂) (liftFiber₁ V) V x₁ (mdiffAt_liftFiber₁ hV)
    (mfderiv_sliceFiber₁_eq_liftFiber₁ x₀ x₂ V) u
  let U : Π y₁ : M₁, TangentSpace I₁ y₁ := FiberBundle.extend E₁ u
  have hU0 : U x₁ = u := FiberBundle.extend_apply_self E₁ u
  have hdι₁ : mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ u = liftFiber₁ U (sliceFiber₁ x₀ x₂ x₁) := by
    rw [← hU0]; exact mfderiv_sliceFiber₁_eq_liftFiber₁ x₀ x₂ U x₁
  have hlev := sliceFiber₁_leviCivita_eq (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)
    (instR₁ := instR₁) (instCR₁ := instCR₁) hbw hf₁ hf₁_pos hf₂ x₀ x₂ x₁ U V hV
  have hinner_eq : inner ℝ
      (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) U (sliceFiber₁ x₀ x₂ x₁))
      (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) V (sliceFiber₁ x₀ x₂ x₁)) =
      (let _ := instR₁_ind; inner ℝ u v) := by
    have hv' : mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ v =
        liftFiber₁ V (sliceFiber₁ x₀ x₂ x₁) := by
      rw [← hV0]; exact mfderiv_sliceFiber₁_eq_liftFiber₁ x₀ x₂ V x₁
    rw [← hdι₁, ← hv']
    exact (sliceFiber₁_isIsometricImmersion (instR₁ := instR₁) (instCR₁ := instCR₁)
      hbw x₀ (hf₁_pos x₀) x₂).inner_mfderiv x₁ u v
  rw [manifoldSecondFundamentalForm_def, hac, hdι₁, hlev, map_sub, map_smul, htan_zero _,
    zero_sub, Submodule.starProjection_eq_self_iff.mpr hgrad_orth, hinner_eq, neg_smul]

omit [I₀.Boundaryless] [T2Space M₀] [I₁.Boundaryless] [T2Space M₁]
  [I₂.Boundaryless] [T2Space M₂] in
private lemma sliceFiber₂_leviCivita_eq
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (hf₁ : MDiff f₁) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀)
    (x₀ : M₀) (x₁ : M₁) (x₂ : M₂) (U V : Π y₂ : M₂, TangentSpace I₂ y₂)
    (hV : MDiffAt (T% V) x₂) : let _ := instRP
    leviCivitaConnection I_prod M_prod (liftFiber₂ V) (sliceFiber₂ x₀ x₁ x₂)
        (liftFiber₂ U (sliceFiber₂ x₀ x₁ x₂)) =
      liftFiber₂ (fun y₂ ↦ leviCivitaConnection I₂ M₂ V y₂ (U y₂)) (sliceFiber₂ x₀ x₁ x₂) -
        inner ℝ (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) U (sliceFiber₂ x₀ x₁ x₂))
            (liftFiber₂ V (sliceFiber₂ x₀ x₁ x₂)) •
          liftBase (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
            (mgradient I₀ (fun y ↦ Real.log (f₂ y))) (sliceFiber₂ x₀ x₁ x₂) := by
  intro _
  have instCRP_val : IsContMDiffRiemannianBundle I_prod ∞ (E₀ × (E₁ × E₂))
      (fun p : M_prod ↦ TangentSpace I_prod p) := instCRP
  have := isContMDiff_one I₀ instCR₀; have := isContMDiff_one I₁ instCR₁
  have := isContMDiff_one I₂ instCR₂; have := isContMDiff_one I_prod instCRP_val
  exact hbw.leviCivitaConnection_liftFiber₂_liftFiber₂ (p := sliceFiber₂ x₀ x₁ x₂)
    (hf₁ x₀) (hf₂ x₀) (hf₂_pos x₀) U (Z := V) hV

omit [T2Space M₀] [T2Space M₁] in
private lemma sliceFiber₂_secondFundamentalForm_eq
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (hf₁ : MDiff f₁) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀)
    (x₀ : M₀) (x₁ : M₁) (x₂ : M₂) (u v : TangentSpace I₂ x₂) :
    let _ := instRP
    let _ := sliceFiberRiemannianBundle I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
    let _ := sliceFiberRiemannianBundle_isContMDiff I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
    manifoldSecondFundamentalForm I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ u v =
      -inner ℝ u v • liftBase (mgradient I₀ (fun y ↦ Real.log (f₂ y)))
        (sliceFiber₂ x₀ x₁ x₂) := by
  intro _
  have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  have hgrad_orth : liftBase (mgradient I₀ (fun y ↦ Real.log (f₂ y)))
        (sliceFiber₂ (M₂ := M₂) x₀ x₁ x₂) ∈
      (LinearMap.range (mfderiv I₂ I_prod (sliceFiber₂ (M₂ := M₂) x₀ x₁) x₂).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    have hw_mem : mfderiv I₂ I_prod (sliceFiber₂ (M₂ := M₂) x₀ x₁) x₂ w ∈
        fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (sliceFiber₂ x₀ x₁ x₂) := by
      let W' := FiberBundle.extend E₂ w
      rw [show w = W' x₂ from (FiberBundle.extend_apply_self E₂ w).symm,
        mfderiv_sliceFiber₂_eq_liftFiber₂]
      exact liftFiber₂_mem_fiber₂Distribution W' (sliceFiber₂ x₀ x₁ x₂)
    rw [real_inner_comm]
    exact hbw.inner_eq_zero_of_base_fiber₂ (liftBase_mem_baseDistribution _ _) hw_mem
  have htan_zero (W : Π y₂ : M₂, TangentSpace I₂ y₂) :
      (LinearMap.range
        (mfderiv I₂ I_prod (sliceFiber₂ (M₂ := M₂) x₀ x₁) x₂).toLinearMap)ᗮ.starProjection
        (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) W
          (sliceFiber₂ (M₂ := M₂) x₀ x₁ x₂)) = 0 := by
    rw [← mfderiv_sliceFiber₂_eq_liftFiber₂ x₀ x₁ W x₂]
    exact Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ _)
  intro instR₂_ind instCR₂_ind
  let V : Π y₂ : M₂, TangentSpace I₂ y₂ := FiberBundle.extend E₂ v
  have hV : MDiffAt (T% V) x₂ := FiberBundle.mdifferentiableAt_extend I₂ E₂ v
  have hV0 : V x₂ = v := FiberBundle.extend_apply_self E₂ v
  have hac := ambientCovDerivAlong_eq_leviCivita_of_lift I₂ instR₂_ind instCR₂_ind I_prod
    (sliceFiber₂_contMDiff x₀ x₁) (liftFiber₂ V) V x₂ (mdiffAt_liftFiber₂ hV)
    (mfderiv_sliceFiber₂_eq_liftFiber₂ x₀ x₁ V) u
  let U : Π y₂ : M₂, TangentSpace I₂ y₂ := FiberBundle.extend E₂ u
  have hU0 : U x₂ = u := FiberBundle.extend_apply_self E₂ u
  have hdι₂ : mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ u = liftFiber₂ U (sliceFiber₂ x₀ x₁ x₂) := by
    rw [← hU0]; exact mfderiv_sliceFiber₂_eq_liftFiber₂ x₀ x₁ U x₂
  have hlev := sliceFiber₂_leviCivita_eq (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)
    (instR₂ := instR₂) (instCR₂ := instCR₂) hbw hf₁ hf₂ hf₂_pos x₀ x₁ x₂ U V hV
  have hinner_eq : inner ℝ
      (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) U (sliceFiber₂ x₀ x₁ x₂))
      (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁) V (sliceFiber₂ x₀ x₁ x₂)) =
      (let _ := instR₂_ind; inner ℝ u v) := by
    have hv' : mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ v =
        liftFiber₂ V (sliceFiber₂ x₀ x₁ x₂) := by
      rw [← hV0]; exact mfderiv_sliceFiber₂_eq_liftFiber₂ x₀ x₁ V x₂
    rw [← hdι₂, ← hv']
    exact (sliceFiber₂_isIsometricImmersion (instR₂ := instR₂) (instCR₂ := instCR₂)
      hbw x₀ x₁ (hf₂_pos x₀)).inner_mfderiv x₂ u v
  rw [manifoldSecondFundamentalForm_def, hac, hdι₂, hlev, map_sub, map_smul, htan_zero _,
    zero_sub, Submodule.starProjection_eq_self_iff.mpr hgrad_orth, hinner_eq, neg_smul]

variable
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- **Theorem 6.2(a) characterization**: `M_T` slices `(x₀ ↦ (x₀, x₁, x₂))` are totally geodesic
in `N` if and only if `M` is `𝒟^T`-geodesic (`h(𝒟^T, 𝒟^T) = 0`). -/
theorem biwarped_base_slice_totallyGeodesic_iff
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} (hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ)
    (hf₁ : MDiff f₁) (hf₂ : MDiff f₂) :
    (∀ (x₁ : M₁) (x₂ : M₂), IsTotallyGeodesicSubmanifold I₀ I_N (φ ∘ sliceBase x₁ x₂)) ↔
      (let _ := instRP
      IsDistGeodesic I_prod I_N φ (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))) := by
  let _ := instRP
  have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  have hcomp (x₁ : M₁) (x₂ : M₂) (x₀ : M₀) (u v : TangentSpace I₀ x₀) :
      manifoldSecondFundamentalForm I₀ I_N (φ ∘ sliceBase x₁ x₂) x₀ u v =
        manifoldSecondFundamentalForm I_prod I_N φ (sliceBase x₁ x₂ x₀)
          (mfderiv I₀ I_prod (sliceBase x₁ x₂) x₀ u)
          (mfderiv I₀ I_prod (sliceBase x₁ x₂) x₀ v) := by
    rw [manifoldSecondFundamentalForm_comp I₀ I_prod I_N
      (sliceBase_isIsometricImmersion hbw x₁ x₂) hφ x₀ u v,
      sliceBase_secondFundamentalForm_eq_zero hbw hf₁ hf₂ x₁ x₂ x₀ u v, map_zero, zero_add]
  refine ⟨fun h ⟨x₀, x₁, x₂⟩ U V hU hV ↦ ?_, fun h x₁ x₂ x₀ u v ↦ ?_⟩
  · let U₀ := FiberBundle.extend E₀ (tripleTangentEquiv (x₀, (x₁, x₂)) U).1
    let V₀ := FiberBundle.extend E₀ (tripleTangentEquiv (x₀, (x₁, x₂)) V).1
    have hUeq : mfderiv I₀ I_prod (sliceBase x₁ x₂) x₀ (U₀ x₀) = U := by
      rw [mfderiv_sliceBase_eq_liftBase]
      apply (tripleTangentEquiv (x₀, (x₁, x₂))).injective
      change tripleTangentEquiv (sliceBase x₁ x₂ x₀) (liftBase U₀ (sliceBase x₁ x₂ x₀)) =
        tripleTangentEquiv (x₀, (x₁, x₂)) U
      rw [tripleTangentEquiv_liftBase]
      change (U₀ x₀, (0, 0)) = tripleTangentEquiv (x₀, (x₁, x₂)) U
      dsimp only [U₀]; rw [FiberBundle.extend_apply_self]
      exact Prod.ext rfl (Prod.ext hU.1.symm hU.2.symm)
    have hVeq : mfderiv I₀ I_prod (sliceBase x₁ x₂) x₀ (V₀ x₀) = V := by
      rw [mfderiv_sliceBase_eq_liftBase]
      apply (tripleTangentEquiv (x₀, (x₁, x₂))).injective
      change tripleTangentEquiv (sliceBase x₁ x₂ x₀) (liftBase V₀ (sliceBase x₁ x₂ x₀)) =
        tripleTangentEquiv (x₀, (x₁, x₂)) V
      rw [tripleTangentEquiv_liftBase]
      change (V₀ x₀, (0, 0)) = tripleTangentEquiv (x₀, (x₁, x₂)) V
      dsimp only [V₀]; rw [FiberBundle.extend_apply_self]
      exact Prod.ext rfl (Prod.ext hV.1.symm hV.2.symm)
    rw [← hUeq, ← hVeq]
    change manifoldSecondFundamentalForm I_prod I_N φ (sliceBase x₁ x₂ x₀) _ _ = 0
    rw [← hcomp x₁ x₂ x₀]
    exact h x₁ x₂ x₀ (U₀ x₀) (V₀ x₀)
  · rw [hcomp]
    let U' := FiberBundle.extend E₀ u
    let V' := FiberBundle.extend E₀ v
    have hUmem : mfderiv I₀ I_prod (sliceBase x₁ x₂) x₀ (U' x₀) ∈ baseDistribution _ := by
      rw [mfderiv_sliceBase_eq_liftBase]; exact liftBase_mem_baseDistribution _ _
    have hVmem : mfderiv I₀ I_prod (sliceBase x₁ x₂) x₀ (V' x₀) ∈ baseDistribution _ := by
      rw [mfderiv_sliceBase_eq_liftBase]; exact liftBase_mem_baseDistribution _ _
    simp only [U', V', FiberBundle.extend_apply_self] at hUmem hVmem
    exact h (sliceBase x₁ x₂ x₀) _ _ hUmem hVmem

/-- **Theorem 6.2(b₁) characterization**: `M_⊥` slices `(x₁ ↦ (x₀, x₁, x₂))` (with the induced
slice metric) are totally umbilical in `N` with mean curvature vector `-dφ(∇(ln f₁))` if and only
if `h(𝒟^⊥, 𝒟^⊥) = 0`. -/
theorem biwarped_fiber1_slice_totallyUmbilical_iff
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} (hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ)
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂) :
    (∀ (x₀ : M₀) (x₂ : M₂),
      let _ := sliceFiberRiemannianBundle I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
      let _ := sliceFiberRiemannianBundle_isContMDiff I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
      IsTotallyUmbilicalSubmanifold I₁ I_N (φ ∘ sliceFiber₁ x₀ x₂)
        (fun x₁ ↦ -mfderiv I_prod I_N φ (sliceFiber₁ x₀ x₂ x₁)
          (liftBase (mgradient I₀ (fun y ↦ Real.log (f₁ y))) (sliceFiber₁ x₀ x₂ x₁)))) ↔
      (let _ := instRP
      IsDistGeodesic I_prod I_N φ (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))) := by
  let _ := instRP
  have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  have hzero₁ (p : M_prod) {a b : TangentSpace I_prod p}
      (ha : a ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p)
      (hb : b ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : inner ℝ a b = 0 :=
    hbw.inner_eq_zero_of_base_fiber₁ ha hb
  have hcomp (x₀ : M₀) (x₂ : M₂) (x₁ : M₁) (u v : TangentSpace I₁ x₁) :
      let _ := sliceFiberRiemannianBundle I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
      let _ := sliceFiberRiemannianBundle_isContMDiff I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
      manifoldSecondFundamentalForm I₁ I_N (φ ∘ sliceFiber₁ x₀ x₂) x₁ u v =
        inner ℝ u v • (-mfderiv I_prod I_N φ (sliceFiber₁ x₀ x₂ x₁)
          (liftBase (mgradient I₀ (fun y ↦ Real.log (f₁ y))) (sliceFiber₁ x₀ x₂ x₁))) +
        manifoldSecondFundamentalForm I_prod I_N φ (sliceFiber₁ x₀ x₂ x₁)
          (mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ u)
          (mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ v) := by
    intro instR₁_ind instCR₁_ind
    rw [manifoldSecondFundamentalForm_comp I₁ I_prod I_N
      (sliceFiber₁_isIsometricImmersion (instR₁ := instR₁) (instCR₁ := instCR₁)
        hbw x₀ (hf₁_pos x₀) x₂) hφ x₁ u v,
      sliceFiber₁_secondFundamentalForm_eq (instR₁ := instR₁) (instCR₁ := instCR₁)
        hbw hf₁ hf₁_pos hf₂ x₀ x₂ x₁ u v,
      map_smul, neg_smul, ← smul_neg]
  refine ⟨fun h ⟨x₀, x₁, x₂⟩ X Y hX hY ↦ ?_, fun h x₀ x₂ ↦ ?_⟩
  · let _ := sliceFiberRiemannianBundle I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
    let _ := sliceFiberRiemannianBundle_isContMDiff I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
    let X₁ := FiberBundle.extend E₁ (tripleTangentEquiv (x₀, (x₁, x₂)) X).2.1
    let Y₁ := FiberBundle.extend E₁ (tripleTangentEquiv (x₀, (x₁, x₂)) Y).2.1
    have hXeq : mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ (X₁ x₁) = X := by
      rw [mfderiv_sliceFiber₁_eq_liftFiber₁]
      apply (tripleTangentEquiv (x₀, (x₁, x₂))).injective
      change tripleTangentEquiv (sliceFiber₁ x₀ x₂ x₁) (liftFiber₁ X₁ (sliceFiber₁ x₀ x₂ x₁)) =
        tripleTangentEquiv (x₀, (x₁, x₂)) X
      rw [tripleTangentEquiv_liftFiber₁]
      change (0, (X₁ x₁, 0)) = tripleTangentEquiv (x₀, (x₁, x₂)) X
      dsimp only [X₁]; rw [FiberBundle.extend_apply_self]
      exact Prod.ext hX.1.symm (Prod.ext rfl hX.2.symm)
    have hYeq : mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ (Y₁ x₁) = Y := by
      rw [mfderiv_sliceFiber₁_eq_liftFiber₁]
      apply (tripleTangentEquiv (x₀, (x₁, x₂))).injective
      change tripleTangentEquiv (sliceFiber₁ x₀ x₂ x₁) (liftFiber₁ Y₁ (sliceFiber₁ x₀ x₂ x₁)) =
        tripleTangentEquiv (x₀, (x₁, x₂)) Y
      rw [tripleTangentEquiv_liftFiber₁]
      change (0, (Y₁ x₁, 0)) = tripleTangentEquiv (x₀, (x₁, x₂)) Y
      dsimp only [Y₁]; rw [FiberBundle.extend_apply_self]
      exact Prod.ext hY.1.symm (Prod.ext rfl hY.2.symm)
    have humb := (h x₀ x₂).2 x₁ (X₁ x₁) (Y₁ x₁)
    have hce := hcomp x₀ x₂ x₁ (X₁ x₁) (Y₁ x₁)
    dsimp only at hce
    rw [humb] at hce
    change manifoldSecondFundamentalForm I_prod I_N φ (x₀, (x₁, x₂)) X Y = 0
    rw [← hXeq, ← hYeq]
    change manifoldSecondFundamentalForm I_prod I_N φ (sliceFiber₁ x₀ x₂ x₁) _ _ = 0
    exact add_left_cancel (hce.symm.trans (add_zero _).symm)
  · let _ := sliceFiberRiemannianBundle I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
    let _ := sliceFiberRiemannianBundle_isContMDiff I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
    refine ⟨fun x₁ ↦ ?_, fun x₁ u v ↦ ?_⟩
    · rw [mem_normalSpace_iff]; intro w
      rw [mfderiv_comp_apply x₁ (hφ.mdifferentiableAt (by norm_num) _)
        ((sliceFiber₁_contMDiff x₀ x₂).mdifferentiableAt (x := x₁) (by simp)),
        inner_neg_right, hφ.inner_mfderiv]
      let W' := FiberBundle.extend E₁ w
      have hw : mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ (W' x₁) ∈ fiber₁Distribution _ := by
        rw [mfderiv_sliceFiber₁_eq_liftFiber₁]; exact liftFiber₁_mem_fiber₁Distribution _ _
      simp only [W', FiberBundle.extend_apply_self] at hw
      rw [real_inner_comm, hzero₁ _ (liftBase_mem_baseDistribution _ _) hw, neg_zero]
    · let U' := FiberBundle.extend E₁ u; let V' := FiberBundle.extend E₁ v
      have hUmem : mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ (U' x₁) ∈ fiber₁Distribution _ := by
        rw [mfderiv_sliceFiber₁_eq_liftFiber₁]; exact liftFiber₁_mem_fiber₁Distribution _ _
      have hVmem : mfderiv I₁ I_prod (sliceFiber₁ x₀ x₂) x₁ (V' x₁) ∈ fiber₁Distribution _ := by
        rw [mfderiv_sliceFiber₁_eq_liftFiber₁]; exact liftFiber₁_mem_fiber₁Distribution _ _
      simp only [U', V', FiberBundle.extend_apply_self] at hUmem hVmem
      have hce := hcomp x₀ x₂ x₁ u v
      dsimp only at hce
      rw [hce, h (sliceFiber₁ x₀ x₂ x₁) _ _ hUmem hVmem, add_zero]

/-- **Theorem 6.2(b₂) characterization**: `M_θ` slices `(x₂ ↦ (x₀, x₁, x₂))` (with the induced
slice metric) are totally umbilical in `N` with mean curvature vector `-dφ(∇(ln f₂))` if and only
if `h(𝒟^θ, 𝒟^θ) = 0`. -/
theorem biwarped_fiber2_slice_totallyUmbilical_iff
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} (hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ)
    (hf₁ : MDiff f₁) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀) :
    (∀ (x₀ : M₀) (x₁ : M₁),
      let _ := sliceFiberRiemannianBundle I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
      let _ := sliceFiberRiemannianBundle_isContMDiff I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
      IsTotallyUmbilicalSubmanifold I₂ I_N (φ ∘ sliceFiber₂ x₀ x₁)
        (fun x₂ ↦ -mfderiv I_prod I_N φ (sliceFiber₂ x₀ x₁ x₂)
          (liftBase (mgradient I₀ (fun y ↦ Real.log (f₂ y))) (sliceFiber₂ x₀ x₁ x₂)))) ↔
      (let _ := instRP
      IsDistGeodesic I_prod I_N φ (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))) := by
  let _ := instRP
  have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  have hzero₂ (p : M_prod) {a b : TangentSpace I_prod p}
      (ha : a ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p)
      (hb : b ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : inner ℝ a b = 0 :=
    hbw.inner_eq_zero_of_base_fiber₂ ha hb
  have hcomp (x₀ : M₀) (x₁ : M₁) (x₂ : M₂) (u v : TangentSpace I₂ x₂) :
      let _ := sliceFiberRiemannianBundle I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
      let _ := sliceFiberRiemannianBundle_isContMDiff I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
      manifoldSecondFundamentalForm I₂ I_N (φ ∘ sliceFiber₂ x₀ x₁) x₂ u v =
        inner ℝ u v • (-mfderiv I_prod I_N φ (sliceFiber₂ x₀ x₁ x₂)
          (liftBase (mgradient I₀ (fun y ↦ Real.log (f₂ y))) (sliceFiber₂ x₀ x₁ x₂))) +
        manifoldSecondFundamentalForm I_prod I_N φ (sliceFiber₂ x₀ x₁ x₂)
          (mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ u)
          (mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ v) := by
    intro instR₂_ind instCR₂_ind
    rw [manifoldSecondFundamentalForm_comp I₂ I_prod I_N
      (sliceFiber₂_isIsometricImmersion (instR₂ := instR₂) (instCR₂ := instCR₂)
        hbw x₀ x₁ (hf₂_pos x₀)) hφ x₂ u v,
      sliceFiber₂_secondFundamentalForm_eq (instR₂ := instR₂) (instCR₂ := instCR₂)
        hbw hf₁ hf₂ hf₂_pos x₀ x₁ x₂ u v,
      map_smul, neg_smul, ← smul_neg]
  refine ⟨fun h ⟨x₀, x₁, x₂⟩ Z W hZ hW ↦ ?_, fun h x₀ x₁ ↦ ?_⟩
  · let _ := sliceFiberRiemannianBundle I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
    let _ := sliceFiberRiemannianBundle_isContMDiff I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
    let Z₂ := FiberBundle.extend E₂ (tripleTangentEquiv (x₀, (x₁, x₂)) Z).2.2
    let W₂ := FiberBundle.extend E₂ (tripleTangentEquiv (x₀, (x₁, x₂)) W).2.2
    have hZeq : mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ (Z₂ x₂) = Z := by
      rw [mfderiv_sliceFiber₂_eq_liftFiber₂]
      apply (tripleTangentEquiv (x₀, (x₁, x₂))).injective
      change tripleTangentEquiv (sliceFiber₂ x₀ x₁ x₂) (liftFiber₂ Z₂ (sliceFiber₂ x₀ x₁ x₂)) =
        tripleTangentEquiv (x₀, (x₁, x₂)) Z
      rw [tripleTangentEquiv_liftFiber₂]
      change (0, (0, Z₂ x₂)) = tripleTangentEquiv (x₀, (x₁, x₂)) Z
      dsimp only [Z₂]; rw [FiberBundle.extend_apply_self]
      exact Prod.ext hZ.1.symm (Prod.ext hZ.2.symm rfl)
    have hWeq : mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ (W₂ x₂) = W := by
      rw [mfderiv_sliceFiber₂_eq_liftFiber₂]
      apply (tripleTangentEquiv (x₀, (x₁, x₂))).injective
      change tripleTangentEquiv (sliceFiber₂ x₀ x₁ x₂) (liftFiber₂ W₂ (sliceFiber₂ x₀ x₁ x₂)) =
        tripleTangentEquiv (x₀, (x₁, x₂)) W
      rw [tripleTangentEquiv_liftFiber₂]
      change (0, (0, W₂ x₂)) = tripleTangentEquiv (x₀, (x₁, x₂)) W
      dsimp only [W₂]; rw [FiberBundle.extend_apply_self]
      exact Prod.ext hW.1.symm (Prod.ext hW.2.symm rfl)
    have humb := (h x₀ x₁).2 x₂ (Z₂ x₂) (W₂ x₂)
    have hce := hcomp x₀ x₁ x₂ (Z₂ x₂) (W₂ x₂)
    dsimp only at hce
    rw [humb] at hce
    change manifoldSecondFundamentalForm I_prod I_N φ (x₀, (x₁, x₂)) Z W = 0
    rw [← hZeq, ← hWeq]
    change manifoldSecondFundamentalForm I_prod I_N φ (sliceFiber₂ x₀ x₁ x₂) _ _ = 0
    exact add_left_cancel (hce.symm.trans (add_zero _).symm)
  · let _ := sliceFiberRiemannianBundle I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
    let _ := sliceFiberRiemannianBundle_isContMDiff I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
    refine ⟨fun x₂ ↦ ?_, fun x₂ u v ↦ ?_⟩
    · rw [mem_normalSpace_iff]; intro w
      rw [mfderiv_comp_apply x₂ (hφ.mdifferentiableAt (by norm_num) _)
        ((sliceFiber₂_contMDiff x₀ x₁).mdifferentiableAt (x := x₂) (by simp)),
        inner_neg_right, hφ.inner_mfderiv]
      let W' := FiberBundle.extend E₂ w
      have hw : mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ (W' x₂) ∈ fiber₂Distribution _ := by
        rw [mfderiv_sliceFiber₂_eq_liftFiber₂]; exact liftFiber₂_mem_fiber₂Distribution _ _
      simp only [W', FiberBundle.extend_apply_self] at hw
      rw [real_inner_comm, hzero₂ _ (liftBase_mem_baseDistribution _ _) hw, neg_zero]
    · let U' := FiberBundle.extend E₂ u; let V' := FiberBundle.extend E₂ v
      have hUmem : mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ (U' x₂) ∈ fiber₂Distribution _ := by
        rw [mfderiv_sliceFiber₂_eq_liftFiber₂]; exact liftFiber₂_mem_fiber₂Distribution _ _
      have hVmem : mfderiv I₂ I_prod (sliceFiber₂ x₀ x₁) x₂ (V' x₂) ∈ fiber₂Distribution _ := by
        rw [mfderiv_sliceFiber₂_eq_liftFiber₂]; exact liftFiber₂_mem_fiber₂Distribution _ _
      simp only [U', V', FiberBundle.extend_apply_self] at hUmem hVmem
      have hce := hcomp x₀ x₁ x₂ u v
      dsimp only at hce
      rw [hce, h (sliceFiber₂ x₀ x₁ x₂) _ _ hUmem hVmem, add_zero]

private lemma sum_bilin_diag_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ E) (b₂ : OrthonormalBasis ι₂ ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    ∑ i, B (b₁ i) (b₁ i) = ∑ j, B (b₂ j) (b₂ j) := by
  have hexp : ∀ i, B (b₁ i) (b₁ i) =
      ∑ j, ∑ k, (inner ℝ (b₂ j) (b₁ i) * inner ℝ (b₁ i) (b₂ k)) • B (b₂ j) (b₂ k) := fun i ↦ by
    nth_rw 1 [← b₂.sum_repr (b₁ i)]; nth_rw 2 [← b₂.sum_repr (b₁ i)]
    simp only [OrthonormalBasis.repr_apply_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm (b₂ k) (b₁ i), mul_comm]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hrow : ∑ k, ∑ i, (inner ℝ (b₂ j) (b₁ i) * inner ℝ (b₁ i) (b₂ k)) • B (b₂ j) (b₂ k) =
      ∑ k, inner ℝ (b₂ j) (b₂ k) • B (b₂ j) (b₂ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_smul, b₁.sum_inner_mul_inner]
  rw [hrow, Finset.sum_eq_single j]
  · have hn : inner ℝ (b₂ j) (b₂ j) = 1 := by
      rw [real_inner_self_eq_norm_sq, b₂.orthonormal.1 j, one_pow]
    rw [hn, one_smul]
  · intro k _ hkj
    rw [b₂.orthonormal.2 hkj.symm, zero_smul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

omit instR₀ instCR₀ instR₁ instCR₁ instR₂ instCR₂ in
/-- **Theorem 6.2(c)** sufficiency: if `h(𝒟^T, 𝒟^T) = 0`, `h(𝒟^⊥, 𝒟^⊥) = 0`, and
`h(𝒟^θ, 𝒟^θ) = 0`, then `M` is minimal in `N` (`IsMinimalSubmanifold`). -/
theorem biwarped_minimal_of_diag_vanishing
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N}
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hTT : let _ := instRP
      IsDistGeodesic I_prod I_N φ (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (hPP : let _ := instRP
      IsDistGeodesic I_prod I_N φ (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (hΘΘ : let _ := instRP
      IsDistGeodesic I_prod I_N φ (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))) :
    let _ := instRP
    IsMinimalSubmanifold I_prod I_N φ := by
  intro _ p ι _ b
  have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  let _ : FiniteDimensional ℝ (TangentSpace I_prod p) :=
    (tangentSpaceCastModel I_prod p).toLinearEquiv.finiteDimensional
  let eT := stdOrthonormalBasis ℝ (gJ.distT p)
  let ePerp := stdOrthonormalBasis ℝ (gJ.distPerp p)
  let eTheta := stdOrthonormalBasis ℝ (gJ.distTheta p)
  have horth_PT : ∀ u ∈ gJ.distPerp p, ∀ v ∈ gJ.distTheta p, inner ℝ u v = 0 :=
    fun u hu v hv ↦ gJ.orthogonal_perp_theta p u v hu hv
  have horth_T_PT :
      ∀ u ∈ gJ.distT p, ∀ v ∈ (gJ.distPerp p ⊔ gJ.distTheta p), inner ℝ u v = 0 := by
    intro u hu v hv
    rw [Submodule.mem_sup] at hv
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hv
    rw [inner_add_right, gJ.orthogonal_T_perp p u w₁ hu hw₁,
      gJ.orthogonal_T_theta p u w₂ hu hw₂, add_zero]
  let bPT := orthonormalBasis_sup_of_orthogonal (gJ.distPerp p) (gJ.distTheta p) horth_PT
    ePerp eTheta
  let bM_sub := orthonormalBasis_sup_of_orthogonal (gJ.distT p) (gJ.distPerp p ⊔ gJ.distTheta p)
    horth_T_PT eT bPT
  have htop_eq : gJ.distT p ⊔ (gJ.distPerp p ⊔ gJ.distTheta p) = ⊤ := by
    rw [← sup_assoc, gJ.sup_eq_top p]
  let topEquiv : (⊤ : Submodule ℝ (TangentSpace I_prod p)) ≃ₗᵢ[ℝ] TangentSpace I_prod p :=
    { Submodule.topEquiv with norm_map' := fun _ ↦ rfl }
  let bM := bM_sub.map ((LinearIsometryEquiv.ofEq _ _ htop_eq).trans topEquiv)
  let B := manifoldSecondFundamentalFormBilin I_prod I_N (hφ.contMDiff.contMDiffAt (x := p))
  have hsum : ∑ i, manifoldSecondFundamentalForm I_prod I_N φ p (b i) (b i) =
      ∑ A, manifoldSecondFundamentalForm I_prod I_N φ p (bM A) (bM A) := by
    simpa only [B, manifoldSecondFundamentalFormBilin_apply] using sum_bilin_diag_eq b bM B
  have hbM0 : ∑ A, manifoldSecondFundamentalForm I_prod I_N φ p (bM A) (bM A) = 0 := by
    have h_inl : ∀ i, (bM (.inl i) : TangentSpace I_prod p) = (eT i : TangentSpace I_prod p) :=
      fun i ↦ by simp [bM, bM_sub, topEquiv, Submodule.topEquiv]
    have h_inr_inl : ∀ a, (bM (.inr (.inl a)) : TangentSpace I_prod p) =
        (ePerp a : TangentSpace I_prod p) :=
      fun a ↦ by simp [bM, bM_sub, bPT, topEquiv, Submodule.topEquiv]
    have h_inr_inr : ∀ r, (bM (.inr (.inr r)) : TangentSpace I_prod p) =
        (eTheta r : TangentSpace I_prod p) :=
      fun r ↦ by simp [bM, bM_sub, bPT, topEquiv, Submodule.topEquiv]
    simp only [Fintype.sum_sum_type, h_inl, h_inr_inl, h_inr_inr]
    have s1 : ∑ i, manifoldSecondFundamentalForm I_prod I_N φ p
        (eT i : TangentSpace I_prod p) (eT i : TangentSpace I_prod p) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hTT p _ _ (hdistT ▸ (eT i).2) (hdistT ▸ (eT i).2)
    have s2 : ∑ a, manifoldSecondFundamentalForm I_prod I_N φ p
        (ePerp a : TangentSpace I_prod p) (ePerp a : TangentSpace I_prod p) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ hPP p _ _ (hdistPerp ▸ (ePerp a).2) (hdistPerp ▸ (ePerp a).2)
    have s3 : ∑ r, manifoldSecondFundamentalForm I_prod I_N φ p
        (eTheta r : TangentSpace I_prod p) (eTheta r : TangentSpace I_prod p) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ hΘΘ p _ _ (hdistTheta ▸ (eTheta r).2) (hdistTheta ▸ (eTheta r).2)
    rw [s1, s2, s3, add_zero, add_zero]
  have hmc : meanCurvatureVector I_prod I_N φ p b =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, manifoldSecondFundamentalForm I_prod I_N φ p (b i) (b i) :=
    rfl
  rw [hmc, hsum, hbM0, smul_zero]

/-- **Theorem 6.2 Equality Characterization**
(Eqs. (6.1), (6.5)–(6.7)):
Equality holds identically in Eq. (6.1) if and only if **a)–d)** hold together with the
`𝒟̄^T`-normal mixed vanishing conditions `g(h(𝒟^T, 𝒟^⊥), 𝒟̄^T) = 0` and
`g(h(𝒟^T, 𝒟^θ), 𝒟̄^T) = 0`. -/
theorem chen_biwarped_equality_iff
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hprop : gJ.IsProper)
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀) :
    (let _ := instRP
    ∀ p : M_prod, secondFundamentalFormNormSq I_prod I_N φ p =
      2 * ((Module.finrank ℝ (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : ℝ) *
            ‖mgradient I₀ (fun y ↦ Real.log (f₁ y)) p.1‖ ^ 2 +
          (Module.finrank ℝ (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : ℝ) *
            ((Real.sin (gJ.slantAngle p))⁻¹ ^ 2 +
              (Real.cos (gJ.slantAngle p) / Real.sin (gJ.slantAngle p)) ^ 2) *
            ‖mgradient I₀ (fun y ↦ Real.log (f₂ y)) p.1‖ ^ 2)) ↔
      (let _ := instRP
      (∀ (x₁ : M₁) (x₂ : M₂), IsTotallyGeodesicSubmanifold I₀ I_N (φ ∘ sliceBase x₁ x₂)) ∧
      (∀ (x₀ : M₀) (x₂ : M₂),
        let _ := sliceFiberRiemannianBundle I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
        let _ := sliceFiberRiemannianBundle_isContMDiff I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
        IsTotallyUmbilicalSubmanifold I₁ I_N (φ ∘ sliceFiber₁ x₀ x₂)
          (fun x₁ ↦ -mfderiv I_prod I_N φ (sliceFiber₁ x₀ x₂ x₁)
            (liftBase (mgradient I₀ (fun y ↦ Real.log (f₁ y))) (sliceFiber₁ x₀ x₂ x₁)))) ∧
      (∀ (x₀ : M₀) (x₁ : M₁),
        let _ := sliceFiberRiemannianBundle I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
        let _ := sliceFiberRiemannianBundle_isContMDiff I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
        IsTotallyUmbilicalSubmanifold I₂ I_N (φ ∘ sliceFiber₂ x₀ x₁)
          (fun x₂ ↦ -mfderiv I_prod I_N φ (sliceFiber₂ x₀ x₁ x₂)
            (liftBase (mgradient I₀ (fun y ↦ Real.log (f₂ y))) (sliceFiber₂ x₀ x₁ x₂)))) ∧
      IsMinimalSubmanifold I_prod I_N φ ∧
      IsMixedGeodesic I_prod I_N φ
        (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
        (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)) ∧
      (∀ (p : M_prod) (V X : TangentSpace I_prod p),
        V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
        X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
        ∀ ξ ∈ gJ.normalInvSubbundle p,
          inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V X) ξ = 0) ∧
      (∀ (p : M_prod) (V Z : TangentSpace I_prod p),
        V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
        Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
        ∀ ξ ∈ gJ.normalInvSubbundle p,
          inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V Z) ξ = 0)) := by
  let _ := instRP
  have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  have hexp (p : M_prod) := secondFundamentalFormNormSq_biwarped_expansion hbw hK gJ hdistT
    hdistPerp hdistTheta hprop hf₁ hf₁_pos hf₂ hf₂_pos p
  have ha := biwarped_base_slice_totallyGeodesic_iff hbw hφ hf₁ hf₂
  have hb₁ := biwarped_fiber1_slice_totallyUmbilical_iff hbw hφ hf₁ hf₁_pos hf₂
  have hb₂ := biwarped_fiber2_slice_totallyUmbilical_iff hbw hφ hf₁ hf₂ hf₂_pos
  refine ⟨fun heq ↦ ?_, fun h p ↦ ?_⟩
  · intro _
    have h6 : ∀ p : M_prod,
        (∀ U V, U ∈ baseDistribution p → V ∈ baseDistribution p →
          manifoldSecondFundamentalForm I_prod I_N φ p U V = 0) ∧
        (∀ X Y, X ∈ fiber₁Distribution p → Y ∈ fiber₁Distribution p →
          manifoldSecondFundamentalForm I_prod I_N φ p X Y = 0) ∧
        (∀ Z W, Z ∈ fiber₂Distribution p → W ∈ fiber₂Distribution p →
          manifoldSecondFundamentalForm I_prod I_N φ p Z W = 0) ∧
        (∀ X Z, X ∈ fiber₁Distribution p → Z ∈ fiber₂Distribution p →
          manifoldSecondFundamentalForm I_prod I_N φ p X Z = 0) ∧
        (∀ V X, V ∈ baseDistribution p → X ∈ fiber₁Distribution p →
          ∀ ξ ∈ gJ.normalInvSubbundle p,
            inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V X) ξ = 0) ∧
        (∀ V Z, V ∈ baseDistribution p → Z ∈ fiber₂Distribution p →
          ∀ ξ ∈ gJ.normalInvSubbundle p,
            inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V Z) ξ = 0) := fun p ↦ by
      obtain ⟨rem, _, hrem0, hnorm⟩ := hexp p
      have hrem : rem = 0 := by linarith [(heq p).trans rfl]
      exact hrem0.mp hrem
    have hTT : IsDistGeodesic I_prod I_N φ (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)) :=
      fun p ↦ (h6 p).1
    have hPP : IsDistGeodesic I_prod I_N φ (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)) :=
      fun p ↦ (h6 p).2.1
    have hΘΘ : IsDistGeodesic I_prod I_N φ (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)) :=
      fun p ↦ (h6 p).2.2.1
    exact ⟨ha.mpr hTT, hb₁.mpr hPP, hb₂.mpr hΘΘ,
      biwarped_minimal_of_diag_vanishing gJ hdistT hdistPerp hdistTheta hTT hPP hΘΘ,
      fun p ↦ (h6 p).2.2.2.1, fun p ↦ (h6 p).2.2.2.2.1, fun p ↦ (h6 p).2.2.2.2.2⟩
  · rcases h with ⟨ha', hb₁', hb₂', _, hd', hTP', hTΘ'⟩
    obtain ⟨rem, _, hrem0, hnorm⟩ := hexp p
    have hTT := ha.mp ha'
    have hPP := hb₁.mp hb₁'
    have hΘΘ := hb₂.mp hb₂'
    have hrem : rem = 0 :=
      hrem0.mpr ⟨hTT p, hPP p, hΘΘ p, hd' p, hTP' p, hTΘ' p⟩
    linarith

/-- **Theorem 6.2 Equality Characterization when `𝒟̄^T = {0}`**:
Under `∀ p, gJ.normalInvSubbundle p = ⊥`, equality holds identically in Eq. (6.1) if and only
if the printed conditions **a)–d)** hold (`M_T` totally geodesic, `M_⊥` and `M_θ` totally
umbilical with mean curvature `-∇(ln f₁)` and `-∇(ln f₂)`, `M` minimal, and `(𝒟^⊥, 𝒟^θ)`-mixed
geodesic). -/
theorem chen_biwarped_equality_iff_of_normalInvSubbundle_eq_bot
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hprop : gJ.IsProper)
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀)
    (hInv : ∀ p : M_prod, gJ.normalInvSubbundle p = ⊥) :
    (let _ := instRP
    ∀ p : M_prod, secondFundamentalFormNormSq I_prod I_N φ p =
      2 * ((Module.finrank ℝ (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : ℝ) *
            ‖mgradient I₀ (fun y ↦ Real.log (f₁ y)) p.1‖ ^ 2 +
          (Module.finrank ℝ (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : ℝ) *
            ((Real.sin (gJ.slantAngle p))⁻¹ ^ 2 +
              (Real.cos (gJ.slantAngle p) / Real.sin (gJ.slantAngle p)) ^ 2) *
            ‖mgradient I₀ (fun y ↦ Real.log (f₂ y)) p.1‖ ^ 2)) ↔
      (let _ := instRP
      (∀ (x₁ : M₁) (x₂ : M₂), IsTotallyGeodesicSubmanifold I₀ I_N (φ ∘ sliceBase x₁ x₂)) ∧
      (∀ (x₀ : M₀) (x₂ : M₂),
        let _ := sliceFiberRiemannianBundle I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
        let _ := sliceFiberRiemannianBundle_isContMDiff I₁ instR₁ instCR₁ (f₁ x₀) (hf₁_pos x₀)
        IsTotallyUmbilicalSubmanifold I₁ I_N (φ ∘ sliceFiber₁ x₀ x₂)
          (fun x₁ ↦ -mfderiv I_prod I_N φ (sliceFiber₁ x₀ x₂ x₁)
            (liftBase (mgradient I₀ (fun y ↦ Real.log (f₁ y))) (sliceFiber₁ x₀ x₂ x₁)))) ∧
      (∀ (x₀ : M₀) (x₁ : M₁),
        let _ := sliceFiberRiemannianBundle I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
        let _ := sliceFiberRiemannianBundle_isContMDiff I₂ instR₂ instCR₂ (f₂ x₀) (hf₂_pos x₀)
        IsTotallyUmbilicalSubmanifold I₂ I_N (φ ∘ sliceFiber₂ x₀ x₁)
          (fun x₂ ↦ -mfderiv I_prod I_N φ (sliceFiber₂ x₀ x₁ x₂)
            (liftBase (mgradient I₀ (fun y ↦ Real.log (f₂ y))) (sliceFiber₂ x₀ x₁ x₂)))) ∧
      IsMinimalSubmanifold I_prod I_N φ ∧
      IsMixedGeodesic I_prod I_N φ
        (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
        (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))) := by
  let _ := instRP
  have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  have hmain := chen_biwarped_equality_iff hbw hK gJ hdistT hdistPerp hdistTheta hprop
    hf₁ hf₁_pos hf₂ hf₂_pos
  refine hmain.trans ⟨fun h ↦ by
      intro _
      rcases h with ⟨ha, hb₁, hb₂, hc, hd, _, _⟩
      exact ⟨ha, hb₁, hb₂, hc, hd⟩,
    fun h ↦ by
      intro _
      rcases h with ⟨ha, hb₁, hb₂, hc, hd⟩
      refine ⟨ha, hb₁, hb₂, hc, hd, fun p _ _ _ _ ξ hξ ↦ ?_,
        fun p _ _ _ _ ξ hξ ↦ ?_⟩ <;>
      · rw [hInv p, Submodule.mem_bot] at hξ
        rw [hξ, inner_zero_right]⟩

end SlicesAndEquality

end Papers.arxiv_1611_08469

end
