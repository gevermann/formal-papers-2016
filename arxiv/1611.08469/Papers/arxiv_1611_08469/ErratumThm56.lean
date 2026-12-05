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
public import Papers.arxiv_1611_08469.ErratumCor41

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame

/-!
# Explicit Counterexample for Theorem 5.7 When `𝒟^θ = {0}` (`arXiv:1611.08469v1`)

In `main.tex` (`lines 295–296`), a generalized `J`-induced
submanifold of order 1 is defined to be *proper* if `𝒟^T ≠ {0}`, `𝒟^⊥ ≠ {0}`, and
`θ(p) ∈ (0, π / 2)` for all `p ∈ M`, omitting the non-degeneracy condition `𝒟^θ ≠ {0}`. Theorem 5.7
(`lines 812–815`) then asserts that a biwarped product *proper* generalized `J`-induced submanifold
of order 1 with `𝒟̄^T = {0}` is locally trivial iff it is `(𝒟^T, 𝒟^⊥)`-mixed geodesic and
`(𝒟^T, 𝒟^θ)`-mixed geodesic. In the converse proof (`line 857`), Eq. (5.27) gives
`sin² θ · JV(ln σ) · g(Z, W) = 0` for `Z, W ∈ 𝒟^θ`, from which `JV(ln σ) = 0` only follows when
`𝒟^θ ≠ {0}` (`hTheta_ne` in `isTrivialBiwarpedProduct_iff_mixedGeodesic`).

This module constructs a global non-trivial biwarped product `ℝ² ×_1 ℝ¹ ×_σ ℝ⁰ → ℂ²` satisfying
every printed hypothesis of Theorem 5.7 (`IsProper` verbatim as printed, `𝒟̄^T = {0}`, and both
mixed-geodesic conditions) while `𝒟^θ = {0}` and `σ(u, v) = √(1 + u² + v²)` is non-constant
(`erratum_thm56_counterexample`).

## Main declarations

- `Papers.arxiv_1611_08469.Thm56M`, `Papers.arxiv_1611_08469.thm56Embedding`,
  `Papers.arxiv_1611_08469.thm56_isBiwarpedProduct`,
  `Papers.arxiv_1611_08469.thm56_isIsometricImmersion`,
  `Papers.arxiv_1611_08469.thm56_generalizedJInduced`,
  `Papers.arxiv_1611_08469.thm56_isProper`: global non-trivial biwarped product generalized
  `J`-induced submanifold of order 1 in `ℂ²` with `M_θ = ℝ⁰` (`𝒟^θ = {0}`).
- `Papers.arxiv_1611_08469.erratum_thm56_counterexample`: verifies all printed hypotheses of
  Theorem 5.7 while `¬IsTrivialBiwarpedProduct`.

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Sections 3 & 5):

- Printed `proper` definition (`lines 295–296`) vs. Theorem 5.7 (`lines 812–815, 857`):
  `erratum_thm56_counterexample` (compare `isTrivialBiwarpedProduct_iff_mixedGeodesic` in
  `SecondFundamentalFormLemmas.lean`).

## Formalization notes

Printed Theorem 5.7 (`main.tex` lines 812–815) fails in the `(⇐)` direction when `𝒟^θ = {0}`,
because `main.tex` lines 295–296 omit `𝒟^θ ≠ {0}` from the definition of *proper*. See
`README.md` (`## Formalization Notes`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

section Thm56Counterexample

/-- Base holomorphic manifold `M_T = ℝ²` (`(u, v)`). -/
abbrev Thm56Base := EuclideanSpace ℝ (Fin 2)

/-- Model with corners on `Thm56Base`. -/
abbrev thm56BaseI : ModelWithCorners ℝ Thm56Base Thm56Base := 𝓘(ℝ, Thm56Base)

/-- First fiber `M_⊥ = ℝ¹` (`x`), totally real. -/
abbrev Thm56Fiber1 := EuclideanSpace ℝ (Fin 1)

/-- Model with corners on `Thm56Fiber1`. -/
abbrev thm56Fiber1I : ModelWithCorners ℝ Thm56Fiber1 Thm56Fiber1 := 𝓘(ℝ, Thm56Fiber1)

/-- Degenerate second fiber `M_θ = ℝ⁰`, giving `𝒟^θ = {0}`. -/
abbrev Thm56Fiber2 := EuclideanSpace ℝ (Fin 0)

/-- Model with corners on `Thm56Fiber2`. -/
abbrev thm56Fiber2I : ModelWithCorners ℝ Thm56Fiber2 Thm56Fiber2 := 𝓘(ℝ, Thm56Fiber2)

/-- Global product manifold `M = ℝ² × (ℝ¹ × ℝ⁰)`. -/
abbrev Thm56M := Thm56Base × (Thm56Fiber1 × Thm56Fiber2)

/-- Product model with corners on `Thm56M`. -/
abbrev thm56I := thm56BaseI.prod (thm56Fiber1I.prod thm56Fiber2I)

/-- Non-constant second warping function `σ(u, v) = √(1 + u² + v²)`. -/
@[expose] def thm56_f₂ (p : Thm56Base) : ℝ :=
  Real.sqrt (1 + p 0 ^ 2 + p 1 ^ 2)

theorem thm56_f₂_pos (p : Thm56Base) : 0 < thm56_f₂ p := by
  apply Real.sqrt_pos.mpr; positivity

theorem thm56_f₂_contMDiff : ContMDiff thm56BaseI 𝓘(ℝ) ∞ thm56_f₂ := by
  have hu : ContDiff ℝ ∞ (fun y : Thm56Base ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hv : ContDiff ℝ ∞ (fun y : Thm56Base ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hs : ContDiff ℝ ∞ (fun y : Thm56Base ↦ 1 + y 0 ^ 2 + y 1 ^ 2) :=
    (contDiff_const.add (hu.pow 2)).add (hv.pow 2)
  exact (hs.sqrt fun y ↦ by positivity).contMDiff

/-- Local biwarped product `RiemannianBundle` on `Thm56M` with `f₁ ≡ 1` and `f₂ = σ`. -/
@[reducible] def thm56RiemannianBundle :
    RiemannianBundle (fun q : Thm56M ↦ TangentSpace thm56I q) :=
  ⟨biwarpedProdRiemannianMetric (I₀ := thm56BaseI) (I₁ := thm56Fiber1I)
    (I₂ := thm56Fiber2I) RiemannianBundle.g
    (fun _ ↦ (1 : ℝ)) thm56_f₂
    (fun _ ↦ one_ne_zero) (fun p ↦ (thm56_f₂_pos p).ne')
    RiemannianBundle.g RiemannianBundle.g⟩

/-- `Thm56M` carries the biwarped product metric `ℝ² ×_1 ℝ¹ ×_σ ℝ⁰`. -/
theorem thm56_isBiwarpedProduct :
    let _ := thm56RiemannianBundle
    IsBiwarpedProduct thm56BaseI thm56Fiber1I thm56Fiber2I
      Thm56Base Thm56Fiber1 Thm56Fiber2 (fun _ ↦ (1 : ℝ)) thm56_f₂ := by
  let _ := thm56RiemannianBundle
  refine ⟨fun q v w ↦ ?_⟩
  change (biwarpedProdRiemannianMetric _ _ _ _ _ _ _).inner q v w = _
  rw [biwarpedProdRiemannianMetric_inner]; rfl

/-- Smoothness (`C^∞`) of `thm56RiemannianBundle`. -/
theorem thm56RiemannianBundle_isContMDiff :
    let _ := thm56RiemannianBundle
    IsContMDiffRiemannianBundle thm56I ∞
      (Thm56Base × (Thm56Fiber1 × Thm56Fiber2))
      (fun q : Thm56M ↦ TangentSpace thm56I q) :=
  let _ := thm56RiemannianBundle
  thm56_isBiwarpedProduct.isContMDiffRiemannianBundle
    contMDiff_const (fun _ ↦ one_ne_zero)
    thm56_f₂_contMDiff (fun p ↦ (thm56_f₂_pos p).ne')

/-- The biwarped product on `Thm56M` is non-trivial (`dσ ≠ 0` at `(1, 0)`). -/
theorem thm56_not_trivial :
    ¬IsTrivialBiwarpedProduct (I₀ := thm56BaseI) (fun _ ↦ (1 : ℝ)) thm56_f₂ := by
  intro htriv
  let p₀ : Thm56Base := WithLp.toLp 2 ![1, 0]
  let e₀_vec : Thm56Base := WithLp.toLp 2 ![1, 0]
  let e₀ : TangentSpace thm56BaseI p₀ := (tangentSpaceCastModel thm56BaseI p₀).symm e₀_vec
  have h2 := (htriv p₀ e₀).2
  have hc0 : HasFDerivAt (fun y : Thm56Base ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hc1 : HasFDerivAt (fun y : Thm56Base ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsum : HasFDerivAt (fun y : Thm56Base ↦ 1 + y 0 ^ 2 + y 1 ^ 2)
      ((2 * p₀ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * p₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p₀ := by
    refine (((hasFDerivAt_const (1 : ℝ) p₀).add (hc0.pow 2)).add (hc1.pow 2)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [two_mul]
  have hsqrt := hsum.sqrt (by positivity)
  rw [mvfderiv_apply_eq_mfderiv_apply] at h2
  have hmf : (mfderiv thm56BaseI 𝓘(ℝ, ℝ) thm56_f₂ p₀ e₀ : ℝ) =
      (1 / (2 * Real.sqrt (1 + p₀ 0 ^ 2 + p₀ 1 ^ 2))) *
        (2 * p₀ 0 * e₀_vec 0 + 2 * p₀ 1 * e₀_vec 1) := by
    have heq : (mfderiv thm56BaseI 𝓘(ℝ, ℝ) thm56_f₂ p₀ e₀ : ℝ) = _ :=
      congrArg (fun L : TangentSpace thm56BaseI p₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (thm56_f₂ p₀) ↦
        (L e₀ : ℝ)) hsqrt.hasMFDerivAt.mfderiv
    rw [heq]
    change (((1 / (2 * Real.sqrt (1 + p₀ 0 ^ 2 + p₀ 1 ^ 2))) •
      ((2 * p₀ 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * p₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) e₀_vec : ℝ) = _
    simp only [smul_apply, add_apply, smul_eq_mul]
    rfl
  rw [hmf] at h2
  dsimp only [p₀, e₀_vec] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  norm_num at h2

private def thm56RawLinear : Thm56M →ₗ[ℝ] EuclideanComplexAmb 2 where
  toFun q := WithLp.toLp 2 ![⟨q.1 0, q.1 1⟩, ⟨q.2.1 0, 0⟩]
  map_add' _ _ := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨Complex.ext (by simp) (by simp), Complex.ext (by simp) (by simp)⟩)
  map_smul' c q := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨Complex.ext (by simp) (by simp), Complex.ext (by simp) (by simp)⟩)

private def thm56LinearMap : Thm56M →L[ℝ] EuclideanComplexAmb 2 :=
  thm56RawLinear.toContinuousLinearMap

private lemma thm56LinearMap_apply (q : Thm56M) :
    thm56LinearMap q = WithLp.toLp 2 ![⟨q.1 0, q.1 1⟩, ⟨q.2.1 0, 0⟩] := by
  simp [thm56LinearMap, thm56RawLinear]

/-- Global totally geodesic isometric immersion `φ : ℝ² × (ℝ¹ × ℝ⁰) → ℂ²`,
`φ((u, v), (x, _)) = (u + iv, x)`. -/
def thm56Embedding (q : Thm56M) : EuclideanComplexAmb 2 :=
  thm56LinearMap q

private lemma thm56_hasMFDerivAt_id (q : Thm56M) :
    HasMFDerivAt thm56I 𝓘(ℝ, Thm56M) id q (ContinuousLinearMap.id ℝ Thm56M) := by
  have hsnd := hasMFDerivAt_snd (I := thm56BaseI) (I' := thm56Fiber1I.prod thm56Fiber2I) q
  have h := (hasMFDerivAt_fst (I := thm56BaseI) (I' := thm56Fiber1I.prod thm56Fiber2I) q).prodMk
    (((hasMFDerivAt_fst (I := thm56Fiber1I) (I' := thm56Fiber2I) q.2).comp q hsnd).prodMk
      ((hasMFDerivAt_snd (I := thm56Fiber1I) (I' := thm56Fiber2I) q.2).comp q hsnd))
  have hclm : ∀ (f' : TangentSpace thm56I q →L[ℝ] TangentSpace 𝓘(ℝ, Thm56M) q),
      HasMFDerivAt thm56I 𝓘(ℝ, Thm56M) id q f' → (∀ v, f' v = v) →
      HasMFDerivAt thm56I 𝓘(ℝ, Thm56M) id q (ContinuousLinearMap.id ℝ Thm56M) :=
    fun f' hf' heq ↦ (ContinuousLinearMap.ext heq : f' = ContinuousLinearMap.id ℝ Thm56M) ▸ hf'
  exact hclm _ h fun _ ↦ rfl

private lemma thm56_embedding_contDiff : ContDiff ℝ ∞ thm56Embedding :=
  thm56LinearMap.contDiff

theorem thm56_contMDiff : ContMDiff thm56I (euclideanComplexAmbI 2) ∞ thm56Embedding := by
  have hid : ContMDiff thm56I 𝓘(ℝ, Thm56M) ∞ (id : Thm56M → Thm56M) :=
    contMDiff_fst.prodMk_space
      ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd))
  exact thm56_embedding_contDiff.contMDiff.comp hid

private lemma thm56_fromTangentSpace_mfderiv (q : Thm56M) (ξ : TangentSpace thm56I q) :
    NormedSpace.fromTangentSpace (thm56Embedding q)
        (mfderiv thm56I (euclideanComplexAmbI 2) thm56Embedding q ξ) =
      thm56LinearMap (tangentSpaceCastModel thm56I q ξ) := by
  have htot : HasMFDerivAt thm56I (euclideanComplexAmbI 2) (thm56Embedding ∘ id) q _ :=
    thm56LinearMap.hasFDerivAt.differentiableAt.mdifferentiableAt.hasMFDerivAt.comp q
      (thm56_hasMFDerivAt_id q)
  change NormedSpace.fromTangentSpace (thm56Embedding q)
      (mfderiv thm56I (euclideanComplexAmbI 2) (thm56Embedding ∘ id) q ξ) = _
  rw [htot.mfderiv, mfderiv_eq_fderiv, thm56LinearMap.fderiv]
  rfl

private lemma thm56_tripleTangentEquiv_apply (q : Thm56M) (ξ : TangentSpace thm56I q) :
    tripleTangentEquiv q ξ = ξ := by
  simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]; rfl

private lemma thm56_tangentSpace_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : E) (u v : TangentSpace 𝓘(ℝ, E) p) :
    inner ℝ u v =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, E) p u) (tangentSpaceCastModel 𝓘(ℝ, E) p v) :=
  rfl

private lemma thm56_biwarped_inner_eq (q : Thm56M) (ξ η : TangentSpace thm56I q) :
    let _ := thm56RiemannianBundle
    inner ℝ ξ η = (ξ.1 0 * η.1 0 + ξ.1 1 * η.1 1) + ξ.2.1 0 * η.2.1 0 := by
  intro _
  rw [thm56_isBiwarpedProduct.inner_eq]
  have h0 : inner ℝ (tripleTangentEquiv q ξ).1 (tripleTangentEquiv q η).1 =
      ξ.1 0 * η.1 0 + ξ.1 1 * η.1 1 := by
    rw [thm56_tangentSpace_inner q.1]
    have hξ : tangentSpaceCastModel thm56BaseI q.1 (tripleTangentEquiv q ξ).1 =
        (ξ.1 : Thm56Base) :=
      congrArg (fun t : TangentSpace thm56BaseI q.1 × _ ↦
          tangentSpaceCastModel thm56BaseI q.1 t.1)
        (thm56_tripleTangentEquiv_apply q ξ)
    have hη : tangentSpaceCastModel thm56BaseI q.1 (tripleTangentEquiv q η).1 =
        (η.1 : Thm56Base) :=
      congrArg (fun t : TangentSpace thm56BaseI q.1 × _ ↦
          tangentSpaceCastModel thm56BaseI q.1 t.1)
        (thm56_tripleTangentEquiv_apply q η)
    rw [hξ, hη]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have h1 : inner ℝ (tripleTangentEquiv q ξ).2.1 (tripleTangentEquiv q η).2.1 =
      ξ.2.1 0 * η.2.1 0 := by
    rw [thm56_tangentSpace_inner q.2.1]
    have hξ : tangentSpaceCastModel thm56Fiber1I q.2.1 (tripleTangentEquiv q ξ).2.1 =
        (ξ.2.1 : Thm56Fiber1) :=
      congrArg (fun t : _ × TangentSpace thm56Fiber1I q.2.1 × _ ↦
          tangentSpaceCastModel thm56Fiber1I q.2.1 t.2.1)
        (thm56_tripleTangentEquiv_apply q ξ)
    have hη : tangentSpaceCastModel thm56Fiber1I q.2.1 (tripleTangentEquiv q η).2.1 =
        (η.2.1 : Thm56Fiber1) :=
      congrArg (fun t : _ × TangentSpace thm56Fiber1I q.2.1 × _ ↦
          tangentSpaceCastModel thm56Fiber1I q.2.1 t.2.1)
        (thm56_tripleTangentEquiv_apply q η)
    rw [hξ, hη]
    simp [PiLp.inner_apply, mul_comm]
  have h2 : inner ℝ (tripleTangentEquiv q ξ).2.2 (tripleTangentEquiv q η).2.2 = 0 := by
    rw [thm56_tangentSpace_inner q.2.2]
    simp [PiLp.inner_apply]
  rw [h0, h1, h2]; ring

/-- `thm56Embedding` is a `C²` isometric immersion of `ℝ² ×_1 ℝ¹ ×_σ ℝ⁰` into `ℂ²`. -/
theorem thm56_isIsometricImmersion :
    let _ := thm56RiemannianBundle
    IsIsometricImmersion thm56I (euclideanComplexAmbI 2) 2 thm56Embedding := by
  let _ := thm56RiemannianBundle
  have hiso : ∀ (q : Thm56M) (ξ η : TangentSpace thm56I q),
      inner ℝ (mfderiv thm56I (euclideanComplexAmbI 2) thm56Embedding q ξ)
        (mfderiv thm56I (euclideanComplexAmbI 2) thm56Embedding q η) = inner ℝ ξ η := by
    intro q ξ η
    change inner ℝ (NormedSpace.fromTangentSpace (thm56Embedding q)
        (mfderiv thm56I (euclideanComplexAmbI 2) thm56Embedding q ξ))
      (NormedSpace.fromTangentSpace (thm56Embedding q)
        (mfderiv thm56I (euclideanComplexAmbI 2) thm56Embedding q η)) = inner ℝ ξ η
    rw [thm56_fromTangentSpace_mfderiv q ξ, thm56_fromTangentSpace_mfderiv q η,
      thm56LinearMap_apply, thm56LinearMap_apply,
      euclideanComplex_inner_amb 2, Fin.sum_univ_two, thm56_biwarped_inner_eq q ξ η]
    change (ξ.1 0 * η.1 0 + ξ.1 1 * η.1 1) + (ξ.2.1 0 * η.2.1 0 + 0 * 0) = _
    ring
  exact (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by norm_num)).mpr
    ⟨thm56_contMDiff.of_le (by simp), hiso⟩

/-- `thm56Embedding` gives a generalized `J`-induced submanifold of order 1 with `𝒟^θ = {0}`
and slant angle `π / 4`. -/
def thm56_generalizedJInduced :
    let _ := thm56RiemannianBundle
    GeneralizedJInducedOrderOne thm56_isIsometricImmersion (euclideanComplexJ 2) :=
  let _ := thm56RiemannianBundle
  { distT := baseDistribution (I₀ := thm56BaseI) (I₁ := thm56Fiber1I) (I₂ := thm56Fiber2I)
    distPerp := fiber₁Distribution (I₀ := thm56BaseI) (I₁ := thm56Fiber1I) (I₂ := thm56Fiber2I)
    distTheta := fiber₂Distribution (I₀ := thm56BaseI) (I₁ := thm56Fiber1I) (I₂ := thm56Fiber2I)
    slantAngle := fun _ ↦ Real.pi / 4
    distT_holomorphic := by
      rw [isHolomorphicDist_iff]
      intro q ξ ⟨hξ1, hξ2⟩
      rw [thm56_tripleTangentEquiv_apply] at hξ1 hξ2
      let η : TangentSpace thm56I q := (WithLp.toLp 2 ![-ξ.1 1, ξ.1 0], (0, 0))
      refine ⟨η, ⟨(congrArg (fun t ↦ t.2.1) (thm56_tripleTangentEquiv_apply q _)).trans rfl,
        (congrArg (fun t ↦ t.2.2) (thm56_tripleTangentEquiv_apply q _)).trans rfl⟩, ?_⟩
      apply (NormedSpace.fromTangentSpace (thm56Embedding q)).injective
      rw [euclideanComplexJ_apply, thm56_fromTangentSpace_mfderiv q ξ,
        thm56_fromTangentSpace_mfderiv q η, thm56LinearMap_apply, thm56LinearMap_apply,
        euclideanComplex_smul_I_toLp]
      apply PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · change Complex.I * ⟨ξ.1 0, ξ.1 1⟩ = ⟨-ξ.1 1, ξ.1 0⟩
        exact Complex.ext (by simp) (by simp)
      · have hx : ξ.2.1 0 = 0 := congrArg (fun t : Thm56Fiber1 ↦ t 0) hξ1
        change Complex.I * ⟨ξ.2.1 0, 0⟩ = ⟨0, 0⟩
        rw [hx]; exact Complex.ext (by simp) (by simp)
    distPerp_totallyReal := by
      rw [isTotallyRealDist_iff]
      intro q ξ ⟨hξ0, hξ2⟩
      rw [thm56_tripleTangentEquiv_apply] at hξ0 hξ2
      rw [mem_normalSpace_iff]; intro η
      change inner ℝ (NormedSpace.fromTangentSpace (thm56Embedding q)
          (mfderiv thm56I (euclideanComplexAmbI 2) thm56Embedding q η))
        (NormedSpace.fromTangentSpace (thm56Embedding q)
          (euclideanComplexJ 2 (thm56Embedding q)
            (mfderiv thm56I (euclideanComplexAmbI 2) thm56Embedding q ξ))) = 0
      rw [euclideanComplexJ_apply, thm56_fromTangentSpace_mfderiv q η,
        thm56_fromTangentSpace_mfderiv q ξ, thm56LinearMap_apply, thm56LinearMap_apply,
        euclideanComplex_smul_I_toLp, euclideanComplex_inner_amb 2, Fin.sum_univ_two]
      have h00 : ξ.1 0 = 0 := congrArg (fun t : Thm56Base ↦ t 0) hξ0
      have h01 : ξ.1 1 = 0 := congrArg (fun t : Thm56Base ↦ t 1) hξ0
      change (η.1 0 * (Complex.I * ⟨ξ.1 0, ξ.1 1⟩).re +
          η.1 1 * (Complex.I * ⟨ξ.1 0, ξ.1 1⟩).im) +
        (η.2.1 0 * (Complex.I * ⟨ξ.2.1 0, 0⟩).re +
          (0 : ℝ) * (Complex.I * ⟨ξ.2.1 0, 0⟩).im) = 0
      rw [h00, h01]; simp
    distTheta_pointwiseSlant := by
      rw [isPointwiseSlantDist_iff thm56I (euclideanComplexAmbI 2) thm56_isIsometricImmersion
        (euclideanComplexJ 2) _ _]
      intro q ξ ⟨hξ0, hξ1⟩
      rw [thm56_tripleTangentEquiv_apply] at hξ0 hξ1
      let _ : Subsingleton (TangentSpace thm56Fiber2I q.2.2) :=
        (tangentSpaceCastModel thm56Fiber2I q.2.2).toEquiv.subsingleton
      have hξ_zero : ξ = 0 := Prod.ext hξ0 (Prod.ext hξ1 (Subsingleton.elim _ 0))
      rw [hξ_zero, map_zero, map_zero, smul_zero]
    orthogonal_T_perp := fun q u v hu hv ↦
      thm56_isBiwarpedProduct.inner_eq_zero_of_base_fiber₁ hu hv
    orthogonal_T_theta := fun q u v hu hv ↦
      thm56_isBiwarpedProduct.inner_eq_zero_of_base_fiber₂ hu hv
    orthogonal_perp_theta := fun q u v hu hv ↦
      thm56_isBiwarpedProduct.inner_eq_zero_of_fiber₁_fiber₂ hu hv
    sup_eq_top := by
      intro q; ext ξ; simp only [Submodule.mem_sup, Submodule.mem_top]
      let _ : Subsingleton (TangentSpace thm56Fiber2I q.2.2) :=
        (tangentSpaceCastModel thm56Fiber2I q.2.2).toEquiv.subsingleton
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨(ξ.1, (0, 0)) + (0, (ξ.2.1, 0)),
        ⟨_, ⟨(congrArg (fun t ↦ t.2.1) (thm56_tripleTangentEquiv_apply q _)).trans rfl,
          (congrArg (fun t ↦ t.2.2) (thm56_tripleTangentEquiv_apply q _)).trans rfl⟩,
          _, ⟨(congrArg (fun t ↦ t.1) (thm56_tripleTangentEquiv_apply q _)).trans rfl,
          (congrArg (fun t ↦ t.2.2) (thm56_tripleTangentEquiv_apply q _)).trans rfl⟩, rfl⟩,
        (0, (0, ξ.2.2)),
        ⟨(congrArg (fun t ↦ t.1) (thm56_tripleTangentEquiv_apply q _)).trans rfl,
          (congrArg (fun t ↦ t.2.1) (thm56_tripleTangentEquiv_apply q _)).trans rfl⟩,
        Prod.ext (by change ξ.1 + 0 + 0 = ξ.1; simp) (Prod.ext
          (by change 0 + ξ.2.1 + 0 = ξ.2.1; simp) (Subsingleton.elim _ _))⟩⟩ }

/-- `thm56_generalizedJInduced` satisfies the printed `IsProper` definition (`main.tex`
lines 295–296): `𝒟^T ≠ {0}`, `𝒟^⊥ ≠ {0}`, and `θ ≡ π / 4 ∈ (0, π / 2)` (even though `𝒟^θ = {0}`).
-/
theorem thm56_isProper :
    let _ := thm56RiemannianBundle
    GeneralizedJInducedOrderOne.IsProper thm56_generalizedJInduced := by
  let _ := thm56RiemannianBundle
  refine ⟨⟨0, fun hbot ↦ ?_⟩, ⟨0, fun hbot ↦ ?_⟩, fun _ ↦ ?_⟩
  · let v₀ : TangentSpace thm56I (0 : Thm56M) := (WithLp.toLp 2 ![1, 0], (0, 0))
    let _ : Subsingleton (TangentSpace thm56Fiber2I (0 : Thm56M).2.2) :=
      (tangentSpaceCastModel thm56Fiber2I _).toEquiv.subsingleton
    have hv₀_mem : v₀ ∈ thm56_generalizedJInduced.distT (0 : Thm56M) :=
      ⟨(congrArg (fun t ↦ t.2.1) (thm56_tripleTangentEquiv_apply 0 v₀)).trans rfl,
        (congrArg (fun t ↦ t.2.2) (thm56_tripleTangentEquiv_apply 0 v₀)).trans
          (Subsingleton.elim _ _)⟩
    have hv₀ : v₀ = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ hv₀_mem)
    have h0 : (1 : ℝ) = 0 := congrArg (fun t : TangentSpace thm56I 0 ↦ t.1 0) hv₀
    norm_num at h0
  · let w₀ : TangentSpace thm56I (0 : Thm56M) := (0, (WithLp.toLp 2 ![1], 0))
    let _ : Subsingleton (TangentSpace thm56Fiber2I (0 : Thm56M).2.2) :=
      (tangentSpaceCastModel thm56Fiber2I _).toEquiv.subsingleton
    have hw₀_mem : w₀ ∈ thm56_generalizedJInduced.distPerp (0 : Thm56M) :=
      ⟨(congrArg (fun t ↦ t.1) (thm56_tripleTangentEquiv_apply 0 w₀)).trans rfl,
        (congrArg (fun t ↦ t.2.2) (thm56_tripleTangentEquiv_apply 0 w₀)).trans
          (Subsingleton.elim _ _)⟩
    have hw₀ : w₀ = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ hw₀_mem)
    have h0 : (1 : ℝ) = 0 := congrArg (fun t : TangentSpace thm56I 0 ↦ t.2.1 0) hw₀
    norm_num at h0
  · change 0 < Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩

private lemma thm56Amb_christoffelMap_eq_zero (x w v : EuclideanComplexAmb 2) :
    christoffelMap (Module.finBasis ℝ (EuclideanComplexAmb 2))
      ((leviCivitaConnection (euclideanComplexAmbI 2)
        (EuclideanComplexAmb 2)).isCovariantDerivativeOn
        (s := (trivializationAt (EuclideanComplexAmb 2)
          (TangentSpace (euclideanComplexAmbI 2)) x).baseSet))
      x w v = 0 := by
  let w' : TangentSpace (euclideanComplexAmbI 2) x := w
  let v' : TangentSpace (euclideanComplexAmbI 2) x := v
  have htriv (a y : EuclideanComplexAmb 2) :
      (trivializationAt (EuclideanComplexAmb 2) (TangentSpace (euclideanComplexAmbI 2)) x).symm
        y a = (tangentSpaceCastModel (euclideanComplexAmbI 2) y).symm a := by
    let C : TangentSpace (euclideanComplexAmbI 2) y :=
      (tangentSpaceCastModel (euclideanComplexAmbI 2) y).symm a
    have hy : y ∈ (trivializationAt (EuclideanComplexAmb 2)
        (TangentSpace (euclideanComplexAmbI 2)) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]; trivial
    have hval : trivializationAt (EuclideanComplexAmb 2)
        (TangentSpace (euclideanComplexAmbI 2)) x ⟨y, C⟩ = (y, a) := by
      rw [TangentBundle.trivializationAt_apply]; simp [C, chartAt_self_eq, fderivWithin_univ]; rfl
    exact (congrArg (fun p ↦ (trivializationAt (EuclideanComplexAmb 2)
        (TangentSpace (euclideanComplexAmbI 2)) x).symm p.1 p.2) hval.symm).trans
      ((trivializationAt (EuclideanComplexAmb 2)
        (TangentSpace (euclideanComplexAmbI 2)) x).symm_apply_apply_mk hy C)
  have hext : FiberBundle.extend (EuclideanComplexAmb 2) w' = fun y ↦
      (tangentSpaceCastModel (euclideanComplexAmbI 2) y).symm
        (NormedSpace.fromTangentSpace x w') :=
    funext fun y ↦ (congrFun (TauCeti.Manifold.extend_eq_trivializationAt_symm
      (I := euclideanComplexAmbI 2) (x := x) w') y).trans (htriv _ y)
  rw [← covariantDerivative_extend_eq_christoffelMap (I := euclideanComplexAmbI 2)
    (cov := leviCivitaConnection (euclideanComplexAmbI 2) (EuclideanComplexAmb 2))
    (Module.finBasis ℝ (EuclideanComplexAmb 2)) v' w', hext]
  exact euclideanComplexAmb_covariant_const 2 x _ v'

private lemma thm56_extend_eq_const (q₀ : Thm56M) (w : TangentSpace thm56I q₀) :
    FiberBundle.extend Thm56M w = fun _ ↦ w := by
  funext q
  have htriv : trivializationAt Thm56M (TangentSpace thm56I) q₀
      ⟨q, (w : TangentSpace thm56I q)⟩ = (q, w) := by
    rw [TangentBundle.trivializationAt_apply]
    have hext : extChartAt thm56I q₀ ∘ (extChartAt thm56I q).symm = id :=
      funext fun _ ↦ Prod.ext rfl (Prod.ext rfl rfl)
    have hfderiv :
        fderivWithin ℝ (extChartAt thm56I q₀ ∘ (extChartAt thm56I q).symm)
          (Set.range thm56I) (extChartAt thm56I q q) =
          ContinuousLinearMap.id ℝ Thm56M := by
      have hrange : Set.range thm56I = Set.univ := by simp
      rw [hrange, fderivWithin_univ, hext, fderiv_id]
    dsimp only [TotalSpace.proj]; erw [hfderiv]; rfl
  rw [congrFun (TauCeti.Manifold.extend_eq_trivializationAt_symm
    (I := thm56I) (x := q₀) w) q]
  have hq : q ∈ (trivializationAt Thm56M (TangentSpace thm56I) q₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact ⟨trivial, ⟨trivial, trivial⟩⟩
  have hs := (trivializationAt Thm56M (TangentSpace thm56I) q₀).symm_apply_apply_mk hq
    (w : TangentSpace thm56I q)
  rw [htriv] at hs; exact hs

private lemma thm56_sff_eq_zero (q₀ : Thm56M) (u w : TangentSpace thm56I q₀) :
    let _ := thm56RiemannianBundle
    let _ := thm56RiemannianBundle_isContMDiff
    manifoldSecondFundamentalForm thm56I (euclideanComplexAmbI 2) thm56Embedding q₀ u w = 0 := by
  intro _ _
  let V := FiberBundle.extend Thm56M w
  have hV := FiberBundle.mdifferentiableAt_extend thm56I Thm56M w
  have hV0 : V q₀ = w := FiberBundle.extend_apply_self Thm56M w
  have hsff := manifoldSecondFundamentalForm_eq_of_section (I_M := thm56I)
    (I_N := euclideanComplexAmbI 2) (thm56_contMDiff.of_le (by simp) q₀) hV u
  change manifoldSecondFundamentalForm thm56I (euclideanComplexAmbI 2)
      thm56Embedding q₀ u (V q₀) = _ at hsff
  rw [hV0] at hsff
  have hamb0 : ambientCovDerivAlong thm56I (euclideanComplexAmbI 2) thm56Embedding V q₀ u = 0 := by
    have hcoord := continuousLinearMapAt_ambientCovDerivAlong (I_M := thm56I)
      (I_N := euclideanComplexAmbI 2) (thm56_contMDiff.of_le (by simp) q₀) hV u
    set e_N := trivializationAt (EuclideanComplexAmb 2) (TangentSpace (euclideanComplexAmbI 2))
      (thm56Embedding q₀)
    set ψ : Thm56M → EuclideanComplexAmb 2 :=
      ↑(extChartAt (euclideanComplexAmbI 2) (thm56Embedding q₀)) ∘ thm56Embedding
    have hchr : christoffelMap (Module.finBasis ℝ (EuclideanComplexAmb 2))
        ((leviCivitaConnection (euclideanComplexAmbI 2)
          (EuclideanComplexAmb 2)).isCovariantDerivativeOn (s := e_N.baseSet))
        (thm56Embedding q₀) (mvfderiv thm56I ψ q₀ (V q₀)) (mvfderiv thm56I ψ q₀ u) = 0 :=
      thm56Amb_christoffelMap_eq_zero (thm56Embedding q₀) _ _
    have hcoord0 : e_N.continuousLinearMapAt ℝ (thm56Embedding q₀)
          (ambientCovDerivAlong thm56I (euclideanComplexAmbI 2) thm56Embedding V q₀ u) =
        mvfderiv thm56I (fun y ↦ mvfderiv thm56I ψ y (V y)) q₀ u :=
      hcoord.trans (by rw [hchr, add_zero])
    have heN (v : TangentSpace (euclideanComplexAmbI 2) (thm56Embedding q₀)) :
        e_N.continuousLinearMapAt ℝ (thm56Embedding q₀) v =
          NormedSpace.fromTangentSpace (thm56Embedding q₀) v := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ _)]
      change (mfderiv (euclideanComplexAmbI 2) (euclideanComplexAmbI 2) id
        (thm56Embedding q₀)) v = _
      rw [mfderiv_id]; rfl
    have hψ : ψ = thm56Embedding := rfl
    have hfun : (fun q ↦ mvfderiv thm56I thm56Embedding q (V q)) =
        fun _ ↦ thm56LinearMap (tangentSpaceCastModel thm56I q₀ w) := funext fun q ↦ by
      rw [mvfderiv_apply_eq_mfderiv_apply]
      change NormedSpace.fromTangentSpace (thm56Embedding q)
          (mfderiv thm56I (euclideanComplexAmbI 2) thm56Embedding q (V q)) = _
      rw [show V q = w from congrFun (thm56_extend_eq_const q₀ w) q]
      exact thm56_fromTangentSpace_mfderiv q w
    rw [hψ, hfun, mvfderiv_const, zero_apply] at hcoord0
    apply (NormedSpace.fromTangentSpace (thm56Embedding q₀)).injective
    rw [← heN, hcoord0, map_zero]
  rw [hsff, hamb0, map_zero]

/-- **Counterexample for Theorem 5.7 (`main.tex` lines 295–296, 812–815, 857)**:
`thm56Embedding : ℝ² ×_1 ℝ¹ ×_σ ℝ⁰ → ℂ²` is a global **non-trivial** biwarped product
(`f₁ ≡ 1`, `σ(u, v) = √(1 + u² + v²)`, `¬IsTrivialBiwarpedProduct`) generalized `J`-induced
submanifold of order 1 satisfying the printed `IsProper` definition (`𝒟^T ≠ ⊥`, `𝒟^⊥ ≠ ⊥`,
`θ ≡ π / 4 ∈ (0, π / 2)`), `𝒟̄^T = {0}`, and both `(𝒟^T, 𝒟^⊥)`-mixed geodesicity and
`(𝒟^T, 𝒟^θ)`-mixed geodesicity, yet `𝒟^θ = {0}` everywhere (`M_θ = ℝ⁰`), refuting printed Theorem
5.7 without the omitted `𝒟^θ ≠ {0}` hypothesis (`hTheta_ne` in
`isTrivialBiwarpedProduct_iff_mixedGeodesic`). -/
theorem erratum_thm56_counterexample :
    let _ := thm56RiemannianBundle
    let _ := thm56RiemannianBundle_isContMDiff
    IsBiwarpedProduct thm56BaseI thm56Fiber1I thm56Fiber2I
      Thm56Base Thm56Fiber1 Thm56Fiber2 (fun _ ↦ (1 : ℝ)) thm56_f₂ ∧
    ¬IsTrivialBiwarpedProduct (I₀ := thm56BaseI) (fun _ ↦ (1 : ℝ)) thm56_f₂ ∧
    (euclideanComplexJ 2).IsKahlerStructure ∧
    thm56_generalizedJInduced.IsProper ∧
    (∀ p : Thm56M, thm56_generalizedJInduced.normalInvSubbundle p = ⊥) ∧
    (∀ p : Thm56M, thm56_generalizedJInduced.distTheta p = ⊥) ∧
    IsMixedGeodesic thm56I (euclideanComplexAmbI 2) thm56Embedding
      (baseDistribution (I₀ := thm56BaseI) (I₁ := thm56Fiber1I) (I₂ := thm56Fiber2I))
      (fiber₁Distribution (I₀ := thm56BaseI) (I₁ := thm56Fiber1I) (I₂ := thm56Fiber2I)) ∧
    IsMixedGeodesic thm56I (euclideanComplexAmbI 2) thm56Embedding
      (baseDistribution (I₀ := thm56BaseI) (I₁ := thm56Fiber1I) (I₂ := thm56Fiber2I))
      (fiber₂Distribution (I₀ := thm56BaseI) (I₁ := thm56Fiber1I) (I₂ := thm56Fiber2I)) ∧
    (∀ x₀, 0 < thm56_f₂ x₀) ∧ MDifferentiable thm56BaseI 𝓘(ℝ) thm56_f₂ := by
  let _ := thm56RiemannianBundle
  let _ := thm56RiemannianBundle_isContMDiff
  refine ⟨thm56_isBiwarpedProduct, thm56_not_trivial, euclideanComplexJ_isKahlerStructure 2,
    thm56_isProper, ?_, ?_, fun p u w _ _ ↦ thm56_sff_eq_zero p u w,
    fun p u w _ _ ↦ thm56_sff_eq_zero p u w, thm56_f₂_pos,
    thm56_f₂_contMDiff.mdifferentiable (by simp)⟩
  · intro p
    rw [eq_bot_iff]
    intro w hw
    have hw_norm : w ∈ normalSpace thm56I (euclideanComplexAmbI 2) thm56Embedding p := by
      rw [thm56_generalizedJInduced.normalSpace_eq_sup p]
      exact Submodule.mem_sup_right hw
    have hw_J' := thm56_generalizedJInduced.normalInvSubbundle_J_invariant
      (euclideanComplexJ_isRiemannianHermitian 2) hw
    have hw_J : euclideanComplexJ 2 (thm56Embedding p) w ∈
        normalSpace thm56I (euclideanComplexAmbI 2) thm56Embedding p := by
      rw [thm56_generalizedJInduced.normalSpace_eq_sup p]
      exact Submodule.mem_sup_right hw_J'
    have horth := (mem_normalSpace_iff thm56I (euclideanComplexAmbI 2) thm56Embedding p w).mp
      hw_norm
    have hJorth := (mem_normalSpace_iff thm56I (euclideanComplexAmbI 2) thm56Embedding p
      (euclideanComplexJ 2 (thm56Embedding p) w)).mp hw_J
    let v₁ : TangentSpace thm56I p :=
      (tangentSpaceCastModel thm56I p).symm (WithLp.toLp 2 ![1, 0], (0, 0))
    let v₂ : TangentSpace thm56I p :=
      (tangentSpaceCastModel thm56I p).symm (WithLp.toLp 2 ![0, 1], (0, 0))
    let v₃ : TangentSpace thm56I p :=
      (tangentSpaceCastModel thm56I p).symm (0, (WithLp.toLp 2 ![1], 0))
    have h1 := horth v₁
    have h2 := horth v₂
    have h3 := horth v₃
    have h4 := hJorth v₃
    change inner ℝ (NormedSpace.fromTangentSpace (thm56Embedding p)
        (mfderiv thm56I (euclideanComplexAmbI 2) thm56Embedding p v₁))
      (NormedSpace.fromTangentSpace (thm56Embedding p) w) = 0 at h1
    change inner ℝ (NormedSpace.fromTangentSpace (thm56Embedding p)
        (mfderiv thm56I (euclideanComplexAmbI 2) thm56Embedding p v₂))
      (NormedSpace.fromTangentSpace (thm56Embedding p) w) = 0 at h2
    change inner ℝ (NormedSpace.fromTangentSpace (thm56Embedding p)
        (mfderiv thm56I (euclideanComplexAmbI 2) thm56Embedding p v₃))
      (NormedSpace.fromTangentSpace (thm56Embedding p) w) = 0 at h3
    change inner ℝ (NormedSpace.fromTangentSpace (thm56Embedding p)
        (mfderiv thm56I (euclideanComplexAmbI 2) thm56Embedding p v₃))
      (NormedSpace.fromTangentSpace (thm56Embedding p)
        (euclideanComplexJ 2 (thm56Embedding p) w)) = 0 at h4
    rw [thm56_fromTangentSpace_mfderiv] at h1 h2 h3 h4
    rw [euclideanComplexJ_apply] at h4
    rw [show tangentSpaceCastModel thm56I p v₁ = (WithLp.toLp 2 ![1, 0], (0, 0)) from
      (tangentSpaceCastModel thm56I p).apply_symm_apply _] at h1
    rw [show tangentSpaceCastModel thm56I p v₂ = (WithLp.toLp 2 ![0, 1], (0, 0)) from
      (tangentSpaceCastModel thm56I p).apply_symm_apply _] at h2
    rw [show tangentSpaceCastModel thm56I p v₃ = (0, (WithLp.toLp 2 ![1], 0)) from
      (tangentSpaceCastModel thm56I p).apply_symm_apply _] at h3 h4
    rw [thm56LinearMap_apply] at h1 h2 h3 h4
    have hw0_re : (NormedSpace.fromTangentSpace (thm56Embedding p) w 0).re = 0 := by
      rw [euclideanComplex_inner_amb 2, Fin.sum_univ_two] at h1
      simpa using h1
    have hw0_im : (NormedSpace.fromTangentSpace (thm56Embedding p) w 0).im = 0 := by
      rw [euclideanComplex_inner_amb 2, Fin.sum_univ_two] at h2
      simpa using h2
    have hw1_re : (NormedSpace.fromTangentSpace (thm56Embedding p) w 1).re = 0 := by
      rw [euclideanComplex_inner_amb 2, Fin.sum_univ_two] at h3
      simpa using h3
    have hw1_im : (NormedSpace.fromTangentSpace (thm56Embedding p) w 1).im = 0 := by
      rw [euclideanComplex_inner_amb 2, Fin.sum_univ_two] at h4
      simpa [PiLp.smul_apply] using h4
    apply (NormedSpace.fromTangentSpace (thm56Embedding p)).injective
    rw [map_zero]
    exact PiLp.ext (Fin.forall_fin_two.mpr
      ⟨Complex.ext hw0_re hw0_im, Complex.ext hw1_re hw1_im⟩)
  · intro p
    rw [eq_bot_iff]
    intro ξ ⟨hξ0, hξ1⟩
    rw [thm56_tripleTangentEquiv_apply] at hξ0 hξ1
    let _ : Subsingleton (TangentSpace thm56Fiber2I p.2.2) :=
      (tangentSpaceCastModel thm56Fiber2I p.2.2).toEquiv.subsingleton
    exact Prod.ext hξ0 (Prod.ext hξ1 (Subsingleton.elim _ 0))

end Thm56Counterexample

end Papers.arxiv_1611_08469

end
