module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Mete Taştan, "Biwarped product
   submanifolds of a K\"{a}hler manifold", arXiv:1611.08469, https://arxiv.org/abs/1611.08469.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1611_08469.GeneralizedJInduced

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Integrability and Autoparallelism on Generalized $J$-Induced Submanifolds

Section 3 (Lemma 3.4, Theorems 3.5–3.6, and Remark 3.7) of Taştan (`arXiv:1611.08469v1`):
covariant derivative identities Eqs. (3.5)–(3.11) involving `𝒟^⊥`, the totally geodesic
criterion for `𝒟^T` (Theorem 3.5), the integrability criterion for `𝒟^θ` (Theorem 3.6), and
the automatic integrability of `𝒟^⊥` (Remark 3.7).

## Main declarations

- `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.inner_leviCivita_T_T_perp`,
  `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.inner_leviCivita_T_perp_theta`,
  `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.inner_leviCivita_perp_perp_T`,
  `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.inner_leviCivita_theta_theta_perp`,
  `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.inner_leviCivita_theta_perp_T`,
  `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.inner_leviCivita_perp_perp_theta`,
  `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.inner_leviCivita_perp_T_theta`:
  Lemma 3.4.
- `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.autoparallel_distT_iff`:
  Theorem 3.5.
- `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.isInvolutive_distTheta_iff`:
  Theorem 3.6.
- `Papers.arxiv_1611_08469.GeneralizedJInducedOrderOne.isInvolutive_distPerp`:
  Remark 3.7.

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 3):

- Lemma 3.4 (Eqs. (3.5)–(3.11)): `inner_leviCivita_T_T_perp`,
  `inner_leviCivita_T_perp_theta`, `inner_leviCivita_perp_perp_T`,
  `inner_leviCivita_theta_theta_perp`, `inner_leviCivita_theta_perp_T`,
  `inner_leviCivita_perp_perp_theta`, `inner_leviCivita_perp_T_theta`.
- Theorem 3.5 (Eqs. (3.12)–(3.13)): `autoparallel_distT_iff`.
- Theorem 3.6 (Eqs. (3.14)–(3.15)): `isInvolutive_distTheta_iff`.
- Remark 3.7: `isInvolutive_distPerp` (requires `cos θ ≠ 0` so `𝒟^θ` does not collapse into
  `𝒟^⊥`, matching the distinctness of slant angles in Definition 3.1).

-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

namespace GeneralizedJInducedOrderOne

section Lemma32AndIntegrability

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
  {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
  {J : SmoothAlmostComplexStructure I_N N} (gJ : GeneralizedJInducedOrderOne hφ J)
  [I_M.Boundaryless] [T2Space M]

/-- **Lemma 3.4 (i)** (Eq. (3.5)):
For `U ∈ 𝒟^T_x`, `V` a differentiable section of `𝒟^T` near `x`, and `X ∈ 𝒟^⊥_x`,
`g(∇_U V, X) = g(A_{JX} U, JV)`. -/
theorem inner_leviCivita_T_T_perp (hK : J.IsKahlerStructure) {x : M}
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x)
    (hVT : ∀ᶠ y in 𝓝 x, V y ∈ gJ.distT y)
    {U X : TangentSpace I_M x} (hX : X ∈ gJ.distPerp x) :
    inner ℝ (leviCivitaConnection I_M M V x U) X =
      inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
          (J (φ x) (mfderiv I_M I_N φ x X)) U) (slantTanOp I_M I_N hφ J x (V x)) := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x U
  have hs_nhds : geodesicInterval I_M M x U ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I_M (maximalGeodesic I_M M x U) 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  generalize hγ_def : maximalGeodesic I_M M x U = γ
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 := hγ_def ▸ hγ_diff0
  have hγ0 : γ 0 = x := hγ_def ▸ maximalGeodesic_zero x U
  rcases hγ0 with rfl
  let TV : Π y : M, TangentSpace I_M y := fun y ↦ slantTanOp I_M I_N hφ J y (V y)
  have hTV_diff : MDiffAt (T% TV) (γ 0) := mdifferentiableAt_slantTanOp_apply hφ J hV
  have hJ_eq : (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (V (γ r)))) =ᶠ[𝓝 0]
      (fun r ↦ mfderiv I_M I_N φ (γ r) (TV (γ r))) := by
    filter_upwards [hγ_diff.continuousAt.tendsto.eventually hVT] with r hr
    exact (gJ.mfderiv_slantTanOp_of_mem_distT hr).symm
  have h0 := inner_leviCivitaConnection_eq_inner_alongCurve_J hφ hK hV U X hγ_def.symm
  have htr : ∀ y v, v ∈ gJ.distPerp y →
      J (φ y) (mfderiv I_M I_N φ y v) ∈ normalSpace I_M I_N φ y :=
    (isTotallyRealDist_iff I_M I_N φ J gJ.distPerp).mp gJ.distPerp_totallyReal
  change inner ℝ (leviCivitaConnection I_M M V (γ 0) U) X =
    inner ℝ (alongCurve (leviCivitaConnection I_N N) (fun t ↦ φ (γ t))
      (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (V (γ r)))) 0)
      (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) X)) at h0
  rw [alongCurve_congr _ _ _ hJ_eq] at h0
  change inner ℝ (leviCivitaConnection I_M M V (γ 0) U) X =
    inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ mfderiv I_M I_N φ (γ r) (TV (γ r))) 0)
      (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) X)) at h0
  rw [inner_alongCurve_mfderiv_normal hφ hTV_diff U (htr (γ 0) X hX) hγ_def.symm] at h0
  exact h0

/-- **Lemma 3.4 (ii)** (Eq. (3.6)):
For `U ∈ 𝒟^T_x`, `X` a differentiable section of `𝒟^⊥` near `x`, and `Z ∈ 𝒟^θ_x`,
`g(∇_U X, Z) = -sec² θ g(A_{JX} TZ - A_{FTZ} X, U)`. -/
theorem inner_leviCivita_T_perp_theta (hK : J.IsKahlerStructure) {x : M}
    (hcos : Real.cos (gJ.slantAngle x) ≠ 0)
    {X : Π y : M, TangentSpace I_M y} (hX : MDiffAt (T% X) x)
    (hXP : ∀ᶠ y in 𝓝 x, X y ∈ gJ.distPerp y)
    {U Z : TangentSpace I_M x} (hZ : Z ∈ gJ.distTheta x) :
    inner ℝ (leviCivitaConnection I_M M X x U) Z =
      -(Real.cos (gJ.slantAngle x) ^ 2)⁻¹ *
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (J (φ x) (mfderiv I_M I_N φ x (X x))) (slantTanOp I_M I_N hφ J x Z) -
          shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) (X x)) U := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x U
  have hs_nhds : geodesicInterval I_M M x U ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I_M (maximalGeodesic I_M M x U) 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  generalize hγ_def : maximalGeodesic I_M M x U = γ
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 := hγ_def ▸ hγ_diff0
  have hγ0 : γ 0 = x := hγ_def ▸ maximalGeodesic_zero x U
  rcases hγ0 with rfl
  have hJ_eq : (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (X (γ r)))) =ᶠ[𝓝 0]
      (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (X (γ r))) := by
    filter_upwards [hγ_diff.continuousAt.tendsto.eventually hXP] with r hr
    exact (gJ.slantNormOp_eq_J_mfderiv_of_mem_distPerp hr).symm
  have h_ac : alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (X (γ r)))) 0 =
      alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (X (γ r))) 0 :=
    alongCurve_congr _ _ _ hJ_eq
  have h0 := inner_leviCivitaConnection_eq_inner_alongCurve_J hφ hK hX U Z hγ_def.symm
  rw [h_ac, ← mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J (γ 0) Z, inner_add_right] at h0
  have h_tan : inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (X (γ r))) 0)
      (mfderiv I_M I_N φ (γ 0) (slantTanOp I_M I_N hφ J (γ 0) Z)) =
      -inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
        (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) (X (γ 0))))
        (slantTanOp I_M I_N hφ J (γ 0) Z)) U := by
    rw [inner_alongCurve_slantNormOp_tangent hφ J hX U _ hγ_def.symm,
      gJ.slantNormOp_eq_J_mfderiv_of_mem_distPerp hXP.self_of_nhds,
      shapeOperator_selfAdjoint I_M I_N _ _ U (slantTanOp I_M I_N hφ J (γ 0) Z),
      real_inner_comm]
  have hps := (isPointwiseSlantDist_iff I_M I_N hφ J gJ.distTheta gJ.slantAngle).mp
    gJ.distTheta_pointwiseSlant
  have h_norm : inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (X (γ r))) 0)
      (slantNormOp I_M I_N hφ J (γ 0) Z) =
      Real.sin (gJ.slantAngle (γ 0)) ^ 2 * inner ℝ (leviCivitaConnection I_M M X (γ 0) U) Z +
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
          (slantNormOp I_M I_N hφ J (γ 0) (slantTanOp I_M I_N hφ J (γ 0) Z)) (X (γ 0))) U := by
    rw [← hK.isRiemannianHermitian.inner_apply (φ (γ 0)), ← h_ac]
    change inner ℝ (J ((φ ∘ γ) 0) (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ J ((φ ∘ γ) r) (mfderiv I_M I_N φ (γ r) (X (γ r)))) 0))
      (J (φ (γ 0)) (slantNormOp I_M I_N hφ J (γ 0) Z)) = _
    rw [alongCurve_J_apply (I_N := I_N) (η := φ ∘ γ)
        (W := fun r ↦ mfderiv I_M I_N φ (γ r) (X (γ r))) hK
        ((mdifferentiableAt_totalSpace_mfderiv hφ hX).comp 0 hγ_diff),
      J.apply_apply ((φ ∘ γ) 0) _, inner_neg_left,
      J_slantNormOp I_M I_N hφ J (γ 0) Z,
      inner_sub_right (𝕜 := ℝ), hps (γ 0) Z hZ,
      map_smul (mfderiv I_M I_N φ (γ 0)), neg_smul, sub_neg_eq_add,
      inner_add_right, inner_neg_right (𝕜 := ℝ),
      inner_smul_right, inner_alongCurve_mfderiv_tangent hφ hX U Z hγ_def.symm,
      inner_alongCurve_mfderiv_normal hφ hX U
        (slantNormOp_mem_normalSpace I_M I_N hφ J (γ 0)
          (slantTanOp I_M I_N hφ J (γ 0) Z)) hγ_def.symm,
      shapeOperator_selfAdjoint I_M I_N _ _ U (X (γ 0)), real_inner_comm U _]
    have hsc := Real.sin_sq_add_cos_sq (gJ.slantAngle (γ 0))
    have hcos_eq : Real.cos (gJ.slantAngle (γ 0)) ^ 2 =
        1 - Real.sin (gJ.slantAngle (γ 0)) ^ 2 := by linarith
    rw [hcos_eq]
    ring
  rw [h_tan, h_norm] at h0
  have hsc := Real.sin_sq_add_cos_sq (gJ.slantAngle (γ 0))
  have hcos2 : Real.cos (gJ.slantAngle (γ 0)) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  rw [inner_sub_left (𝕜 := ℝ)]
  apply mul_left_cancel₀ hcos2
  rw [neg_mul, mul_neg, mul_inv_cancel_left₀ hcos2]
  calc Real.cos (gJ.slantAngle (γ 0)) ^ 2 * inner ℝ (leviCivitaConnection I_M M X (γ 0) U) Z
      = (1 - Real.sin (gJ.slantAngle (γ 0)) ^ 2) *
          inner ℝ (leviCivitaConnection I_M M X (γ 0) U) Z := by
        rw [← hsc]; ring
    _ = inner ℝ (leviCivitaConnection I_M M X (γ 0) U) Z -
          Real.sin (gJ.slantAngle (γ 0)) ^ 2 *
            inner ℝ (leviCivitaConnection I_M M X (γ 0) U) Z := by ring
    _ = -(inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) (X (γ 0))))
            (slantTanOp I_M I_N hφ J (γ 0) Z)) U -
          inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J (γ 0) (slantTanOp I_M I_N hφ J (γ 0) Z))
            (X (γ 0))) U) := by
        linarith

/-- **Lemma 3.4 (iii)** (Eq. (3.7)):
For `X ∈ 𝒟^⊥_x`, `Y` a differentiable section of `𝒟^⊥` near `x`, and `U ∈ 𝒟^T_x`,
`g(∇_X Y, U) = -g(A_{JY} X, JU)`. -/
theorem inner_leviCivita_perp_perp_T (hK : J.IsKahlerStructure) {x : M}
    {Y : Π y : M, TangentSpace I_M y} (hY : MDiffAt (T% Y) x)
    (hYP : ∀ᶠ y in 𝓝 x, Y y ∈ gJ.distPerp y)
    {X U : TangentSpace I_M x} (hU : U ∈ gJ.distT x) :
    inner ℝ (leviCivitaConnection I_M M Y x X) U =
      -inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
          (J (φ x) (mfderiv I_M I_N φ x (Y x))) X) (slantTanOp I_M I_N hφ J x U) := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x X
  have hs_nhds : geodesicInterval I_M M x X ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I_M (maximalGeodesic I_M M x X) 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  generalize hγ_def : maximalGeodesic I_M M x X = γ
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 := hγ_def ▸ hγ_diff0
  have hγ0 : γ 0 = x := hγ_def ▸ maximalGeodesic_zero x X
  rcases hγ0 with rfl
  have hJ_eq : (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (Y (γ r)))) =ᶠ[𝓝 0]
      (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (Y (γ r))) := by
    filter_upwards [hγ_diff.continuousAt.tendsto.eventually hYP] with r hr
    exact (gJ.slantNormOp_eq_J_mfderiv_of_mem_distPerp hr).symm
  have h0 := inner_leviCivitaConnection_eq_inner_alongCurve_J hφ hK hY X U hγ_def.symm
  change inner ℝ (leviCivitaConnection I_M M Y (γ 0) X) U =
    inner ℝ (alongCurve (leviCivitaConnection I_N N) (fun t ↦ φ (γ t))
      (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (Y (γ r)))) 0)
      (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) U)) at h0
  rw [alongCurve_congr _ _ _ hJ_eq, ← gJ.mfderiv_slantTanOp_of_mem_distT hU] at h0
  change inner ℝ (leviCivitaConnection I_M M Y (γ 0) X) U =
    inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (Y (γ r))) 0)
      (mfderiv I_M I_N φ (γ 0) (slantTanOp I_M I_N hφ J (γ 0) U)) at h0
  rw [inner_alongCurve_slantNormOp_tangent hφ J hY X _ hγ_def.symm,
    gJ.slantNormOp_eq_J_mfderiv_of_mem_distPerp hYP.self_of_nhds] at h0
  exact h0

/-- **Lemma 3.4 (iv)** (Eq. (3.8)):
For `Z ∈ 𝒟^θ_x`, `W` a differentiable section of `𝒟^θ` near `x`, and `Y ∈ 𝒟^⊥_x`,
`g(∇_Z W, Y) = sec² θ g(A_{JY} TW - A_{FTW} Y, Z)`. -/
theorem inner_leviCivita_theta_theta_perp (hK : J.IsKahlerStructure) {x : M}
    (hcos : Real.cos (gJ.slantAngle x) ≠ 0)
    {W : Π y : M, TangentSpace I_M y} (hW : MDiffAt (T% W) x)
    (hWTheta : ∀ᶠ y in 𝓝 x, W y ∈ gJ.distTheta y) (hθ : MDiffAt gJ.slantAngle x)
    {Z Y : TangentSpace I_M x} (hY : Y ∈ gJ.distPerp x) :
    inner ℝ (leviCivitaConnection I_M M W x Z) Y =
      (Real.cos (gJ.slantAngle x) ^ 2)⁻¹ *
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (J (φ x) (mfderiv I_M I_N φ x Y)) (slantTanOp I_M I_N hφ J x (W x)) -
          shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x (W x))) Y) Z := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x Z
  have hs_nhds : geodesicInterval I_M M x Z ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I_M (maximalGeodesic I_M M x Z) 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  generalize hγ_def : maximalGeodesic I_M M x Z = γ
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 := hγ_def ▸ hγ_diff0
  have hγ0 : γ 0 = x := hγ_def ▸ maximalGeodesic_zero x Z
  rcases hγ0 with rfl
  let TW : Π y : M, TangentSpace I_M y := fun y ↦ slantTanOp I_M I_N hφ J y (W y)
  have hTW_diff : MDiffAt (T% TW) (γ 0) := mdifferentiableAt_slantTanOp_apply hφ J hW
  have h0 := inner_leviCivitaConnection_eq_inner_alongCurve_J hφ hK hW Z Y hγ_def.symm
  have hsplit : (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (W (γ r)))) =
      (fun r ↦ mfderiv I_M I_N φ (γ r) (TW (γ r)) +
        slantNormOp I_M I_N hφ J (γ r) (W (γ r))) :=
    funext fun r ↦ (mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J (γ r) (W (γ r))).symm
  rw [hsplit,
    alongCurve_add (leviCivitaConnection I_N N) (φ ∘ γ) _ _
      (differentiableAt_sectionCoord (φ ∘ γ) (fun r ↦ mfderiv I_M I_N φ (γ r) (TW (γ r)))
        ((mdifferentiableAt_totalSpace_mfderiv hφ hTW_diff).comp 0 hγ_diff)
        (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) ((φ ∘ γ) 0)))
      (differentiableAt_sectionCoord (φ ∘ γ)
        (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (W (γ r)))
        ((mdifferentiableAt_slantNormOp_apply hφ J hW).comp 0 hγ_diff)
        (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) ((φ ∘ γ) 0))),
    inner_add_left] at h0
  have h_tan : inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ mfderiv I_M I_N φ (γ r) (TW (γ r))) 0)
      (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) Y)) =
      inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
        (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) Y)) (TW (γ 0))) Z := by
    have htr : ∀ y v, v ∈ gJ.distPerp y →
        J (φ y) (mfderiv I_M I_N φ y v) ∈ normalSpace I_M I_N φ y :=
      (isTotallyRealDist_iff I_M I_N φ J gJ.distPerp).mp gJ.distPerp_totallyReal
    rw [inner_alongCurve_mfderiv_normal hφ hTW_diff Z (htr (γ 0) Y hY) hγ_def.symm,
      shapeOperator_selfAdjoint I_M I_N _ _ Z (TW (γ 0)), real_inner_comm]
  have h_norm : inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (W (γ r))) 0)
      (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) Y)) =
      Real.sin (gJ.slantAngle (γ 0)) ^ 2 * inner ℝ (leviCivitaConnection I_M M W (γ 0) Z) Y -
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
          (slantNormOp I_M I_N hφ J (γ 0) (TW (γ 0))) Y) Z := by
    have h_eq : (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (W (γ r))) =
        (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (W (γ r))) -
          mfderiv I_M I_N φ (γ r) (TW (γ r))) :=
      funext fun r ↦
        eq_sub_of_add_eq' (mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J (γ r) (W (γ r)))
    rw [h_eq, ← hK.isRiemannianHermitian.inner_apply (φ (γ 0))]
    change inner ℝ (J.toEndomorphism ((φ ∘ γ) 0)
        (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (W (γ r))) -
            mfderiv I_M I_N φ (γ r) (TW (γ r))) 0))
      (J (φ (γ 0)) (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) Y))) = _
    have hJdφW : MDifferentiableAt 𝓘(ℝ, ℝ) I_N.tangent
        (fun r ↦ TotalSpace.mk' E_N ((φ ∘ γ) r)
          (J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (W (γ r))))) 0 :=
      (J.toEndomorphism.contMDiff.mdifferentiableAt (x := φ (γ 0)) (by simp)).comp 0
        ((hφ.mdifferentiableAt (by norm_num) (γ 0)).comp 0 hγ_diff)
        |>.clm_bundle_apply ((mdifferentiableAt_totalSpace_mfderiv hφ hW).comp 0 hγ_diff)
    rw [J.apply_apply, inner_neg_right,
      alongCurve_sub (leviCivitaConnection I_N N) (φ ∘ γ) _ _
        (differentiableAt_sectionCoord (φ ∘ γ)
          (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (W (γ r)))) hJdφW
          (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) ((φ ∘ γ) 0)))
        (differentiableAt_sectionCoord (φ ∘ γ)
          (fun r ↦ mfderiv I_M I_N φ (γ r) (TW (γ r)))
          ((mdifferentiableAt_totalSpace_mfderiv hφ hTW_diff).comp 0 hγ_diff)
          (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) ((φ ∘ γ) 0))),
      map_sub (J.toEndomorphism ((φ ∘ γ) 0))]
    change -inner ℝ (J ((φ ∘ γ) 0) (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ J ((φ ∘ γ) r) (mfderiv I_M I_N φ (γ r) (W (γ r)))) 0) -
      J ((φ ∘ γ) 0) (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_M I_N φ (γ r) (TW (γ r))) 0))
      (mfderiv I_M I_N φ (γ 0) Y) = _
    rw [alongCurve_J_apply (I_N := I_N) (η := φ ∘ γ)
        (W := fun r ↦ mfderiv I_M I_N φ (γ r) (W (γ r))) hK
        ((mdifferentiableAt_totalSpace_mfderiv hφ hW).comp 0 hγ_diff),
      ← alongCurve_J_apply (I_N := I_N) (η := φ ∘ γ)
        (W := fun r ↦ mfderiv I_M I_N φ (γ r) (TW (γ r))) hK
        ((mdifferentiableAt_totalSpace_mfderiv hφ hTW_diff).comp 0 hγ_diff),
      J.apply_apply ((φ ∘ γ) 0) _,
      alongCurve_congr (V := fun r ↦ J ((φ ∘ γ) r) (mfderiv I_M I_N φ (γ r) (TW (γ r)))) _ _ (by
        filter_upwards with r
        exact (mfderiv_slantTanOp_add_slantNormOp I_M I_N hφ J (γ r) (TW (γ r))).symm),
      alongCurve_add (leviCivitaConnection I_N N) (φ ∘ γ) _ _
        (differentiableAt_sectionCoord (φ ∘ γ)
          (fun r ↦ mfderiv I_M I_N φ (γ r) (slantTanOp I_M I_N hφ J (γ r) (TW (γ r))))
          ((mdifferentiableAt_totalSpace_mfderiv hφ
            (mdifferentiableAt_slantTanOp_apply hφ J hTW_diff)).comp 0 hγ_diff)
          (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) ((φ ∘ γ) 0)))
        (differentiableAt_sectionCoord (φ ∘ γ)
          (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (TW (γ r)))
          ((mdifferentiableAt_slantNormOp_apply hφ J hTW_diff).comp 0 hγ_diff)
          (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) ((φ ∘ γ) 0))),
      inner_sub_left, inner_neg_left, inner_add_left,
      inner_alongCurve_mfderiv_tangent hφ hW Z Y hγ_def.symm,
      inner_alongCurve_slantNormOp_tangent hφ J hTW_diff Z Y hγ_def.symm,
      inner_alongCurve_mfderiv_tangent hφ
        (mdifferentiableAt_slantTanOp_apply hφ J hTW_diff) Z Y hγ_def.symm,
      shapeOperator_selfAdjoint I_M I_N _ _ Z Y,
      real_inner_comm (shapeOperator I_M I_N _ _ Y) Z,
      gJ.inner_leviCivita_slantTanOp_slantTanOp_of_orthogonal hW hWTheta hθ Z Y
        (by
          rw [real_inner_comm]
          exact gJ.orthogonal_perp_theta (γ 0) Y (W (γ 0)) hY hWTheta.self_of_nhds)]
    have hsc := Real.sin_sq_add_cos_sq (gJ.slantAngle (γ 0))
    have hcos_eq : Real.cos (gJ.slantAngle (γ 0)) ^ 2 =
        1 - Real.sin (gJ.slantAngle (γ 0)) ^ 2 := by linarith
    rw [hcos_eq]
    ring
  rw [h_tan, h_norm] at h0
  have hsc := Real.sin_sq_add_cos_sq (gJ.slantAngle (γ 0))
  have hcos2 : Real.cos (gJ.slantAngle (γ 0)) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  rw [inner_sub_left (𝕜 := ℝ)]
  apply mul_left_cancel₀ hcos2
  rw [mul_inv_cancel_left₀ hcos2]
  calc Real.cos (gJ.slantAngle (γ 0)) ^ 2 * inner ℝ (leviCivitaConnection I_M M W (γ 0) Z) Y
      = (1 - Real.sin (gJ.slantAngle (γ 0)) ^ 2) *
          inner ℝ (leviCivitaConnection I_M M W (γ 0) Z) Y := by
        rw [← hsc]; ring
    _ = inner ℝ (leviCivitaConnection I_M M W (γ 0) Z) Y -
          Real.sin (gJ.slantAngle (γ 0)) ^ 2 *
            inner ℝ (leviCivitaConnection I_M M W (γ 0) Z) Y := by ring
    _ = inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) Y)) (TW (γ 0))) Z -
          inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J (γ 0) (TW (γ 0))) Y) Z := by
        linarith

/-- **Lemma 3.4 (v)** (Eq. (3.9)):
For `Z ∈ 𝒟^θ_x`, `Y` a differentiable section of `𝒟^⊥` near `x`, and `U ∈ 𝒟^T_x`,
`g(∇_Z Y, U) = -g(A_{JY} JU, Z)`. -/
theorem inner_leviCivita_theta_perp_T (hK : J.IsKahlerStructure) {x : M}
    {Y : Π y : M, TangentSpace I_M y} (hY : MDiffAt (T% Y) x)
    (hYP : ∀ᶠ y in 𝓝 x, Y y ∈ gJ.distPerp y)
    {Z U : TangentSpace I_M x} (hU : U ∈ gJ.distT x) :
    inner ℝ (leviCivitaConnection I_M M Y x Z) U =
      -inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
          (J (φ x) (mfderiv I_M I_N φ x (Y x))) (slantTanOp I_M I_N hφ J x U)) Z := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x Z
  have hs_nhds : geodesicInterval I_M M x Z ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I_M (maximalGeodesic I_M M x Z) 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  generalize hγ_def : maximalGeodesic I_M M x Z = γ
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 := hγ_def ▸ hγ_diff0
  have hγ0 : γ 0 = x := hγ_def ▸ maximalGeodesic_zero x Z
  rcases hγ0 with rfl
  have h0 := inner_leviCivitaConnection_eq_inner_alongCurve_J hφ hK hY Z U hγ_def.symm
  have hJ_eq : (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (Y (γ r)))) =ᶠ[𝓝 0]
      (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (Y (γ r))) := by
    filter_upwards [hγ_diff.continuousAt.tendsto.eventually hYP] with r hr
    exact (gJ.slantNormOp_eq_J_mfderiv_of_mem_distPerp hr).symm
  change inner ℝ (leviCivitaConnection I_M M Y (γ 0) Z) U =
    inner ℝ (alongCurve (leviCivitaConnection I_N N) (fun t ↦ φ (γ t))
      (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (Y (γ r)))) 0)
      (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) U)) at h0
  rw [alongCurve_congr _ _ _ hJ_eq, ← gJ.mfderiv_slantTanOp_of_mem_distT hU] at h0
  change inner ℝ (leviCivitaConnection I_M M Y (γ 0) Z) U =
    inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (Y (γ r))) 0)
      (mfderiv I_M I_N φ (γ 0) (slantTanOp I_M I_N hφ J (γ 0) U)) at h0
  rw [inner_alongCurve_slantNormOp_tangent hφ J hY Z _ hγ_def.symm,
    gJ.slantNormOp_eq_J_mfderiv_of_mem_distPerp hYP.self_of_nhds,
    shapeOperator_selfAdjoint I_M I_N _ _ Z (slantTanOp I_M I_N hφ J (γ 0) U)] at h0
  rw [h0]
  congr 1
  exact real_inner_comm _ _

/-- **Lemma 3.4 (vi)** (Eq. (3.10)):
For `X ∈ 𝒟^⊥_x`, `Y` a differentiable section of `𝒟^⊥` near `x`, and `Z ∈ 𝒟^θ_x`,
`g(∇_X Y, Z) = -sec² θ (g(A_{JY} X, TZ) - g(A_{FTZ} X, Y))`. -/
theorem inner_leviCivita_perp_perp_theta (hK : J.IsKahlerStructure) {x : M}
    (hcos : Real.cos (gJ.slantAngle x) ≠ 0)
    {Y : Π y : M, TangentSpace I_M y} (hY : MDiffAt (T% Y) x)
    (hYP : ∀ᶠ y in 𝓝 x, Y y ∈ gJ.distPerp y)
    {X Z : TangentSpace I_M x} (hZ : Z ∈ gJ.distTheta x) :
    inner ℝ (leviCivitaConnection I_M M Y x X) Z =
      -(Real.cos (gJ.slantAngle x) ^ 2)⁻¹ *
        (inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (J (φ x) (mfderiv I_M I_N φ x (Y x))) X) (slantTanOp I_M I_N hφ J x Z) -
          inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) X) (Y x)) := by
  have h := gJ.inner_leviCivita_T_perp_theta hK hcos hY hYP (U := X) hZ
  have h1 : inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
      (J (φ x) (mfderiv I_M I_N φ x (Y x))) (slantTanOp I_M I_N hφ J x Z)) X =
      inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
      (J (φ x) (mfderiv I_M I_N φ x (Y x))) X) (slantTanOp I_M I_N hφ J x Z) := by
    rw [shapeOperator_selfAdjoint I_M I_N _ _ (slantTanOp I_M I_N hφ J x Z) X, real_inner_comm]
  have h2 : inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
      (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) (Y x)) X =
      inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
      (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) X) (Y x) := by
    rw [shapeOperator_selfAdjoint I_M I_N _ _ (Y x) X, real_inner_comm]
  rw [h, inner_sub_left, h1, h2]

/-- **Lemma 3.4 (vii)** (Eq. (3.11)):
For `X ∈ 𝒟^⊥_x`, `U` a differentiable section of `𝒟^T` near `x`, and `Z ∈ 𝒟^θ_x`,
`g(∇_X U, Z) = csc² θ (g(A_{FZ} JU - A_{FTZ} U, X))`. -/
theorem inner_leviCivita_perp_T_theta (hK : J.IsKahlerStructure) {x : M}
    (hsin : Real.sin (gJ.slantAngle x) ≠ 0)
    {U : Π y : M, TangentSpace I_M y} (hU : MDiffAt (T% U) x)
    (hUT : ∀ᶠ y in 𝓝 x, U y ∈ gJ.distT y)
    {X Z : TangentSpace I_M x} (hZ : Z ∈ gJ.distTheta x) :
    inner ℝ (leviCivitaConnection I_M M U x X) Z =
      (Real.sin (gJ.slantAngle x) ^ 2)⁻¹ *
        (inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x (U x))) X -
          inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) (U x)) X) := by
  have h := gJ.inner_leviCivita_T_T_theta hK hsin hU hUT (U := X) hZ
  rw [inner_sub_left] at h
  exact h

/-- **Theorem 3.5** (Eqs. (3.12)–(3.13)):
On a generalized `J`-induced submanifold of order 1 with `sin θ ≠ 0` everywhere, the holomorphic
distribution `𝒟^T` is totally geodesic (autoparallel) if and only if
`g(A_{JX} U, JV) = 0` and `g(A_{FZ} U, JV) = g(A_{FTZ} U, V)` for all `U, V ∈ 𝒟^T`, `X ∈ 𝒟^⊥`,
and `Z ∈ 𝒟^θ`. -/
theorem autoparallel_distT_iff (hK : J.IsKahlerStructure)
    (hsin : ∀ x : M, Real.sin (gJ.slantAngle x) ≠ 0)
    (hT_reg : ∃ k_T, IsContMDiffDistribution I_M 1 k_T gJ.distT) :
    IsAutoparallel I_M gJ.distT ↔
      (∀ (x : M) (U V X : TangentSpace I_M x),
        U ∈ gJ.distT x → V ∈ gJ.distT x → X ∈ gJ.distPerp x →
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
          (J (φ x) (mfderiv I_M I_N φ x X)) U) (slantTanOp I_M I_N hφ J x V) = 0) ∧
      (∀ (x : M) (U V Z : TangentSpace I_M x),
        U ∈ gJ.distT x → V ∈ gJ.distT x → Z ∈ gJ.distTheta x →
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x Z) U) (slantTanOp I_M I_N hφ J x V) =
          inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) U) V) := by
  rw [isAutoparallel_iff]
  refine ⟨fun hauto ↦ ?_, fun ⟨hg12, hg13⟩ ↦ ?_⟩
  · obtain ⟨k_T, hreg⟩ := hT_reg
    refine ⟨fun x U V X hU hV hX ↦ ?_, fun x U V Z hU hV hZ ↦ ?_⟩
    · obtain ⟨O, hO, hxO, Vf, hVf_c, hVf_mem, hVf_x⟩ :=
        hreg.exists_contMDiffOn_apply_eq (x := x) ⟨V, hV⟩
      have hVf_diff : MDiffAt (T% Vf) x :=
        (hVf_c.mdifferentiableOn one_ne_zero _ hxO).mdifferentiableAt (hO.mem_nhds hxO)
      have hVf_ev : ∀ᶠ y in 𝓝 x, Vf y ∈ gJ.distT y :=
        Filter.eventually_of_mem (hO.mem_nhds hxO) hVf_mem
      have h1 := gJ.inner_leviCivita_T_T_perp hK hVf_diff hVf_ev hX (U := U)
      have hmem : leviCivitaConnection I_M M Vf x U ∈ gJ.distT x :=
        hauto hO Vf hVf_mem x hxO (hVf_c.mdifferentiableOn one_ne_zero) U hU
      rw [gJ.orthogonal_T_perp x _ X hmem hX, hVf_x] at h1
      exact h1.symm
    · obtain ⟨O, hO, hxO, Vf, hVf_c, hVf_mem, hVf_x⟩ :=
        hreg.exists_contMDiffOn_apply_eq (x := x) ⟨V, hV⟩
      have hVf_diff : MDiffAt (T% Vf) x :=
        (hVf_c.mdifferentiableOn one_ne_zero _ hxO).mdifferentiableAt (hO.mem_nhds hxO)
      have hVf_ev : ∀ᶠ y in 𝓝 x, Vf y ∈ gJ.distT y :=
        Filter.eventually_of_mem (hO.mem_nhds hxO) hVf_mem
      have h1 := gJ.inner_leviCivita_T_T_theta hK (hsin x) hVf_diff hVf_ev hZ (U := U)
      have hmem : leviCivitaConnection I_M M Vf x U ∈ gJ.distT x :=
        hauto hO Vf hVf_mem x hxO (hVf_c.mdifferentiableOn one_ne_zero) U hU
      rw [gJ.orthogonal_T_theta x _ Z hmem hZ, hVf_x] at h1
      have hsin2 : Real.sin (gJ.slantAngle x) ^ 2 ≠ 0 := pow_ne_zero 2 (hsin x)
      have hdiff0 : inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
          (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x V) -
        shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
          (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) V) U = 0 := by
        by_contra hne
        exact mul_ne_zero (inv_ne_zero hsin2) hne h1.symm
      rw [inner_sub_left, sub_eq_zero,
        shapeOperator_selfAdjoint I_M I_N _ _ (slantTanOp I_M I_N hφ J x V) U,
        shapeOperator_selfAdjoint I_M I_N _ _ V U] at hdiff0
      rw [real_inner_comm] at hdiff0
      conv_rhs at hdiff0 => rw [real_inner_comm]
      exact hdiff0
  · intro O hO Vf hVf x hx hVf_diff U hU
    have hVf_at : MDiffAt (T% Vf) x := (hVf_diff x hx).mdifferentiableAt (hO.mem_nhds hx)
    have hVf_ev : ∀ᶠ y in 𝓝 x, Vf y ∈ gJ.distT y :=
      Filter.eventually_of_mem (hO.mem_nhds hx) hVf
    let W := leviCivitaConnection I_M M Vf x U
    have hW_perp : ∀ X ∈ gJ.distPerp x, inner ℝ W X = 0 := fun X hX ↦ by
      rw [gJ.inner_leviCivita_T_T_perp hK hVf_at hVf_ev hX]
      exact hg12 x U (Vf x) X hU (hVf x hx) hX
    have hW_theta : ∀ Z ∈ gJ.distTheta x, inner ℝ W Z = 0 := fun Z hZ ↦ by
      have h1 := hg13 x U (Vf x) Z hU (hVf x hx) hZ
      rw [real_inner_comm] at h1
      conv_rhs at h1 => rw [real_inner_comm]
      rw [gJ.inner_leviCivita_T_T_theta hK (hsin x) hVf_at hVf_ev hZ, inner_sub_left,
        shapeOperator_selfAdjoint I_M I_N _ _ (slantTanOp I_M I_N hφ J x (Vf x)) U,
        shapeOperator_selfAdjoint I_M I_N _ _ (Vf x) U, h1, sub_self, mul_zero]
    have hW_top : W ∈ gJ.distT x ⊔ gJ.distPerp x ⊔ gJ.distTheta x := by
      rw [gJ.sup_eq_top]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at hW_top
    obtain ⟨w_tp, hw_tp, z, hz, hwz⟩ := hW_top
    rw [Submodule.mem_sup] at hw_tp
    obtain ⟨u, hu, y, hy, rfl⟩ := hw_tp
    have hy0 : inner ℝ y y = 0 := by
      have h := hW_perp y hy
      rw [← hwz, inner_add_left, inner_add_left, gJ.orthogonal_T_perp x u y hu hy, zero_add] at h
      linarith [gJ.orthogonal_perp_theta x y z hy hz, real_inner_comm y z]
    have hz0 : inner ℝ z z = 0 := by
      have h := hW_theta z hz
      rw [← hwz, inner_add_left, inner_add_left, gJ.orthogonal_T_theta x u z hu hz,
        gJ.orthogonal_perp_theta x y z hy hz, zero_add, zero_add] at h
      exact h
    change W ∈ gJ.distT x
    rw [← hwz, inner_self_eq_zero.mp hy0, inner_self_eq_zero.mp hz0, add_zero, add_zero]
    exact hu

/-- **Theorem 3.6** (Eqs. (3.14)–(3.15)):
On a generalized `J`-induced submanifold of order 1 with `sin θ ≠ 0` and `cos θ ≠ 0` everywhere,
the pointwise slant distribution `𝒟^θ` is integrable (involutive) if and only if
`g(A_{FTZ} V - A_{FZ} JV, W) = g(A_{FTW} V - A_{FW} JV, Z)` and
`g(A_{JX} TW - A_{FTW} X, Z) = g(A_{JX} TZ - A_{FTZ} X, W)` for all `V ∈ 𝒟^T`, `X ∈ 𝒟^⊥`, and
`Z, W ∈ 𝒟^θ`. -/
theorem isInvolutive_distTheta_iff (hK : J.IsKahlerStructure)
    (hsin : ∀ x : M, Real.sin (gJ.slantAngle x) ≠ 0)
    (hcos : ∀ x : M, Real.cos (gJ.slantAngle x) ≠ 0)
    (hθ : MDiff gJ.slantAngle)
    (hTheta_reg : ∃ k_θ, IsContMDiffDistribution I_M 1 k_θ gJ.distTheta) :
    IsInvolutiveDistribution I_M gJ.distTheta ↔
      (∀ (x : M) (V Z W : TangentSpace I_M x),
        V ∈ gJ.distT x → Z ∈ gJ.distTheta x → W ∈ gJ.distTheta x →
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) V -
          shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x V)) W =
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x W)) V -
          shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x W) (slantTanOp I_M I_N hφ J x V)) Z) ∧
      (∀ (x : M) (X Z W : TangentSpace I_M x),
        X ∈ gJ.distPerp x → Z ∈ gJ.distTheta x → W ∈ gJ.distTheta x →
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (J (φ x) (mfderiv I_M I_N φ x X)) (slantTanOp I_M I_N hφ J x W) -
          shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x W)) X) Z =
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (J (φ x) (mfderiv I_M I_N φ x X)) (slantTanOp I_M I_N hφ J x Z) -
          shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) X) W) := by
  have : IsManifold I_M (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have htor := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero
    (leviCivitaConnection I_M M)).2 (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I_M)
  rw [CovariantDerivative.isTorsionFree_iff] at htor
  rw [TauCeti.isInvolutiveDistribution_iff]
  refine ⟨fun hinv ↦ ?_, fun ⟨hg14, hg15⟩ U hO Zf Wf hZf hWf hZf_mem hWf_mem x hx ↦ ?_⟩
  · obtain ⟨k_θ, hreg⟩ := hTheta_reg
    refine ⟨fun x V Z W hV hZ hW ↦ ?_, fun x X Z W hX hZ hW ↦ ?_⟩
    · obtain ⟨O₁, hO₁, hxO₁, Zf, hZf_c, hZf_mem, hZf_x⟩ :=
        hreg.exists_contMDiffOn_apply_eq (x := x) ⟨Z, hZ⟩
      obtain ⟨O₂, hO₂, hxO₂, Wf, hWf_c, hWf_mem, hWf_x⟩ :=
        hreg.exists_contMDiffOn_apply_eq (x := x) ⟨W, hW⟩
      let O := O₁ ∩ O₂
      have hO : IsOpen O := hO₁.inter hO₂
      have hxO : x ∈ O := ⟨hxO₁, hxO₂⟩
      have hZf_d : MDiffAt (T% Zf) x :=
        (hZf_c.mdifferentiableOn one_ne_zero _ hxO₁).mdifferentiableAt (hO₁.mem_nhds hxO₁)
      have hWf_d : MDiffAt (T% Wf) x :=
        (hWf_c.mdifferentiableOn one_ne_zero _ hxO₂).mdifferentiableAt (hO₂.mem_nhds hxO₂)
      have hbr_mem : mlieBracket I_M Zf Wf x ∈ gJ.distTheta x :=
        hinv hO ((hZf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_left)
          ((hWf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
          (fun y hy ↦ hZf_mem y hy.1) (fun y hy ↦ hWf_mem y hy.2) x hxO
      have hbr0 : inner ℝ (mlieBracket I_M Zf Wf x) V = 0 := by
        rw [real_inner_comm]; exact gJ.orthogonal_T_theta x V _ hV hbr_mem
      rw [← htor hZf_d hWf_d, inner_sub_left,
        gJ.inner_leviCivita_theta_theta_T hK (hsin x) hWf_d
          (Filter.eventually_of_mem (hO₂.mem_nhds hxO₂) hWf_mem) (hθ x) hV,
        gJ.inner_leviCivita_theta_theta_T hK (hsin x) hZf_d
          (Filter.eventually_of_mem (hO₁.mem_nhds hxO₁) hZf_mem) (hθ x) hV,
        hZf_x, hWf_x] at hbr0
      have hsin2 : Real.sin (gJ.slantAngle x) ^ 2 ≠ 0 := pow_ne_zero 2 (hsin x)
      have hdiff0 : (Real.sin (gJ.slantAngle x) ^ 2)⁻¹ *
          (inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
              (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x W)) V -
            shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
              (slantNormOp I_M I_N hφ J x W) (slantTanOp I_M I_N hφ J x V)) Z -
          inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
              (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) V -
            shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
              (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x V)) W) = 0 := by
        linarith
      rcases mul_eq_zero.mp hdiff0 with hinv0 | hsub0
      · exact absurd hinv0 (inv_ne_zero hsin2)
      · exact (sub_eq_zero.mp hsub0).symm
    · obtain ⟨O₁, hO₁, hxO₁, Zf, hZf_c, hZf_mem, hZf_x⟩ :=
        hreg.exists_contMDiffOn_apply_eq (x := x) ⟨Z, hZ⟩
      obtain ⟨O₂, hO₂, hxO₂, Wf, hWf_c, hWf_mem, hWf_x⟩ :=
        hreg.exists_contMDiffOn_apply_eq (x := x) ⟨W, hW⟩
      let O := O₁ ∩ O₂
      have hO : IsOpen O := hO₁.inter hO₂
      have hxO : x ∈ O := ⟨hxO₁, hxO₂⟩
      have hZf_d : MDiffAt (T% Zf) x :=
        (hZf_c.mdifferentiableOn one_ne_zero _ hxO₁).mdifferentiableAt (hO₁.mem_nhds hxO₁)
      have hWf_d : MDiffAt (T% Wf) x :=
        (hWf_c.mdifferentiableOn one_ne_zero _ hxO₂).mdifferentiableAt (hO₂.mem_nhds hxO₂)
      have hbr_mem : mlieBracket I_M Zf Wf x ∈ gJ.distTheta x :=
        hinv hO ((hZf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_left)
          ((hWf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
          (fun y hy ↦ hZf_mem y hy.1) (fun y hy ↦ hWf_mem y hy.2) x hxO
      have hbr0 : inner ℝ (mlieBracket I_M Zf Wf x) X = 0 := by
        rw [real_inner_comm]; exact gJ.orthogonal_perp_theta x X _ hX hbr_mem
      rw [← htor hZf_d hWf_d, inner_sub_left,
        gJ.inner_leviCivita_theta_theta_perp hK (hcos x) hWf_d
          (Filter.eventually_of_mem (hO₂.mem_nhds hxO₂) hWf_mem) (hθ x) hX,
        gJ.inner_leviCivita_theta_theta_perp hK (hcos x) hZf_d
          (Filter.eventually_of_mem (hO₁.mem_nhds hxO₁) hZf_mem) (hθ x) hX,
        hZf_x, hWf_x] at hbr0
      have hcos2 : Real.cos (gJ.slantAngle x) ^ 2 ≠ 0 := pow_ne_zero 2 (hcos x)
      have hdiff0 : (Real.cos (gJ.slantAngle x) ^ 2)⁻¹ *
          (inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
              (J (φ x) (mfderiv I_M I_N φ x X)) (slantTanOp I_M I_N hφ J x W) -
            shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
              (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x W)) X) Z -
          inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
              (J (φ x) (mfderiv I_M I_N φ x X)) (slantTanOp I_M I_N hφ J x Z) -
            shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
              (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) X) W) = 0 := by
        linarith
      rcases mul_eq_zero.mp hdiff0 with hinv0 | hsub0
      · exact absurd hinv0 (inv_ne_zero hcos2)
      · exact sub_eq_zero.mp hsub0
  · have hZf_d : MDiffAt (T% Zf) x := (hZf x hx).mdifferentiableAt (hO.mem_nhds hx)
    have hWf_d : MDiffAt (T% Wf) x := (hWf x hx).mdifferentiableAt (hO.mem_nhds hx)
    rw [gJ.mem_distTheta_iff_inner_eq_zero]
    refine ⟨fun V hV ↦ ?_, fun X hX ↦ ?_⟩
    · rw [← htor hZf_d hWf_d, inner_sub_left,
        gJ.inner_leviCivita_theta_theta_T hK (hsin x) hWf_d
          (Filter.eventually_of_mem (hO.mem_nhds hx) hWf_mem) (hθ x) hV,
        gJ.inner_leviCivita_theta_theta_T hK (hsin x) hZf_d
          (Filter.eventually_of_mem (hO.mem_nhds hx) hZf_mem) (hθ x) hV,
        hg14 x V (Zf x) (Wf x) hV (hZf_mem x hx) (hWf_mem x hx), sub_self]
    · rw [← htor hZf_d hWf_d, inner_sub_left,
        gJ.inner_leviCivita_theta_theta_perp hK (hcos x) hWf_d
          (Filter.eventually_of_mem (hO.mem_nhds hx) hWf_mem) (hθ x) hX,
        gJ.inner_leviCivita_theta_theta_perp hK (hcos x) hZf_d
          (Filter.eventually_of_mem (hO.mem_nhds hx) hZf_mem) (hθ x) hX,
        hg15 x X (Zf x) (Wf x) hX (hZf_mem x hx) (hWf_mem x hx), sub_self]

/-- **Remark 3.7** (Section 3):
On a generalized `J`-induced submanifold of order 1 satisfying the Definition 3.1 distinctness
condition `θ(x) ≠ π / 2` (`hcos : ∀ x, cos (θ x) ≠ 0`, so `𝒟^θ` does not collapse into the totally
real part `𝒟^⊥`), the totally real distribution `𝒟^⊥` is always integrable (involutive). -/
theorem isInvolutive_distPerp (hK : J.IsKahlerStructure)
    (hcos : ∀ x : M, Real.cos (gJ.slantAngle x) ≠ 0) :
    IsInvolutiveDistribution I_M gJ.distPerp := by
  have : IsManifold I_M (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have htor := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero
    (leviCivitaConnection I_M M)).2 (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I_M)
  rw [CovariantDerivative.isTorsionFree_iff] at htor
  rw [TauCeti.isInvolutiveDistribution_iff]
  intro U hO Xf Yf hXf hYf hXf_mem hYf_mem x hx
  have hXf_d : MDiffAt (T% Xf) x := (hXf x hx).mdifferentiableAt (hO.mem_nhds hx)
  have hYf_d : MDiffAt (T% Yf) x := (hYf x hx).mdifferentiableAt (hO.mem_nhds hx)
  have hXf_ev : ∀ᶠ y in 𝓝 x, Xf y ∈ gJ.distPerp y :=
    Filter.eventually_of_mem (hO.mem_nhds hx) hXf_mem
  have hYf_ev : ∀ᶠ y in 𝓝 x, Yf y ∈ gJ.distPerp y :=
    Filter.eventually_of_mem (hO.mem_nhds hx) hYf_mem
  have hsym (w : TangentSpace I_M x) :
      inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
          (J (φ x) (mfderiv I_M I_N φ x (Yf x))) (Xf x)) w =
        inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
          (J (φ x) (mfderiv I_M I_N φ x (Xf x))) (Yf x)) w := by
    have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x w
    have hs_nhds : geodesicInterval I_M M x w ∈ 𝓝 (0 : ℝ) :=
      isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
    have hγ_diff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I_M (maximalGeodesic I_M M x w) 0 :=
      (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
    generalize hγ_def : maximalGeodesic I_M M x w = γ
    have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 := hγ_def ▸ hγ_diff0
    have hγ0 : γ 0 = x := hγ_def ▸ maximalGeodesic_zero x w
    rcases hγ0 with rfl
    have hJX_eq : (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (Xf (γ r)))) =ᶠ[𝓝 0]
        (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (Xf (γ r))) := by
      filter_upwards [hγ_diff.continuousAt.tendsto.eventually hXf_ev] with r hr
      exact (gJ.slantNormOp_eq_J_mfderiv_of_mem_distPerp hr).symm
    have htr : ∀ y v, v ∈ gJ.distPerp y →
        J (φ y) (mfderiv I_M I_N φ y v) ∈ normalSpace I_M I_N φ y :=
      (isTotallyRealDist_iff I_M I_N φ J gJ.distPerp).mp gJ.distPerp_totallyReal
    have h1 : inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
        (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) (Yf (γ 0)))) (Xf (γ 0))) w =
        inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ mfderiv I_M I_N φ (γ r) (Xf (γ r))) 0)
          (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) (Yf (γ 0)))) := by
      rw [inner_alongCurve_mfderiv_normal hφ hXf_d w
        (htr (γ 0) (Yf (γ 0)) (hYf_mem (γ 0) hx)) hγ_def.symm,
        shapeOperator_selfAdjoint I_M I_N _ _ w (Xf (γ 0)), real_inner_comm]
    have h2 : inner ℝ (shapeOperator I_M I_N (hφ.contMDiff.contMDiffAt)
        (J (φ (γ 0)) (mfderiv I_M I_N φ (γ 0) (Xf (γ 0)))) (Yf (γ 0))) w =
        -inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (Xf (γ r)))) 0)
          (mfderiv I_M I_N φ (γ 0) (Yf (γ 0))) := by
      have h_eq : alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ J (φ (γ r)) (mfderiv I_M I_N φ (γ r) (Xf (γ r)))) 0 =
          alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ slantNormOp I_M I_N hφ J (γ r) (Xf (γ r))) 0 := by
        dsimp only [Function.comp_def]
        exact alongCurve_congr _ _ _ hJX_eq
      rw [h_eq, inner_alongCurve_slantNormOp_tangent hφ J hXf_d w (Yf (γ 0)) hγ_def.symm,
        gJ.slantNormOp_eq_J_mfderiv_of_mem_distPerp (hXf_mem (γ 0) hx),
        neg_neg, shapeOperator_selfAdjoint I_M I_N _ _ w (Yf (γ 0)), real_inner_comm]
    rw [h1, h2]
    dsimp only [Function.comp_def]
    rw [alongCurve_J_apply (I_N := I_N) hK
        ((mdifferentiableAt_totalSpace_mfderiv hφ hXf_d).comp 0 hγ_diff),
      hK.isRiemannianHermitian.inner_apply_left (φ (γ 0))]
    ring
  have hbr_top : mlieBracket I_M Xf Yf x ∈ gJ.distT x ⊔ gJ.distPerp x ⊔ gJ.distTheta x := by
    rw [gJ.sup_eq_top]; exact Submodule.mem_top
  rw [Submodule.mem_sup] at hbr_top
  obtain ⟨w_tp, hw_tp, z, hz, hwz⟩ := hbr_top
  rw [Submodule.mem_sup] at hw_tp
  obtain ⟨u, hu, y, hy, rfl⟩ := hw_tp
  have hbr_T : inner ℝ (mlieBracket I_M Xf Yf x) u = 0 := by
    rw [← htor hXf_d hYf_d, inner_sub_left,
      gJ.inner_leviCivita_perp_perp_T hK hYf_d hYf_ev hu,
      gJ.inner_leviCivita_perp_perp_T hK hXf_d hXf_ev hu, hsym]
    ring
  have hbr_Theta : inner ℝ (mlieBracket I_M Xf Yf x) z = 0 := by
    rw [← htor hXf_d hYf_d, inner_sub_left,
      gJ.inner_leviCivita_perp_perp_theta hK (hcos x) hYf_d hYf_ev hz,
      gJ.inner_leviCivita_perp_perp_theta hK (hcos x) hXf_d hXf_ev hz, hsym,
      shapeOperator_selfAdjoint I_M I_N _ _ (Xf x) (Yf x), real_inner_comm (Xf x) _]
    ring
  have hu0 : inner ℝ u u = 0 := by
    have h := hbr_T
    rw [← hwz, inner_add_left, inner_add_left, real_inner_comm u y,
      gJ.orthogonal_T_perp x u y hu hy, add_zero] at h
    linarith [gJ.orthogonal_T_theta x u z hu hz, real_inner_comm u z]
  have hz0 : inner ℝ z z = 0 := by
    have h := hbr_Theta
    rw [← hwz, inner_add_left, inner_add_left, gJ.orthogonal_T_theta x u z hu hz,
      gJ.orthogonal_perp_theta x y z hy hz, zero_add, zero_add] at h
    exact h
  rw [← hwz, inner_self_eq_zero.mp hu0, inner_self_eq_zero.mp hz0, zero_add, add_zero]
  exact hy

end Lemma32AndIntegrability

end GeneralizedJInducedOrderOne

end Papers.arxiv_1611_08469

end
