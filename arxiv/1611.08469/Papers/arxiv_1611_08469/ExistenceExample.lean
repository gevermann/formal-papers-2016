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

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-!
# Sharp Non-Existence Conditions for Biwarped Product Submanifolds

Section 4.1 (Corollaries 4.1–4.3) of Taştan (`arXiv:1611.08469v1`):

- **Corollary 4.1 (sharp form)** (`nonexistence_biwarped_perp_T_theta`): every biwarped product
  submanifold `M_⊥ ×_f M_T ×_σ M_θ` of a Kähler manifold `(M̄, J, g)` with `M_⊥` totally real and
  `M_T` holomorphic (of positive dimension) has `df = 0`.
- **Corollary 4.2 (sharp form)** (`nonexistence_biwarped_theta_T_perp`): every biwarped product
  submanifold `M_θ ×_f M_T ×_σ M_⊥` of a Kähler manifold `(M̄, J, g)` with `M_T` holomorphic (of
  positive dimension) has `df = 0`.
- **Corollary 4.3 (sharp form)** (`nonexistence_biwarped_T_phi_perp`): every biwarped product
  submanifold `M_T ×_f M_φ ×_σ M_⊥` of a Kähler manifold `(M̄, J, g)` with `M_T` holomorphic, `M_φ`
  proper slant (with constant slant angle `θ ∈ (0, π / 2)` and positive dimension), and `M_⊥`
  totally real has `df = 0`.

## Main declarations

- `Papers.arxiv_1611_08469.nonexistence_biwarped_perp_T_theta`: Corollary 4.1 (sharp `df₁ = 0`).
- `Papers.arxiv_1611_08469.nonexistence_biwarped_theta_T_perp`: Corollary 4.2 (sharp `df₁ = 0`).
- `Papers.arxiv_1611_08469.nonexistence_biwarped_T_phi_perp`: Corollary 4.3 (sharp `df₁ = 0`).

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 4.1):

- Corollary 4.1 (`lines 392–395`): `nonexistence_biwarped_perp_T_theta`.
- Corollary 4.2 (`lines 398–400`): `nonexistence_biwarped_theta_T_perp`.
- Corollary 4.3 (`lines 404–407`): `nonexistence_biwarped_T_phi_perp`.

## Formalization notes

In `main.tex` (`lines 127–129, 392–407`), a biwarped product
`M₀ ×_f M₁ ×_σ M₂` is defined to be *trivial* iff both `f` and `σ` are constants, and Corollaries
4.1–4.3 claim that no non-trivial biwarped product submanifolds exist in the types
`M_⊥ ×_f M_T ×_σ M_θ`, `M_θ ×_f M_T ×_σ M_⊥`, and `M_T ×_f M_φ ×_σ M_⊥`. While `df = 0` holds
in all three cases (proved here), `dσ` need not vanish when `f ≡ 1`: explicit global non-trivial
counterexamples with `f ≡ 1` and non-constant `σ` are constructed in `ErratumCor41.lean`,
`ErratumCor42.lean`, and `ErratumCor43.lean`, and documented in `README.md`
(`## Formalization Notes`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

section NonExistence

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

private lemma mem_fiber₁Distribution_iff
    {p : M_prod} {v : TangentSpace I_prod p} :
    v ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p ↔
      (tripleTangentEquiv p v).1 = 0 ∧ (tripleTangentEquiv p v).2.2 = 0 :=
  Iff.rfl

private lemma mdifferentiableAt_liftBase [IsManifold I₀ 2 M₀] [IsManifold I₁ 2 M₁]
    [IsManifold I₂ 2 M₂]
    {X₀ : Π x₀ : M₀, TangentSpace I₀ x₀} {p : M_prod} (hX₀ : MDiffAt (T% X₀) p.1) :
    MDiffAt (T% (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) X₀)) p :=
  mdiffAt_liftBase hX₀

private lemma mdifferentiableAt_liftFiber₁ [IsManifold I₀ 2 M₀] [IsManifold I₁ 2 M₁]
    [IsManifold I₂ 2 M₂]
    {X₁ : Π x₁ : M₁, TangentSpace I₁ x₁} {p : M_prod} (hX₁ : MDiffAt (T% X₁) p.2.1) :
    MDiffAt (T% (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁)) p :=
  mdiffAt_liftFiber₁ hX₁

private lemma inner_liftBase_liftFiber₁
    [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
    [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
    [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
    {instRP : RiemannianBundle (fun p : M_prod ↦ TangentSpace I_prod p)}
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (X₀ : Π x₀ : M₀, TangentSpace I₀ x₀) (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁)
    (p : M_prod) :
    let _ := instRP
    inner ℝ (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) X₀ p)
      (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁ p) = 0 := by
  intro _
  rw [hbw.inner_eq, tripleTangentEquiv_liftBase, tripleTangentEquiv_liftFiber₁]
  simp

private lemma inner_liftFiber₁_self
    [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
    [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
    [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
    {instRP : RiemannianBundle (fun p : M_prod ↦ TangentSpace I_prod p)}
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (X₁ : Π x₁ : M₁, TangentSpace I₁ x₁) (p : M_prod) :
    let _ := instRP
    inner ℝ (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁ p)
      (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X₁ p) =
      f₁ p.1 ^ 2 * inner ℝ (X₁ p.2.1) (X₁ p.2.1) := by
  intro _
  rw [hbw.inner_eq, tripleTangentEquiv_liftFiber₁]
  simp

private lemma liftBase_tripleTangentEquiv_eq [IsManifold I₀ 1 M₀]
    {p : M_prod} {v : TangentSpace I_prod p}
    (hv : v ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) :
    liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
      (FiberBundle.extend E₀ (tripleTangentEquiv p v).1) p = v := by
  apply (tripleTangentEquiv p).injective
  rw [tripleTangentEquiv_liftBase, FiberBundle.extend_apply_self]
  exact Prod.ext rfl (Prod.ext hv.1.symm hv.2.symm)

private lemma liftFiber₁_tripleTangentEquiv_eq [IsManifold I₁ 1 M₁]
    {p : M_prod} {w : TangentSpace I_prod p}
    (hw : w ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) :
    liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
      (FiberBundle.extend E₁ (tripleTangentEquiv p w).2.1) p = w := by
  apply (tripleTangentEquiv p).injective
  rw [tripleTangentEquiv_liftFiber₁, FiberBundle.extend_apply_self]
  exact Prod.ext hw.1.symm (Prod.ext rfl hw.2.symm)

private lemma mvfderiv_log_comp
    {f : M₀ → ℝ} {x₀ : M₀} (hf : MDiffAt f x₀) (hfpos : 0 < f x₀)
    (v₀ : TangentSpace I₀ x₀) :
    mvfderiv I₀ (fun y ↦ Real.log (f y)) x₀ v₀ = (f x₀)⁻¹ * mvfderiv I₀ f x₀ v₀ := by
  have hlog : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.log (f x₀) :=
    (Real.differentiableAt_log hfpos.ne').mdifferentiableAt
  have hcomp : mvfderiv I₀ (Real.log ∘ f) x₀ v₀ =
      mvfderiv 𝓘(ℝ, ℝ) Real.log (f x₀) (mfderiv I₀ 𝓘(ℝ, ℝ) f x₀ v₀) :=
    mfderiv_comp_apply x₀ hlog hf v₀
  change mvfderiv I₀ (Real.log ∘ f) x₀ v₀ = (f x₀)⁻¹ * mvfderiv I₀ f x₀ v₀
  rw [hcomp, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv,
    smul_eq_mul, Real.deriv_log, mul_comm]
  rfl

section SlantHelpers

variable
  [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

private lemma slantTanOp_mem_baseDistribution
    {instRP : RiemannianBundle (fun p : M_prod ↦ TangentSpace I_prod p)}
    {φ : M_prod → N} (hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N}
    (hHol₀ : IsHolomorphicDist I_prod I_N φ J
      (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (p : M_prod) {v : TangentSpace I_prod p}
    (hv : v ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) :
    let _ := instRP
    slantTanOp I_prod I_N hφ J p v ∈
      baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p ∧
    mfderiv I_prod I_N φ p (slantTanOp I_prod I_N hφ J p v) =
      J (φ p) (mfderiv I_prod I_N φ p v) := by
  intro _
  let _ : FiniteDimensional ℝ (TangentSpace I_prod p) :=
    (tangentSpaceCastModel I_prod p).toLinearEquiv.finiteDimensional
  obtain ⟨w, hw, hJw⟩ := (isHolomorphicDist_iff I_prod I_N φ J _).mp hHol₀ p v hv
  have hproj :
      (tangentRange I_prod I_N φ p).starProjection
        (J (φ p) (mfderiv I_prod I_N φ p v)) = mfderiv I_prod I_N φ p w := by
    rw [hJw]
    exact Submodule.starProjection_eq_self_iff.mpr (mem_tangentRange_mfderiv I_prod I_N φ p w)
  have heq : slantTanOp I_prod I_N hφ J p v = w :=
    hφ.mfderiv_injective p ((mfderiv_slantTanOp I_prod I_N hφ J p v).trans hproj)
  rw [heq]
  exact ⟨hw, hJw.symm⟩

private lemma slantTanOp_mem_fiber₁Distribution
    {instRP : RiemannianBundle (fun p : M_prod ↦ TangentSpace I_prod p)}
    {φ : M_prod → N} (hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N}
    (hHol₁ : IsHolomorphicDist I_prod I_N φ J
      (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (p : M_prod) {v : TangentSpace I_prod p}
    (hv : v ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) :
    let _ := instRP
    slantTanOp I_prod I_N hφ J p v ∈
      fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p ∧
    mfderiv I_prod I_N φ p (slantTanOp I_prod I_N hφ J p v) =
      J (φ p) (mfderiv I_prod I_N φ p v) := by
  intro _
  let _ : FiniteDimensional ℝ (TangentSpace I_prod p) :=
    (tangentSpaceCastModel I_prod p).toLinearEquiv.finiteDimensional
  obtain ⟨w, hw, hJw⟩ := (isHolomorphicDist_iff I_prod I_N φ J _).mp hHol₁ p v hv
  have hproj :
      (tangentRange I_prod I_N φ p).starProjection
        (J (φ p) (mfderiv I_prod I_N φ p v)) = mfderiv I_prod I_N φ p w := by
    rw [hJw]
    exact Submodule.starProjection_eq_self_iff.mpr (mem_tangentRange_mfderiv I_prod I_N φ p w)
  have heq : slantTanOp I_prod I_N hφ J p v = w :=
    hφ.mfderiv_injective p ((mfderiv_slantTanOp I_prod I_N hφ J p v).trans hproj)
  rw [heq]
  exact ⟨hw, hJw.symm⟩

private lemma slantTanOp_mem_fiber₁Distribution_of_biwarped
    [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
    [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
    [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
    {instRP : RiemannianBundle (fun p : M_prod ↦ TangentSpace I_prod p)}
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
    [IsManifold I₀ 1 M₀] [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} (hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (hHol₀ : IsHolomorphicDist I_prod I_N φ J
      (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (hTotReal₂ : IsTotallyRealDist I_prod I_N φ J
      (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (q : M_prod) {Y : TangentSpace I_prod q}
    (hY : Y ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) q) :
    let _ := instRP
    slantTanOp I_prod I_N hφ J q Y ∈
      fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) q := by
  intro _
  let _ : FiniteDimensional ℝ (TangentSpace I_prod q) :=
    (tangentSpaceCastModel I_prod q).toLinearEquiv.finiteDimensional
  have hY_eq := liftFiber₁_tripleTangentEquiv_eq hY
  rw [mem_fiber₁Distribution_iff]
  refine ⟨?_, ?_⟩
  · apply ext_inner_right ℝ; intro u₀
    let u := liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
      (FiberBundle.extend E₀ u₀) q
    have hu : u ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) q :=
      liftBase_mem_baseDistribution _ q
    have h1 : inner ℝ (slantTanOp I_prod I_N hφ J q Y) u =
        inner ℝ (tripleTangentEquiv q (slantTanOp I_prod I_N hφ J q Y)).1 u₀ := by
      rw [hbw.inner_eq]
      dsimp only [u]
      rw [tripleTangentEquiv_liftBase, FiberBundle.extend_apply_self]
      simp
    rw [← h1, inner_slantTanOp_left I_prod I_N hφ hK.isRiemannianHermitian]
    have hu' := (slantTanOp_mem_baseDistribution hφ hHol₀ q hu).1
    have horth0 : inner ℝ (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
        (FiberBundle.extend E₁ (tripleTangentEquiv q Y).2.1) q)
        (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
          (FiberBundle.extend E₀
            (tripleTangentEquiv q (slantTanOp I_prod I_N hφ J q u)).1) q) = 0 := by
      rw [real_inner_comm]
      exact inner_liftBase_liftFiber₁ hbw _ _ q
    rw [← liftBase_tripleTangentEquiv_eq hu', ← hY_eq, horth0, neg_zero, inner_zero_left]
  · apply ext_inner_right ℝ; intro u₂
    by_cases hf₂0 : f₂ q.1 = 0
    · have hz : liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁)
          (FiberBundle.extend E₂ u₂) q = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ), hbw.inner_eq, tripleTangentEquiv_liftFiber₂]
        simp [hf₂0]
      have hu₂0 : u₂ = 0 := by
        have h := congrArg (fun v ↦ (tripleTangentEquiv q v).2.2) hz
        rw [tripleTangentEquiv_liftFiber₂, FiberBundle.extend_apply_self, map_zero] at h
        exact h
      subst hu₂0
      simp only [inner_zero_right]
    have hf₂_pos : 0 < f₂ q.1 ^ 2 := sq_pos_of_ne_zero hf₂0
    apply mul_left_cancel₀ hf₂_pos.ne'
    rw [inner_zero_left, mul_zero]
    let u := liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁)
      (FiberBundle.extend E₂ u₂) q
    have hu : u ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) q :=
      liftFiber₂_mem_fiber₂Distribution _ q
    have h1 : inner ℝ (slantTanOp I_prod I_N hφ J q Y) u =
        f₂ q.1 ^ 2 * inner ℝ (tripleTangentEquiv q (slantTanOp I_prod I_N hφ J q Y)).2.2 u₂ := by
      rw [hbw.inner_eq]
      dsimp only [u]
      rw [tripleTangentEquiv_liftFiber₂, FiberBundle.extend_apply_self]
      simp
    rw [← h1, ← hφ.inner_mfderiv q, mfderiv_slantTanOp,
      Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (mem_tangentRange_mfderiv I_prod I_N φ q u),
      hK.isRiemannianHermitian.inner_apply_left]
    have horth := (mem_normalSpace_iff I_prod I_N φ q _).mp
      ((isTotallyRealDist_iff I_prod I_N φ J _).mp hTotReal₂ q u hu) Y
    rw [horth, neg_zero]

private lemma inner_slantTanOp_self_eq_zero
    {instRP : RiemannianBundle (fun p : M_prod ↦ TangentSpace I_prod p)}
    {φ : M_prod → N} (hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N} (hJ : J.IsRiemannianHermitian)
    (p : M_prod) (v : TangentSpace I_prod p) :
    let _ := instRP
    inner ℝ (slantTanOp I_prod I_N hφ J p v) v = 0 := by
  intro _
  have h1 := inner_slantTanOp_left I_prod I_N hφ hJ p v v
  have h2 : inner ℝ v (slantTanOp I_prod I_N hφ J p v) =
      inner ℝ (slantTanOp I_prod I_N hφ J p v) v := real_inner_comm _ _
  linarith

section ConnectionHelpers

variable
  [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [IsManifold I₂ ∞ M₂]
  [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  {instRP : RiemannianBundle (fun p : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) p)}
  [instCRP : let _ := instRP
    IsContMDiffRiemannianBundle (I₀.prod (I₁.prod I₂)) ∞ (E₀ × (E₁ × E₂))
      (fun p : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) p)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

private lemma deriv_inner_J_base_fiber₁
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} (hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (hHol₁ : IsHolomorphicDist I_prod I_N φ J
      (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (p : M_prod) (X₀ : TangentSpace I₀ p.1)
    {u w : TangentSpace I_prod p}
    (hw : w ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) :
    let _ := instRP
    inner ℝ (leviCivitaConnection I_prod M_prod
          (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
            (FiberBundle.extend E₀ X₀)) p u)
        (slantTanOp I_prod I_N hφ J p w) -
      inner ℝ (slantTanOp I_prod I_N hφ J p
          (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
            (FiberBundle.extend E₀ X₀) p))
        (leviCivitaConnection I_prod M_prod
          (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
            (FiberBundle.extend E₁ (tripleTangentEquiv p w).2.1)) p u) -
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p u w)
        (slantNormOp I_prod I_N hφ J p
          (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
            (FiberBundle.extend E₀ X₀) p)) = 0 := by
  intro _
  let X_ext₀ := FiberBundle.extend E₀ X₀
  let X_ext : Π q : M_prod, TangentSpace I_prod q := liftBase X_ext₀
  let W₁ := FiberBundle.extend E₁ (tripleTangentEquiv p w).2.1
  let W_ext : Π q : M_prod, TangentSpace I_prod q := liftFiber₁ W₁
  have hX_diff : MDiffAt (T% X_ext) p :=
    mdifferentiableAt_liftBase (FiberBundle.mdifferentiableAt_extend I₀ E₀ X₀)
  have hW_diff : MDiffAt (T% W_ext) p :=
    mdifferentiableAt_liftFiber₁ (FiberBundle.mdifferentiableAt_extend I₁ E₁ _)
  have hWp : W_ext p = w := liftFiber₁_tripleTangentEquiv_eq hw
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic p u
  have hs_nhds : geodesicInterval I_prod M_prod p u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff0 : MDiffAt (maximalGeodesic I_prod M_prod p u) 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  generalize hγ_def : maximalGeodesic I_prod M_prod p u = γ
  have hγ_diff : MDiffAt γ 0 := hγ_def ▸ hγ_diff0
  have hγ0 : γ 0 = p := hγ_def ▸ maximalGeodesic_zero p u
  rcases hγ0 with rfl
  have hφγ : MDiffAt (φ ∘ γ) 0 := (hφ.mdifferentiableAt (by norm_num) (γ 0)).comp 0 hγ_diff
  have hdφX : MDiffAt (fun r ↦ TotalSpace.mk' E_N (φ (γ r))
      (mfderiv I_prod I_N φ (γ r) (X_ext (γ r)))) 0 :=
    (mdifferentiableAt_totalSpace_mfderiv hφ hX_diff).comp 0 hγ_diff
  have hJdφX_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (φ ∘ γ)
      (fun r ↦ J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (X_ext (γ r)))) (φ (γ 0))) 0 :=
    differentiableAt_sectionCoord (φ ∘ γ) _
      (((J.toEndomorphism.contMDiff.mdifferentiableAt (x := φ (γ 0)) (by simp)).comp 0 hφγ
        |>.clm_bundle_apply hdφX))
      (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ (γ 0)))
  have hdφW_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (φ ∘ γ)
      (fun r ↦ mfderiv I_prod I_N φ (γ r) (W_ext (γ r))) (φ (γ 0))) 0 :=
    differentiableAt_sectionCoord (φ ∘ γ) _
      ((mdifferentiableAt_totalSpace_mfderiv hφ hW_diff).comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ (γ 0)))
  have hd := (isMetricCompatible_leviCivitaConnection I_N).hasDerivAt_inner_alongCurve
    hφγ hJdφX_coord hdφW_coord
  have h0 : (fun r ↦ inner ℝ (J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (X_ext (γ r))))
      (mfderiv I_prod I_N φ (γ r) (W_ext (γ r)))) = fun _ ↦ 0 := funext fun r ↦ by
    rw [← mfderiv_slantTanOp_add_slantNormOp I_prod I_N hφ J (γ r) (X_ext (γ r)), inner_add_left,
      hφ.inner_mfderiv (γ r), inner_slantNormOp_mfderiv_eq_zero, add_zero,
      inner_slantTanOp_left I_prod I_N hφ hK.isRiemannianHermitian]
    have hTw := (slantTanOp_mem_fiber₁Distribution hφ hHol₁ (γ r)
      (liftFiber₁_mem_fiber₁Distribution W₁ (γ r))).1
    rw [← liftFiber₁_tripleTangentEquiv_eq hTw, inner_liftBase_liftFiber₁ hbw, neg_zero]
  rw [h0] at hd
  have huniq := hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hJw : mfderiv I_prod I_N φ (γ 0) (W_ext (γ 0)) =
      -J (φ (γ 0)) (mfderiv I_prod I_N φ (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) w)) := by
    rw [hWp, (slantTanOp_mem_fiber₁Distribution hφ hHol₁ (γ 0) hw).2, J.apply_apply, neg_neg]
  have hfirst : inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (X_ext (γ r)))) 0)
      (mfderiv I_prod I_N φ (γ 0) (W_ext (γ 0))) =
      -inner ℝ (leviCivitaConnection I_prod M_prod X_ext (γ 0) u)
        (slantTanOp I_prod I_N hφ J (γ 0) w) := by
    rw [hJw, inner_neg_right, inner_leviCivitaConnection_eq_inner_alongCurve_J hφ hK hX_diff u
      (slantTanOp I_prod I_N hφ J (γ 0) w) hγ_def.symm]
  have hsecond : inner ℝ (J (φ (γ 0)) (mfderiv I_prod I_N φ (γ 0) (X_ext (γ 0))))
      (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_prod I_N φ (γ r) (W_ext (γ r))) 0) =
      inner ℝ (slantTanOp I_prod I_N hφ J (γ 0) (X_ext (γ 0)))
        (leviCivitaConnection I_prod M_prod W_ext (γ 0) u) +
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ (γ 0) u w)
        (slantNormOp I_prod I_N hφ J (γ 0) (X_ext (γ 0))) := by
    have hcomm1 : inner ℝ
        (mfderiv I_prod I_N φ (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) (X_ext (γ 0))))
        (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ mfderiv I_prod I_N φ (γ r) (W_ext (γ r))) 0) =
        inner ℝ
          (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
            (fun r ↦ mfderiv I_prod I_N φ (γ r) (W_ext (γ r))) 0)
          (mfderiv I_prod I_N φ (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) (X_ext (γ 0)))) :=
      real_inner_comm _ _
    have hcomm2 : inner ℝ (slantNormOp I_prod I_N hφ J (γ 0) (X_ext (γ 0)))
        (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ mfderiv I_prod I_N φ (γ r) (W_ext (γ r))) 0) =
        inner ℝ
          (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
            (fun r ↦ mfderiv I_prod I_N φ (γ r) (W_ext (γ r))) 0)
          (slantNormOp I_prod I_N hφ J (γ 0) (X_ext (γ 0))) :=
      real_inner_comm _ _
    rw [← mfderiv_slantTanOp_add_slantNormOp I_prod I_N hφ J (γ 0) (X_ext (γ 0)), inner_add_left,
      hcomm1, inner_alongCurve_mfderiv_tangent hφ hW_diff u _ hγ_def.symm,
      real_inner_comm (leviCivitaConnection I_prod M_prod W_ext (γ 0) u),
      hcomm2, inner_alongCurve_mfderiv_normal hφ hW_diff u
        (slantNormOp_mem_normalSpace I_prod I_N hφ J (γ 0) (X_ext (γ 0))) hγ_def.symm,
      shapeOperator_inner, hWp]
  rw [hfirst, hsecond] at huniq
  linarith

private lemma deriv_inner_base_J_fiber₁
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} (hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (hHol₀ : IsHolomorphicDist I_prod I_N φ J
      (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (hTotReal₂ : IsTotallyRealDist I_prod I_N φ J
      (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (p : M_prod) (V₀ : TangentSpace I₀ p.1)
    {u : TangentSpace I_prod p} {Y : TangentSpace I_prod p}
    (hY : Y ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) :
    let _ := instRP
    inner ℝ (leviCivitaConnection I_prod M_prod
          (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
            (FiberBundle.extend E₀ V₀)) p u)
        (slantTanOp I_prod I_N hφ J p Y) +
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p u
          (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
            (FiberBundle.extend E₀ V₀) p))
        (slantNormOp I_prod I_N hφ J p Y) -
      inner ℝ (slantTanOp I_prod I_N hφ J p
          (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
            (FiberBundle.extend E₀ V₀) p))
        (leviCivitaConnection I_prod M_prod
          (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
            (FiberBundle.extend E₁ (tripleTangentEquiv p Y).2.1)) p u) = 0 := by
  intro _
  let V_ext₀ := FiberBundle.extend E₀ V₀
  let V_ext : Π q : M_prod, TangentSpace I_prod q := liftBase V_ext₀
  let Y₁ := FiberBundle.extend E₁ (tripleTangentEquiv p Y).2.1
  let Y_ext : Π q : M_prod, TangentSpace I_prod q := liftFiber₁ Y₁
  have hV_diff : MDiffAt (T% V_ext) p :=
    mdifferentiableAt_liftBase (FiberBundle.mdifferentiableAt_extend I₀ E₀ V₀)
  have hY_diff : MDiffAt (T% Y_ext) p :=
    mdifferentiableAt_liftFiber₁ (FiberBundle.mdifferentiableAt_extend I₁ E₁ _)
  have hYp : Y_ext p = Y := liftFiber₁_tripleTangentEquiv_eq hY
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic p u
  have hs_nhds : geodesicInterval I_prod M_prod p u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff0 : MDiffAt (maximalGeodesic I_prod M_prod p u) 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  generalize hγ_def : maximalGeodesic I_prod M_prod p u = γ
  have hγ_diff : MDiffAt γ 0 := hγ_def ▸ hγ_diff0
  have hγ0 : γ 0 = p := hγ_def ▸ maximalGeodesic_zero p u
  rcases hγ0 with rfl
  have hφγ : MDiffAt (φ ∘ γ) 0 := (hφ.mdifferentiableAt (by norm_num) (γ 0)).comp 0 hγ_diff
  have hdφV_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (φ ∘ γ)
      (fun r ↦ mfderiv I_prod I_N φ (γ r) (V_ext (γ r))) (φ (γ 0))) 0 :=
    differentiableAt_sectionCoord (φ ∘ γ) _
      ((mdifferentiableAt_totalSpace_mfderiv hφ hV_diff).comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ (γ 0)))
  have hdφY : MDiffAt (fun r ↦ TotalSpace.mk' E_N (φ (γ r))
      (mfderiv I_prod I_N φ (γ r) (Y_ext (γ r)))) 0 :=
    (mdifferentiableAt_totalSpace_mfderiv hφ hY_diff).comp 0 hγ_diff
  have hJdφY_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (φ ∘ γ)
      (fun r ↦ J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (Y_ext (γ r)))) (φ (γ 0))) 0 :=
    differentiableAt_sectionCoord (φ ∘ γ) _
      (((J.toEndomorphism.contMDiff.mdifferentiableAt (x := φ (γ 0)) (by simp)).comp 0 hφγ
        |>.clm_bundle_apply hdφY))
      (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ (γ 0)))
  have hd := (isMetricCompatible_leviCivitaConnection I_N).hasDerivAt_inner_alongCurve
    hφγ hdφV_coord hJdφY_coord
  have h0 : (fun r ↦ inner ℝ (mfderiv I_prod I_N φ (γ r) (V_ext (γ r)))
      (J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (Y_ext (γ r))))) = fun _ ↦ 0 := funext fun r ↦ by
    have hcomm0 : inner ℝ (mfderiv I_prod I_N φ (γ r) (V_ext (γ r)))
        (slantNormOp I_prod I_N hφ J (γ r) (Y_ext (γ r))) =
        inner ℝ (slantNormOp I_prod I_N hφ J (γ r) (Y_ext (γ r)))
          (mfderiv I_prod I_N φ (γ r) (V_ext (γ r))) := real_inner_comm _ _
    rw [← mfderiv_slantTanOp_add_slantNormOp I_prod I_N hφ J (γ r) (Y_ext (γ r)), inner_add_right,
      hφ.inner_mfderiv (γ r), hcomm0, inner_slantNormOp_mfderiv_eq_zero, add_zero]
    have hTY := slantTanOp_mem_fiber₁Distribution_of_biwarped hbw hφ hK hHol₀ hTotReal₂ (γ r)
      (liftFiber₁_mem_fiber₁Distribution Y₁ (γ r))
    rw [← liftFiber₁_tripleTangentEquiv_eq hTY, inner_liftBase_liftFiber₁ hbw]
  rw [h0] at hd
  have huniq := hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hfirst : inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ mfderiv I_prod I_N φ (γ r) (V_ext (γ r))) 0)
      (J (φ (γ 0)) (mfderiv I_prod I_N φ (γ 0) (Y_ext (γ 0)))) =
      inner ℝ (leviCivitaConnection I_prod M_prod V_ext (γ 0) u)
        (slantTanOp I_prod I_N hφ J (γ 0) Y) +
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ (γ 0) u (V_ext (γ 0)))
        (slantNormOp I_prod I_N hφ J (γ 0) Y) := by
    rw [hYp, ← mfderiv_slantTanOp_add_slantNormOp I_prod I_N hφ J (γ 0) Y, inner_add_right,
      inner_alongCurve_mfderiv_tangent hφ hV_diff u _ hγ_def.symm,
      inner_alongCurve_mfderiv_normal hφ hV_diff u
        (slantNormOp_mem_normalSpace I_prod I_N hφ J (γ 0) Y) hγ_def.symm,
      shapeOperator_inner]
  have hJV' : mfderiv I_prod I_N φ (γ 0) (V_ext (γ 0)) =
      -J (φ (γ 0))
        (mfderiv I_prod I_N φ (γ 0) (slantTanOp I_prod I_N hφ J (γ 0) (V_ext (γ 0)))) := by
    rw [(slantTanOp_mem_baseDistribution hφ hHol₀ (γ 0)
      (liftBase_mem_baseDistribution V_ext₀ (γ 0))).2, J.apply_apply, neg_neg]
  have hsecond : inner ℝ (mfderiv I_prod I_N φ (γ 0) (V_ext (γ 0)))
      (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (Y_ext (γ r)))) 0) =
      -inner ℝ (slantTanOp I_prod I_N hφ J (γ 0) (V_ext (γ 0)))
        (leviCivitaConnection I_prod M_prod Y_ext (γ 0) u) := by
    have hcomm : inner ℝ
        (J (φ (γ 0)) (mfderiv I_prod I_N φ (γ 0)
          (slantTanOp I_prod I_N hφ J (γ 0) (V_ext (γ 0)))))
        (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
          (fun r ↦ J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (Y_ext (γ r)))) 0) =
        inner ℝ
          (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
            (fun r ↦ J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (Y_ext (γ r)))) 0)
          (J (φ (γ 0)) (mfderiv I_prod I_N φ (γ 0)
            (slantTanOp I_prod I_N hφ J (γ 0) (V_ext (γ 0))))) := real_inner_comm _ _
    have hrhs : inner ℝ (slantTanOp I_prod I_N hφ J (γ 0) (V_ext (γ 0)))
        (leviCivitaConnection I_prod M_prod Y_ext (γ 0) u) =
        inner ℝ (leviCivitaConnection I_prod M_prod Y_ext (γ 0) u)
          (slantTanOp I_prod I_N hφ J (γ 0) (V_ext (γ 0))) := real_inner_comm _ _
    rw [hJV', inner_neg_left, hcomm, hrhs,
      inner_leviCivitaConnection_eq_inner_alongCurve_J hφ hK hY_diff u
        (slantTanOp I_prod I_N hφ J (γ 0) (V_ext (γ 0))) hγ_def.symm]
  rw [hfirst, hsecond] at huniq
  linarith

end ConnectionHelpers

end SlantHelpers

section Corollaries

variable
  [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [IsManifold I₂ ∞ M₂]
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

private lemma isContMDiff_one
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    (instR : RiemannianBundle (fun x : M' ↦ TangentSpace I' x))
    (instCR : let _ := instR
      IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)) :
    let _ := instR
    IsContMDiffRiemannianBundle I' 1 E' (fun x : M' ↦ TangentSpace I' x) :=
  let _ := instR; let _ := instCR; IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- **Corollary 4.1 (sharp `df₁ = 0` form)** (`lines 392–395`):
Any biwarped product submanifold `M_⊥ ×_{f₁} M_T ×_{f₂} M_θ` of a Kähler manifold `(N, J, g)`
with `M_⊥` totally real and `M_T` holomorphic (of positive dimension) has `df₁ = 0` everywhere on
`M_⊥`. Note that `f₂` need not be constant when `f₁ ≡ 1`; see `ErratumCor41.lean` and
`README.md` (`## Formalization Notes`). -/
theorem nonexistence_biwarped_perp_T_theta
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} (hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (hTotReal₀ : IsTotallyRealDist I_prod I_N φ J
      (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (hHol₁ : IsHolomorphicDist I_prod I_N φ J
      (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂)
    {x₁ : M₁} [Nontrivial (TangentSpace I₁ x₁)] [Nonempty M₂]
    (x₀ : M₀) (X₀ : TangentSpace I₀ x₀) :
    mvfderiv I₀ f₁ x₀ X₀ = 0 := by
  let _ := instRP
  have : IsContMDiffRiemannianBundle I_prod 1 _ _ := isContMDiff_one I_prod instRP instCRP
  obtain ⟨x₂⟩ := ‹Nonempty M₂›
  let p : M_prod := (x₀, (x₁, x₂))
  obtain ⟨V₁, hV₁⟩ := exists_ne (0 : TangentSpace I₁ x₁)
  let X_ext₀ := FiberBundle.extend E₀ X₀
  let X_ext : Π q : M_prod, TangentSpace I_prod q := liftBase X_ext₀
  have hTXp : slantTanOp I_prod I_N hφ J p (X_ext p) = 0 := by
    let _ : FiniteDimensional ℝ (TangentSpace I_prod p) :=
      (tangentSpaceCastModel I_prod p).toLinearEquiv.finiteDimensional
    apply hφ.mfderiv_injective p
    rw [mfderiv_slantTanOp, map_zero]
    have hu : J (φ p) (mfderiv I_prod I_N φ p (X_ext p)) ∈
        (tangentRange I_prod I_N φ p)ᗮ :=
      (isTotallyRealDist_iff I_prod I_N φ J _).mp hTotReal₀ p (X_ext p)
        (liftBase_mem_baseDistribution X_ext₀ p)
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [Submodule.inner_starProjection_left_eq_right]
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.coe_mem _) hu
  have hFXp : slantNormOp I_prod I_N hφ J p (X_ext p) =
      J (φ p) (mfderiv I_prod I_N φ p (X_ext p)) := by
    have h := mfderiv_slantTanOp_add_slantNormOp I_prod I_N hφ J p (X_ext p)
    rw [hTXp, map_zero, zero_add] at h
    exact h
  have hdiag : ∀ w ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p,
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p w w)
        (J (φ p) (mfderiv I_prod I_N φ p (X_ext p))) = 0 := by
    intro w hw
    have hid := (deriv_inner_J_base_fiber₁ hbw hφ hK hHol₁ p X₀ hw (u := w)).trans rfl
    rw [hTXp, inner_zero_left, sub_zero, hFXp] at hid
    have hlc : leviCivitaConnection I_prod M_prod X_ext p w =
        mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) x₀ X₀ • w := by
      rw [← liftFiber₁_tripleTangentEquiv_eq hw]
      have h := hbw.leviCivitaConnection_liftFiber₁_liftBase (p := p) (hf₁ x₀) (hf₁_pos x₀)
        (hf₂ x₀) (FiberBundle.mdifferentiableAt_extend I₀ E₀ X₀)
        (FiberBundle.extend E₁ (tripleTangentEquiv p w).2.1)
      simpa [X_ext, X_ext₀, p, FiberBundle.extend_apply_self] using h
    have hww_orth : inner ℝ w (slantTanOp I_prod I_N hφ J p w) = 0 := by
      rw [real_inner_comm]
      exact inner_slantTanOp_self_eq_zero hφ hK.isRiemannianHermitian p w
    rw [hlc, inner_smul_left, RCLike.conj_to_real, hww_orth, mul_zero, zero_sub,
      neg_eq_zero] at hid
    exact hid
  let v : TangentSpace I_prod p :=
    liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) (FiberBundle.extend E₁ V₁) p
  have hv : v ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
    liftFiber₁_mem_fiber₁Distribution _ p
  let v' : TangentSpace I_prod p := slantTanOp I_prod I_N hφ J p v
  have hv' : v' ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
    (slantTanOp_mem_fiber₁Distribution hφ hHol₁ p hv).1
  have hvv' : inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p v v')
      (J (φ p) (mfderiv I_prod I_N φ p (X_ext p))) = 0 := by
    have h1 := hdiag (v + v') ((fiber₁Distribution p).add_mem hv hv')
    have h2 := hdiag v hv
    have h3 := hdiag v' hv'
    have hbil := manifoldSecondFundamentalFormBilin_apply (I_M := I_prod) (I_N := I_N)
      (hφ.contMDiff.contMDiffAt (x := p))
    have hadd : manifoldSecondFundamentalForm I_prod I_N φ p (v + v') (v + v') =
        (manifoldSecondFundamentalForm I_prod I_N φ p v v +
          manifoldSecondFundamentalForm I_prod I_N φ p v' v) +
          (manifoldSecondFundamentalForm I_prod I_N φ p v v' +
            manifoldSecondFundamentalForm I_prod I_N φ p v' v') := by
      rw [← hbil, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        hbil, hbil, hbil, hbil]
    rw [hadd, manifoldSecondFundamentalForm_symm (hφ.contMDiff.contMDiffAt (x := p)) v' v,
      inner_add_left, inner_add_left, inner_add_left] at h1
    linarith
  have hid2 := (deriv_inner_J_base_fiber₁ hbw hφ hK hHol₁ p X₀ hv' (u := v)).trans rfl
  rw [hTXp, inner_zero_left, sub_zero, hFXp, hvv', sub_zero] at hid2
  have hTv' : slantTanOp I_prod I_N hφ J p v' = -v := by
    apply hφ.mfderiv_injective p
    rw [(slantTanOp_mem_fiber₁Distribution hφ hHol₁ p hv').2,
      (slantTanOp_mem_fiber₁Distribution hφ hHol₁ p hv).2, J.apply_apply, map_neg]
  have hlcv : leviCivitaConnection I_prod M_prod X_ext p v =
      mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) x₀ X₀ • v := by
    have h := hbw.leviCivitaConnection_liftFiber₁_liftBase (p := p) (hf₁ x₀) (hf₁_pos x₀)
      (hf₂ x₀) (FiberBundle.mdifferentiableAt_extend I₀ E₀ X₀) (FiberBundle.extend E₁ V₁)
    simpa [X_ext, X_ext₀, v, p, FiberBundle.extend_apply_self] using h
  rw [hTv', hlcv, inner_smul_left, inner_neg_right, RCLike.conj_to_real, mul_neg,
    neg_eq_zero, mul_eq_zero] at hid2
  have hvv_pos : 0 < inner ℝ v v := by
    rw [inner_liftFiber₁_self hbw, FiberBundle.extend_apply_self]
    exact mul_pos (sq_pos_of_pos (hf₁_pos x₀)) (real_inner_self_pos.mpr hV₁)
  have hlog : mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) x₀ X₀ = 0 :=
    hid2.resolve_right hvv_pos.ne'
  rw [mvfderiv_log_comp (hf₁ x₀) (hf₁_pos x₀) X₀, mul_eq_zero, inv_eq_zero] at hlog
  exact hlog.resolve_left (hf₁_pos x₀).ne'

/-- **Corollary 4.2 (sharp `df₁ = 0` form)** (`lines 398–400`):
Any biwarped product submanifold `M_₀ ×_{f₁} M_T ×_{f₂} M_₂` of a Kähler manifold `(N, J, g)`
whose first fiber `M_T` is holomorphic (of positive dimension) has `df₁ = 0` everywhere on the
base `M_₀`. Note that `f₂` need not be constant when `f₁ ≡ 1`; see `ErratumCor42.lean` and
`README.md` (`## Formalization Notes`). -/
theorem nonexistence_biwarped_theta_T_perp
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} (hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (hHol₁ : IsHolomorphicDist I_prod I_N φ J
      (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂)
    {x₁ : M₁} [Nontrivial (TangentSpace I₁ x₁)] [Nonempty M₂]
    (x₀ : M₀) (X₀ : TangentSpace I₀ x₀) :
    mvfderiv I₀ f₁ x₀ X₀ = 0 := by
  let _ := instRP
  have : IsContMDiffRiemannianBundle I_prod 1 _ _ := isContMDiff_one I_prod instRP instCRP
  obtain ⟨x₂⟩ := ‹Nonempty M₂›
  let p : M_prod := (x₀, (x₁, x₂))
  obtain ⟨V₁, hV₁⟩ := exists_ne (0 : TangentSpace I₁ x₁)
  let X_ext₀ := FiberBundle.extend E₀ X₀
  let X_ext : Π q : M_prod, TangentSpace I_prod q := liftBase X_ext₀
  let c : ℝ := mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) x₀
    (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p (X_ext p))).1
  have hdiag : ∀ w ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p,
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p w w)
        (slantNormOp I_prod I_N hφ J p (X_ext p)) = c * inner ℝ w w := by
    intro w hw
    have hid := (deriv_inner_J_base_fiber₁ hbw hφ hK hHol₁ p X₀ hw (u := w)).trans rfl
    have hlcX : leviCivitaConnection I_prod M_prod X_ext p w =
        mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) x₀ X₀ • w := by
      rw [← liftFiber₁_tripleTangentEquiv_eq hw]
      have h := hbw.leviCivitaConnection_liftFiber₁_liftBase (p := p) (hf₁ x₀) (hf₁_pos x₀)
        (hf₂ x₀) (FiberBundle.mdifferentiableAt_extend I₀ E₀ X₀)
        (FiberBundle.extend E₁ (tripleTangentEquiv p w).2.1)
      simpa [X_ext, X_ext₀, p, FiberBundle.extend_apply_self] using h
    have hlcW : inner ℝ (slantTanOp I_prod I_N hφ J p (X_ext p))
        (leviCivitaConnection I_prod M_prod
          (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
            (FiberBundle.extend E₁ (tripleTangentEquiv p w).2.1)) p w) =
        -c * inner ℝ w w := by
      have hw_eq := liftFiber₁_tripleTangentEquiv_eq hw
      have h := hbw.leviCivitaConnection_liftFiber₁_liftFiber₁ (p := p) (hf₁ x₀) (hf₁_pos x₀)
        (hf₂ x₀) (FiberBundle.extend E₁ (tripleTangentEquiv p w).2.1)
        (Z := FiberBundle.extend E₁ (tripleTangentEquiv p w).2.1)
        (FiberBundle.mdifferentiableAt_extend I₁ E₁ _)
      rw [hw_eq] at h
      rw [h, inner_sub_right]
      let W_lc : Π x₁' : M₁, TangentSpace I₁ x₁' := fun x₁' ↦
        leviCivitaConnection I₁ M₁
          (FiberBundle.extend E₁ (tripleTangentEquiv p w).2.1) x₁'
          (FiberBundle.extend E₁ (tripleTangentEquiv p w).2.1 x₁')
      have horth : inner ℝ (slantTanOp I_prod I_N hφ J p (X_ext p))
          (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) W_lc p) = 0 := by
        rw [inner_slantTanOp_left I_prod I_N hφ hK.isRiemannianHermitian]
        have hu' := (slantTanOp_mem_fiber₁Distribution hφ hHol₁ p
          (liftFiber₁_mem_fiber₁Distribution W_lc p)).1
        rw [← liftFiber₁_tripleTangentEquiv_eq hu', inner_liftBase_liftFiber₁ hbw, neg_zero]
      have hgrad : inner ℝ (slantTanOp I_prod I_N hφ J p (X_ext p))
          (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
            (mgradient I₀ (fun y ↦ Real.log (f₁ y))) p) = c := by
        rw [hbw.inner_eq, tripleTangentEquiv_liftBase]
        simp only [inner_zero_right, mul_zero, add_zero]
        rw [real_inner_comm]
        exact inner_mgradient _
      rw [horth, zero_sub, inner_smul_right, hgrad]
      ring
    have hww_orth : inner ℝ w (slantTanOp I_prod I_N hφ J p w) = 0 := by
      rw [real_inner_comm]
      exact inner_slantTanOp_self_eq_zero hφ hK.isRiemannianHermitian p w
    rw [hlcX, inner_smul_left, RCLike.conj_to_real, hww_orth, mul_zero, zero_sub, hlcW] at hid
    linarith
  let v : TangentSpace I_prod p :=
    liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) (FiberBundle.extend E₁ V₁) p
  have hv : v ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
    liftFiber₁_mem_fiber₁Distribution _ p
  let v' : TangentSpace I_prod p := slantTanOp I_prod I_N hφ J p v
  have hv' : v' ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
    (slantTanOp_mem_fiber₁Distribution hφ hHol₁ p hv).1
  have horth_vv' : inner ℝ v v' = 0 := by
    rw [real_inner_comm]
    exact inner_slantTanOp_self_eq_zero hφ hK.isRiemannianHermitian p v
  have hvv' : inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p v v')
      (slantNormOp I_prod I_N hφ J p (X_ext p)) = 0 := by
    have h1 := hdiag (v + v') ((fiber₁Distribution p).add_mem hv hv')
    have h2 := hdiag v hv
    have h3 := hdiag v' hv'
    have hbil := manifoldSecondFundamentalFormBilin_apply (I_M := I_prod) (I_N := I_N)
      (hφ.contMDiff.contMDiffAt (x := p))
    have hadd : manifoldSecondFundamentalForm I_prod I_N φ p (v + v') (v + v') =
        (manifoldSecondFundamentalForm I_prod I_N φ p v v +
          manifoldSecondFundamentalForm I_prod I_N φ p v' v) +
          (manifoldSecondFundamentalForm I_prod I_N φ p v v' +
            manifoldSecondFundamentalForm I_prod I_N φ p v' v') := by
      rw [← hbil, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        hbil, hbil, hbil, hbil]
    have horth_v'v : inner ℝ v' v = 0 := by rw [real_inner_comm]; exact horth_vv'
    rw [hadd, manifoldSecondFundamentalForm_symm (hφ.contMDiff.contMDiffAt (x := p)) v' v,
      inner_add_left, inner_add_left, inner_add_left,
      inner_add_left, inner_add_right, inner_add_right, horth_vv', horth_v'v] at h1
    ring_nf at h1
    linarith
  have hid2 := (deriv_inner_J_base_fiber₁ hbw hφ hK hHol₁ p X₀ hv' (u := v)).trans rfl
  rw [hvv', sub_zero] at hid2
  have hlcW2 : inner ℝ (slantTanOp I_prod I_N hφ J p (X_ext p))
      (leviCivitaConnection I_prod M_prod
        (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
          (FiberBundle.extend E₁ (tripleTangentEquiv p v').2.1)) p v) = 0 := by
    have hv_eq := liftFiber₁_tripleTangentEquiv_eq hv
    have hv'_eq := liftFiber₁_tripleTangentEquiv_eq hv'
    have h := hbw.leviCivitaConnection_liftFiber₁_liftFiber₁ (p := p) (hf₁ x₀) (hf₁_pos x₀)
      (hf₂ x₀) (FiberBundle.extend E₁ (tripleTangentEquiv p v).2.1)
      (Z := FiberBundle.extend E₁ (tripleTangentEquiv p v').2.1)
      (FiberBundle.mdifferentiableAt_extend I₁ E₁ _)
    rw [hv_eq, hv'_eq] at h
    rw [h, inner_sub_right]
    let W_lc2 : Π x₁' : M₁, TangentSpace I₁ x₁' := fun x₁' ↦
      leviCivitaConnection I₁ M₁
        (FiberBundle.extend E₁ (tripleTangentEquiv p v').2.1) x₁'
        (FiberBundle.extend E₁ (tripleTangentEquiv p v).2.1 x₁')
    have horth : inner ℝ (slantTanOp I_prod I_N hφ J p (X_ext p))
        (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) W_lc2 p) = 0 := by
      rw [inner_slantTanOp_left I_prod I_N hφ hK.isRiemannianHermitian]
      have hu' := (slantTanOp_mem_fiber₁Distribution hφ hHol₁ p
        (liftFiber₁_mem_fiber₁Distribution W_lc2 p)).1
      rw [← liftFiber₁_tripleTangentEquiv_eq hu', inner_liftBase_liftFiber₁ hbw, neg_zero]
    rw [horth, zero_sub, inner_smul_right, horth_vv', zero_mul, neg_zero]
  have hTv' : slantTanOp I_prod I_N hφ J p v' = -v := by
    apply hφ.mfderiv_injective p
    rw [(slantTanOp_mem_fiber₁Distribution hφ hHol₁ p hv').2,
      (slantTanOp_mem_fiber₁Distribution hφ hHol₁ p hv).2, J.apply_apply, map_neg]
  have hlcv : leviCivitaConnection I_prod M_prod X_ext p v =
      mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) x₀ X₀ • v := by
    have h := hbw.leviCivitaConnection_liftFiber₁_liftBase (p := p) (hf₁ x₀) (hf₁_pos x₀)
      (hf₂ x₀) (FiberBundle.mdifferentiableAt_extend I₀ E₀ X₀) (FiberBundle.extend E₁ V₁)
    simpa [X_ext, X_ext₀, v, p, FiberBundle.extend_apply_self] using h
  rw [hlcW2, sub_zero, hTv', hlcv, inner_smul_left, inner_neg_right, RCLike.conj_to_real, mul_neg,
    neg_eq_zero, mul_eq_zero] at hid2
  have hvv_pos : 0 < inner ℝ v v := by
    rw [inner_liftFiber₁_self hbw, FiberBundle.extend_apply_self]
    exact mul_pos (sq_pos_of_pos (hf₁_pos x₀)) (real_inner_self_pos.mpr hV₁)
  have hlog : mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) x₀ X₀ = 0 :=
    hid2.resolve_right hvv_pos.ne'
  rw [mvfderiv_log_comp (hf₁ x₀) (hf₁_pos x₀) X₀, mul_eq_zero, inv_eq_zero] at hlog
  exact hlog.resolve_left (hf₁_pos x₀).ne'

/-- **Corollary 4.3 (sharp `df₁ = 0` form)** (`lines 404–407`):
Any biwarped product submanifold `M_T ×_{f₁} M_φ ×_{f₂} M_⊥` of a Kähler manifold `(N, J, g)`
with `M_T` holomorphic, `M_φ` proper slant (with constant slant angle `θ₀ ∈ (0, π / 2)` and
positive dimension), and `M_⊥` totally real has `df₁ = 0` everywhere on `M_T`. Note that `f₂`
need not be constant when `f₁ ≡ 1`; see `ErratumCor43.lean` and `README.md`
(`## Formalization Notes`). -/
theorem nonexistence_biwarped_T_phi_perp
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} (hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ)
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (hHol₀ : IsHolomorphicDist I_prod I_N φ J
      (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hSlant₁ : IsSlantDist I_prod I_N hφ J
      (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)) θ₀)
    (hTotReal₂ : IsTotallyRealDist I_prod I_N φ J
      (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)))
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂)
    {x₁ : M₁} [Nontrivial (TangentSpace I₁ x₁)] [Nonempty M₂]
    (x₀ : M₀) (V₀ : TangentSpace I₀ x₀) :
    mvfderiv I₀ f₁ x₀ V₀ = 0 := by
  let _ := instRP
  have : IsContMDiffRiemannianBundle I_prod 1 _ _ := isContMDiff_one I_prod instRP instCRP
  obtain ⟨x₂⟩ := ‹Nonempty M₂›
  let p : M_prod := (x₀, (x₁, x₂))
  obtain ⟨X₁, hX₁⟩ := exists_ne (0 : TangentSpace I₁ x₁)
  let V_ext₀ := FiberBundle.extend E₀ V₀
  let V_ext : Π q : M_prod, TangentSpace I_prod q := liftBase V_ext₀
  let V : TangentSpace I_prod p := V_ext p
  let X_ext₁ := FiberBundle.extend E₁ X₁
  let X_ext : Π q : M_prod, TangentSpace I_prod q := liftFiber₁ X_ext₁
  let X : TangentSpace I_prod p := X_ext p
  have hX : X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
    liftFiber₁_mem_fiber₁Distribution X_ext₁ p
  let TX : TangentSpace I_prod p := slantTanOp I_prod I_N hφ J p X
  have hTX : TX ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
    slantTanOp_mem_fiber₁Distribution_of_biwarped hbw hφ hK hHol₀ hTotReal₂ p hX
  have hTTX : slantTanOp I_prod I_N hφ J p TX = -(Real.cos θ₀ ^ 2) • X :=
    (isSlantDist_iff I_prod I_N hφ J _ _).mp hSlant₁ p X hX
  have hcos : Real.cos θ₀ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo
      ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) hθ₀_pos, hθ₀_lt⟩).ne'
  have horth_X_TX : inner ℝ X TX = 0 := by
    rw [real_inner_comm]
    exact inner_slantTanOp_self_eq_zero hφ hK.isRiemannianHermitian p X
  let a : ℝ := mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) x₀ V₀
  have h_hVX_FTX : inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V X)
      (slantNormOp I_prod I_N hφ J p TX) = Real.cos θ₀ ^ 2 * a * inner ℝ X X := by
    have hid := (deriv_inner_base_J_fiber₁ hbw hφ hK hHol₀ hTotReal₂ p V₀ hTX (u := X)).trans rfl
    have hlcV : leviCivitaConnection I_prod M_prod V_ext p X = a • X := by
      have h := hbw.leviCivitaConnection_liftFiber₁_liftBase (p := p) (hf₁ x₀) (hf₁_pos x₀)
        (hf₂ x₀) (FiberBundle.mdifferentiableAt_extend I₀ E₀ V₀) X_ext₁
      simpa [V_ext, V_ext₀, X, X_ext, a, p, FiberBundle.extend_apply_self] using h
    have hlcTX : inner ℝ (slantTanOp I_prod I_N hφ J p V)
        (leviCivitaConnection I_prod M_prod
          (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
            (FiberBundle.extend E₁ (tripleTangentEquiv p TX).2.1)) p X) = 0 := by
      have h := hbw.leviCivitaConnection_liftFiber₁_liftFiber₁ (p := p) (hf₁ x₀) (hf₁_pos x₀)
        (hf₂ x₀) X_ext₁
        (Z := FiberBundle.extend E₁ (tripleTangentEquiv p TX).2.1)
        (FiberBundle.mdifferentiableAt_extend I₁ E₁ (tripleTangentEquiv p TX).2.1)
      have hX1 : liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂) X_ext₁ p = X := rfl
      rw [hX1] at h
      rw [h, inner_sub_right]
      have horth : inner ℝ (slantTanOp I_prod I_N hφ J p V)
          (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
            (fun x₁' ↦ leviCivitaConnection I₁ M₁
              (FiberBundle.extend E₁ (tripleTangentEquiv p TX).2.1) x₁'
              (FiberBundle.extend E₁ X₁ x₁')) p) = 0 := by
        have hTV : (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p V)).2.1 = 0 :=
          (slantTanOp_mem_baseDistribution hφ hHol₀ p
            (liftBase_mem_baseDistribution V_ext₀ p)).1.1
        rw [hbw.inner_eq, hTV, tripleTangentEquiv_liftFiber₁]
        simp only [inner_zero_left, inner_zero_right, mul_zero, add_zero]
      rw [horth, zero_sub, inner_smul_right, liftFiber₁_tripleTangentEquiv_eq hTX, horth_X_TX,
        zero_mul, neg_zero]
    rw [hlcV, hTTX, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hlcTX, sub_zero,
      manifoldSecondFundamentalForm_symm (hφ.contMDiff.contMDiffAt (x := p)) X
        (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
          (FiberBundle.extend E₀ V₀) p)] at hid
    linarith
  have hTX_norm : inner ℝ TX TX = Real.cos θ₀ ^ 2 * inner ℝ X X := by
    have h1 := inner_slantTanOp_left I_prod I_N hφ hK.isRiemannianHermitian p X TX
    change inner ℝ TX TX = _ at h1
    rw [h1, hTTX, inner_smul_right]; ring
  have h_hVTX_FX : inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V TX)
      (slantNormOp I_prod I_N hφ J p X) = -Real.cos θ₀ ^ 2 * a * inner ℝ X X := by
    have hid := (deriv_inner_base_J_fiber₁ hbw hφ hK hHol₀ hTotReal₂ p V₀ hX (u := TX)).trans rfl
    have hlcV : leviCivitaConnection I_prod M_prod V_ext p TX = a • TX := by
      rw [← liftFiber₁_tripleTangentEquiv_eq hTX]
      have h := hbw.leviCivitaConnection_liftFiber₁_liftBase (p := p) (hf₁ x₀) (hf₁_pos x₀)
        (hf₂ x₀) (FiberBundle.mdifferentiableAt_extend I₀ E₀ V₀)
        (FiberBundle.extend E₁ (tripleTangentEquiv p TX).2.1)
      simpa [V_ext, V_ext₀, a, p, FiberBundle.extend_apply_self] using h
    have hlcX : inner ℝ (slantTanOp I_prod I_N hφ J p V)
        (leviCivitaConnection I_prod M_prod
          (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
            (FiberBundle.extend E₁ (tripleTangentEquiv p X).2.1)) p TX) = 0 := by
      have h := hbw.leviCivitaConnection_liftFiber₁_liftFiber₁ (p := p) (hf₁ x₀) (hf₁_pos x₀)
        (hf₂ x₀) (FiberBundle.extend E₁ (tripleTangentEquiv p TX).2.1)
        (Z := FiberBundle.extend E₁ (tripleTangentEquiv p X).2.1)
        (FiberBundle.mdifferentiableAt_extend I₁ E₁ (tripleTangentEquiv p X).2.1)
      rw [liftFiber₁_tripleTangentEquiv_eq hTX, liftFiber₁_tripleTangentEquiv_eq hX] at h
      rw [h, inner_sub_right]
      have horth : inner ℝ (slantTanOp I_prod I_N hφ J p V)
          (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
            (fun x₁' ↦ leviCivitaConnection I₁ M₁
              (FiberBundle.extend E₁ (tripleTangentEquiv p X).2.1) x₁'
              (FiberBundle.extend E₁ (tripleTangentEquiv p TX).2.1 x₁')) p) = 0 := by
        have hTV : (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p V)).2.1 = 0 :=
          (slantTanOp_mem_baseDistribution hφ hHol₀ p
            (liftBase_mem_baseDistribution V_ext₀ p)).1.1
        rw [hbw.inner_eq, hTV, tripleTangentEquiv_liftFiber₁]
        simp only [inner_zero_left, inner_zero_right, mul_zero, add_zero]
      rw [horth, zero_sub, inner_smul_right, real_inner_comm, horth_X_TX, zero_mul, neg_zero]
    rw [hlcV, inner_smul_left, RCLike.conj_to_real, hTX_norm, hlcX, sub_zero,
      manifoldSecondFundamentalForm_symm (hφ.contMDiff.contMDiffAt (x := p)) TX
        (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
          (FiberBundle.extend E₀ V₀) p)] at hid
    linarith
  have hJFX : J (φ p) (slantNormOp I_prod I_N hφ J p X) =
      -(Real.sin θ₀ ^ 2) • mfderiv I_prod I_N φ p X -
        slantNormOp I_prod I_N hφ J p TX := by
    have h1 : slantNormOp I_prod I_N hφ J p X =
        J (φ p) (mfderiv I_prod I_N φ p X) - mfderiv I_prod I_N φ p TX :=
      eq_sub_of_add_eq' (mfderiv_slantTanOp_add_slantNormOp I_prod I_N hφ J p X)
    have hJJ : J (φ p) (J (φ p) (mfderiv I_prod I_N φ p X)) = -mfderiv I_prod I_N φ p X :=
      J.apply_apply (φ p) _
    have hJTX : J (φ p) (mfderiv I_prod I_N φ p TX) =
        mfderiv I_prod I_N φ p (-Real.cos θ₀ ^ 2 • X) +
          slantNormOp I_prod I_N hφ J p TX := by
      rw [← mfderiv_slantTanOp_add_slantNormOp I_prod I_N hφ J p TX, hTTX]
    rw [h1]
    dsimp only at hJJ hJTX ⊢
    rw [map_sub (J.toEndomorphism (φ p)), hJJ, hJTX, map_smul (mfderiv I_prod I_N φ p)]
    have hcoeff : Real.cos θ₀ ^ 2 - 1 = -(Real.sin θ₀ ^ 2) := by
      linarith [Real.sin_sq_add_cos_sq θ₀]
    calc -mfderiv I_prod I_N φ p X -
            (-Real.cos θ₀ ^ 2 • mfderiv I_prod I_N φ p X +
              slantNormOp I_prod I_N hφ J p TX)
        = (Real.cos θ₀ ^ 2 - 1) • mfderiv I_prod I_N φ p X -
            slantNormOp I_prod I_N hφ J p TX := by module
      _ = -(Real.sin θ₀ ^ 2) • mfderiv I_prod I_N φ p X -
            slantNormOp I_prod I_N hφ J p TX := by rw [hcoeff]
  have hX_diff : MDiffAt (T% X_ext) p :=
    mdifferentiableAt_liftFiber₁ (FiberBundle.mdifferentiableAt_extend I₁ E₁ _)
  let T_ext : Π q : M_prod, TangentSpace I_prod q :=
    fun q ↦ slantTanOp I_prod I_N hφ J q (X_ext q)
  let F_ext : Π q : M_prod, TangentSpace I_N (φ q) :=
    fun q ↦ slantNormOp I_prod I_N hφ J q (X_ext q)
  have hT_diff : MDiffAt (T% T_ext) p := mdifferentiableAt_slantTanOp_apply hφ J hX_diff
  have hF_diff : MDiffAt (fun q ↦ TotalSpace.mk' E_N (φ q) (F_ext q)) p :=
    mdifferentiableAt_slantNormOp_apply hφ J hX_diff
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic p V
  have hs_nhds : geodesicInterval I_prod M_prod p V ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff0 : MDiffAt (maximalGeodesic I_prod M_prod p V) 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  generalize hγ_def : maximalGeodesic I_prod M_prod p V = γ
  have hγ_diff : MDiffAt γ 0 := hγ_def ▸ hγ_diff0
  have hγ0 : γ 0 = p := hγ_def ▸ maximalGeodesic_zero p V
  have hX_diff0 : MDiffAt (T% X_ext) (γ 0) := hγ0.symm ▸ hX_diff
  have hT_diff0 : MDiffAt (T% T_ext) (γ 0) := hγ0.symm ▸ hT_diff
  have hF_diff0 : MDiffAt (fun q ↦ TotalSpace.mk' E_N (φ q) (F_ext q)) (γ 0) :=
    hγ0.symm ▸ hF_diff
  let V_at0 : TangentSpace I_prod (γ 0) := hγ0.symm ▸ V
  let X_at0 : TangentSpace I_prod (γ 0) := hγ0.symm ▸ X
  let TX_at0 : TangentSpace I_prod (γ 0) := hγ0.symm ▸ TX
  have hγ_def0 : γ = maximalGeodesic I_prod M_prod (γ 0) V_at0 := by
    have haux : ∀ (q : M_prod) (hq : p = q),
        maximalGeodesic I_prod M_prod p V = maximalGeodesic I_prod M_prod q (hq ▸ V) := by
      rintro q rfl; rfl
    exact hγ_def.symm.trans (haux (γ 0) hγ0.symm)
  have hφγ : MDiffAt (φ ∘ γ) 0 := (hφ.mdifferentiableAt (by norm_num) (γ 0)).comp 0 hγ_diff
  have hdφX_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (φ ∘ γ)
      (fun r ↦ mfderiv I_prod I_N φ (γ r) (X_ext (γ r))) (φ (γ 0))) 0 :=
    differentiableAt_sectionCoord (φ ∘ γ) _
      ((mdifferentiableAt_totalSpace_mfderiv hφ hX_diff0).comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ (γ 0)))
  have hF_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E_N) (φ ∘ γ)
      (fun r ↦ F_ext (γ r)) (φ (γ 0))) 0 :=
    differentiableAt_sectionCoord (φ ∘ γ) _ (hF_diff0.comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ (γ 0)))
  have hd_F := (isMetricCompatible_leviCivitaConnection I_N).hasDerivAt_inner_alongCurve
    hφγ hF_coord hF_coord
  have hd_dφX := (isMetricCompatible_leviCivitaConnection I_N).hasDerivAt_inner_alongCurve
    hφγ hdφX_coord hdφX_coord
  have h_eq_fn : (fun r ↦ inner ℝ (F_ext (γ r)) (F_ext (γ r))) =
      fun r ↦ Real.sin θ₀ ^ 2 *
        inner ℝ (mfderiv I_prod I_N φ (γ r) (X_ext (γ r)))
          (mfderiv I_prod I_N φ (γ r) (X_ext (γ r))) := funext fun r ↦ by
    have hXr : X_ext (γ r) ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (γ r) :=
      liftFiber₁_mem_fiber₁Distribution X_ext₁ (γ r)
    have hTTr : slantTanOp I_prod I_N hφ J (γ r) (T_ext (γ r)) =
        -(Real.cos θ₀ ^ 2) • X_ext (γ r) :=
      (isSlantDist_iff I_prod I_N hφ J _ _).mp hSlant₁ (γ r) (X_ext (γ r)) hXr
    have hTr_norm : inner ℝ (T_ext (γ r)) (T_ext (γ r)) =
        Real.cos θ₀ ^ 2 * inner ℝ (X_ext (γ r)) (X_ext (γ r)) := by
      have h1 := inner_slantTanOp_left I_prod I_N hφ hK.isRiemannianHermitian (γ r)
        (X_ext (γ r)) (T_ext (γ r))
      change inner ℝ (T_ext (γ r)) (T_ext (γ r)) = _ at h1
      rw [h1, hTTr, inner_smul_right]; ring
    have h1 : inner ℝ (mfderiv I_prod I_N φ (γ r) (X_ext (γ r)))
        (mfderiv I_prod I_N φ (γ r) (X_ext (γ r))) =
        inner ℝ (mfderiv I_prod I_N φ (γ r) (T_ext (γ r)) + F_ext (γ r))
          (mfderiv I_prod I_N φ (γ r) (T_ext (γ r)) + F_ext (γ r)) := by
      rw [mfderiv_slantTanOp_add_slantNormOp I_prod I_N hφ J (γ r) (X_ext (γ r)),
        hK.isRiemannianHermitian.inner_apply (φ (γ r))]
    dsimp only [F_ext] at h1
    have horth : inner ℝ (mfderiv I_prod I_N φ (γ r) (T_ext (γ r)))
        (slantNormOp I_prod I_N hφ J (γ r) (X_ext (γ r))) = 0 := by
      rw [real_inner_comm]
      exact inner_slantNormOp_mfderiv_eq_zero I_prod I_N hφ J (γ r) (X_ext (γ r)) (T_ext (γ r))
    rw [hφ.inner_mfderiv (γ r), inner_add_left, inner_add_right, inner_add_right,
      hφ.inner_mfderiv (γ r), hTr_norm, horth, inner_slantNormOp_mfderiv_eq_zero,
      add_zero, zero_add] at h1
    have hsc := Real.sin_sq_add_cos_sq θ₀
    rw [hφ.inner_mfderiv (γ r)]
    calc inner ℝ (F_ext (γ r)) (F_ext (γ r))
        = (1 - Real.cos θ₀ ^ 2) * inner ℝ (X_ext (γ r)) (X_ext (γ r)) := by linarith
      _ = Real.sin θ₀ ^ 2 * inner ℝ (X_ext (γ r)) (X_ext (γ r)) := by rw [← hsc]; ring
  rw [h_eq_fn] at hd_F
  have huniq := hd_F.unique (hd_dφX.const_mul (Real.sin θ₀ ^ 2))
  have hsplit : (fun r ↦ J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (X_ext (γ r)))) =
      (fun r ↦ mfderiv I_prod I_N φ (γ r) (T_ext (γ r)) + F_ext (γ r)) :=
    funext fun r ↦ (mfderiv_slantTanOp_add_slantNormOp I_prod I_N hφ J (γ r) (X_ext (γ r))).symm
  have h_ac_sum : alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ J (φ (γ r)) (mfderiv I_prod I_N φ (γ r) (X_ext (γ r)))) 0 =
      alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_prod I_N φ (γ r) (T_ext (γ r))) 0 +
      alongCurve (leviCivitaConnection I_N N) (φ ∘ γ) (fun r ↦ F_ext (γ r)) 0 := by
    rw [hsplit]
    exact alongCurve_add (leviCivitaConnection I_N N) (φ ∘ γ) _ _
      (differentiableAt_sectionCoord (φ ∘ γ) (fun r ↦ mfderiv I_prod I_N φ (γ r) (T_ext (γ r)))
        ((mdifferentiableAt_totalSpace_mfderiv hφ hT_diff0).comp 0 hγ_diff)
        (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) ((φ ∘ γ) 0)))
      (differentiableAt_sectionCoord (φ ∘ γ) (fun r ↦ F_ext (γ r))
        (hF_diff0.comp 0 hγ_diff)
        (FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) ((φ ∘ γ) 0)))
  have h_ac_F : alongCurve (leviCivitaConnection I_N N) (φ ∘ γ) (fun r ↦ F_ext (γ r)) 0 =
      J ((φ ∘ γ) 0) (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_prod I_N φ (γ r) (X_ext (γ r))) 0) -
      alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_prod I_N φ (γ r) (T_ext (γ r))) 0 := by
    have hJal := alongCurve_J_apply (I_N := I_N) (η := φ ∘ γ)
      (W := fun r ↦ mfderiv I_prod I_N φ (γ r) (X_ext (γ r))) hK
      ((mdifferentiableAt_totalSpace_mfderiv hφ hX_diff0).comp 0 hγ_diff)
    exact eq_sub_of_add_eq' (hJal.symm.trans h_ac_sum).symm
  have hJFX0 : J ((φ ∘ γ) 0) (F_ext (γ 0)) =
      -(Real.sin θ₀ ^ 2) • mfderiv I_prod I_N φ (γ 0) X_at0 -
        slantNormOp I_prod I_N hφ J (γ 0) TX_at0 := by
    have haux : ∀ (q : M_prod) (hq : p = q),
        J (φ q) (F_ext q) =
          -(Real.sin θ₀ ^ 2) • mfderiv I_prod I_N φ q (hq ▸ X) -
            slantNormOp I_prod I_N hφ J q (hq ▸ TX) := by
      rintro q rfl; exact hJFX
    exact haux (γ 0) hγ0.symm
  have hF0_norm : F_ext (γ 0) ∈ normalSpace I_prod I_N φ (γ 0) :=
    slantNormOp_mem_normalSpace I_prod I_N hφ J (γ 0) (X_ext (γ 0))
  have hX0_eq : X_ext (γ 0) = X_at0 := by
    have haux : ∀ (q : M_prod) (hq : p = q), X_ext q = hq ▸ X := by
      rintro q rfl; rfl
    exact haux (γ 0) hγ0.symm
  have h_lhs_term : inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ F_ext (γ r)) 0) (F_ext (γ 0)) =
      -(-Real.sin θ₀ ^ 2 * inner ℝ (leviCivitaConnection I_prod M_prod X_ext (γ 0) V_at0) X_at0 -
          inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ (γ 0) V_at0 X_at0)
            (slantNormOp I_prod I_N hφ J (γ 0) TX_at0)) -
        inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ (γ 0) V_at0 (T_ext (γ 0)))
          (F_ext (γ 0)) := by
    rw [h_ac_F, inner_sub_left, hK.isRiemannianHermitian.inner_apply_left, hJFX0,
      inner_sub_right, inner_smul_right,
      inner_alongCurve_mfderiv_tangent hφ hX_diff0 V_at0 X_at0 hγ_def0,
      inner_alongCurve_mfderiv_normal hφ hX_diff0 V_at0
        (slantNormOp_mem_normalSpace I_prod I_N hφ J (γ 0) TX_at0) hγ_def0,
      shapeOperator_inner, hX0_eq,
      inner_alongCurve_mfderiv_normal hφ hT_diff0 V_at0 hF0_norm hγ_def0,
      shapeOperator_inner]
  have h_rhs_term : inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ mfderiv I_prod I_N φ (γ r) (X_ext (γ r))) 0)
      (mfderiv I_prod I_N φ (γ 0) (X_ext (γ 0))) =
      inner ℝ (leviCivitaConnection I_prod M_prod X_ext (γ 0) V_at0) (X_ext (γ 0)) :=
    inner_alongCurve_mfderiv_tangent hφ hX_diff0 V_at0 (X_ext (γ 0)) hγ_def0
  have huniq' : 2 * inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
      (fun r ↦ F_ext (γ r)) 0) (F_ext (γ 0)) =
      Real.sin θ₀ ^ 2 * (2 * inner ℝ (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_prod I_N φ (γ r) (X_ext (γ r))) 0)
        (mfderiv I_prod I_N φ (γ 0) (X_ext (γ 0)))) := by
    have hc1 := real_inner_comm (F_ext (γ 0))
      (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ) (fun r ↦ F_ext (γ r)) 0)
    have hc2 := real_inner_comm (mfderiv I_prod I_N φ (γ 0) (X_ext (γ 0)))
      (alongCurve (leviCivitaConnection I_N N) (φ ∘ γ)
        (fun r ↦ mfderiv I_prod I_N φ (γ r) (X_ext (γ r))) 0)
    rw [← hc1, ← hc2, ← two_mul, ← two_mul] at huniq
    exact huniq
  rw [h_lhs_term, h_rhs_term] at huniq'
  have haux_end : ∀ (q : M_prod) (hq : p = q),
      2 * (-(-Real.sin θ₀ ^ 2 *
          inner ℝ (leviCivitaConnection I_prod M_prod X_ext q (hq ▸ V)) (hq ▸ X) -
          inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ q (hq ▸ V) (hq ▸ X))
            (slantNormOp I_prod I_N hφ J q (hq ▸ TX))) -
        inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ q (hq ▸ V) (T_ext q)) (F_ext q)) =
      Real.sin θ₀ ^ 2 *
        (2 * inner ℝ (leviCivitaConnection I_prod M_prod X_ext q (hq ▸ V)) (X_ext q)) →
      2 * (-(-Real.sin θ₀ ^ 2 * inner ℝ (leviCivitaConnection I_prod M_prod X_ext p V) X -
          inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V X)
            (slantNormOp I_prod I_N hφ J p TX)) -
        inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V (T_ext p)) (F_ext p)) =
      Real.sin θ₀ ^ 2 *
        (2 * inner ℝ (leviCivitaConnection I_prod M_prod X_ext p V) (X_ext p)) := by
    rintro q rfl h; exact h
  have h_at_p := haux_end (γ 0) hγ0.symm huniq'
  change 2 * (-(-Real.sin θ₀ ^ 2 * inner ℝ (leviCivitaConnection I_prod M_prod X_ext p V) X -
        inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V X)
          (slantNormOp I_prod I_N hφ J p TX)) -
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V TX)
        (slantNormOp I_prod I_N hφ J p X)) =
    Real.sin θ₀ ^ 2 *
      (2 * inner ℝ (leviCivitaConnection I_prod M_prod X_ext p V) X) at h_at_p
  rw [h_hVX_FTX, h_hVTX_FX] at h_at_p
  have hXX_pos : 0 < inner ℝ X X := by
    rw [inner_liftFiber₁_self hbw]
    dsimp only [X_ext₁]
    rw [FiberBundle.extend_apply_self]
    exact mul_pos (sq_pos_of_pos (hf₁_pos x₀)) (real_inner_self_pos.mpr hX₁)
  have h_cos_a : Real.cos θ₀ ^ 2 * a * inner ℝ X X = 0 := by linarith
  have ha0 : a = 0 :=
    (mul_eq_zero.mp h_cos_a).resolve_right hXX_pos.ne' |> fun h ↦
      (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hcos)
  have hlog : mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) x₀ V₀ = 0 := ha0
  rw [mvfderiv_log_comp (hf₁ x₀) (hf₁_pos x₀) V₀, mul_eq_zero, inv_eq_zero] at hlog
  exact hlog.resolve_left (hf₁_pos x₀).ne'

end Corollaries

end NonExistence

end Papers.arxiv_1611_08469

end
