module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Mete Taştan, "Biwarped product
   submanifolds of a K\"{a}hler manifold", arXiv:1611.08469, https://arxiv.org/abs/1611.08469.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1611_08469.BiwarpedSplitting
public import Papers.arxiv_1611_08469.GeneralizedJInducedIntegrability
public import Papers.arxiv_1611_08469.SecondFundamentalFormLemmas
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import PaperLib.Geometry.Riemannian.IsometricEmbedding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Characterization of Biwarped Product Submanifolds of Kähler Manifolds

Section 5 (Remark 5.1 and Theorem 5.2) of Taştan (`arXiv:1611.08469v1`): both directions of
the characterization theorem for locally biwarped product proper generalized `J`-induced
submanifolds of order 1 (Eqs. (5.1)–(5.18)).

## Main declarations

- `Papers.arxiv_1611_08469.biwarped_characterization_forward`: Theorem 5.2 (`⇒`), deriving
  Eqs. (5.1)–(5.2), `X(λ) = Z(λ) = 0`, `X(μ) = Z(μ) = 0`, Eq. (5.3), and the
  corrected Eq. (5.4) for a biwarped product `M_T ×_f M_⊥ ×_σ M_θ`.
- `Papers.arxiv_1611_08469.biwarped_characterization_distribution_converse`: Theorem 5.2 (`⇐`,
  distribution conclusions), proving that Eqs. (5.1)–(5.4) imply `𝒟^T` is autoparallel,
  `𝒟^⊥` and `𝒟^θ` are involutive and spherical with mean curvature vector fields `-∇λ` and `-∇μ`,
  and `(𝒟^⊥)^⊥ = 𝒟^T ⊕ 𝒟^θ` and `(𝒟^θ)^⊥ = 𝒟^T ⊕ 𝒟^⊥` are autoparallel.
- `Papers.arxiv_1611_08469.biwarped_characterization_converse`: Theorem 5.2 (`⇐`), combining
  `biwarped_characterization_distribution_converse` with `dillenNolker_local_biwarped_splitting`
  from `BiwarpedSplitting.lean` unconditionally under standard Lean axioms (adding nontriviality of
  `𝒟^θ`, tacitly required by Remark 5.1 and omitted in `main.tex` lines 295–296).

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 5):

- Remark 5.1: `dillenNolker_local_biwarped_splitting` in `BiwarpedSplitting.lean`.
- Theorem 5.2 (Eqs. (5.1)–(5.18)):
  `biwarped_characterization_forward`, `biwarped_characterization_distribution_converse`,
  `biwarped_characterization_converse`.

## Formalization notes

In `main.tex` (`line 465`), equation Eq. (5.4) is printed as
`g(A_{JY} TW, Z) = g(A_{FTZ} Y, W)` with `Z` and `W` swapped on the right-hand side; the proof
(`lines 563, 638, 713`) uses `g(∇_Z W, Y) = 0`, which by Eq. (3.8) (`line 332`) is equivalent
to `g(A_{JY} TW, Z) = g(A_{FTW} Y, Z)`. See `ErratumK2.lean` (`erratum_k2_counterexample`) and
`README.md` (`## Formalization Notes` §1). In addition, `main.tex` (`lines 295–296`) omits
`𝒟^θ ≠ {0}` from the definition of *proper*; `biwarped_characterization_converse` includes
`hTheta_ne` as required by Remark 5.1 (see `ErratumThm57.lean` and `README.md`
(`## Formalization Notes` §4)).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

private lemma mdiffAt_slantAngle_of_section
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
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J)
    (hθ_range : ∀ x, 0 < gJ.slantAngle x ∧ gJ.slantAngle x < Real.pi / 2)
    {x : M} {Z₀ : Π y : M, TangentSpace I_M y} (hZ₀ : MDiffAt (T% Z₀) x)
    (hZ₀_mem : ∀ᶠ y in 𝓝 x, Z₀ y ∈ gJ.distTheta y) (hZ₀_ne : Z₀ x ≠ 0) :
    MDiffAt gJ.slantAngle x := by
  let TZ : Π y : M, TangentSpace I_M y := fun y ↦ slantTanOp I_M I_N hφ J y (Z₀ y)
  have hTZ : MDiffAt (T% TZ) x := mdifferentiableAt_slantTanOp_apply hφ J hZ₀
  let num : M → ℝ := fun y ↦ inner ℝ (TZ y) (TZ y)
  let den : M → ℝ := fun y ↦ inner ℝ (Z₀ y) (Z₀ y)
  have hnum : MDiffAt num x :=
    mdifferentiableAt_inner_sections (mdifferentiableAt_id (I := I_M)) hTZ hTZ
  have hden : MDiffAt den x :=
    mdifferentiableAt_inner_sections (mdifferentiableAt_id (I := I_M)) hZ₀ hZ₀
  have hden_pos : 0 < den x := by
    change 0 < inner ℝ (Z₀ x) (Z₀ x)
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hZ₀_ne)
  have hc_diff : MDiffAt (fun y ↦ num y / den y) x := hnum.div hden hden_pos.ne'
  have hden_ev : ∀ᶠ y in 𝓝 x, 0 < den y :=
    hden.continuousAt.eventually (isOpen_Ioi.mem_nhds hden_pos)
  have hev : (fun y ↦ Real.arccos (Real.sqrt (num y / den y))) =ᶠ[𝓝 x] gJ.slantAngle := by
    filter_upwards [hZ₀_mem, hden_ev] with y hy_mem hy_pos
    have hcos_pos : 0 < Real.cos (gJ.slantAngle y) :=
      Real.cos_pos_of_mem_Ioo
        ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) (hθ_range y).1, (hθ_range y).2⟩
    have hnum_eq : num y = Real.cos (gJ.slantAngle y) ^ 2 * den y :=
      inner_slantTanOp_slantTanOp I_M I_N hφ hK.isRiemannianHermitian
        gJ.distTheta_pointwiseSlant hy_mem
    rw [hnum_eq, mul_div_cancel_right₀ _ hy_pos.ne', Real.sqrt_sq hcos_pos.le,
      Real.arccos_cos (hθ_range y).1.le (le_trans (hθ_range y).2.le (half_le_self Real.pi_pos.le))]
  have hcos_x_pos : 0 < Real.cos (gJ.slantAngle x) :=
    Real.cos_pos_of_mem_Ioo
      ⟨lt_trans (neg_lt_zero.mpr (half_pos Real.pi_pos)) (hθ_range x).1, (hθ_range x).2⟩
  have hcos_x_lt1 : Real.cos (gJ.slantAngle x) < 1 :=
    Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨(hθ_range x).1.le, le_trans (hθ_range x).2.le (half_le_self Real.pi_pos.le)⟩ (hθ_range x).1
  have hc_x : num x / den x = Real.cos (gJ.slantAngle x) ^ 2 := by
    dsimp only [num, den]
    rw [inner_slantTanOp_slantTanOp I_M I_N hφ hK.isRiemannianHermitian
        gJ.distTheta_pointwiseSlant hZ₀_mem.self_of_nhds,
      mul_div_cancel_right₀ _ hden_pos.ne']
  have hsq_pos : 0 < Real.sqrt (num x / den x) := by
    rw [hc_x, Real.sqrt_sq hcos_x_pos.le]; exact hcos_x_pos
  have hsq_lt1 : Real.sqrt (num x / den x) < 1 := by
    rw [hc_x, Real.sqrt_sq hcos_x_pos.le]; exact hcos_x_lt1
  have hc_pos : 0 < num x / den x := by
    rw [hc_x]; exact sq_pos_of_pos hcos_x_pos
  have houter : DifferentiableAt ℝ (fun r ↦ Real.arccos (Real.sqrt r)) (num x / den x) :=
    (Real.hasDerivAt_arccos (by linarith) hsq_lt1.ne).comp (num x / den x)
      ((hasDerivAt_id (num x / den x)).sqrt hc_pos.ne') |>.differentiableAt
  have hev' : gJ.slantAngle =ᶠ[𝓝 x]
      ((fun r ↦ Real.arccos (Real.sqrt r)) ∘ fun y ↦ num y / den y) := hev.symm
  exact (houter.mdifferentiableAt.comp x hc_diff).congr_of_eventuallyEq hev'

private lemma mvfderiv_comp_fst_apply
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    (g : M₀ → ℝ) (p : M₀ × (M₁ × M₂))
    (v : TangentSpace (I₀.prod (I₁.prod I₂)) p) :
    mvfderiv (I₀.prod (I₁.prod I₂)) (fun q : M₀ × (M₁ × M₂) ↦ g q.1) p v =
      mvfderiv I₀ g p.1 (tripleTangentEquiv p v).1 := by
  have h := TauCeti.mvfderiv_comp_fst_apply (I := I₀) (J := I₁.prod I₂) g p v
  change mvfderiv (I₀.prod (I₁.prod I₂)) (g ∘ Prod.fst) p v = _
  simpa only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply] using h

private lemma decompose_triple_tangent
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    (p : M₀ × (M₁ × M₂)) (W : TangentSpace (I₀.prod (I₁.prod I₂)) p) :
    W = liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
          (FiberBundle.extend E₀ (tripleTangentEquiv p W).1) p +
        liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
          (FiberBundle.extend E₁ (tripleTangentEquiv p W).2.1) p +
        liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁)
          (FiberBundle.extend E₂ (tripleTangentEquiv p W).2.2) p := by
  apply (tripleTangentEquiv p).injective
  rw [map_add, map_add, tripleTangentEquiv_liftBase, tripleTangentEquiv_liftFiber₁,
    tripleTangentEquiv_liftFiber₂, FiberBundle.extend_apply_self,
    FiberBundle.extend_apply_self, FiberBundle.extend_apply_self]
  ext <;> simp

section Theorem52Forward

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

private lemma biwarped_char_g16
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂)
    (p : M_prod) (V X : TangentSpace I_prod p)
    (hV : V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p)
    (hX : X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : let _ := instRP
    shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
        (J (φ p) (mfderiv I_prod I_N φ p X)) V =
      -(mvfderiv I_prod (fun q : M_prod ↦ Real.log (f₁ q.1)) p
        (slantTanOp I_prod I_N hφ J p V)) • X := by
  intro _; have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  obtain ⟨he12, he13, he14⟩ :=
    secondFundamentalForm_J_perp hbw hK gJ hdistT hdistPerp hf₁ hf₁_pos hf₂ p
  apply ext_inner_right ℝ; intro W
  rw [shapeOperator_inner]
  conv_lhs => rw [decompose_triple_tangent p W]
  conv_rhs => rw [decompose_triple_tangent p W]
  simp only [manifoldSecondFundamentalForm_add_right hφ.contMDiff.contMDiffAt,
    inner_add_left, inner_add_right]
  rw [he12 V _ X hV (liftBase_mem_baseDistribution _ p) hX,
    he13 V _ X hV (liftFiber₁_mem_fiber₁Distribution _ p) hX,
    he14 V X _ hV hX (liftFiber₂_mem_fiber₂Distribution _ p)]
  rw [inner_smul_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
  have hX0 : inner ℝ X (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
      (FiberBundle.extend E₀ (tripleTangentEquiv p W).1) p) = 0 := by
    rw [real_inner_comm]
    exact hbw.inner_eq_zero_of_base_fiber₁ (liftBase_mem_baseDistribution _ p) hX
  have hX2 : inner ℝ X (liftFiber₂ (I₀ := I₀) (I₁ := I₁) (M₀ := M₀) (M₁ := M₁)
      (FiberBundle.extend E₂ (tripleTangentEquiv p W).2.2) p) = 0 :=
    hbw.inner_eq_zero_of_fiber₁_fiber₂ hX (liftFiber₂_mem_fiber₂Distribution _ p)
  rw [hX0, hX2, mvfderiv_comp_fst_apply (fun y ↦ Real.log (f₁ y)) p _, real_inner_comm _ X]
  ring

private lemma biwarped_char_g17
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀)
    (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀)
    (p : M_prod) (V Z : TangentSpace I_prod p)
    (hV : V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p)
    (hZ : Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : let _ := instRP
    shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
        (slantNormOp I_prod I_N hφ J p (slantTanOp I_prod I_N hφ J p Z)) V -
      shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
        (slantNormOp I_prod I_N hφ J p Z) (slantTanOp I_prod I_N hφ J p V) =
      -(Real.sin (gJ.slantAngle p) ^ 2 *
        mvfderiv I_prod (fun q : M_prod ↦ Real.log (f₂ q.1)) p V) • Z := by
  intro _; have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  obtain ⟨he15, he16, he17⟩ :=
    secondFundamentalForm_F_theta hbw hK gJ hdistT hdistTheta hf₁ hf₁_pos hf₂ hf₂_pos p
  have hV' : V ∈ gJ.distT p := hdistT ▸ hV
  have hZ' : Z ∈ gJ.distTheta p := hdistTheta ▸ hZ
  have hTV : slantTanOp I_prod I_N hφ J p V ∈
      baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
    hdistT ▸ gJ.slantTanOp_mem_distT hV'
  have hTZ : slantTanOp I_prod I_N hφ J p Z ∈
      fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
    hdistTheta ▸ gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian hZ'
  apply ext_inner_right ℝ; intro W
  rw [inner_sub_left, shapeOperator_inner, shapeOperator_inner]
  conv_lhs => rw [decompose_triple_tangent p W]
  conv_rhs => rw [decompose_triple_tangent p W]
  simp only [manifoldSecondFundamentalForm_add_right hφ.contMDiff.contMDiffAt,
    inner_add_left, inner_add_right]
  rw [he15 V _ _ hV (liftBase_mem_baseDistribution _ p) hTZ,
    he15 _ _ Z hTV (liftBase_mem_baseDistribution _ p) hZ,
    he16 V _ _ hV (liftFiber₁_mem_fiber₁Distribution _ p) hTZ,
    he16 _ _ Z hTV (liftFiber₁_mem_fiber₁Distribution _ p) hZ,
    he17 V _ _ hV (liftFiber₂_mem_fiber₂Distribution _ p) hTZ,
    he17 _ _ Z hTV (liftFiber₂_mem_fiber₂Distribution _ p) hZ]
  rw [inner_smul_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
  have hZ0 : inner ℝ Z (liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
      (FiberBundle.extend E₀ (tripleTangentEquiv p W).1) p) = 0 := by
    rw [real_inner_comm]
    exact hbw.inner_eq_zero_of_base_fiber₂ (liftBase_mem_baseDistribution _ p) hZ
  have hZ1 : inner ℝ Z (liftFiber₁ (I₀ := I₀) (I₂ := I₂) (M₀ := M₀) (M₂ := M₂)
      (FiberBundle.extend E₁ (tripleTangentEquiv p W).2.1) p) = 0 := by
    rw [real_inner_comm]
    exact hbw.inner_eq_zero_of_fiber₁_fiber₂ (liftFiber₁_mem_fiber₁Distribution _ p) hZ
  rw [hZ0, hZ1]
  have hTTV := gJ.slantTanOp_slantTanOp_of_mem_distT hV'
  have hTTZ : slantTanOp I_prod I_N hφ J p (slantTanOp I_prod I_N hφ J p Z) =
      -(Real.cos (gJ.slantAngle p) ^ 2) • Z :=
    (isPointwiseSlantDist_iff I_prod I_N hφ J _ _).mp gJ.distTheta_pointwiseSlant p Z hZ'
  rw [hTTV, hTTZ, map_neg, Prod.fst_neg, map_neg, inner_smul_right,
    mvfderiv_comp_fst_apply (fun y ↦ Real.log (f₂ y)) p V, real_inner_comm Z _]
  have hsc := Real.sin_sq_add_cos_sq (gJ.slantAngle p)
  have hsin_eq : Real.sin (gJ.slantAngle p) ^ 2 = 1 - Real.cos (gJ.slantAngle p) ^ 2 := by linarith
  rw [hsin_eq]; ring

private lemma biwarped_char_k1
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hprop : gJ.IsProper)
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂)
    (p : M_prod) (X Y Z : TangentSpace I_prod p)
    (hX : X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p)
    (hY : Y ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p)
    (hZ : Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : let _ := instRP
    inner ℝ (shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
        (J (φ p) (mfderiv I_prod I_N φ p Y)) (slantTanOp I_prod I_N hφ J p Z)) X =
      inner ℝ (shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
        (slantNormOp I_prod I_N hφ J p (slantTanOp I_prod I_N hφ J p Z)) Y) X := by
  intro _; have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  have : IsContMDiffRiemannianBundle I_prod 1 (E₀ × (E₁ × E₂))
      (fun p : M_prod ↦ TangentSpace I_prod p) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let Y₁ := FiberBundle.extend E₁ (tripleTangentEquiv p Y).2.1
  let Y_ext : Π q : M_prod, TangentSpace I_prod q := liftFiber₁ Y₁
  have hY_diff : MDiffAt (T% Y_ext) p :=
    mdiffAt_liftFiber₁ (FiberBundle.mdifferentiableAt_extend I₁ E₁ _)
  have hYp : Y_ext p = Y := by
    apply (tripleTangentEquiv p).injective
    rw [tripleTangentEquiv_liftFiber₁]; dsimp only [Y₁]; rw [FiberBundle.extend_apply_self]
    exact Prod.ext hY.1.symm (Prod.ext rfl hY.2.symm)
  have hYP : ∀ᶠ q in 𝓝 p, Y_ext q ∈ gJ.distPerp q :=
    Filter.Eventually.of_forall fun q ↦ hdistPerp ▸ liftFiber₁_mem_fiber₁Distribution Y₁ q
  have hg10 := gJ.inner_leviCivita_perp_perp_theta hK (hprop.cos_ne_zero p) hY_diff hYP
    (hdistTheta ▸ hZ) (X := X)
  rw [hYp] at hg10
  have hlc_zero : inner ℝ (leviCivitaConnection I_prod M_prod Y_ext p X) Z = 0 := by
    let X₁ := FiberBundle.extend E₁ (tripleTangentEquiv p X).2.1
    have hXp : liftFiber₁ X₁ p = X := by
      apply (tripleTangentEquiv p).injective
      rw [tripleTangentEquiv_liftFiber₁]; dsimp only [X₁]; rw [FiberBundle.extend_apply_self]
      exact Prod.ext hX.1.symm (Prod.ext rfl hX.2.symm)
    rw [← hXp]
    have ha3 := hbw.leviCivitaConnection_liftFiber₁_liftFiber₁ (p := p) (hf₁ p.1) (hf₁_pos p.1)
      (hf₂ p.1) X₁ (Z := Y₁)
      (FiberBundle.mdifferentiableAt_extend I₁ E₁ (tripleTangentEquiv p Y).2.1)
    change inner ℝ (leviCivitaConnection I_prod M_prod (liftFiber₁ Y₁) p (liftFiber₁ X₁ p)) Z = 0
    rw [ha3, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      hbw.inner_eq_zero_of_fiber₁_fiber₂ (liftFiber₁_mem_fiber₁Distribution _ p) hZ,
      hbw.inner_eq_zero_of_base_fiber₂ (liftBase_mem_baseDistribution _ p) hZ, mul_zero,
      sub_zero]
  rw [hlc_zero] at hg10
  have hcos2 : Real.cos (gJ.slantAngle p) ^ 2 ≠ 0 := pow_ne_zero 2 (hprop.cos_ne_zero p)
  have hsub0 : inner ℝ (shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
        (J (φ p) (mfderiv I_prod I_N φ p Y)) X) (slantTanOp I_prod I_N hφ J p Z) -
      inner ℝ (shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
        (slantNormOp I_prod I_N hφ J p (slantTanOp I_prod I_N hφ J p Z)) X) Y = 0 := by
    rcases mul_eq_zero.mp hg10.symm with hneg | h0
    · exact absurd hneg (neg_ne_zero.mpr (inv_ne_zero hcos2))
    · exact h0
  rw [shapeOperator_selfAdjoint I_prod I_N _ _ X (slantTanOp I_prod I_N hφ J p Z),
    shapeOperator_selfAdjoint I_prod I_N _ _ X Y, real_inner_comm _ X,
    real_inner_comm _ X] at hsub0
  exact sub_eq_zero.mp hsub0

private lemma biwarped_char_k2
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hprop : gJ.IsProper)
    (hf₁ : MDiff f₁) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀)
    (p : M_prod) (Y Z W : TangentSpace I_prod p)
    (hY : Y ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p)
    (hZ : Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p)
    (hW : W ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : let _ := instRP
    inner ℝ (shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
        (J (φ p) (mfderiv I_prod I_N φ p Y)) (slantTanOp I_prod I_N hφ J p W)) Z =
      inner ℝ (shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
        (slantNormOp I_prod I_N hφ J p (slantTanOp I_prod I_N hφ J p W)) Y) Z := by
  intro _; have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  have : IsContMDiffRiemannianBundle I_prod 1 (E₀ × (E₁ × E₂))
      (fun p : M_prod ↦ TangentSpace I_prod p) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  by_cases hZ0 : Z = 0
  · subst hZ0; simp
  · let W₂ := FiberBundle.extend E₂ (tripleTangentEquiv p W).2.2
    let W_ext : Π q : M_prod, TangentSpace I_prod q := liftFiber₂ W₂
    have hW_diff : MDiffAt (T% W_ext) p :=
      mdiffAt_liftFiber₂ (FiberBundle.mdifferentiableAt_extend I₂ E₂ _)
    have hWp : W_ext p = W := by
      apply (tripleTangentEquiv p).injective
      rw [tripleTangentEquiv_liftFiber₂]; dsimp only [W₂]; rw [FiberBundle.extend_apply_self]
      exact Prod.ext hW.1.symm (Prod.ext hW.2.symm rfl)
    have hWTheta : ∀ᶠ q in 𝓝 p, W_ext q ∈ gJ.distTheta q :=
      Filter.Eventually.of_forall fun q ↦ hdistTheta ▸ liftFiber₂_mem_fiber₂Distribution W₂ q
    have hθ_diff : MDiffAt gJ.slantAngle p := by
      let Z₂ := FiberBundle.extend E₂ (tripleTangentEquiv p Z).2.2
      let Z_ext : Π q : M_prod, TangentSpace I_prod q := liftFiber₂ Z₂
      have hZ_diff : MDiffAt (T% Z_ext) p :=
        mdiffAt_liftFiber₂ (FiberBundle.mdifferentiableAt_extend I₂ E₂ _)
      have hZp : Z_ext p = Z := by
        apply (tripleTangentEquiv p).injective
        rw [tripleTangentEquiv_liftFiber₂]; dsimp only [Z₂]; rw [FiberBundle.extend_apply_self]
        exact Prod.ext hZ.1.symm (Prod.ext hZ.2.symm rfl)
      exact mdiffAt_slantAngle_of_section hK gJ hprop.2.2 hZ_diff
        (Filter.Eventually.of_forall fun q ↦ hdistTheta ▸ liftFiber₂_mem_fiber₂Distribution Z₂ q)
        (hZp.symm ▸ hZ0)
    have hg8 := gJ.inner_leviCivita_theta_theta_perp hK (hprop.cos_ne_zero p) hW_diff hWTheta
      hθ_diff (hdistPerp ▸ hY) (Z := Z)
    rw [hWp] at hg8
    have hlc_zero : inner ℝ (leviCivitaConnection I_prod M_prod W_ext p Z) Y = 0 := by
      let Z₂ := FiberBundle.extend E₂ (tripleTangentEquiv p Z).2.2
      have hZp : liftFiber₂ Z₂ p = Z := by
        apply (tripleTangentEquiv p).injective
        rw [tripleTangentEquiv_liftFiber₂]; dsimp only [Z₂]; rw [FiberBundle.extend_apply_self]
        exact Prod.ext hZ.1.symm (Prod.ext hZ.2.symm rfl)
      rw [← hZp]
      have ha3 := hbw.leviCivitaConnection_liftFiber₂_liftFiber₂ (p := p) (hf₁ p.1) (hf₂ p.1)
        (hf₂_pos p.1) Z₂ (Z := W₂)
        (FiberBundle.mdifferentiableAt_extend I₂ E₂ (tripleTangentEquiv p W).2.2)
      change inner ℝ (leviCivitaConnection I_prod M_prod (liftFiber₂ W₂) p (liftFiber₂ Z₂ p)) Y = 0
      rw [ha3, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        (real_inner_comm Y _).trans
          (hbw.inner_eq_zero_of_fiber₁_fiber₂ hY (liftFiber₂_mem_fiber₂Distribution _ p)),
        hbw.inner_eq_zero_of_base_fiber₁ (liftBase_mem_baseDistribution _ p) hY,
        mul_zero, sub_zero]
    rw [hlc_zero] at hg8
    have hcos2 : Real.cos (gJ.slantAngle p) ^ 2 ≠ 0 := pow_ne_zero 2 (hprop.cos_ne_zero p)
    have hsub0 : inner ℝ (shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
          (J (φ p) (mfderiv I_prod I_N φ p Y)) (slantTanOp I_prod I_N hφ J p W) -
        shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_prod I_N hφ J p (slantTanOp I_prod I_N hφ J p W)) Y) Z = 0 := by
      rcases mul_eq_zero.mp hg8.symm with hinv | h0
      · exact absurd hinv (inv_ne_zero hcos2)
      · exact h0
    rw [inner_sub_left, sub_eq_zero] at hsub0
    exact hsub0

/-- **Theorem 5.2 (`⇒`)** (`lines 469–566`, Eqs. (5.1), (5.2), (5.3), and
corrected Eq. (5.4)):
If `M = M_T ×_f M_⊥ ×_σ M_θ` is a biwarped product proper generalized `J`-induced submanifold of
order 1 of a Kähler manifold `(M̄, J, g)`, then `λ = ln f ∘ π₁` and `μ = ln σ ∘ π₁` satisfy:
- `A_{JX} V = -JV(λ) X` (Eq. (5.1)),
- `A_{FTZ} V - A_{FZ} JV = -sin² θ V(μ) Z` (Eq. (5.2)),
- `X(λ) = Z(λ) = 0` and `X(μ) = Z(μ) = 0`,
- `g(A_{JY} TZ, X) = g(A_{FTZ} Y, X)` (Eq. (5.3)), and
- `g(A_{JY} TW, Z) = g(A_{FTW} Y, Z)` (corrected Eq. (5.4)). -/
theorem biwarped_characterization_forward
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hprop : gJ.IsProper)
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀) :
    let _ := instRP
    let lam : M_prod → ℝ := fun p ↦ Real.log (f₁ p.1)
    let mu : M_prod → ℝ := fun p ↦ Real.log (f₂ p.1)
    (∀ (p : M_prod) (V X : TangentSpace I_prod p),
      V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
          (J (φ p) (mfderiv I_prod I_N φ p X)) V =
        -(mvfderiv I_prod lam p (slantTanOp I_prod I_N hφ J p V)) • X) ∧
    (∀ (p : M_prod) (V Z : TangentSpace I_prod p),
      V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_prod I_N hφ J p (slantTanOp I_prod I_N hφ J p Z)) V -
        shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_prod I_N hφ J p Z) (slantTanOp I_prod I_N hφ J p V) =
        -(Real.sin (gJ.slantAngle p) ^ 2 * mvfderiv I_prod mu p V) • Z) ∧
    (∀ (p : M_prod) (X Z : TangentSpace I_prod p),
      X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      mvfderiv I_prod lam p X = 0 ∧ mvfderiv I_prod lam p Z = 0 ∧
      mvfderiv I_prod mu p X = 0 ∧ mvfderiv I_prod mu p Z = 0) ∧
    (∀ (p : M_prod) (X Y Z : TangentSpace I_prod p),
      X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      Y ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      inner ℝ (shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
          (J (φ p) (mfderiv I_prod I_N φ p Y)) (slantTanOp I_prod I_N hφ J p Z)) X =
        inner ℝ (shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_prod I_N hφ J p (slantTanOp I_prod I_N hφ J p Z)) Y) X) ∧
    (∀ (p : M_prod) (Y Z W : TangentSpace I_prod p),
      Y ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      W ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
      inner ℝ (shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
          (J (φ p) (mfderiv I_prod I_N φ p Y)) (slantTanOp I_prod I_N hφ J p W)) Z =
        inner ℝ (shapeOperator I_prod I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_prod I_N hφ J p (slantTanOp I_prod I_N hφ J p W)) Y) Z) := by
  intro _ lam mu; have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  refine ⟨fun p V X hV hX ↦
      biwarped_char_g16 hbw hK gJ hdistT hdistPerp hf₁ hf₁_pos hf₂ p V X hV hX,
    fun p V Z hV hZ ↦
      biwarped_char_g17 hbw hK gJ hdistT hdistTheta hf₁ hf₁_pos hf₂ hf₂_pos p V Z hV hZ,
    fun p X Z hX hZ ↦ ?_,
    fun p X Y Z hX hY hZ ↦ biwarped_char_k1 hbw hK gJ hdistPerp hdistTheta hprop hf₁ hf₁_pos hf₂
      p X Y Z hX hY hZ,
    fun p Y Z W hY hZ hW ↦ biwarped_char_k2 hbw hK gJ hdistPerp hdistTheta hprop hf₁ hf₂ hf₂_pos
      p Y Z W hY hZ hW⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mvfderiv_comp_fst_apply (fun y ↦ Real.log (f₁ y)) p X, hX.1, map_zero]
  · rw [mvfderiv_comp_fst_apply (fun y ↦ Real.log (f₁ y)) p Z, hZ.1, map_zero]
  · rw [mvfderiv_comp_fst_apply (fun y ↦ Real.log (f₂ y)) p X, hX.1, map_zero]
  · rw [mvfderiv_comp_fst_apply (fun y ↦ Real.log (f₂ y)) p Z, hZ.1, map_zero]

end Theorem52Forward

section Theorem52Converse

universe u

private lemma dist_ne_bot_of_exists_ne_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {n : ℕ∞ω} {k : ℕ}
    (hk : IsContMDiffDistribution I n k D) (hne : ∃ x₀, D x₀ ≠ ⊥) : ∀ x, D x ≠ ⊥ := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨x₀, hx₀⟩ := hne
  intro x hbot
  obtain ⟨_, _, hx₀U, X₀, hX₀⟩ := (TauCeti.isContMDiffDistribution_iff.mp hk) x₀
  have hk_pos : 0 < k := by
    by_contra hk0
    have h0 : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst h0
    have hsp := hX₀.span_eq hx₀U
    rw [Set.range_eq_empty, Submodule.span_empty] at hsp
    exact hx₀ hsp.symm
  obtain ⟨_, _, hxU, X, hX⟩ := (TauCeti.isContMDiffDistribution_iff.mp hk) x
  have hmem : X ⟨0, hk_pos⟩ x ∈ D x := by
    rw [← hX.span_eq hxU]; exact Submodule.subset_span ⟨⟨0, hk_pos⟩, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact (hX.linearIndependent hxU).ne_zero ⟨0, hk_pos⟩ hmem

private lemma inner_leviCivita_eq_neg_inner_of_eventually_orth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [I.Boundaryless] [T2Space M]
    {U : Set M} (hU : IsOpen U)
    {Xf Yf : Π y : M, TangentSpace I y} (hXf : MDiff[U] (T% Xf)) (hYf : MDiff[U] (T% Yf))
    (horth : ∀ y ∈ U, inner ℝ (Xf y) (Yf y) = 0)
    {x : M} (hx : x ∈ U) (E_vec : TangentSpace I x) :
    inner ℝ (leviCivitaConnection I M Xf x E_vec) (Yf x) =
      -inner ℝ (Xf x) (leviCivitaConnection I M Yf x E_vec) := by
  have hXf_at : MDiffAt (T% Xf) x := (hXf x hx).mdifferentiableAt (hU.mem_nhds hx)
  have hYf_at : MDiffAt (T% Yf) x := (hYf x hx).mdifferentiableAt (hU.mem_nhds hx)
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x E_vec
  have hs_nhds : geodesicInterval I M x E_vec ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff0 : MDiffAt (maximalGeodesic I M x E_vec) 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hvel0 : HEq (curveVelocity I (maximalGeodesic I M x E_vec) 0) E_vec := by
    rw [← curveVelocityWithin_of_mem_nhds hs_nhds]
    exact hgeo.velocity_heq
  generalize hγ_def : maximalGeodesic I M x E_vec = γ
  have hγ_diff : MDiffAt γ 0 := hγ_def ▸ hγ_diff0
  have hγ0 : γ 0 = x := hγ_def ▸ maximalGeodesic_zero x E_vec
  have hvel_heq : HEq (curveVelocity I γ 0) E_vec := hγ_def ▸ hvel0
  rcases hγ0 with rfl
  have hvel : curveVelocity I γ 0 = E_vec := eq_of_heq hvel_heq
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hLC := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hd := hLC.hasDerivAt_inner_alongCurve hγ_diff
    (differentiableAt_sectionCoord γ _ (hXf_at.comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0)))
    (differentiableAt_sectionCoord γ _ (hYf_at.comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0)))
  have hfn0 : (fun r ↦ inner ℝ (Xf (γ r)) (Yf (γ r))) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hγ_diff.continuousAt.tendsto.eventually (hU.mem_nhds hx)] with r hr
    exact horth (γ r) hr
  have hd0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hfn0
  have huniq := hd.unique hd0
  have hγ_mfderiv : HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight E_vec) :=
    hvel ▸ hasMFDerivAt_curveVelocity hγ_diff
  rw [CovariantDerivative.alongCurve_pullback (leviCivitaConnection I M) γ Xf hγ_mfderiv hXf_at,
    CovariantDerivative.alongCurve_pullback (leviCivitaConnection I M) γ Yf hγ_mfderiv hYf_at]
    at huniq
  linarith

private lemma inner_leviCivita_mgradient_comm_of_vanish_on_section
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [I.Boundaryless] [T2Space M]
    {lam : M → ℝ} (hlam : ContMDiff I 𝓘(ℝ, ℝ) 2 lam)
    {U : Set M} (hU : IsOpen U)
    {Xf Vf : Π y : M, TangentSpace I y}
    (hXf : MDiff[U] (T% Xf)) (hVf : MDiff[U] (T% Vf))
    (hXf_lam : ∀ y ∈ U, mvfderiv I lam y (Xf y) = 0)
    {x : M} (hx : x ∈ U) :
    inner ℝ (leviCivitaConnection I M (mgradient I lam) x (Xf x)) (Vf x) =
      -inner ℝ (mgradient I lam x) (leviCivitaConnection I M Xf x (Vf x)) := by
  have hman2 : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hn2 : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by rw [minSmoothness_of_isRCLikeNormedField]
  have htor := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero
    (leviCivitaConnection I M)).2 (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I)
  rw [CovariantDerivative.isTorsionFree_iff] at htor
  have hXf_at : MDiffAt (T% Xf) x := (hXf x hx).mdifferentiableAt (hU.mem_nhds hx)
  have hVf_at : MDiffAt (T% Vf) x := (hVf x hx).mdifferentiableAt (hU.mem_nhds hx)
  have hgrad_diff : MDiff (T% (mgradient I lam)) := mdifferentiable_mgradient hlam
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x (Xf x)
  have hs_nhds : geodesicInterval I M x (Xf x) ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff0 : MDiffAt (maximalGeodesic I M x (Xf x)) 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hvel0 : HEq (curveVelocity I (maximalGeodesic I M x (Xf x)) 0) (Xf x) := by
    rw [← curveVelocityWithin_of_mem_nhds hs_nhds]
    exact hgeo.velocity_heq
  generalize hγ_def : maximalGeodesic I M x (Xf x) = γ
  have hγ_diff : MDiffAt γ 0 := hγ_def ▸ hγ_diff0
  have hγ0 : γ 0 = x := hγ_def ▸ maximalGeodesic_zero x (Xf x)
  have hvel_heq : HEq (curveVelocity I γ 0) (Xf x) := hγ_def ▸ hvel0
  rcases hγ0 with rfl
  have hvel : curveVelocity I γ 0 = Xf (γ 0) := eq_of_heq hvel_heq
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hLC := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hd1 := hLC.hasDerivAt_inner_alongCurve hγ_diff
    (differentiableAt_sectionCoord γ _ ((hgrad_diff (γ 0)).comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0)))
    (differentiableAt_sectionCoord γ _ (hVf_at.comp 0 hγ_diff)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0)))
  have hfn_eq : (fun r ↦ inner ℝ (mgradient I lam (γ r)) (Vf (γ r))) =
      fun r ↦ mvfderiv I lam (γ r) (Vf (γ r)) :=
    funext fun r ↦ inner_mgradient _
  rw [hfn_eq] at hd1
  have hschwarz : mvfderiv I (fun y ↦ mvfderiv I lam y (Vf y)) (γ 0) (Xf (γ 0)) -
      mvfderiv I (fun y ↦ mvfderiv I lam y (Xf y)) (γ 0) (Vf (γ 0)) =
      mvfderiv I lam (γ 0) (mlieBracket I Xf Vf (γ 0)) :=
    (mvfderiv_mlieBracket (hlam (γ 0)) hn2 hXf_at hVf_at).symm
  have hXf_lam_zero : mvfderiv I (fun y ↦ mvfderiv I lam y (Xf y)) (γ 0) (Vf (γ 0)) = 0 := by
    have hev : (fun y ↦ mvfderiv I lam y (Xf y)) =ᶠ[𝓝 (γ 0)] fun _ ↦ 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy; exact hXf_lam y hy
    rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply]
  have hVf_lam_diff : MDiffAt (fun y ↦ mvfderiv I lam y (Vf y)) (γ 0) :=
    TauCeti.mdifferentiableAt_mvfderiv_apply (hlam (γ 0)) le_rfl hVf_at
  have hd2 := hasDerivAt_comp_curve hVf_lam_diff (hasMFDerivAt_curveVelocity hγ_diff)
  have hderiv_eq : mvfderiv I (fun y ↦ mvfderiv I lam y (Vf y)) (γ 0) (Xf (γ 0)) =
      mvfderiv I lam (γ 0) (mlieBracket I Xf Vf (γ 0)) := by
    rw [← hschwarz, hXf_lam_zero, sub_zero]
  rw [hvel, hderiv_eq] at hd2
  have huniq := hd1.unique hd2
  have hγ_mfderiv : HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (Xf (γ 0))) :=
    hvel ▸ hasMFDerivAt_curveVelocity hγ_diff
  rw [CovariantDerivative.alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I lam)
      hγ_mfderiv (hgrad_diff (γ 0)),
    CovariantDerivative.alongCurve_pullback (leviCivitaConnection I M) γ Vf hγ_mfderiv hVf_at,
    ← htor hXf_at hVf_at, map_sub, ← inner_mgradient, ← inner_mgradient] at huniq
  linarith

private lemma inner_shapeOperator_slantNormOp_distT_perp_eq_zero
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    [I_M.Boundaryless] [T2Space M]
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (gJ : GeneralizedJInducedOrderOne hφ J)
    {x : M} (hsin : Real.sin (gJ.slantAngle x) ≠ 0)
    {V Z X : TangentSpace I_M x} (hV : V ∈ gJ.distT x) (hZ : Z ∈ gJ.distTheta x)
    (hdiff1 : inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) V) X =
        inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x V)) X)
    (hdiff2 : inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_M I_N hφ J x
            (slantTanOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)))
          (slantTanOp I_M I_N hφ J x V)) X =
        inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z))
          (slantTanOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x V))) X) :
    inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
        (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x V)) X = 0 ∧
      inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
        (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) V) X = 0 := by
  have hTTV := gJ.slantTanOp_slantTanOp_of_mem_distT hV
  have hTTZ : slantTanOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z) =
      -(Real.cos (gJ.slantAngle x) ^ 2) • Z :=
    (isPointwiseSlantDist_iff I_M I_N hφ J _ _).mp gJ.distTheta_pointwiseSlant x Z hZ
  rw [hTTZ, map_smul, shapeOperator_inner I_M I_N hφ.contMDiff.contMDiffAt, inner_smul_right,
    ← shapeOperator_inner I_M I_N hφ.contMDiff.contMDiffAt, hTTV, map_neg, inner_neg_left,
    hdiff1] at hdiff2
  have hsc := Real.sin_sq_add_cos_sq (gJ.slantAngle x)
  have hsin_sq_mul : Real.sin (gJ.slantAngle x) ^ 2 *
      inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
        (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x V)) X = 0 := by
    calc Real.sin (gJ.slantAngle x) ^ 2 *
          inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
            (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x V)) X
        = (1 - Real.cos (gJ.slantAngle x) ^ 2) *
            inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
              (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x V)) X := by
          rw [show (1 - Real.cos (gJ.slantAngle x) ^ 2) = Real.sin (gJ.slantAngle x) ^ 2 by
            linarith]
      _ = 0 := by linarith
  have h1 : inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
      (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x V)) X = 0 :=
    (mul_eq_zero.mp hsin_sq_mul).resolve_left (pow_ne_zero 2 hsin)
  exact ⟨h1, hdiff1.trans h1⟩

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [I_M.Boundaryless] [T2Space M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- **Theorem 5.2 (`⇐`, unconditional distribution properties)** (`lines 568–732`,
Eqs. (5.11)–(5.18)):
On a proper generalized `J`-induced submanifold of order 1 satisfying Eqs. (5.1)–(5.2),
`X(λ) = Z(λ) = 0`, `X(μ) = Z(μ) = 0`, Eq. (5.3), and corrected Eq. (5.4):
1. `𝒟^T` is autoparallel (hence involutive),
2. `𝒟^⊥` and `𝒟^θ` are involutive,
3. `𝒟^⊥` is spherical with mean curvature vector field `-∇λ`,
4. `𝒟^θ` is spherical with mean curvature vector field `-∇μ`, and
5. the orthogonal complements `(𝒟^⊥)^⊥ = 𝒟^T ⊕ 𝒟^θ` and `(𝒟^θ)^⊥ = 𝒟^T ⊕ 𝒟^⊥` are
   autoparallel. -/
theorem biwarped_characterization_distribution_converse
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J)
    (hprop : gJ.IsProper)
    (hT_reg : ∃ k_T, IsContMDiffDistribution I_M 1 k_T gJ.distT)
    (hPerp_reg : ∃ k_perp, IsContMDiffDistribution I_M 1 k_perp gJ.distPerp)
    (hTheta_reg : ∃ k_theta, IsContMDiffDistribution I_M 1 k_theta gJ.distTheta)
    {lam mu : M → ℝ} (hlam : ContMDiff I_M 𝓘(ℝ, ℝ) 2 lam) (hmu : ContMDiff I_M 𝓘(ℝ, ℝ) 2 mu)
    (hg16 : ∀ (x : M) (V X : TangentSpace I_M x),
      V ∈ gJ.distT x → X ∈ gJ.distPerp x →
      shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
          (J (φ x) (mfderiv I_M I_N φ x X)) V =
        -(mvfderiv I_M lam x (slantTanOp I_M I_N hφ J x V)) • X)
    (hg17 : ∀ (x : M) (V Z : TangentSpace I_M x),
      V ∈ gJ.distT x → Z ∈ gJ.distTheta x →
      shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) V -
        shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x V) =
        -(Real.sin (gJ.slantAngle x) ^ 2 * mvfderiv I_M mu x V) • Z)
    (hlam_vanish : ∀ (x : M) (X Z : TangentSpace I_M x),
      X ∈ gJ.distPerp x → Z ∈ gJ.distTheta x →
      mvfderiv I_M lam x X = 0 ∧ mvfderiv I_M lam x Z = 0)
    (hmu_vanish : ∀ (x : M) (X Z : TangentSpace I_M x),
      X ∈ gJ.distPerp x → Z ∈ gJ.distTheta x →
      mvfderiv I_M mu x X = 0 ∧ mvfderiv I_M mu x Z = 0)
    (hk1 : ∀ (x : M) (X Y Z : TangentSpace I_M x),
      X ∈ gJ.distPerp x → Y ∈ gJ.distPerp x → Z ∈ gJ.distTheta x →
      inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
          (J (φ x) (mfderiv I_M I_N φ x Y)) (slantTanOp I_M I_N hφ J x Z)) X =
        inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) Y) X)
    (hk2 : ∀ (x : M) (Y Z W : TangentSpace I_M x),
      Y ∈ gJ.distPerp x → Z ∈ gJ.distTheta x → W ∈ gJ.distTheta x →
      inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
          (J (φ x) (mfderiv I_M I_N φ x Y)) (slantTanOp I_M I_N hφ J x W)) Z =
        inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x W)) Y) Z) :
    IsAutoparallel I_M gJ.distT ∧
    IsInvolutiveDistribution I_M gJ.distPerp ∧
    IsInvolutiveDistribution I_M gJ.distTheta ∧
    IsSphericalDist I_M gJ.distPerp (fun x ↦ -mgradient I_M lam x) ∧
    IsSphericalDist I_M gJ.distTheta (fun x ↦ -mgradient I_M mu x) ∧
    IsAutoparallel I_M (fun x ↦ gJ.distT x ⊔ gJ.distTheta x) ∧
    IsAutoparallel I_M (fun x ↦ gJ.distT x ⊔ gJ.distPerp x) := by
  obtain ⟨k_theta, hreg_th⟩ := hTheta_reg
  have htheta_bot_or_diff : (∀ x, gJ.distTheta x = ⊥) ∨ MDiff gJ.slantAngle := by
    by_cases hk0 : k_theta = 0
    · left; intro x
      exact Submodule.finrank_eq_zero.mp ((hreg_th.finrank_eq x).trans hk0)
    · right; intro x
      obtain ⟨U, hU, hxU, X, hX⟩ := (TauCeti.isContMDiffDistribution_iff.mp hreg_th) x
      let i₀ : Fin k_theta := ⟨0, Nat.pos_of_ne_zero hk0⟩
      have hZ₀_at : MDiffAt (T% (X i₀)) x :=
        ((hX.contMDiffOn i₀).mdifferentiableOn one_ne_zero x hxU).mdifferentiableAt
          (hU.mem_nhds hxU)
      have hZ₀_ev : ∀ᶠ y in 𝓝 x, X i₀ y ∈ gJ.distTheta y := by
        filter_upwards [hU.mem_nhds hxU] with y hy
        rw [← hX.span_eq hy]
        exact Submodule.subset_span ⟨i₀, rfl⟩
      have hZ₀_ne : X i₀ x ≠ 0 := (hX.linearIndependent hxU).ne_zero i₀
      exact mdiffAt_slantAngle_of_section hK gJ hprop.2.2 hZ₀_at hZ₀_ev hZ₀_ne
  have hT_auto : IsAutoparallel I_M gJ.distT := by
    rw [gJ.autoparallel_distT_iff hK hprop.sin_ne_zero hT_reg]
    refine ⟨fun x U V X hU hV hX ↦ ?_, fun x U V Z hU hV hZ ↦ ?_⟩
    · have hXV : inner ℝ X (slantTanOp I_M I_N hφ J x V) = 0 :=
        (real_inner_comm (slantTanOp I_M I_N hφ J x V) X).trans
          (gJ.orthogonal_T_perp x (slantTanOp I_M I_N hφ J x V) X (gJ.slantTanOp_mem_distT hV) hX)
      rw [hg16 x U X hU hX, inner_smul_left, RCLike.conj_to_real, hXV, mul_zero]
    · have h1 := congrArg (fun w ↦ inner ℝ w U) (hg17 x V Z hV hZ)
      simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at h1
      have hZU : inner ℝ Z U = 0 := (real_inner_comm U Z).trans (gJ.orthogonal_T_theta x U Z hU hZ)
      rw [hZU, mul_zero] at h1
      rw [shapeOperator_selfAdjoint I_M I_N hφ.contMDiff.contMDiffAt _ U
          (slantTanOp I_M I_N hφ J x V),
        shapeOperator_selfAdjoint I_M I_N hφ.contMDiff.contMDiffAt _ U V,
        real_inner_comm _ U, real_inner_comm _ U]
      linarith
  have hPerp_inv : IsInvolutiveDistribution I_M gJ.distPerp :=
    gJ.isInvolutive_distPerp hK hprop.cos_ne_zero
  have hTheta_inv : IsInvolutiveDistribution I_M gJ.distTheta := by
    rcases htheta_bot_or_diff with hbot | hθ_diff
    · rw [TauCeti.isInvolutiveDistribution_iff]
      intro U hO Zf Wf hZf hWf hZf_mem hWf_mem x hx
      have : IsManifold I_M (minSmoothness ℝ 2) M := by
        rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
      have htor := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero
        (leviCivitaConnection I_M M)).2
        (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I_M)
      rw [CovariantDerivative.isTorsionFree_iff] at htor
      have hZf_d : MDiffAt (T% Zf) x := (hZf x hx).mdifferentiableAt (hO.mem_nhds hx)
      have hWf_d : MDiffAt (T% Wf) x := (hWf x hx).mdifferentiableAt (hO.mem_nhds hx)
      have hZ0 : Zf x = 0 := (Submodule.mem_bot ℝ).mp (hbot x ▸ hZf_mem x hx)
      have hW0 : Wf x = 0 := (Submodule.mem_bot ℝ).mp (hbot x ▸ hWf_mem x hx)
      rw [← htor hZf_d hWf_d, hZ0, hW0, map_zero, map_zero, sub_zero, hbot x]
      exact Submodule.zero_mem _
    · rw [gJ.isInvolutive_distTheta_iff hK hprop.sin_ne_zero hprop.cos_ne_zero hθ_diff
        ⟨k_theta, hreg_th⟩]
      refine ⟨fun x V Z W hV hZ hW ↦ ?_, fun x X Z W hX hZ hW ↦ ?_⟩
      · rw [hg17 x V Z hV hZ, hg17 x V W hV hW, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, real_inner_comm W Z]
      · rw [inner_sub_left, inner_sub_left, hk2 x X Z W hX hZ hW, hk2 x X W Z hX hW hZ,
          sub_self, sub_self]
  have hgrad_T : ∀ {f : M → ℝ},
      (∀ x X Z, X ∈ gJ.distPerp x → Z ∈ gJ.distTheta x →
        mvfderiv I_M f x X = 0 ∧ mvfderiv I_M f x Z = 0) →
      ∀ x, mgradient I_M f x ∈ gJ.distT x := by
    intro f hvanish x
    have htop : mgradient I_M f x ∈ gJ.distT x ⊔ gJ.distPerp x ⊔ gJ.distTheta x := by
      rw [gJ.sup_eq_top]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at htop
    obtain ⟨w, hw, z, hz, hwz⟩ := htop
    rw [Submodule.mem_sup] at hw
    obtain ⟨u, hu, y, hy, rfl⟩ := hw
    have hzy : inner ℝ z y = 0 :=
      (real_inner_comm y z).trans (gJ.orthogonal_perp_theta x y z hy hz)
    have hy0 : inner ℝ y y = 0 := by
      have h := inner_mgradient (I := I_M) (f := f) (x := x) y
      rw [(hvanish x y z hy hz).1, ← hwz, inner_add_left, inner_add_left,
        gJ.orthogonal_T_perp x u y hu hy, hzy] at h
      linarith
    have hz0 : inner ℝ z z = 0 := by
      have h := inner_mgradient (I := I_M) (f := f) (x := x) z
      rw [(hvanish x y z hy hz).2, ← hwz, inner_add_left, inner_add_left,
        gJ.orthogonal_T_theta x u z hu hz, gJ.orthogonal_perp_theta x y z hy hz] at h
      linarith
    rw [← hwz, inner_self_eq_zero.mp hy0, inner_self_eq_zero.mp hz0, add_zero, add_zero]
    exact hu
  have hgrad_lam_T := hgrad_T hlam_vanish
  have hgrad_mu_T := hgrad_T hmu_vanish
  have horth_split : ∀ (x : M) (D : Submodule ℝ (TangentSpace I_M x)),
      (D = gJ.distPerp x → ∀ E ∈ Dᗮ, ∃ V ∈ gJ.distT x, ∃ Z ∈ gJ.distTheta x, E = V + Z) ∧
      (D = gJ.distTheta x → ∀ E ∈ Dᗮ, ∃ V ∈ gJ.distT x, ∃ X ∈ gJ.distPerp x, E = V + X) := by
    intro x D
    refine ⟨fun hD E hE ↦ ?_, fun hD E hE ↦ ?_⟩
    · have htop : E ∈ gJ.distT x ⊔ gJ.distPerp x ⊔ gJ.distTheta x := by
        rw [gJ.sup_eq_top]; exact Submodule.mem_top
      rw [Submodule.mem_sup] at htop
      obtain ⟨w, hw, z, hz, hwz⟩ := htop
      rw [Submodule.mem_sup] at hw
      obtain ⟨v, hv, y, hy, rfl⟩ := hw
      have hy0 : inner ℝ y y = 0 := by
        have h := Submodule.inner_right_of_mem_orthogonal (hD ▸ hy) hE
        rw [← hwz, inner_add_right, inner_add_right, real_inner_comm v y,
          gJ.orthogonal_T_perp x v y hv hy, gJ.orthogonal_perp_theta x y z hy hz] at h
        linarith
      refine ⟨v, hv, z, hz, ?_⟩
      rw [← hwz, inner_self_eq_zero.mp hy0, add_zero]
    · have htop : E ∈ gJ.distT x ⊔ gJ.distPerp x ⊔ gJ.distTheta x := by
        rw [gJ.sup_eq_top]; exact Submodule.mem_top
      rw [Submodule.mem_sup] at htop
      obtain ⟨w, hw, z, hz, hwz⟩ := htop
      rw [Submodule.mem_sup] at hw
      obtain ⟨v, hv, y, hy, rfl⟩ := hw
      have hz0 : inner ℝ z z = 0 := by
        have h := Submodule.inner_right_of_mem_orthogonal (hD ▸ hz) hE
        rw [← hwz, inner_add_right, inner_add_right, real_inner_comm v z,
          gJ.orthogonal_T_theta x v z hv hz, real_inner_comm y z,
          gJ.orthogonal_perp_theta x y z hy hz] at h
        linarith
      refine ⟨v, hv, y, hy, ?_⟩
      rw [← hwz, inner_self_eq_zero.mp hz0, add_zero]
  have h17_perp_zero : ∀ (x : M) {V Z X : TangentSpace I_M x},
      V ∈ gJ.distT x → Z ∈ gJ.distTheta x → X ∈ gJ.distPerp x →
      inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
        (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x V)) X = 0 ∧
      inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
        (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) V) X = 0 := by
    intro x V Z X hV hZ hX
    have heq : ∀ {V' : TangentSpace I_M x} {Z' : TangentSpace I_M x},
        V' ∈ gJ.distT x → Z' ∈ gJ.distTheta x →
        inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z')) V') X =
          inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
            (slantNormOp I_M I_N hφ J x Z') (slantTanOp I_M I_N hφ J x V')) X := by
      intro V' Z' hV' hZ'
      have h1 := congrArg (fun w ↦ inner ℝ w X) (hg17 x V' Z' hV' hZ')
      simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at h1
      rw [real_inner_comm X Z', gJ.orthogonal_perp_theta x X Z' hX hZ', mul_zero] at h1
      linarith
    exact inner_shapeOperator_slantNormOp_distT_perp_eq_zero gJ (hprop.sin_ne_zero x) hV hZ
      (heq hV hZ) (heq (gJ.slantTanOp_mem_distT hV)
        (gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian hZ))
  have hPerp_sph : IsSphericalDist I_M gJ.distPerp (fun x ↦ -mgradient I_M lam x) := by
    refine ⟨⟨fun x ↦ (Submodule.mem_orthogonal _ _).mpr fun X hX ↦ ?_,
      fun U hU Xf Yf hXf hYf _ hYf_d x hx E hE ↦ ?_⟩,
      ⟨(contMDiff_neg_mgradient_one hlam).mdifferentiable one_ne_zero,
       fun x X E hX hE ↦ ?_⟩⟩
    · dsimp only
      rw [inner_neg_right, real_inner_comm, inner_mgradient,
        (hlam_vanish x X 0 hX (Submodule.zero_mem _)).1, neg_zero]
    · obtain ⟨V, hV, Z, hZ, rfl⟩ := (horth_split x (gJ.distPerp x)).1 rfl E hE
      have hYf_at : MDiffAt (T% Yf) x := (hYf_d x hx).mdifferentiableAt (hU.mem_nhds hx)
      have hYf_ev : ∀ᶠ y in 𝓝 x, Yf y ∈ gJ.distPerp y :=
        Filter.eventually_of_mem (hU.mem_nhds hx) hYf
      have hg24 : inner ℝ (leviCivitaConnection I_M M Yf x (Xf x)) Z = 0 := by
        have hk1' : inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
              (J (φ x) (mfderiv I_M I_N φ x (Yf x))) (Xf x)) (slantTanOp I_M I_N hφ J x Z) =
            inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
              (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z)) (Xf x)) (Yf x) := by
          rw [shapeOperator_inner I_M I_N hφ.contMDiff.contMDiffAt,
            manifoldSecondFundamentalForm_symm hφ.contMDiff.contMDiffAt,
            ← shapeOperator_inner I_M I_N hφ.contMDiff.contMDiffAt,
            hk1 x (Xf x) (Yf x) Z (hXf x hx) (hYf x hx) hZ,
            shapeOperator_inner I_M I_N hφ.contMDiff.contMDiffAt,
            manifoldSecondFundamentalForm_symm hφ.contMDiff.contMDiffAt,
            ← shapeOperator_inner I_M I_N hφ.contMDiff.contMDiffAt]
        rw [gJ.inner_leviCivita_perp_perp_theta hK (hprop.cos_ne_zero x) hYf_at hYf_ev hZ,
          hk1', sub_self, mul_zero]
      have hg25 : inner ℝ (leviCivitaConnection I_M M Yf x (Xf x)) V =
          inner ℝ (Xf x) (Yf x) * inner ℝ (-mgradient I_M lam x) V := by
        rw [gJ.inner_leviCivita_perp_perp_T hK hYf_at hYf_ev hV,
          shapeOperator_selfAdjoint I_M I_N hφ.contMDiff.contMDiffAt _ (Xf x)
            (slantTanOp I_M I_N hφ J x V),
          real_inner_comm _ (Xf x),
          hg16 x (slantTanOp I_M I_N hφ J x V) (Yf x) (gJ.slantTanOp_mem_distT hV) (hYf x hx),
          inner_smul_left, RCLike.conj_to_real, gJ.slantTanOp_slantTanOp_of_mem_distT hV,
          map_neg, neg_neg, inner_neg_left, inner_mgradient, real_inner_comm (Yf x) (Xf x)]
        ring
      rw [inner_add_right, inner_add_right, hg24, hg25]
      simp only [inner_neg_left, inner_mgradient, (hlam_vanish x 0 Z (Submodule.zero_mem _) hZ).2]
      ring
    · obtain ⟨k_perp, hreg_p⟩ := hPerp_reg
      obtain ⟨k_T, hreg_T⟩ := hT_reg
      obtain ⟨O_p, hO_p, hxO_p, Xf, hXf_c, hXf_mem, hXf_x⟩ :=
        hreg_p.exists_contMDiffOn_apply_eq (x := x) ⟨X, hX⟩
      obtain ⟨V, hV, Z, hZ, rfl⟩ := (horth_split x (gJ.distPerp x)).1 rfl E hE
      obtain ⟨O_T, hO_T, hxO_T, Vf, hVf_c, hVf_mem, hVf_x⟩ :=
        hreg_T.exists_contMDiffOn_apply_eq (x := x) ⟨V, hV⟩
      obtain ⟨O_th, hO_th, hxO_th, Zf, hZf_c, hZf_mem, hZf_x⟩ :=
        hreg_th.exists_contMDiffOn_apply_eq (x := x) ⟨Z, hZ⟩
      have hcommV := inner_leviCivita_mgradient_comm_of_vanish_on_section hlam
        (hO_p.inter hO_T) ((hXf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_left)
        ((hVf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
        (fun y hy ↦ (hlam_vanish y (Xf y) 0 (hXf_mem y hy.1) (Submodule.zero_mem _)).1)
        ⟨hxO_p, hxO_T⟩
      have hcommZ := inner_leviCivita_mgradient_comm_of_vanish_on_section hlam
        (hO_p.inter hO_th) ((hXf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_left)
        ((hZf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
        (fun y hy ↦ (hlam_vanish y (Xf y) 0 (hXf_mem y hy.1) (Submodule.zero_mem _)).1)
        ⟨hxO_p, hxO_th⟩
      rw [hXf_x, hVf_x] at hcommV
      rw [hXf_x, hZf_x] at hcommZ
      have hg26 : inner ℝ (mgradient I_M lam x) (leviCivitaConnection I_M M Xf x V) = 0 := by
        have hswap := inner_leviCivita_eq_neg_inner_of_eventually_orth hO_p
          ((mdifferentiable_mgradient hlam).mdifferentiableOn)
          (hXf_c.mdifferentiableOn one_ne_zero)
          (fun y hy ↦ by
            rw [inner_mgradient]
            exact (hlam_vanish y (Xf y) 0 (hXf_mem y hy) (Submodule.zero_mem _)).1)
          hxO_p V
        have hswap' : inner ℝ (mgradient I_M lam x) (leviCivitaConnection I_M M Xf x V) =
            -inner ℝ (leviCivitaConnection I_M M (mgradient I_M lam) x V) X := by
          rw [hXf_x] at hswap; linarith
        have hXV : inner ℝ X V = 0 :=
          (real_inner_comm V X).trans (gJ.orthogonal_T_perp x V X hV hX)
        rw [hswap', gJ.inner_leviCivita_T_T_perp hK (mdifferentiable_mgradient hlam x)
            (Filter.Eventually.of_forall hgrad_lam_T) hX,
          shapeOperator_selfAdjoint I_M I_N hφ.contMDiff.contMDiffAt _ V
            (slantTanOp I_M I_N hφ J x (mgradient I_M lam x)),
          real_inner_comm _ V,
          hg16 x (slantTanOp I_M I_N hφ J x (mgradient I_M lam x)) X
            (gJ.slantTanOp_mem_distT (hgrad_lam_T x)) hX,
          inner_smul_left, RCLike.conj_to_real, hXV, mul_zero, neg_zero]
      have hg27 : inner ℝ (mgradient I_M lam x) (leviCivitaConnection I_M M Xf x Z) = 0 := by
        have hXf_at : MDiffAt (T% Xf) x :=
          (hXf_c.mdifferentiableOn one_ne_zero x hxO_p).mdifferentiableAt (hO_p.mem_nhds hxO_p)
        have hXf_ev : ∀ᶠ y in 𝓝 x, Xf y ∈ gJ.distPerp y :=
          Filter.eventually_of_mem (hO_p.mem_nhds hxO_p) hXf_mem
        rw [real_inner_comm (leviCivitaConnection I_M M Xf x Z) (mgradient I_M lam x),
          gJ.inner_leviCivita_theta_perp_T hK hXf_at hXf_ev (hgrad_lam_T x), hXf_x,
          hg16 x (slantTanOp I_M I_N hφ J x (mgradient I_M lam x)) X
            (gJ.slantTanOp_mem_distT (hgrad_lam_T x)) hX,
          inner_smul_left, RCLike.conj_to_real,
          gJ.orthogonal_perp_theta x X Z hX hZ, mul_zero, neg_zero]
      have hneg_lev : leviCivitaConnection I_M M (fun y ↦ -mgradient I_M lam y) x X =
          -leviCivitaConnection I_M M (mgradient I_M lam) x X :=
        congrArg (fun L ↦ L X) ((leviCivitaConnection I_M M).isCovariantDerivativeOnUniv.neg
          (mdifferentiable_mgradient hlam x))
      change inner ℝ (leviCivitaConnection I_M M (fun y ↦ -mgradient I_M lam y) x X) (V + Z) = 0
      rw [hneg_lev, inner_neg_left, inner_add_right, hcommV, hcommZ, hg26, hg27]
      ring
  have hTheta_sph : IsSphericalDist I_M gJ.distTheta (fun x ↦ -mgradient I_M mu x) := by
    refine ⟨⟨fun x ↦ (Submodule.mem_orthogonal _ _).mpr fun Z hZ ↦ ?_,
      fun U hU Zf Wf hZf hWf _ hWf_d x hx E hE ↦ ?_⟩,
      ⟨(contMDiff_neg_mgradient_one hmu).mdifferentiable one_ne_zero,
       fun x Z E hZ hE ↦ ?_⟩⟩
    · dsimp only
      rw [inner_neg_right, real_inner_comm, inner_mgradient,
        (hmu_vanish x 0 Z (Submodule.zero_mem _) hZ).2, neg_zero]
    · rcases htheta_bot_or_diff with hbot | hθ_diff
      · have hZ0 : Zf x = 0 := by
          have hm := hZf x hx
          rw [hbot x, Submodule.mem_bot] at hm
          exact hm
        rw [hZ0, map_zero, inner_zero_left, inner_zero_left, zero_mul]
      · obtain ⟨V, hV, X, hX, rfl⟩ := (horth_split x (gJ.distTheta x)).2 rfl E hE
        have hWf_at : MDiffAt (T% Wf) x := (hWf_d x hx).mdifferentiableAt (hU.mem_nhds hx)
        have hWf_ev : ∀ᶠ y in 𝓝 x, Wf y ∈ gJ.distTheta y :=
          Filter.eventually_of_mem (hU.mem_nhds hx) hWf
        have hg28 : inner ℝ (leviCivitaConnection I_M M Wf x (Zf x)) X = 0 := by
          rw [gJ.inner_leviCivita_theta_theta_perp hK (hprop.cos_ne_zero x) hWf_at hWf_ev
            (hθ_diff x) hX, inner_sub_left, hk2 x X (Zf x) (Wf x) hX (hZf x hx) (hWf x hx),
            sub_self, mul_zero]
        have hg29 : inner ℝ (leviCivitaConnection I_M M Wf x (Zf x)) V =
            inner ℝ (Zf x) (Wf x) * inner ℝ (-mgradient I_M mu x) V := by
          have hZW : inner ℝ (Wf x) (Zf x) = inner ℝ (Zf x) (Wf x) := real_inner_comm _ _
          rw [gJ.inner_leviCivita_theta_theta_T hK (hprop.sin_ne_zero x) hWf_at hWf_ev
            (hθ_diff x) hV, hg17 x V (Wf x) hV (hWf x hx),
            inner_smul_left, RCLike.conj_to_real, hZW, inner_neg_left, inner_mgradient]
          field_simp [hprop.sin_ne_zero x]
        rw [inner_add_right, inner_add_right, hg28, hg29]
        simp only [inner_neg_left, inner_mgradient, (hmu_vanish x X 0 hX (Submodule.zero_mem _)).1]
        ring
    · obtain ⟨k_T, hreg_T⟩ := hT_reg
      obtain ⟨k_perp, hreg_p⟩ := hPerp_reg
      obtain ⟨O_th, hO_th, hxO_th, Zf, hZf_c, hZf_mem, hZf_x⟩ :=
        hreg_th.exists_contMDiffOn_apply_eq (x := x) ⟨Z, hZ⟩
      obtain ⟨V, hV, X, hX, rfl⟩ := (horth_split x (gJ.distTheta x)).2 rfl E hE
      obtain ⟨O_T, hO_T, hxO_T, Vf, hVf_c, hVf_mem, hVf_x⟩ :=
        hreg_T.exists_contMDiffOn_apply_eq (x := x) ⟨V, hV⟩
      obtain ⟨O_p, hO_p, hxO_p, Xf, hXf_c, hXf_mem, hXf_x⟩ :=
        hreg_p.exists_contMDiffOn_apply_eq (x := x) ⟨X, hX⟩
      have hcommV := inner_leviCivita_mgradient_comm_of_vanish_on_section hmu
        (hO_th.inter hO_T) ((hZf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_left)
        ((hVf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
        (fun y hy ↦ (hmu_vanish y 0 (Zf y) (Submodule.zero_mem _) (hZf_mem y hy.1)).2)
        ⟨hxO_th, hxO_T⟩
      have hcommX := inner_leviCivita_mgradient_comm_of_vanish_on_section hmu
        (hO_th.inter hO_p) ((hZf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_left)
        ((hXf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
        (fun y hy ↦ (hmu_vanish y 0 (Zf y) (Submodule.zero_mem _) (hZf_mem y hy.1)).2)
        ⟨hxO_th, hxO_p⟩
      rw [hZf_x, hVf_x] at hcommV
      rw [hZf_x, hXf_x] at hcommX
      have hg31 : inner ℝ (mgradient I_M mu x) (leviCivitaConnection I_M M Zf x V) = 0 := by
        have hswap := inner_leviCivita_eq_neg_inner_of_eventually_orth hO_th
          ((mdifferentiable_mgradient hmu).mdifferentiableOn)
          (hZf_c.mdifferentiableOn one_ne_zero)
          (fun y hy ↦ by
            rw [inner_mgradient]
            exact (hmu_vanish y 0 (Zf y) (Submodule.zero_mem _) (hZf_mem y hy)).2)
          hxO_th V
        have hswap' : inner ℝ (mgradient I_M mu x) (leviCivitaConnection I_M M Zf x V) =
            -inner ℝ (leviCivitaConnection I_M M (mgradient I_M mu) x V) Z := by
          rw [hZf_x] at hswap; linarith
        rw [hswap', gJ.inner_leviCivita_T_T_theta hK (hprop.sin_ne_zero x)
            (mdifferentiable_mgradient hmu x) (Filter.Eventually.of_forall hgrad_mu_T) hZ,
          inner_sub_left]
        have h1 := congrArg (fun w ↦ inner ℝ w V) (hg17 x (mgradient I_M mu x) Z (hgrad_mu_T x) hZ)
        simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at h1
        have hZV : inner ℝ Z V = 0 :=
          (real_inner_comm V Z).trans (gJ.orthogonal_T_theta x V Z hV hZ)
        rw [hZV, mul_zero] at h1
        have hsub0 : inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
              (slantNormOp I_M I_N hφ J x Z) (slantTanOp I_M I_N hφ J x (mgradient I_M mu x))) V -
            inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
              (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x Z))
              (mgradient I_M mu x)) V = 0 := by linarith
        rw [hsub0, mul_zero, neg_zero]
      have hg30 : inner ℝ (mgradient I_M mu x) (leviCivitaConnection I_M M Zf x X) = 0 := by
        have hswap := inner_leviCivita_eq_neg_inner_of_eventually_orth hO_th
          ((mdifferentiable_mgradient hmu).mdifferentiableOn)
          (hZf_c.mdifferentiableOn one_ne_zero)
          (fun y hy ↦ by
            rw [inner_mgradient]
            exact (hmu_vanish y 0 (Zf y) (Submodule.zero_mem _) (hZf_mem y hy)).2)
          hxO_th X
        have hswap' : inner ℝ (mgradient I_M mu x) (leviCivitaConnection I_M M Zf x X) =
            -inner ℝ (leviCivitaConnection I_M M (mgradient I_M mu) x X) Z := by
          rw [hZf_x] at hswap; linarith
        rw [hswap', gJ.inner_leviCivita_perp_T_theta hK (hprop.sin_ne_zero x)
            (mdifferentiable_mgradient hmu x) (Filter.Eventually.of_forall hgrad_mu_T) hZ]
        have h0 := h17_perp_zero x (hgrad_mu_T x) hZ hX
        rw [h0.1, h0.2, sub_self, mul_zero, neg_zero]
      have hneg_lev : leviCivitaConnection I_M M (fun y ↦ -mgradient I_M mu y) x Z =
          -leviCivitaConnection I_M M (mgradient I_M mu) x Z :=
        congrArg (fun L ↦ L Z) ((leviCivitaConnection I_M M).isCovariantDerivativeOnUniv.neg
          (mdifferentiable_mgradient hmu x))
      change inner ℝ (leviCivitaConnection I_M M (fun y ↦ -mgradient I_M mu y) x Z) (V + X) = 0
      rw [hneg_lev, inner_neg_left, inner_add_right, hcommV, hcommX, hg31, hg30]
      ring
  have hcomp_T_theta : IsAutoparallel I_M (fun x ↦ gJ.distT x ⊔ gJ.distTheta x) := by
    rw [isAutoparallel_iff]
    intro U hU Sf hSf x hx hSf_d E hE
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hE
    obtain ⟨sT, hsT, sTh, hsTh, hs_eq⟩ := Submodule.mem_sup.mp (hSf x hx)
    have hperp : ∀ y ∈ gJ.distPerp x,
        inner ℝ (leviCivitaConnection I_M M Sf x (u + z)) y = 0 := fun y hy ↦ by
      obtain ⟨k_perp, hreg_p⟩ := hPerp_reg
      obtain ⟨k_T, hreg_T⟩ := hT_reg
      obtain ⟨O_p, hO_p, hxO_p, Yf, hYf_c, hYf_mem, hYf_x⟩ :=
        hreg_p.exists_contMDiffOn_apply_eq (x := x) ⟨y, hy⟩
      obtain ⟨O_T, hO_T, hxO_T, Tf, hTf_c, hTf_mem, hTf_x⟩ :=
        hreg_T.exists_contMDiffOn_apply_eq (x := x) ⟨sT, hsT⟩
      obtain ⟨O_th, hO_th, hxO_th, Thf, hThf_c, hThf_mem, hThf_x⟩ :=
        hreg_th.exists_contMDiffOn_apply_eq (x := x) ⟨sTh, hsTh⟩
      have hswap_SY := inner_leviCivita_eq_neg_inner_of_eventually_orth (hU.inter hO_p)
        (hSf_d.mono Set.inter_subset_left)
        ((hYf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
        (fun r hr ↦ by
          obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hSf r hr.1)
          rw [← hab, inner_add_left, gJ.orthogonal_T_perp r a (Yf r) ha (hYf_mem r hr.2),
            real_inner_comm (Yf r) b, gJ.orthogonal_perp_theta r (Yf r) b (hYf_mem r hr.2) hb,
            add_zero])
        ⟨hx, hxO_p⟩ (u + z)
      have hYf_at : MDiffAt (T% Yf) x :=
        (hYf_c.mdifferentiableOn one_ne_zero x hxO_p).mdifferentiableAt (hO_p.mem_nhds hxO_p)
      have hYf_ev : ∀ᶠ r in 𝓝 x, Yf r ∈ gJ.distPerp r :=
        Filter.eventually_of_mem (hO_p.mem_nhds hxO_p) hYf_mem
      have hTf_at : MDiffAt (T% Tf) x :=
        (hTf_c.mdifferentiableOn one_ne_zero x hxO_T).mdifferentiableAt (hO_T.mem_nhds hxO_T)
      have hTf_ev : ∀ᶠ r in 𝓝 x, Tf r ∈ gJ.distT r :=
        Filter.eventually_of_mem (hO_T.mem_nhds hxO_T) hTf_mem
      have hThf_at : MDiffAt (T% Thf) x :=
        (hThf_c.mdifferentiableOn one_ne_zero x hxO_th).mdifferentiableAt (hO_th.mem_nhds hxO_th)
      have hThf_ev : ∀ᶠ r in 𝓝 x, Thf r ∈ gJ.distTheta r :=
        Filter.eventually_of_mem (hO_th.mem_nhds hxO_th) hThf_mem
      have hu_T : inner ℝ sT (leviCivitaConnection I_M M Yf x u) = 0 := by
        have hsw := inner_leviCivita_eq_neg_inner_of_eventually_orth (hO_T.inter hO_p)
          ((hTf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_left)
          ((hYf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
          (fun r hr ↦ gJ.orthogonal_T_perp r (Tf r) (Yf r) (hTf_mem r hr.1) (hYf_mem r hr.2))
          ⟨hxO_T, hxO_p⟩ u
        have hswap' : inner ℝ sT (leviCivitaConnection I_M M Yf x u) =
            -inner ℝ (leviCivitaConnection I_M M Tf x u) y := by
          rw [hTf_x, hYf_x] at hsw; linarith
        have huy : inner ℝ y u = 0 :=
          (real_inner_comm u y).trans (gJ.orthogonal_T_perp x u y hu hy)
        rw [hswap', gJ.inner_leviCivita_T_T_perp hK hTf_at hTf_ev hy, hTf_x,
          shapeOperator_selfAdjoint I_M I_N hφ.contMDiff.contMDiffAt _ u
            (slantTanOp I_M I_N hφ J x sT),
          real_inner_comm _ u,
          hg16 x (slantTanOp I_M I_N hφ J x sT) y (gJ.slantTanOp_mem_distT hsT) hy,
          inner_smul_left, RCLike.conj_to_real, huy, mul_zero, neg_zero]
      have hu_Th : inner ℝ sTh (leviCivitaConnection I_M M Yf x u) = 0 := by
        rw [real_inner_comm (leviCivitaConnection I_M M Yf x u) sTh,
          gJ.inner_leviCivita_T_perp_theta hK (hprop.cos_ne_zero x) hYf_at hYf_ev hsTh,
          hYf_x, inner_sub_left,
          shapeOperator_selfAdjoint I_M I_N hφ.contMDiff.contMDiffAt _
            (slantTanOp I_M I_N hφ J x sTh) u,
          real_inner_comm (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
            (J (φ x) (mfderiv I_M I_N φ x y)) u) _,
          hg16 x u y hu hy, inner_smul_left, RCLike.conj_to_real,
          gJ.orthogonal_perp_theta x y (slantTanOp I_M I_N hφ J x sTh) hy
            (gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian hsTh),
          mul_zero, shapeOperator_selfAdjoint I_M I_N hφ.contMDiff.contMDiffAt _ y u,
          real_inner_comm (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x sTh)) u) _,
          (h17_perp_zero x hu hsTh hy).2, sub_self, mul_zero]
      have hz_T : inner ℝ sT (leviCivitaConnection I_M M Yf x z) = 0 := by
        rw [real_inner_comm (leviCivitaConnection I_M M Yf x z) sT,
          gJ.inner_leviCivita_theta_perp_T hK hYf_at hYf_ev hsT, hYf_x,
          hg16 x (slantTanOp I_M I_N hφ J x sT) y (gJ.slantTanOp_mem_distT hsT) hy,
          inner_smul_left, RCLike.conj_to_real, gJ.orthogonal_perp_theta x y z hy hz, mul_zero,
          neg_zero]
      have hz_Th : inner ℝ sTh (leviCivitaConnection I_M M Yf x z) = 0 := by
        rcases htheta_bot_or_diff with hbot | hθ_diff
        · have hsTh0 : sTh = 0 := (Submodule.mem_bot ℝ).mp (hbot x ▸ hsTh)
          rw [hsTh0, inner_zero_left]
        · have hsw := inner_leviCivita_eq_neg_inner_of_eventually_orth (hO_th.inter hO_p)
            ((hThf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_left)
            ((hYf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
            (fun r hr ↦ by
              rw [real_inner_comm]
              exact gJ.orthogonal_perp_theta r (Yf r) (Thf r) (hYf_mem r hr.2) (hThf_mem r hr.1))
            ⟨hxO_th, hxO_p⟩ z
          have hswap' : inner ℝ sTh (leviCivitaConnection I_M M Yf x z) =
              -inner ℝ (leviCivitaConnection I_M M Thf x z) y := by
            rw [hThf_x, hYf_x] at hsw; linarith
          rw [hswap', gJ.inner_leviCivita_theta_theta_perp hK (hprop.cos_ne_zero x)
              hThf_at hThf_ev (hθ_diff x) hy, hThf_x, inner_sub_left,
            hk2 x y z sTh hy hz hsTh, sub_self, mul_zero, neg_zero]
      have hswap_SY' : inner ℝ (leviCivitaConnection I_M M Sf x (u + z)) y =
          -inner ℝ (Sf x) (leviCivitaConnection I_M M Yf x (u + z)) := by
        rw [hYf_x] at hswap_SY; exact hswap_SY
      rw [hswap_SY', (leviCivitaConnection I_M M Yf x).map_add u z, ← hs_eq,
        inner_add_left, inner_add_right, inner_add_right, hu_T, hu_Th, hz_T, hz_Th]
      ring
    have hlev_top : leviCivitaConnection I_M M Sf x (u + z) ∈
        gJ.distT x ⊔ gJ.distPerp x ⊔ gJ.distTheta x := by
      rw [gJ.sup_eq_top]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at hlev_top
    obtain ⟨w', hw', z', hz', hwz'⟩ := hlev_top
    rw [Submodule.mem_sup] at hw'
    obtain ⟨u', hu', y', hy', rfl⟩ := hw'
    have hy'0 : inner ℝ y' y' = 0 := by
      have h := hperp y' hy'
      have hzy' : inner ℝ z' y' = 0 :=
        (real_inner_comm y' z').trans (gJ.orthogonal_perp_theta x y' z' hy' hz')
      rw [← hwz', inner_add_left, inner_add_left, gJ.orthogonal_T_perp x u' y' hu' hy', hzy'] at h
      linarith
    rw [← hwz', inner_self_eq_zero.mp hy'0, add_zero]
    exact Submodule.add_mem_sup hu' hz'
  have hcomp_T_perp : IsAutoparallel I_M (fun x ↦ gJ.distT x ⊔ gJ.distPerp x) := by
    rw [isAutoparallel_iff]
    intro U hU Sf hSf x hx hSf_d E hE
    obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hE
    obtain ⟨sT, hsT, sP, hsP, hs_eq⟩ := Submodule.mem_sup.mp (hSf x hx)
    have hperp : ∀ z ∈ gJ.distTheta x,
        inner ℝ (leviCivitaConnection I_M M Sf x (u + y)) z = 0 := fun z hz ↦ by
      obtain ⟨k_T, hreg_T⟩ := hT_reg
      obtain ⟨k_perp, hreg_p⟩ := hPerp_reg
      obtain ⟨O_th, hO_th, hxO_th, Zf, hZf_c, hZf_mem, hZf_x⟩ :=
        hreg_th.exists_contMDiffOn_apply_eq (x := x) ⟨z, hz⟩
      obtain ⟨O_T, hO_T, hxO_T, Tf, hTf_c, hTf_mem, hTf_x⟩ :=
        hreg_T.exists_contMDiffOn_apply_eq (x := x) ⟨sT, hsT⟩
      obtain ⟨O_p, hO_p, hxO_p, Pf, hPf_c, hPf_mem, hPf_x⟩ :=
        hreg_p.exists_contMDiffOn_apply_eq (x := x) ⟨sP, hsP⟩
      have hswap_SZ := inner_leviCivita_eq_neg_inner_of_eventually_orth (hU.inter hO_th)
        (hSf_d.mono Set.inter_subset_left)
        ((hZf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
        (fun r hr ↦ by
          obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hSf r hr.1)
          rw [← hab, inner_add_left, gJ.orthogonal_T_theta r a (Zf r) ha (hZf_mem r hr.2),
            gJ.orthogonal_perp_theta r b (Zf r) hb (hZf_mem r hr.2), add_zero])
        ⟨hx, hxO_th⟩ (u + y)
      have hTf_at : MDiffAt (T% Tf) x :=
        (hTf_c.mdifferentiableOn one_ne_zero x hxO_T).mdifferentiableAt (hO_T.mem_nhds hxO_T)
      have hTf_ev : ∀ᶠ r in 𝓝 x, Tf r ∈ gJ.distT r :=
        Filter.eventually_of_mem (hO_T.mem_nhds hxO_T) hTf_mem
      have hPf_at : MDiffAt (T% Pf) x :=
        (hPf_c.mdifferentiableOn one_ne_zero x hxO_p).mdifferentiableAt (hO_p.mem_nhds hxO_p)
      have hPf_ev : ∀ᶠ r in 𝓝 x, Pf r ∈ gJ.distPerp r :=
        Filter.eventually_of_mem (hO_p.mem_nhds hxO_p) hPf_mem
      have hu_T : inner ℝ sT (leviCivitaConnection I_M M Zf x u) = 0 := by
        have hsw := inner_leviCivita_eq_neg_inner_of_eventually_orth (hO_T.inter hO_th)
          ((hTf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_left)
          ((hZf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
          (fun r hr ↦ gJ.orthogonal_T_theta r (Tf r) (Zf r) (hTf_mem r hr.1) (hZf_mem r hr.2))
          ⟨hxO_T, hxO_th⟩ u
        have hswap' : inner ℝ sT (leviCivitaConnection I_M M Zf x u) =
            -inner ℝ (leviCivitaConnection I_M M Tf x u) z := by
          rw [hTf_x, hZf_x] at hsw; linarith
        rw [hswap', gJ.inner_leviCivita_T_T_theta hK (hprop.sin_ne_zero x) hTf_at hTf_ev hz,
          hTf_x, inner_sub_left]
        have h1 := congrArg (fun w ↦ inner ℝ w u) (hg17 x sT z hsT hz)
        simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at h1
        rw [real_inner_comm u z, gJ.orthogonal_T_theta x u z hu hz, mul_zero] at h1
        have hsub0 : inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
              (slantNormOp I_M I_N hφ J x z) (slantTanOp I_M I_N hφ J x sT)) u -
            inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
              (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x z)) sT) u = 0 := by
          linarith
        rw [hsub0, mul_zero, neg_zero]
      have hu_P : inner ℝ sP (leviCivitaConnection I_M M Zf x u) = 0 := by
        have hsw := inner_leviCivita_eq_neg_inner_of_eventually_orth (hO_p.inter hO_th)
          ((hPf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_left)
          ((hZf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
          (fun r hr ↦ gJ.orthogonal_perp_theta r (Pf r) (Zf r) (hPf_mem r hr.1) (hZf_mem r hr.2))
          ⟨hxO_p, hxO_th⟩ u
        have hswap' : inner ℝ sP (leviCivitaConnection I_M M Zf x u) =
            -inner ℝ (leviCivitaConnection I_M M Pf x u) z := by
          rw [hPf_x, hZf_x] at hsw; linarith
        rw [hswap', gJ.inner_leviCivita_T_perp_theta hK (hprop.cos_ne_zero x) hPf_at hPf_ev hz,
          hPf_x, inner_sub_left,
          shapeOperator_selfAdjoint I_M I_N hφ.contMDiff.contMDiffAt _
            (slantTanOp I_M I_N hφ J x z) u,
          real_inner_comm (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
            (J (φ x) (mfderiv I_M I_N φ x sP)) u) _,
          hg16 x u sP hu hsP, inner_smul_left, RCLike.conj_to_real,
          gJ.orthogonal_perp_theta x sP (slantTanOp I_M I_N hφ J x z) hsP
            (gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian hz),
          mul_zero, shapeOperator_selfAdjoint I_M I_N hφ.contMDiff.contMDiffAt _ sP u,
          real_inner_comm (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
            (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x z)) u) _,
          (h17_perp_zero x hu hz hsP).2, sub_self, mul_zero, neg_zero]
      have hy_T : inner ℝ sT (leviCivitaConnection I_M M Zf x y) = 0 := by
        have hsw := inner_leviCivita_eq_neg_inner_of_eventually_orth (hO_T.inter hO_th)
          ((hTf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_left)
          ((hZf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
          (fun r hr ↦ gJ.orthogonal_T_theta r (Tf r) (Zf r) (hTf_mem r hr.1) (hZf_mem r hr.2))
          ⟨hxO_T, hxO_th⟩ y
        have hswap' : inner ℝ sT (leviCivitaConnection I_M M Zf x y) =
            -inner ℝ (leviCivitaConnection I_M M Tf x y) z := by
          rw [hTf_x, hZf_x] at hsw; linarith
        rw [hswap', gJ.inner_leviCivita_perp_T_theta hK (hprop.sin_ne_zero x) hTf_at hTf_ev hz,
          hTf_x]
        have h0 := h17_perp_zero x hsT hz hy
        rw [h0.1, h0.2, sub_self, mul_zero, neg_zero]
      have hy_P : inner ℝ sP (leviCivitaConnection I_M M Zf x y) = 0 := by
        have hsw := inner_leviCivita_eq_neg_inner_of_eventually_orth (hO_p.inter hO_th)
          ((hPf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_left)
          ((hZf_c.mdifferentiableOn one_ne_zero).mono Set.inter_subset_right)
          (fun r hr ↦ gJ.orthogonal_perp_theta r (Pf r) (Zf r) (hPf_mem r hr.1) (hZf_mem r hr.2))
          ⟨hxO_p, hxO_th⟩ y
        have hswap' : inner ℝ sP (leviCivitaConnection I_M M Zf x y) =
            -inner ℝ (leviCivitaConnection I_M M Pf x y) z := by
          rw [hPf_x, hZf_x] at hsw; linarith
        have h1 : inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
              (J (φ x) (mfderiv I_M I_N φ x sP)) y) (slantTanOp I_M I_N hφ J x z) =
            inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
              (J (φ x) (mfderiv I_M I_N φ x sP)) (slantTanOp I_M I_N hφ J x z)) y :=
          (shapeOperator_selfAdjoint I_M I_N hφ.contMDiff.contMDiffAt _ y
            (slantTanOp I_M I_N hφ J x z)).trans (real_inner_comm _ y)
        have h2 : inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
              (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x z)) y) sP =
            inner ℝ (shapeOperator I_M I_N hφ.contMDiff.contMDiffAt
              (slantNormOp I_M I_N hφ J x (slantTanOp I_M I_N hφ J x z)) sP) y := by
          rw [shapeOperator_inner I_M I_N hφ.contMDiff.contMDiffAt,
            manifoldSecondFundamentalForm_symm hφ.contMDiff.contMDiffAt,
            ← shapeOperator_inner I_M I_N hφ.contMDiff.contMDiffAt]
        rw [hswap', gJ.inner_leviCivita_perp_perp_theta hK (hprop.cos_ne_zero x) hPf_at hPf_ev hz,
          hPf_x]; dsimp only
        rw [h1, h2, hk1 x y sP z hy hsP hz, sub_self, mul_zero, neg_zero]
      have hswap_SZ' : inner ℝ (leviCivitaConnection I_M M Sf x (u + y)) z =
          -inner ℝ (Sf x) (leviCivitaConnection I_M M Zf x (u + y)) := by
        rw [hZf_x] at hswap_SZ; exact hswap_SZ
      rw [hswap_SZ', (leviCivitaConnection I_M M Zf x).map_add u y, ← hs_eq,
        inner_add_left, inner_add_right, inner_add_right, hu_T, hu_P, hy_T, hy_P]
      ring
    have hlev_top : leviCivitaConnection I_M M Sf x (u + y) ∈
        gJ.distT x ⊔ gJ.distPerp x ⊔ gJ.distTheta x := by
      rw [gJ.sup_eq_top]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at hlev_top
    obtain ⟨w', hw', z', hz', hwz'⟩ := hlev_top
    have hz'0 : inner ℝ z' z' = 0 := by
      have h := hperp z' hz'
      rw [← hwz', inner_add_left] at h
      have hw'_orth : inner ℝ w' z' = 0 := by
        rw [Submodule.mem_sup] at hw'
        obtain ⟨u', hu', y', hy', rfl⟩ := hw'
        rw [inner_add_left, gJ.orthogonal_T_theta x u' z' hu' hz',
          gJ.orthogonal_perp_theta x y' z' hy' hz', add_zero]
      linarith
    rw [← hwz', inner_self_eq_zero.mp hz'0, add_zero]
    exact hw'
  exact ⟨hT_auto, hPerp_inv, hTheta_inv, hPerp_sph, hTheta_sph, hcomp_T_theta, hcomp_T_perp⟩

/-- **Theorem 5.2 (`⇐`)** (`lines 568–732`):
Any smooth-distribution proper generalized `J`-induced submanifold of order 1 with nontrivial `𝒟^θ`
satisfying Eqs. (5.1)–(5.2), `X(λ) = Z(λ) = 0`, `X(μ) = Z(μ) = 0`, Eq. (5.3), and
corrected Eq. (5.4) is locally isometric to a biwarped product `M_T ×_f M_⊥ ×_σ M_θ`. -/
theorem biwarped_characterization_converse
    {E_M' : Type u} [NormedAddCommGroup E_M'] [NormedSpace ℝ E_M'] [FiniteDimensional ℝ E_M']
    {H_M' : Type*} [TopologicalSpace H_M'] {I_M' : ModelWithCorners ℝ E_M' H_M'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H_M' M'] [IsManifold I_M' ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace I_M' x)]
    [IsContMDiffRiemannianBundle I_M' ∞ E_M' (fun x : M' ↦ TangentSpace I_M' x)]
    [I_M'.Boundaryless] [T2Space M']
    {φ : M' → N} {hφ : IsIsometricImmersion I_M' I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J)
    (hprop : gJ.IsProper)
    (hTheta_ne : ∃ x, gJ.distTheta x ≠ ⊥)
    (hT_reg : ∃ k_T, IsContMDiffDistribution I_M' ∞ k_T gJ.distT)
    (hPerp_reg : ∃ k_perp, IsContMDiffDistribution I_M' ∞ k_perp gJ.distPerp)
    (hTheta_reg : ∃ k_theta, IsContMDiffDistribution I_M' ∞ k_theta gJ.distTheta)
    {lam mu : M' → ℝ} (hlam : ContMDiff I_M' 𝓘(ℝ, ℝ) 2 lam) (hmu : ContMDiff I_M' 𝓘(ℝ, ℝ) 2 mu)
    (hg16 : ∀ (x : M') (V X : TangentSpace I_M' x),
      V ∈ gJ.distT x → X ∈ gJ.distPerp x →
      shapeOperator I_M' I_N hφ.contMDiff.contMDiffAt
          (J (φ x) (mfderiv I_M' I_N φ x X)) V =
        -(mvfderiv I_M' lam x (slantTanOp I_M' I_N hφ J x V)) • X)
    (hg17 : ∀ (x : M') (V Z : TangentSpace I_M' x),
      V ∈ gJ.distT x → Z ∈ gJ.distTheta x →
      shapeOperator I_M' I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_M' I_N hφ J x (slantTanOp I_M' I_N hφ J x Z)) V -
        shapeOperator I_M' I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_M' I_N hφ J x Z) (slantTanOp I_M' I_N hφ J x V) =
        -(Real.sin (gJ.slantAngle x) ^ 2 * mvfderiv I_M' mu x V) • Z)
    (hlam_vanish : ∀ (x : M') (X Z : TangentSpace I_M' x),
      X ∈ gJ.distPerp x → Z ∈ gJ.distTheta x →
      mvfderiv I_M' lam x X = 0 ∧ mvfderiv I_M' lam x Z = 0)
    (hmu_vanish : ∀ (x : M') (X Z : TangentSpace I_M' x),
      X ∈ gJ.distPerp x → Z ∈ gJ.distTheta x →
      mvfderiv I_M' mu x X = 0 ∧ mvfderiv I_M' mu x Z = 0)
    (hk1 : ∀ (x : M') (X Y Z : TangentSpace I_M' x),
      X ∈ gJ.distPerp x → Y ∈ gJ.distPerp x → Z ∈ gJ.distTheta x →
      inner ℝ (shapeOperator I_M' I_N hφ.contMDiff.contMDiffAt
          (J (φ x) (mfderiv I_M' I_N φ x Y)) (slantTanOp I_M' I_N hφ J x Z)) X =
        inner ℝ (shapeOperator I_M' I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_M' I_N hφ J x (slantTanOp I_M' I_N hφ J x Z)) Y) X)
    (hk2 : ∀ (x : M') (Y Z W : TangentSpace I_M' x),
      Y ∈ gJ.distPerp x → Z ∈ gJ.distTheta x → W ∈ gJ.distTheta x →
      inner ℝ (shapeOperator I_M' I_N hφ.contMDiff.contMDiffAt
          (J (φ x) (mfderiv I_M' I_N φ x Y)) (slantTanOp I_M' I_N hφ J x W)) Z =
        inner ℝ (shapeOperator I_M' I_N hφ.contMDiff.contMDiffAt
          (slantNormOp I_M' I_N hφ J x (slantTanOp I_M' I_N hφ J x W)) Y) Z) :
    ∀ p₀ : M', ∃ (U : TopologicalSpace.Opens M') (_ : p₀ ∈ U)
      (E₀ E₁ E₂ : Type u)
      (_ : NormedAddCommGroup E₀) (_ : NormedSpace ℝ E₀) (_ : FiniteDimensional ℝ E₀)
      (_ : NormedAddCommGroup E₁) (_ : NormedSpace ℝ E₁) (_ : FiniteDimensional ℝ E₁)
      (_ : NormedAddCommGroup E₂) (_ : NormedSpace ℝ E₂) (_ : FiniteDimensional ℝ E₂)
      (H₀ H₁' H₂' : Type u)
      (_ : TopologicalSpace H₀) (_ : TopologicalSpace H₁') (_ : TopologicalSpace H₂')
      (I₀ : ModelWithCorners ℝ E₀ H₀) (I₁ : ModelWithCorners ℝ E₁ H₁')
      (I₂ : ModelWithCorners ℝ E₂ H₂')
      (M₀ : Type u) (_ : TopologicalSpace M₀) (_ : ChartedSpace H₀ M₀) (_ : IsManifold I₀ ∞ M₀)
      (M₁ : Type u) (_ : TopologicalSpace M₁) (_ : ChartedSpace H₁' M₁) (_ : IsManifold I₁ ∞ M₁)
      (M₂ : Type u) (_ : TopologicalSpace M₂) (_ : ChartedSpace H₂' M₂) (_ : IsManifold I₂ ∞ M₂)
      (_ : RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀))
      (_ : RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁))
      (_ : RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂))
      (_ : RiemannianBundle (fun q : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) q))
      (f₁ f₂ : M₀ → ℝ),
      (∀ x₀, 0 < f₁ x₀) ∧ (∀ x₀, 0 < f₂ x₀) ∧
      IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂ ∧
      ∃ (ψ : M₀ × (M₁ × M₂) → U),
        Function.Bijective ψ ∧
        IsIsometricImmersion (I₀.prod (I₁.prod I₂)) I_M' 2 (fun q ↦ (ψ q : M')) ∧
        (∀ q, Submodule.map (mfderiv (I₀.prod (I₁.prod I₂)) I_M' (fun r ↦ (ψ r : M')) q).toLinearMap
          (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) q) = gJ.distT (ψ q : M')) ∧
        (∀ q, Submodule.map (mfderiv (I₀.prod (I₁.prod I₂)) I_M' (fun r ↦ (ψ r : M')) q).toLinearMap
          (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) q) = gJ.distPerp (ψ q : M')) ∧
        (∀ q, Submodule.map (mfderiv (I₀.prod (I₁.prod I₂)) I_M' (fun r ↦ (ψ r : M')) q).toLinearMap
          (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) q) = gJ.distTheta (ψ q : M')) := by
  obtain ⟨k_T, hk_T⟩ := hT_reg
  obtain ⟨k_perp, hk_perp⟩ := hPerp_reg
  obtain ⟨k_theta, hk_theta⟩ := hTheta_reg
  have hT_ne := dist_ne_bot_of_exists_ne_bot hk_T hprop.1
  have hPerp_ne := dist_ne_bot_of_exists_ne_bot hk_perp hprop.2.1
  have hTheta_ne' := dist_ne_bot_of_exists_ne_bot hk_theta hTheta_ne
  obtain ⟨_, _, _, hPerp_sph, hTheta_sph, hcomp_T_theta, hcomp_T_perp⟩ :=
    biwarped_characterization_distribution_converse hK gJ hprop
      ⟨k_T, hk_T.of_le (by simp)⟩ ⟨k_perp, hk_perp.of_le (by simp)⟩
      ⟨k_theta, hk_theta.of_le (by simp)⟩
      hlam hmu hg16 hg17 hlam_vanish hmu_vanish hk1 hk2
  exact dillenNolker_local_biwarped_splitting gJ.distT gJ.distPerp gJ.distTheta
    (fun x ↦ -mgradient I_M' lam x) (fun x ↦ -mgradient I_M' mu x)
    hT_ne hPerp_ne hTheta_ne'
    gJ.orthogonal_T_perp gJ.orthogonal_T_theta gJ.orthogonal_perp_theta gJ.sup_eq_top
    ⟨k_T, hk_T⟩ ⟨k_perp, hk_perp⟩ ⟨k_theta, hk_theta⟩
    hPerp_sph hTheta_sph hcomp_T_theta hcomp_T_perp

end Theorem52Converse

end Papers.arxiv_1611_08469

end
