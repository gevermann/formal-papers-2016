module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Mete Taştan, "Biwarped product
   submanifolds of a K\"{a}hler manifold", arXiv:1611.08469, https://arxiv.org/abs/1611.08469.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1611_08469.SecondFundamentalFormLemmas
public import Papers.arxiv_1611_08469.Example44
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.WarpedProd

/-!
# Chen-Type Inequality for Biwarped Product Generalized `J`-Induced Submanifolds

Section 6 (Remark 6.1 and Theorem 6.2 inequality Eq. (6.1)) of Taştan (`arXiv:1611.08469v1`):
- adapted orthonormal frames `{Je_i}`, `{sec θ T ē_r}`, `{csc θ F ē_r}`
  (Remark 6.1);
- canonical squared Hilbert–Schmidt norm `‖h_p‖²` (`secondFundamentalFormNormSq`);
- the exact orthonormal-frame expansion `secondFundamentalFormNormSq_biwarped_expansion` and the
  optimal inequality Eq. (6.1) bounding `‖h‖²` from below by
  `2 (n ‖∇(ln f)‖² + m (csc² θ + cot² θ) ‖∇(ln σ)‖²)` (Theorem 6.2); and
- joint non-vacuity instantiation on Example 4.4 (`example44_chen_biwarped_inequality`).

## Main declarations

- `Papers.arxiv_1611_08469.remark61_orthonormalBasis_distT`,
  `Papers.arxiv_1611_08469.remark61_orthonormalBasis_distTheta`,
  `Papers.arxiv_1611_08469.remark61_orthonormalBasis_F_distTheta`:
  Remark 6.1.
- `Papers.arxiv_1611_08469.secondFundamentalFormNormSq`:
  Canonical squared Hilbert–Schmidt norm `‖h_p‖²` of the second fundamental form.
- `Papers.arxiv_1611_08469.secondFundamentalFormNormSq_biwarped_expansion`,
  `Papers.arxiv_1611_08469.chen_biwarped_inequality`:
  Theorem 6.2 expansion and inequality (Eq. (6.1)).
- `Papers.arxiv_1611_08469.IsBiwarpedProduct.isContMDiffRiemannianBundle`,
  `Papers.arxiv_1611_08469.example44_chen_biwarped_inequality`:
  smoothness of biwarped metrics and joint non-vacuity instantiation of Theorem 6.2 on Example 4.4.

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 6):

- Remark 6.1: `remark61_orthonormalBasis_distT`,
  `remark61_orthonormalBasis_distTheta`, `remark61_orthonormalBasis_F_distTheta`.
- Theorem 6.2 (Eqs. (6.1)–(6.4)):
  `secondFundamentalFormNormSq_biwarped_expansion`, `chen_biwarped_inequality`.

## Formalization notes

None in Remark 6.1 or the inequality Eq. (6.1) of Theorem 6.2. (For the equality
characterization **a)–d)** when `𝒟̄^T ≠ {0}`, see `InequalityEquality` and `README.md`,
`## Formalization Notes`.)
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
open scoped BigOperators Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

private lemma orthonormalBasis_mk_span_of_repr
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {v : ι → E}
    (hspan : ∀ x : E, ∃ c : ι → ℝ, x = ∑ i, c i • v i) :
    ⊤ ≤ Submodule.span ℝ (Set.range v) := by
  intro x _
  obtain ⟨c, rfl⟩ := hspan x
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma submodule_coe_repr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Submodule ℝ E} {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ S)
    (x : E) (hx : x ∈ S) :
    x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : E) := by
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
    congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm

section AdaptedFramesAndNorm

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

omit [IsManifold I_M ∞ M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
/-- **Remark 6.1(i)** (Section 6):
If `{e_1, ..., e_k}` is an orthonormal family in `𝒟^T_p`, then `{T e_1, ..., T e_k}` (where
`dφ_p(T e_i) = J dφ_p(e_i)`) is also an orthonormal family in `𝒟^T_p`. -/
theorem remark61_orthonormal_distT
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J)
    {p : M} {ι : Type*} {e : ι → gJ.distT p} (he : Orthonormal ℝ e) :
    Orthonormal ℝ (fun i ↦
      (⟨slantTanOp I_M I_N hφ J p (e i : TangentSpace I_M p),
        gJ.slantTanOp_mem_distT (e i).2⟩ : gJ.distT p)) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · change ‖slantTanOp I_M I_N hφ J p (e i : TangentSpace I_M p)‖ = 1
    rw [← hφ.norm_mfderiv p, gJ.mfderiv_slantTanOp_of_mem_distT (e i).2,
      hK.isRiemannianHermitian.norm_apply, hφ.norm_mfderiv p]
    exact he.1 i
  · change inner ℝ (slantTanOp I_M I_N hφ J p (e i : TangentSpace I_M p))
      (slantTanOp I_M I_N hφ J p (e j : TangentSpace I_M p)) = 0
    rw [← hφ.inner_mfderiv p, gJ.mfderiv_slantTanOp_of_mem_distT (e i).2,
      gJ.mfderiv_slantTanOp_of_mem_distT (e j).2, hK.isRiemannianHermitian.inner_apply,
      hφ.inner_mfderiv p]
    exact he.2 hij

/-- **Remark 6.1(i)** (basis version):
If `e` is an orthonormal basis of `𝒟^T_p`, then `{T e_i}` is also an orthonormal basis of
`𝒟^T_p`. -/
def remark61_orthonormalBasis_distT
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J)
    {p : M} {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (gJ.distT p)) :
    OrthonormalBasis ι ℝ (gJ.distT p) :=
  let v : ι → gJ.distT p := fun i ↦
    ⟨slantTanOp I_M I_N hφ J p (e i : TangentSpace I_M p), gJ.slantTanOp_mem_distT (e i).2⟩
  let hv := remark61_orthonormal_distT I_M I_N hK gJ e.orthonormal
  OrthonormalBasis.mk (v := v) hv
    (orthonormalBasis_mk_span_of_repr fun ⟨u, hu⟩ ↦ by
      let Tu : gJ.distT p := ⟨slantTanOp I_M I_N hφ J p u, gJ.slantTanOp_mem_distT hu⟩
      refine ⟨fun i ↦ -(e.repr Tu i), ?_⟩
      ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, v]
      have h1 := congrArg (slantTanOp I_M I_N hφ J p) (submodule_coe_repr e Tu Tu.2)
      rw [gJ.slantTanOp_slantTanOp_of_mem_distT hu, map_sum] at h1
      have h2 := congrArg Neg.neg h1
      rw [neg_neg, ← Finset.sum_neg_distrib] at h2
      rw [h2]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, neg_smul])

omit [IsManifold I_M ∞ M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
@[simp]
theorem remark61_orthonormalBasis_distT_apply
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J)
    {p : M} {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (gJ.distT p)) (i : ι) :
    (remark61_orthonormalBasis_distT I_M I_N hK gJ e i : TangentSpace I_M p) =
      slantTanOp I_M I_N hφ J p (e i : TangentSpace I_M p) :=
  congrArg Subtype.val
    (congrFun (OrthonormalBasis.coe_mk (remark61_orthonormal_distT I_M I_N hK gJ e.orthonormal)
      _) i)

omit [IsManifold I_M ∞ M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
/-- **Remark 6.1(ii)** (Section 6):
If `{\bar{e}_1, ..., \bar{e}_m}` is an orthonormal family in `𝒟^θ_p` and `cos θ(p) ≠ 0`, then
`{sec θ(p) T \bar{e}_1, ..., sec θ(p) T \bar{e}_m}` is also an orthonormal family in `𝒟^θ_p`. -/
theorem remark61_orthonormal_distTheta
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J)
    {p : M} (hcos : Real.cos (gJ.slantAngle p) ≠ 0)
    {ι : Type*} {e : ι → gJ.distTheta p} (he : Orthonormal ℝ e) :
    Orthonormal ℝ (fun r ↦
      (⟨(Real.cos (gJ.slantAngle p))⁻¹ • slantTanOp I_M I_N hφ J p (e r : TangentSpace I_M p),
        Submodule.smul_mem _ _
          (gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian (e r).2)⟩ : gJ.distTheta p)) := by
  refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
  · change ‖(Real.cos (gJ.slantAngle p))⁻¹ •
      slantTanOp I_M I_N hφ J p (e r : TangentSpace I_M p)‖ = 1
    have hsq : ‖(Real.cos (gJ.slantAngle p))⁻¹ •
        slantTanOp I_M I_N hφ J p (e r : TangentSpace I_M p)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
        inner_slantTanOp_slantTanOp I_M I_N hφ hK.isRiemannianHermitian
          gJ.distTheta_pointwiseSlant (e r).2,
        real_inner_self_eq_norm_sq, show ‖(e r : TangentSpace I_M p)‖ = 1 from he.1 r]
      field_simp [hcos]
    nlinarith [norm_nonneg ((Real.cos (gJ.slantAngle p))⁻¹ •
      slantTanOp I_M I_N hφ J p (e r : TangentSpace I_M p))]
  · change inner ℝ
      ((Real.cos (gJ.slantAngle p))⁻¹ • slantTanOp I_M I_N hφ J p (e r : TangentSpace I_M p))
      ((Real.cos (gJ.slantAngle p))⁻¹ • slantTanOp I_M I_N hφ J p (e s : TangentSpace I_M p)) = 0
    rw [real_inner_smul_left, real_inner_smul_right,
      inner_slantTanOp_slantTanOp I_M I_N hφ hK.isRiemannianHermitian
        gJ.distTheta_pointwiseSlant (e s).2,
      show inner ℝ (e r : TangentSpace I_M p) (e s : TangentSpace I_M p) = 0 from he.2 hrs,
      mul_zero, mul_zero, mul_zero]

/-- **Remark 6.1(ii)** (basis version):
If `e` is an orthonormal basis of `𝒟^θ_p` and `cos θ(p) ≠ 0`, then `{sec θ(p) T e_r}` is also an
orthonormal basis of `𝒟^θ_p`. -/
def remark61_orthonormalBasis_distTheta
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J)
    {p : M} (hcos : Real.cos (gJ.slantAngle p) ≠ 0)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (gJ.distTheta p)) :
    OrthonormalBasis ι ℝ (gJ.distTheta p) :=
  let v : ι → gJ.distTheta p := fun r ↦
    ⟨(Real.cos (gJ.slantAngle p))⁻¹ • slantTanOp I_M I_N hφ J p (e r : TangentSpace I_M p),
      Submodule.smul_mem _ _ (gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian (e r).2)⟩
  let hv := remark61_orthonormal_distTheta I_M I_N hK gJ hcos e.orthonormal
  OrthonormalBasis.mk (v := v) hv
    (orthonormalBasis_mk_span_of_repr fun ⟨z, hz⟩ ↦ by
      let Tz : gJ.distTheta p :=
        ⟨slantTanOp I_M I_N hφ J p z, gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian hz⟩
      refine ⟨fun r ↦ -(Real.cos (gJ.slantAngle p))⁻¹ * e.repr Tz r, ?_⟩
      ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, v]
      have hps := (isPointwiseSlantDist_iff I_M I_N hφ J gJ.distTheta gJ.slantAngle).mp
        gJ.distTheta_pointwiseSlant p z hz
      have h1 := congrArg (slantTanOp I_M I_N hφ J p) (submodule_coe_repr e Tz Tz.2)
      change slantTanOp I_M I_N hφ J p (slantTanOp I_M I_N hφ J p z) = _ at h1
      rw [hps, map_sum] at h1
      have h2 := congrArg (fun w : TangentSpace I_M p ↦
        -(Real.cos (gJ.slantAngle p) ^ 2)⁻¹ • w) h1
      have hc2 : -(Real.cos (gJ.slantAngle p) ^ 2)⁻¹ * -(Real.cos (gJ.slantAngle p) ^ 2) = 1 := by
        field_simp [hcos]
      rw [smul_smul, hc2, one_smul, Finset.smul_sum] at h2
      rw [h2]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [map_smul, smul_smul, smul_smul]; congr 1; field_simp [hcos])

omit [IsManifold I_M ∞ M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
/-- **Remark 6.1(iii)** (Section 6):
If `{\bar{e}_1, ..., \bar{e}_m}` is an orthonormal family in `𝒟^θ_p` and `sin θ(p) ≠ 0`, then
`{csc θ(p) F \bar{e}_1, ..., csc θ(p) F \bar{e}_m}` is an orthonormal family in `F(𝒟^θ_p)`. -/
theorem remark61_orthonormal_F_distTheta
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J)
    {p : M} (hsin : Real.sin (gJ.slantAngle p) ≠ 0)
    {ι : Type*} {e : ι → gJ.distTheta p} (he : Orthonormal ℝ e) :
    Orthonormal ℝ (fun r ↦
      (⟨(Real.sin (gJ.slantAngle p))⁻¹ • slantNormOp I_M I_N hφ J p (e r : TangentSpace I_M p),
        Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (e r).2)⟩ :
          Submodule.map (slantNormOp I_M I_N hφ J p) (gJ.distTheta p))) := by
  refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
  · change ‖(Real.sin (gJ.slantAngle p))⁻¹ •
      slantNormOp I_M I_N hφ J p (e r : TangentSpace I_M p)‖ = 1
    have hsq : ‖(Real.sin (gJ.slantAngle p))⁻¹ •
        slantNormOp I_M I_N hφ J p (e r : TangentSpace I_M p)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
        inner_slantNormOp_slantNormOp I_M I_N hφ hK.isRiemannianHermitian
          gJ.distTheta_pointwiseSlant (e r).2,
        real_inner_self_eq_norm_sq, show ‖(e r : TangentSpace I_M p)‖ = 1 from he.1 r]
      field_simp [hsin]
    nlinarith [norm_nonneg ((Real.sin (gJ.slantAngle p))⁻¹ •
      slantNormOp I_M I_N hφ J p (e r : TangentSpace I_M p))]
  · change inner ℝ
      ((Real.sin (gJ.slantAngle p))⁻¹ • slantNormOp I_M I_N hφ J p (e r : TangentSpace I_M p))
      ((Real.sin (gJ.slantAngle p))⁻¹ • slantNormOp I_M I_N hφ J p (e s : TangentSpace I_M p)) = 0
    rw [real_inner_smul_left, real_inner_smul_right,
      inner_slantNormOp_slantNormOp I_M I_N hφ hK.isRiemannianHermitian
        gJ.distTheta_pointwiseSlant (e s).2,
      show inner ℝ (e r : TangentSpace I_M p) (e s : TangentSpace I_M p) = 0 from he.2 hrs,
      mul_zero, mul_zero, mul_zero]

/-- **Remark 6.1(iii)** (basis version):
If `e` is an orthonormal basis of `𝒟^θ_p` and `sin θ(p) ≠ 0`, then `{csc θ(p) F e_r}` is an
orthonormal basis of `F(𝒟^θ_p)`. -/
def remark61_orthonormalBasis_F_distTheta
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J)
    {p : M} (hsin : Real.sin (gJ.slantAngle p) ≠ 0)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (gJ.distTheta p)) :
    OrthonormalBasis ι ℝ (Submodule.map (slantNormOp I_M I_N hφ J p) (gJ.distTheta p)) :=
  let v : ι → Submodule.map (slantNormOp I_M I_N hφ J p) (gJ.distTheta p) :=
    fun r ↦ ⟨(Real.sin (gJ.slantAngle p))⁻¹ •
      slantNormOp I_M I_N hφ J p (e r : TangentSpace I_M p),
      Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (e r).2)⟩
  let hv := remark61_orthonormal_F_distTheta I_M I_N hK gJ hsin e.orthonormal
  OrthonormalBasis.mk (v := v) hv
    (orthonormalBasis_mk_span_of_repr fun ⟨_, ⟨z, hz, rfl⟩⟩ ↦ by
      refine ⟨fun r ↦ e.repr ⟨z, hz⟩ r * Real.sin (gJ.slantAngle p), ?_⟩
      ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, v]
      nth_rw 1 [submodule_coe_repr e z hz]
      rw [map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hsin, mul_one])

omit [IsManifold I_M ∞ M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
@[simp]
theorem remark61_orthonormalBasis_F_distTheta_apply
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J)
    {p : M} (hsin : Real.sin (gJ.slantAngle p) ≠ 0)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (gJ.distTheta p)) (r : ι) :
    (remark61_orthonormalBasis_F_distTheta I_M I_N hK gJ hsin e r : TangentSpace I_N (φ p)) =
      (Real.sin (gJ.slantAngle p))⁻¹ •
        slantNormOp I_M I_N hφ J p (e r : TangentSpace I_M p) :=
  congrArg Subtype.val
    (congrFun (OrthonormalBasis.coe_mk
      (remark61_orthonormal_F_distTheta I_M I_N hK gJ hsin e.orthonormal) _) r)

omit [IsManifold I_M ∞ M] in
private lemma orthonormalBasis_J_distPerp_proof
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J) {p : M}
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (gJ.distPerp p)) :
    let L := (J.toEndomorphism (φ p)).toLinearMap.comp (mfderiv I_M I_N φ p).toLinearMap
    Orthonormal ℝ (fun a ↦ (⟨L (e a : TangentSpace I_M p),
      Submodule.mem_map_of_mem (e a).2⟩ : Submodule.map L (gJ.distPerp p))) :=
  ⟨fun a ↦ by
    change ‖J (φ p) (mfderiv I_M I_N φ p (e a : TangentSpace I_M p))‖ = 1
    rw [hK.isRiemannianHermitian.norm_apply, hφ.norm_mfderiv]
    exact e.orthonormal.1 a,
  fun a b hab ↦ by
    change inner ℝ (J (φ p) (mfderiv I_M I_N φ p (e a : TangentSpace I_M p)))
      (J (φ p) (mfderiv I_M I_N φ p (e b : TangentSpace I_M p))) = 0
    rw [hK.isRiemannianHermitian.inner_apply, hφ.inner_mfderiv]
    exact e.orthonormal.2 hab⟩

/-- Orthonormal basis of `J dφ_p(𝒟^⊥_p)` induced by an orthonormal basis of `𝒟^⊥_p`. -/
def orthonormalBasis_J_distPerp
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J) {p : M}
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (gJ.distPerp p)) :
    OrthonormalBasis ι ℝ
      (Submodule.map ((J.toEndomorphism (φ p)).toLinearMap.comp (mfderiv I_M I_N φ p).toLinearMap)
        (gJ.distPerp p)) :=
  let L := (J.toEndomorphism (φ p)).toLinearMap.comp (mfderiv I_M I_N φ p).toLinearMap
  let v : ι → Submodule.map L (gJ.distPerp p) :=
    fun a ↦ ⟨L (e a : TangentSpace I_M p), Submodule.mem_map_of_mem (e a).2⟩
  let hv := orthonormalBasis_J_distPerp_proof I_M I_N hK gJ e
  OrthonormalBasis.mk (v := v) hv
    (orthonormalBasis_mk_span_of_repr fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ by
      refine ⟨fun a ↦ e.repr ⟨x, hx⟩ a, ?_⟩
      ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, v]
      nth_rw 1 [submodule_coe_repr e x hx]
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ map_smul L _ _)

omit [IsManifold I_M ∞ M] in
@[simp]
theorem orthonormalBasis_J_distPerp_apply
    {φ : M → N} {hφ : IsIsometricImmersion I_M I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : GeneralizedJInducedOrderOne hφ J) {p : M}
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (gJ.distPerp p)) (a : ι) :
    (orthonormalBasis_J_distPerp I_M I_N hK gJ e a : TangentSpace I_N (φ p)) =
      J (φ p) (mfderiv I_M I_N φ p (e a : TangentSpace I_M p)) :=
  congrArg Subtype.val
    (congrFun (OrthonormalBasis.coe_mk (orthonormalBasis_J_distPerp_proof I_M I_N hK gJ e) _) a)

private lemma orthonormalBasis_sup_of_orthogonal_proof
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S₁ S₂ : Submodule ℝ E) (horth : ∀ u ∈ S₁, ∀ v ∈ S₂, inner ℝ u v = 0)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e₁ : OrthonormalBasis ι₁ ℝ S₁) (e₂ : OrthonormalBasis ι₂ ℝ S₂) :
    Orthonormal ℝ (Sum.elim (fun i ↦ (⟨(e₁ i : E), Submodule.mem_sup_left (e₁ i).2⟩ :
        (S₁ ⊔ S₂ : Submodule ℝ E)))
      (fun j ↦ ⟨(e₂ j : E), Submodule.mem_sup_right (e₂ j).2⟩)) :=
  ⟨fun x ↦ by
    rcases x with i | j
    · change ‖(e₁ i : E)‖ = 1; rw [Submodule.norm_coe]; exact e₁.orthonormal.1 i
    · change ‖(e₂ j : E)‖ = 1; rw [Submodule.norm_coe]; exact e₂.orthonormal.1 j,
  fun x y hxy ↦ by
    rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
    · exact e₁.orthonormal.2 (fun h ↦ hxy (congrArg Sum.inl h))
    · exact horth _ (e₁ i₁).2 _ (e₂ j₂).2
    · rw [real_inner_comm]; exact horth _ (e₁ i₂).2 _ (e₂ j₁).2
    · exact e₂.orthonormal.2 (fun h ↦ hxy (congrArg Sum.inr h))⟩

/-- Direct sum of orthonormal bases of two mutually orthogonal submodules `S₁, S₂` as an
orthonormal basis of `S₁ ⊔ S₂`. -/
def orthonormalBasis_sup_of_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S₁ S₂ : Submodule ℝ E) (horth : ∀ u ∈ S₁, ∀ v ∈ S₂, inner ℝ u v = 0)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e₁ : OrthonormalBasis ι₁ ℝ S₁) (e₂ : OrthonormalBasis ι₂ ℝ S₂) :
    OrthonormalBasis (ι₁ ⊕ ι₂) ℝ (S₁ ⊔ S₂ : Submodule ℝ E) :=
  let v : ι₁ ⊕ ι₂ → (S₁ ⊔ S₂ : Submodule ℝ E) :=
    Sum.elim (fun i ↦ ⟨(e₁ i : E), Submodule.mem_sup_left (e₁ i).2⟩)
      (fun j ↦ ⟨(e₂ j : E), Submodule.mem_sup_right (e₂ j).2⟩)
  let hv := orthonormalBasis_sup_of_orthogonal_proof S₁ S₂ horth e₁ e₂
  OrthonormalBasis.mk (v := v) hv
    (orthonormalBasis_mk_span_of_repr fun ⟨z, hz⟩ ↦ by
      rw [Submodule.mem_sup] at hz
      obtain ⟨u, hu, w, hw, rfl⟩ := hz
      refine ⟨Sum.elim (e₁.repr ⟨u, hu⟩) (e₂.repr ⟨w, hw⟩), ?_⟩
      ext
      simp only [Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr]
      rw [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum]
      simp only [Submodule.coe_smul_of_tower]
      rw [← submodule_coe_repr e₁ u hu, ← submodule_coe_repr e₂ w hw])

@[simp]
theorem orthonormalBasis_sup_of_orthogonal_inl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S₁ S₂ : Submodule ℝ E) (horth : ∀ u ∈ S₁, ∀ v ∈ S₂, inner ℝ u v = 0)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e₁ : OrthonormalBasis ι₁ ℝ S₁) (e₂ : OrthonormalBasis ι₂ ℝ S₂) (i : ι₁) :
    (orthonormalBasis_sup_of_orthogonal S₁ S₂ horth e₁ e₂ (.inl i) : E) = (e₁ i : E) :=
  congrArg Subtype.val (congrFun (OrthonormalBasis.coe_mk
    (orthonormalBasis_sup_of_orthogonal_proof S₁ S₂ horth e₁ e₂) _) (.inl i))

@[simp]
theorem orthonormalBasis_sup_of_orthogonal_inr
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S₁ S₂ : Submodule ℝ E) (horth : ∀ u ∈ S₁, ∀ v ∈ S₂, inner ℝ u v = 0)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e₁ : OrthonormalBasis ι₁ ℝ S₁) (e₂ : OrthonormalBasis ι₂ ℝ S₂) (j : ι₂) :
    (orthonormalBasis_sup_of_orthogonal S₁ S₂ horth e₁ e₂ (.inr j) : E) = (e₂ j : E) :=
  congrArg Subtype.val (congrFun (OrthonormalBasis.coe_mk
    (orthonormalBasis_sup_of_orthogonal_proof S₁ S₂ horth e₁ e₂) _) (.inr j))

omit [IsManifold I_M ∞ M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  [IsManifold I_N ∞ N]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)] in
/-- Canonical squared Hilbert–Schmidt norm `‖h_p‖²` of the second fundamental form at `p`. -/
def secondFundamentalFormNormSq (φ : M → N) (p : M) : ℝ :=
  let _ : FiniteDimensional ℝ (TangentSpace I_M p) :=
    (tangentSpaceCastModel I_M p).toLinearEquiv.finiteDimensional
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M p)
  ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ p (b i) (b j)‖ ^ 2

private lemma sum_linear_norm_sq_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ E) (b₂ : OrthonormalBasis ι₂ ℝ E) (L : E →ₗ[ℝ] F) :
    ∑ i, ‖L (b₁ i)‖ ^ 2 = ∑ j, ‖L (b₂ j)‖ ^ 2 := by
  have h1 : ∀ i, ‖L (b₁ i)‖ ^ 2 =
      ∑ j, inner ℝ (b₂ j) (b₁ i) * inner ℝ (L (b₂ j)) (L (b₁ i)) := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [← b₂.sum_repr (b₁ i)]
    simp only [OrthonormalBasis.repr_apply_apply, map_sum, map_smul, sum_inner,
      real_inner_smul_left]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : ∑ i, inner ℝ (b₂ j) (b₁ i) * inner ℝ (L (b₂ j)) (L (b₁ i)) =
      inner ℝ (L (b₂ j)) (L (∑ i, inner ℝ (b₁ i) (b₂ j) • b₁ i)) := by
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right,
      real_inner_comm (b₂ j)]
  have hsum : ∑ i, inner ℝ (b₁ i) (b₂ j) • b₁ i = b₂ j := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b₁.sum_repr (b₂ j)
  rw [h2, hsum, real_inner_self_eq_norm_sq]

/-- Basis independence of `secondFundamentalFormNormSq`: `‖h_p‖² = ∑_{A, B} ‖h_p(e_A, e_B)‖²` for
any orthonormal basis `{e_A}` of `T_p M`. -/
theorem secondFundamentalFormNormSq_eq_sum_orthonormalBasis
    [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {p : M} (hφ : ContMDiffAt I_M I_N 2 φ p)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I_M p)) :
    secondFundamentalFormNormSq I_M I_N φ p =
      ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ p (b i) (b j)‖ ^ 2 := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M p) :=
    (tangentSpaceCastModel I_M p).toLinearEquiv.finiteDimensional
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I_M p)
  let B := manifoldSecondFundamentalFormBilin I_M I_N hφ
  have hrow : ∀ u : TangentSpace I_M p,
      ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ p u (b₀ j)‖ ^ 2 =
        ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ p u (b j)‖ ^ 2 := fun u ↦ by
    simpa only [B, manifoldSecondFundamentalFormBilin_apply] using sum_linear_norm_sq_eq b₀ b (B u)
  have hcol : ∀ j : ι,
      ∑ i, ‖manifoldSecondFundamentalForm I_M I_N φ p (b₀ i) (b j)‖ ^ 2 =
        ∑ i, ‖manifoldSecondFundamentalForm I_M I_N φ p (b i) (b j)‖ ^ 2 := fun j ↦ by
    have hsym : ∀ u, manifoldSecondFundamentalForm I_M I_N φ p u (b j) = B (b j) u :=
      fun u ↦ (manifoldSecondFundamentalForm_symm hφ u (b j)).trans
        (manifoldSecondFundamentalFormBilin_apply hφ (b j) u).symm
    simp_rw [hsym]
    exact sum_linear_norm_sq_eq b₀ b (B (b j))
  change ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ p (b₀ i) (b₀ j)‖ ^ 2 = _
  simp_rw [hrow]; rw [Finset.sum_comm]; simp_rw [hcol]; rw [Finset.sum_comm]

/-- Decomposition Eq. (6.2) of `‖h_p‖²` along an orthonormal basis `b` of `T_p M` and an
orthonormal basis `ν` of the normal space `T^⊥_p M`. -/
theorem secondFundamentalFormNormSq_eq_sum_normalBasis
    [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {p : M} (hφ : ContMDiffAt I_M I_N 2 φ p)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M p))
    (ν : OrthonormalBasis κ ℝ (normalSpace I_M I_N φ p)) :
    secondFundamentalFormNormSq I_M I_N φ p =
      ∑ i, ∑ j, ∑ α,
        inner ℝ (manifoldSecondFundamentalForm I_M I_N φ p (b i) (b j))
          (ν α : TangentSpace I_N (φ p)) ^ 2 := by
  rw [secondFundamentalFormNormSq_eq_sum_orthonormalBasis I_M I_N hφ b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  let ξ : normalSpace I_M I_N φ p :=
    ⟨manifoldSecondFundamentalForm I_M I_N φ p (b i) (b j),
      manifoldSecondFundamentalForm_mem_orthogonal φ p (b i) (b j)⟩
  change ‖(ξ : TangentSpace I_N (φ p))‖ ^ 2 = _
  rw [Submodule.norm_coe, ← ν.sum_sq_norm_inner_left ξ]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; rfl

end AdaptedFramesAndNorm

section MainInequality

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

omit [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [IsManifold I₁ ∞ M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [IsManifold I₂ ∞ M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  instCRP
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)] in
private lemma mgradient_log_inner_liftBase
    {f₁ f₂ f : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N}
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂)) (p : M_prod) :
    let _ := instRP
    let g₀ : TangentSpace I₀ p.1 := mgradient I₀ (fun y ↦ Real.log (f y)) p.1
    let gLift : gJ.distT p :=
      ⟨liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) (FiberBundle.extend E₀ g₀) p,
        hdistT ▸ liftBase_mem_baseDistribution _ p⟩
    ‖gLift‖ ^ 2 = ‖g₀‖ ^ 2 ∧
      ∀ v : gJ.distT p,
        mvfderiv I₀ (fun y ↦ Real.log (f y)) p.1
            (tripleTangentEquiv p (v : TangentSpace I_prod p)).1 =
          inner ℝ gLift v := by
  intro _ g₀ gLift
  have hgLift_eq : tripleTangentEquiv p (gLift : TangentSpace I_prod p) = (g₀, (0, 0)) := by
    simp [gLift, FiberBundle.extend_apply_self]
  refine ⟨?_, fun v ↦ ?_⟩
  · change ‖(gLift : TangentSpace I_prod p)‖ ^ 2 = ‖g₀‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hbw.inner_eq, hgLift_eq]
    simp
  · rw [← inner_mgradient (I := I₀)]
    change inner ℝ g₀ _ = inner ℝ (gLift : TangentSpace I_prod p) (v : TangentSpace I_prod p)
    rw [hbw.inner_eq, hgLift_eq]; simp

omit [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [IsManifold I₁ ∞ M₁]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [IsManifold I₂ ∞ M₂]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  instCRP
  in
private lemma mgradient_log_norm_sq_eq_sum_distT
    {f₁ f₂ f : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (p : M_prod) {k : ℕ} (eT : let _ := instRP; OrthonormalBasis (Fin k) ℝ (gJ.distT p)) :
    let _ := instRP
    ∑ i : Fin k,
        (mvfderiv I₀ (fun y ↦ Real.log (f y)) p.1
          (tripleTangentEquiv p
            (slantTanOp I_prod I_N hφ J p (eT i : TangentSpace I_prod p))).1) ^ 2 =
      ‖mgradient I₀ (fun y ↦ Real.log (f y)) p.1‖ ^ 2 ∧
    ∑ i : Fin k,
        (mvfderiv I₀ (fun y ↦ Real.log (f y)) p.1
          (tripleTangentEquiv p (eT i : TangentSpace I_prod p)).1) ^ 2 =
      ‖mgradient I₀ (fun y ↦ Real.log (f y)) p.1‖ ^ 2 := by
  intro _
  let g₀ : TangentSpace I₀ p.1 := mgradient I₀ (fun y ↦ Real.log (f y)) p.1
  let gLift : gJ.distT p :=
    ⟨liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) (FiberBundle.extend E₀ g₀) p,
      hdistT ▸ liftBase_mem_baseDistribution _ p⟩
  obtain ⟨hnorm_gLift, hinner_eval⟩ := mgradient_log_inner_liftBase (f := f) hbw gJ hdistT p
  refine ⟨?_, ?_⟩
  · let eJT := remark61_orthonormalBasis_distT I_prod I_N hK gJ eT
    have hparseval := eJT.sum_sq_norm_inner_left gLift
    have h2 : ∑ i : Fin k,
        (mvfderiv I₀ (fun y ↦ Real.log (f y)) p.1
          (tripleTangentEquiv p
            (slantTanOp I_prod I_N hφ J p (eT i : TangentSpace I_prod p))).1) ^ 2 =
        ∑ i : Fin k, ‖inner ℝ gLift (eJT i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heJT : (eJT i : TangentSpace I_prod p) =
          slantTanOp I_prod I_N hφ J p (eT i : TangentSpace I_prod p) := by simp [eJT]
      rw [← heJT, hinner_eval (eJT i), Real.norm_eq_abs, sq_abs]
    rw [h2, hparseval, hnorm_gLift]
  · have hparseval := eT.sum_sq_norm_inner_left gLift
    have h2 : ∑ i : Fin k,
        (mvfderiv I₀ (fun y ↦ Real.log (f y)) p.1
          (tripleTangentEquiv p (eT i : TangentSpace I_prod p)).1) ^ 2 =
        ∑ i : Fin k, ‖inner ℝ gLift (eT i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hinner_eval (eT i), Real.norm_eq_abs, sq_abs]
    rw [h2, hparseval, hnorm_gLift]

omit [IsManifold I₀ ∞ M₀]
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
  instCRP
  in
private lemma normal_eq_zero_of_sum_sq_eq_zero
    {φ : M_prod → N} {J : SmoothAlmostComplexStructure I_N N}
    {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J) (p : M_prod)
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (ePerp : let _ := instRP; OrthonormalBasis ι₁ ℝ (gJ.distPerp p))
    (eTheta : let _ := instRP; OrthonormalBasis ι₂ ℝ (gJ.distTheta p))
    (eInv : OrthonormalBasis ι₃ ℝ (gJ.normalInvSubbundle p))
    (hsin : Real.sin (gJ.slantAngle p) ≠ 0)
    (νN : OrthonormalBasis ((ι₁ ⊕ ι₂) ⊕ ι₃) ℝ (normalSpace I_prod I_N φ p))
    (hν_inl_inl : let _ := instRP; ∀ a, (νN (.inl (.inl a)) : TangentSpace I_N (φ p)) =
      (orthonormalBasis_J_distPerp I_prod I_N hK gJ ePerp a : TangentSpace I_N (φ p)))
    (hν_inl_inr : let _ := instRP; ∀ r, (νN (.inl (.inr r)) : TangentSpace I_N (φ p)) =
      (remark61_orthonormalBasis_F_distTheta I_prod I_N hK gJ hsin eTheta r :
        TangentSpace I_N (φ p)))
    (hν_inr : ∀ t, (νN (.inr t) : TangentSpace I_N (φ p)) =
      (eInv t : TangentSpace I_N (φ p)))
    {v : TangentSpace I_N (φ p)} (hv : v ∈ normalSpace I_prod I_N φ p)
    (h0 : let _ := instRP
      ∑ c, inner ℝ v (orthonormalBasis_J_distPerp I_prod I_N hK gJ ePerp c :
        TangentSpace I_N (φ p)) ^ 2 +
      ∑ s, inner ℝ v (remark61_orthonormalBasis_F_distTheta I_prod I_N hK gJ hsin eTheta s :
        TangentSpace I_N (φ p)) ^ 2 +
      ∑ t, inner ℝ v (eInv t : TangentSpace I_N (φ p)) ^ 2 = 0) :
    v = 0 := by
  let _ := instRP
  let ξ : normalSpace I_prod I_N φ p := ⟨v, hv⟩
  have hnorm0 : ‖(ξ : TangentSpace I_N (φ p))‖ ^ 2 = 0 := by
    rw [Submodule.norm_coe, ← νN.sum_sq_norm_inner_left ξ]
    simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type]
    have h1 (a) : inner ℝ ξ (νN (.inl (.inl a))) ^ 2 =
        inner ℝ v (orthonormalBasis_J_distPerp I_prod I_N hK gJ ePerp a :
          TangentSpace I_N (φ p)) ^ 2 := by
      change inner ℝ v (νN (.inl (.inl a)) : TangentSpace I_N (φ p)) ^ 2 = _
      rw [hν_inl_inl]
    have h2 (r) : inner ℝ ξ (νN (.inl (.inr r))) ^ 2 =
        inner ℝ v (remark61_orthonormalBasis_F_distTheta I_prod I_N hK gJ hsin eTheta r :
          TangentSpace I_N (φ p)) ^ 2 := by
      change inner ℝ v (νN (.inl (.inr r)) : TangentSpace I_N (φ p)) ^ 2 = _
      rw [hν_inl_inr]
    have h3 (t) : inner ℝ ξ (νN (.inr t)) ^ 2 =
        inner ℝ v (eInv t : TangentSpace I_N (φ p)) ^ 2 := by
      change inner ℝ v (νN (.inr t) : TangentSpace I_N (φ p)) ^ 2 = _
      rw [hν_inr]
    simp_rw [h1, h2, h3]; exact h0.trans rfl
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

private lemma bilin_eq_zero_of_basis
    {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup W] [Module ℝ W]
    {S₁ : Submodule ℝ U} {S₂ : Submodule ℝ V}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e₁ : OrthonormalBasis ι₁ ℝ S₁) (e₂ : OrthonormalBasis ι₂ ℝ S₂)
    (B : U →ₗ[ℝ] V →ₗ[ℝ] W)
    (hb : ∀ i j, B (e₁ i : U) (e₂ j : V) = 0)
    {u : U} (hu : u ∈ S₁) {v : V} (hv : v ∈ S₂) : B u v = 0 := by
  rw [submodule_coe_repr e₁ u hu, submodule_coe_repr e₂ v hv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb, smul_zero,
    Finset.sum_const_zero]

private lemma inner_bilin_eq_zero_of_basis
    {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {S₁ : Submodule ℝ U} {S₂ : Submodule ℝ V} {S₃ : Submodule ℝ W}
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (e₁ : OrthonormalBasis ι₁ ℝ S₁) (e₂ : OrthonormalBasis ι₂ ℝ S₂)
    (e₃ : OrthonormalBasis ι₃ ℝ S₃)
    (B : U →ₗ[ℝ] V →ₗ[ℝ] W)
    (hb : ∀ i j k, inner ℝ (B (e₁ i : U) (e₂ j : V)) (e₃ k : W) = 0)
    {u : U} (hu : u ∈ S₁) {v : V} (hv : v ∈ S₂) {w : W} (hw : w ∈ S₃) :
    inner ℝ (B u v) w = 0 := by
  rw [submodule_coe_repr e₁ u hu, submodule_coe_repr e₂ v hv, submodule_coe_repr e₃ w hw]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, hb, mul_zero, Finset.sum_const_zero]

private lemma sum_six_nonneg_eq_zero_iff
    {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) :
    a + b + c + 2 * d + 2 * e + 2 * f = 0 ↔
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 :=
  ⟨fun h ↦ ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    by rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; ring⟩

private lemma sum3_sq_eq_zero {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {f : ι₁ → ι₂ → ι₃ → ℝ} (h0 : ∑ i, ∑ j, ∑ k, f i j k ^ 2 = 0) (i j k) : f i j k = 0 :=
  sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp h0 i
          (Finset.mem_univ _)) j (Finset.mem_univ _)) k (Finset.mem_univ _))

private lemma sum2_add3_eq_zero {ι₁ ι₂ ι₃ ι₄ ι₅ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] [Fintype ι₅]
    {a : ι₁ → ι₂ → ι₃ → ℝ} {b : ι₁ → ι₂ → ι₄ → ℝ} {c : ι₁ → ι₂ → ι₅ → ℝ}
    (h0 : ∑ i, ∑ j, (∑ k, a i j k ^ 2 + ∑ k, b i j k ^ 2 + ∑ k, c i j k ^ 2) = 0) (i j) :
    ∑ k, a i j k ^ 2 + ∑ k, b i j k ^ 2 + ∑ k, c i j k ^ 2 = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp h0 i
      (Finset.mem_univ _)) j (Finset.mem_univ _)

private lemma sff_sum_split
    {V W : Type*} {ιT ιP ιΘ ιI : Type*} [Fintype ιT] [Fintype ιP] [Fintype ιΘ] [Fintype ιI]
    (sqI : V → V → W → ℝ) (hsym : ∀ u v w, sqI u v w = sqI v u w)
    (bM : ιT ⊕ (ιP ⊕ ιΘ) → V) (νN : (ιP ⊕ ιΘ) ⊕ ιI → W)
    (vT : ιT → V) (vP : ιP → V) (vΘ : ιΘ → V)
    (wJP : ιP → W) (wFΘ : ιΘ → W) (wInv : ιI → W)
    (hbT : ∀ i, bM (.inl i) = vT i) (hbP : ∀ a, bM (.inr (.inl a)) = vP a)
    (hbΘ : ∀ r, bM (.inr (.inr r)) = vΘ r)
    (hνJP : ∀ b, νN (.inl (.inl b)) = wJP b) (hνFΘ : ∀ s, νN (.inl (.inr s)) = wFΘ s)
    (hνInv : ∀ t, νN (.inr t) = wInv t)
    (hTT_JP : ∀ i j b, sqI (vT i) (vT j) (wJP b) = 0)
    (hTT_FΘ : ∀ i j s, sqI (vT i) (vT j) (wFΘ s) = 0)
    (hTP_FΘ : ∀ i a s, sqI (vT i) (vP a) (wFΘ s) = 0)
    (hTΘ_JP : ∀ i r b, sqI (vT i) (vΘ r) (wJP b) = 0) :
    ∑ A, ∑ B, ∑ α, sqI (bM A) (bM B) (νN α) =
      2 * ((∑ i, ∑ a, ∑ b, sqI (vT i) (vP a) (wJP b)) +
          (∑ i, ∑ r, ∑ s, sqI (vT i) (vΘ r) (wFΘ s))) +
        ((∑ i, ∑ j, ∑ t, sqI (vT i) (vT j) (wInv t)) +
          ∑ a, ∑ b, (∑ c, sqI (vP a) (vP b) (wJP c) +
            ∑ s, sqI (vP a) (vP b) (wFΘ s) + ∑ t, sqI (vP a) (vP b) (wInv t)) +
          ∑ r, ∑ s, (∑ c, sqI (vΘ r) (vΘ s) (wJP c) +
            ∑ q, sqI (vΘ r) (vΘ s) (wFΘ q) + ∑ t, sqI (vΘ r) (vΘ s) (wInv t)) +
          2 * ∑ a, ∑ r, (∑ c, sqI (vP a) (vΘ r) (wJP c) +
            ∑ q, sqI (vP a) (vΘ r) (wFΘ q) + ∑ t, sqI (vP a) (vΘ r) (wInv t)) +
          2 * ∑ i, ∑ a, ∑ t, sqI (vT i) (vP a) (wInv t) +
          2 * ∑ i, ∑ r, ∑ t, sqI (vT i) (vΘ r) (wInv t)) := by
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, hbT, hbP, hbΘ, hνJP, hνFΘ, hνInv]
  have h0_1 : ∑ i, ∑ j, ∑ b, sqI (vT i) (vT j) (wJP b) = 0 := by simp [hTT_JP]
  have h0_2 : ∑ i, ∑ j, ∑ s, sqI (vT i) (vT j) (wFΘ s) = 0 := by simp [hTT_FΘ]
  have h0_3 : ∑ i, ∑ a, ∑ s, sqI (vT i) (vP a) (wFΘ s) = 0 := by simp [hTP_FΘ]
  have h0_4 : ∑ a, ∑ i, ∑ s, sqI (vP a) (vT i) (wFΘ s) = 0 := by
    simp_rw [hsym, hTP_FΘ, Finset.sum_const_zero]
  have h0_5 : ∑ i, ∑ r, ∑ b, sqI (vT i) (vΘ r) (wJP b) = 0 := by simp [hTΘ_JP]
  have h0_6 : ∑ r, ∑ i, ∑ b, sqI (vΘ r) (vT i) (wJP b) = 0 := by
    simp_rw [hsym, hTΘ_JP, Finset.sum_const_zero]
  have hPT : ∑ a, ∑ i, ∑ b, sqI (vP a) (vT i) (wJP b) =
      ∑ i, ∑ a, ∑ b, sqI (vT i) (vP a) (wJP b) := by rw [Finset.sum_comm]; simp_rw [hsym]
  have hPT_Inv : ∑ a, ∑ i, ∑ t, sqI (vP a) (vT i) (wInv t) =
      ∑ i, ∑ a, ∑ t, sqI (vT i) (vP a) (wInv t) := by rw [Finset.sum_comm]; simp_rw [hsym]
  have hΘT : ∑ r, ∑ i, ∑ s, sqI (vΘ r) (vT i) (wFΘ s) =
      ∑ i, ∑ r, ∑ s, sqI (vT i) (vΘ r) (wFΘ s) := by rw [Finset.sum_comm]; simp_rw [hsym]
  have hΘT_Inv : ∑ r, ∑ i, ∑ t, sqI (vΘ r) (vT i) (wInv t) =
      ∑ i, ∑ r, ∑ t, sqI (vT i) (vΘ r) (wInv t) := by rw [Finset.sum_comm]; simp_rw [hsym]
  have hΘP_JP : ∑ r, ∑ a, ∑ c, sqI (vΘ r) (vP a) (wJP c) =
      ∑ a, ∑ r, ∑ c, sqI (vP a) (vΘ r) (wJP c) := by rw [Finset.sum_comm]; simp_rw [hsym]
  have hΘP_FΘ : ∑ r, ∑ a, ∑ q, sqI (vΘ r) (vP a) (wFΘ q) =
      ∑ a, ∑ r, ∑ q, sqI (vP a) (vΘ r) (wFΘ q) := by rw [Finset.sum_comm]; simp_rw [hsym]
  have hΘP_Inv : ∑ r, ∑ a, ∑ t, sqI (vΘ r) (vP a) (wInv t) =
      ∑ a, ∑ r, ∑ t, sqI (vP a) (vΘ r) (wInv t) := by rw [Finset.sum_comm]; simp_rw [hsym]
  rw [h0_1, h0_2, h0_3, h0_4, h0_5, h0_6,
    hPT, hPT_Inv, hΘT, hΘT_Inv, hΘP_JP, hΘP_FΘ, hΘP_Inv]; ring

omit [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  instCRP
  [IsManifold I_N ∞ N]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)] in
private noncomputable def tangentAdaptedBasis
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N}
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (p : M_prod)
    (eT : let _ := instRP;
      OrthonormalBasis (Fin (Module.finrank ℝ (gJ.distT p))) ℝ (gJ.distT p))
    (ePerp : let _ := instRP;
      OrthonormalBasis (Fin (Module.finrank ℝ (gJ.distPerp p))) ℝ (gJ.distPerp p))
    (eTheta : let _ := instRP;
      OrthonormalBasis (Fin (Module.finrank ℝ (gJ.distTheta p))) ℝ (gJ.distTheta p)) :
    let _ := instRP
    OrthonormalBasis
      (Fin (Module.finrank ℝ (gJ.distT p)) ⊕
        (Fin (Module.finrank ℝ (gJ.distPerp p)) ⊕ Fin (Module.finrank ℝ (gJ.distTheta p))))
      ℝ (TangentSpace I_prod p) :=
  let _ := instRP
  let horth_PT : ∀ u ∈ gJ.distPerp p, ∀ v ∈ gJ.distTheta p, inner ℝ u v = 0 :=
    fun u hu v hv ↦ gJ.orthogonal_perp_theta p u v hu hv
  let horth_T_PT :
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
  let htop_eq : (gJ.distT p ⊔ (gJ.distPerp p ⊔ gJ.distTheta p)) = ⊤ := by
    rw [← sup_assoc, gJ.sup_eq_top p]
  let topEquiv : (⊤ : Submodule ℝ (TangentSpace I_prod p)) ≃ₗᵢ[ℝ] TangentSpace I_prod p :=
    { Submodule.topEquiv with norm_map' := fun _ ↦ rfl }
  bM_sub.map ((LinearIsometryEquiv.ofEq _ _ htop_eq).trans topEquiv)

omit [IsManifold I₀ ∞ M₀] [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀)]
  [I₀.Boundaryless] [T2Space M₀]
  [IsManifold I₁ ∞ M₁] [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁)]
  [I₁.Boundaryless] [T2Space M₁]
  [IsManifold I₂ ∞ M₂] [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂)]
  [I₂.Boundaryless] [T2Space M₂]
  instCRP
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)] in
private lemma tangentAdaptedBasis_apply
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N}
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (p : M_prod)
    (eT : let _ := instRP;
      OrthonormalBasis (Fin (Module.finrank ℝ (gJ.distT p))) ℝ (gJ.distT p))
    (ePerp : let _ := instRP;
      OrthonormalBasis (Fin (Module.finrank ℝ (gJ.distPerp p))) ℝ (gJ.distPerp p))
    (eTheta : let _ := instRP;
      OrthonormalBasis (Fin (Module.finrank ℝ (gJ.distTheta p))) ℝ (gJ.distTheta p)) :
    let _ := instRP
    (∀ i, tangentAdaptedBasis gJ p eT ePerp eTheta (.inl i) = (eT i : TangentSpace I_prod p)) ∧
    (∀ a, tangentAdaptedBasis gJ p eT ePerp eTheta (.inr (.inl a)) =
      (ePerp a : TangentSpace I_prod p)) ∧
    (∀ r, tangentAdaptedBasis gJ p eT ePerp eTheta (.inr (.inr r)) =
      (eTheta r : TangentSpace I_prod p)) := by
  intro _
  refine ⟨fun i ↦ ?_, fun a ↦ ?_, fun r ↦ ?_⟩ <;> simp [tangentAdaptedBasis, Submodule.topEquiv]

private lemma biwarped_fiber2_sff_sum_eval
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hprop : gJ.IsProper)
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀)
    (p : M_prod)
    (eT : let _ := instRP;
      OrthonormalBasis (Fin (Module.finrank ℝ (gJ.distT p))) ℝ (gJ.distT p))
    (eTheta : let _ := instRP;
      OrthonormalBasis (Fin (Module.finrank ℝ (gJ.distTheta p))) ℝ (gJ.distTheta p)) :
    let _ := instRP
    let eFTheta :=
      remark61_orthonormalBasis_F_distTheta I_prod I_N hK gJ (hprop.sin_ne_zero p) eTheta
    ∑ i, ∑ r, ∑ s,
        inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p
          (eT i : TangentSpace I_prod p) (eTheta r : TangentSpace I_prod p))
          (eFTheta s : TangentSpace I_N (φ p)) ^ 2 =
      (Module.finrank ℝ (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : ℝ) *
        ((Real.sin (gJ.slantAngle p))⁻¹ ^ 2 +
          (Real.cos (gJ.slantAngle p) / Real.sin (gJ.slantAngle p)) ^ 2) *
        ‖mgradient I₀ (fun y ↦ Real.log (f₂ y)) p.1‖ ^ 2 := by
  intro _ eFTheta; have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  let θ := gJ.slantAngle p
  have hsin : Real.sin θ ≠ 0 := hprop.sin_ne_zero p
  have hlem2 := secondFundamentalForm_F_theta hbw hK gJ hdistT hdistTheta hf₁ hf₁_pos hf₂ hf₂_pos p
  have hgrad2 := mgradient_log_norm_sq_eq_sum_distT (f := f₂) hbw hK gJ hdistT p eT
  let vT : Fin (Module.finrank ℝ (gJ.distT p)) → TangentSpace I_prod p := fun i ↦ (eT i).1
  let vΘ : Fin (Module.finrank ℝ (gJ.distTheta p)) → TangentSpace I_prod p := fun r ↦ (eTheta r).1
  let α : Fin (Module.finrank ℝ (gJ.distT p)) → ℝ := fun i ↦
    mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1
      (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p (vT i))).1
  let β : Fin (Module.finrank ℝ (gJ.distT p)) → ℝ := fun i ↦
    mvfderiv I₀ (fun y ↦ Real.log (f₂ y)) p.1 (tripleTangentEquiv p (vT i)).1
  have hterm : ∀ i r s, inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p (vT i) (vΘ r))
      (eFTheta s : TangentSpace I_N (φ p)) ^ 2 =
      (Real.sin θ)⁻¹ ^ 2 *
        ((if r = s then α i ^ 2 else 0) +
          2 * α i * β i * (if r = s then inner ℝ (vΘ r) (slantTanOp I_prod I_N hφ J p (vΘ s))
            else 0) +
          β i ^ 2 * inner ℝ (vΘ r) (slantTanOp I_prod I_N hφ J p (vΘ s)) ^ 2) := fun i r s ↦ by
    rw [remark61_orthonormalBasis_F_distTheta_apply, inner_smul_right,
      hlem2.2.2 (vT i) (vΘ r) (vΘ s) (hdistT ▸ (eT i).2) (hdistTheta ▸ (eTheta r).2)
        (hdistTheta ▸ (eTheta s).2)]
    by_cases hrs : r = s
    · subst hrs
      have hn : inner ℝ (vΘ r) (vΘ r) = 1 := by
        rw [real_inner_self_eq_norm_sq]
        simpa only [vΘ, Submodule.norm_coe] using
          (congrArg (· ^ 2) (eTheta.orthonormal.1 r)).trans (one_pow 2)
      simp only [↓reduceIte, hn, α, β]; ring
    · have ho : inner ℝ (vΘ r) (vΘ s) = 0 := eTheta.orthonormal.2 hrs
      simp only [hrs, ↓reduceIte, ho, α, β]; ring
  have hcross_zero : ∑ i, α i * β i = 0 := by
    let g₀ : TangentSpace I₀ p.1 := mgradient I₀ (fun y ↦ Real.log (f₂ y)) p.1
    let gLift : gJ.distT p :=
      ⟨liftBase (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) (FiberBundle.extend E₀ g₀) p,
        hdistT ▸ liftBase_mem_baseDistribution _ p⟩
    have hinner_eval := (mgradient_log_inner_liftBase (f := f₂) hbw gJ hdistT p).2
    let TgLift : gJ.distT p := ⟨slantTanOp I_prod I_N hφ J p (gLift : TangentSpace I_prod p),
      gJ.slantTanOp_mem_distT gLift.2⟩
    have hα_inner : ∀ i, α i = -inner ℝ (eT i) TgLift := fun i ↦ by
      have hev :=
        hinner_eval ⟨slantTanOp I_prod I_N hφ J p (vT i), gJ.slantTanOp_mem_distT (eT i).2⟩
      change α i = inner ℝ gLift ⟨slantTanOp I_prod I_N hφ J p (vT i), _⟩ at hev
      rw [hev]
      change inner ℝ (gLift : TangentSpace I_prod p) (slantTanOp I_prod I_N hφ J p (vT i)) = _
      rw [real_inner_comm _ (gLift : TangentSpace I_prod p),
        inner_slantTanOp_left I_prod I_N hφ hK.isRiemannianHermitian]; rfl
    have hβ_inner : ∀ i, β i = inner ℝ (eT i) gLift := fun i ↦ by
      have hev := hinner_eval (eT i)
      change β i = inner ℝ gLift (eT i) at hev
      rw [hev, real_inner_comm]
    have hsum_neg : ∑ i, α i * β i = -(∑ i, inner ℝ TgLift (eT i) * inner ℝ (eT i) gLift) := by
      simp_rw [hα_inner, hβ_inner, neg_mul, Finset.sum_neg_distrib,
        fun i ↦ real_inner_comm (eT i) TgLift]
    rw [hsum_neg, neg_eq_zero, eT.sum_inner_mul_inner]
    change inner ℝ (slantTanOp I_prod I_N hφ J p (gLift : TangentSpace I_prod p))
      (gLift : TangentSpace I_prod p) = 0
    rw [← hφ.inner_mfderiv p, gJ.mfderiv_slantTanOp_of_mem_distT gLift.2]
    exact hK.isRiemannianHermitian.inner_apply_self (φ p) _
  have hTΘ_norm : ∀ r, ∑ s, inner ℝ (vΘ r) (slantTanOp I_prod I_N hφ J p (vΘ s)) ^ 2 =
      Real.cos θ ^ 2 := fun r ↦ by
    let Tr : gJ.distTheta p :=
      ⟨slantTanOp I_prod I_N hφ J p (vΘ r),
        gJ.slantTanOp_mem_distTheta hK.isRiemannianHermitian (eTheta r).2⟩
    have h2 : ∑ s, inner ℝ (vΘ r) (slantTanOp I_prod I_N hφ J p (vΘ s)) ^ 2 =
        ∑ s, ‖inner ℝ Tr (eTheta s)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hadj :
          inner ℝ (vΘ r) (slantTanOp I_prod I_N hφ J p (vΘ s)) = -inner ℝ Tr (eTheta s) := by
        change inner ℝ (eTheta r : TangentSpace I_prod p)
            (slantTanOp I_prod I_N hφ J p (eTheta s : TangentSpace I_prod p)) =
          -inner ℝ (slantTanOp I_prod I_N hφ J p (eTheta r : TangentSpace I_prod p))
            (eTheta s : TangentSpace I_prod p)
        rw [real_inner_comm _ (eTheta r : TangentSpace I_prod p),
          inner_slantTanOp_left I_prod I_N hφ hK.isRiemannianHermitian,
          real_inner_comm _ (eTheta s : TangentSpace I_prod p)]
      rw [hadj, neg_sq, Real.norm_eq_abs, sq_abs]
    rw [h2, eTheta.sum_sq_norm_inner_left Tr, ← real_inner_self_eq_norm_sq]
    change inner ℝ (slantTanOp I_prod I_N hφ J p (vΘ r)) (slantTanOp I_prod I_N hφ J p (vΘ r)) = _
    rw [inner_slantTanOp_slantTanOp I_prod I_N hφ hK.isRiemannianHermitian
        gJ.distTheta_pointwiseSlant (eTheta r).2,
      real_inner_self_eq_norm_sq,
      show ‖(vΘ r : TangentSpace I_prod p)‖ = 1 from by
        simpa only [vΘ, Submodule.norm_coe] using eTheta.orthonormal.1 r]
    ring
  change ∑ i, ∑ r, ∑ s,
      inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p (vT i) (vΘ r))
        (eFTheta s : TangentSpace I_N (φ p)) ^ 2 = _
  simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, hTΘ_norm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hmid0 : ∑ i, 2 * α i * β i *
      (∑ r, inner ℝ (vΘ r) (slantTanOp I_prod I_N hφ J p (vΘ r))) = 0 := by
    have hfac : ∀ i, 2 * α i * β i *
        (∑ r, inner ℝ (vΘ r) (slantTanOp I_prod I_N hφ J p (vΘ r))) =
        (2 * ∑ r, inner ℝ (vΘ r) (slantTanOp I_prod I_N hφ J p (vΘ r))) * (α i * β i) :=
      fun i ↦ by ring
    simp_rw [hfac, ← Finset.mul_sum, hcross_zero, mul_zero]
  rw [hmid0, add_zero, ← Finset.sum_mul, hgrad2.1, hgrad2.2, ← hdistTheta]
  dsimp only [θ]; field_simp [hsin]

/-- Exact orthonormal-frame expansion of `‖h_p‖²` on a biwarped product proper generalized
`J`-induced submanifold of order 1, isolating the gradient lower-bound terms from the
non-negative curvature-tensor remainder terms (Eqs. (6.2)–(6.4)). -/
theorem secondFundamentalFormNormSq_biwarped_expansion
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hprop : gJ.IsProper)
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀)
    (p : M_prod) :
    let _ := instRP
    ∃ (rem : ℝ), 0 ≤ rem ∧
      (rem = 0 ↔
        (∀ U V : TangentSpace I_prod p,
          U ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          manifoldSecondFundamentalForm I_prod I_N φ p U V = 0) ∧
        (∀ X Y : TangentSpace I_prod p,
          X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          Y ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          manifoldSecondFundamentalForm I_prod I_N φ p X Y = 0) ∧
        (∀ Z W : TangentSpace I_prod p,
          Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          W ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          manifoldSecondFundamentalForm I_prod I_N φ p Z W = 0) ∧
        (∀ X Z : TangentSpace I_prod p,
          X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          manifoldSecondFundamentalForm I_prod I_N φ p X Z = 0) ∧
        (∀ V X : TangentSpace I_prod p,
          V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          X ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          ∀ ξ ∈ gJ.normalInvSubbundle p,
            inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V X) ξ = 0) ∧
        (∀ V Z : TangentSpace I_prod p,
          V ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          Z ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p →
          ∀ ξ ∈ gJ.normalInvSubbundle p,
            inner ℝ (manifoldSecondFundamentalForm I_prod I_N φ p V Z) ξ = 0)) ∧
      secondFundamentalFormNormSq I_prod I_N φ p =
        2 * ((Module.finrank ℝ (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : ℝ) *
              ‖mgradient I₀ (fun y ↦ Real.log (f₁ y)) p.1‖ ^ 2 +
            (Module.finrank ℝ (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : ℝ) *
              ((Real.sin (gJ.slantAngle p))⁻¹ ^ 2 +
                (Real.cos (gJ.slantAngle p) / Real.sin (gJ.slantAngle p)) ^ 2) *
              ‖mgradient I₀ (fun y ↦ Real.log (f₂ y)) p.1‖ ^ 2) + rem := by
  intro _; have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  let _ : FiniteDimensional ℝ (TangentSpace I_prod p) :=
    (tangentSpaceCastModel I_prod p).toLinearEquiv.finiteDimensional
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ p)) :=
    (tangentSpaceCastModel I_N (φ p)).toLinearEquiv.finiteDimensional
  let eT := stdOrthonormalBasis ℝ (gJ.distT p)
  let ePerp := stdOrthonormalBasis ℝ (gJ.distPerp p)
  let eTheta := stdOrthonormalBasis ℝ (gJ.distTheta p)
  let eInv := stdOrthonormalBasis ℝ (gJ.normalInvSubbundle p)
  let bM := tangentAdaptedBasis gJ p eT ePerp eTheta
  let S_JPerp := Submodule.map
    ((J.toEndomorphism (φ p)).toLinearMap.comp (mfderiv I_prod I_N φ p).toLinearMap) (gJ.distPerp p)
  let S_FTheta := Submodule.map (slantNormOp I_prod I_N hφ J p) (gJ.distTheta p)
  let eJPerp := orthonormalBasis_J_distPerp I_prod I_N hK gJ ePerp
  let eFTheta := remark61_orthonormalBasis_F_distTheta I_prod I_N hK gJ (hprop.sin_ne_zero p) eTheta
  have horth_JF : ∀ u ∈ S_JPerp, ∀ v ∈ S_FTheta, inner ℝ u v = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
    change inner ℝ (J (φ p) (mfderiv I_prod I_N φ p x)) (slantNormOp I_prod I_N hφ J p z) = 0
    have hz_eq : slantNormOp I_prod I_N hφ J p z =
        J (φ p) (mfderiv I_prod I_N φ p z) -
          mfderiv I_prod I_N φ p (slantTanOp I_prod I_N hφ J p z) :=
      eq_sub_of_add_eq' (mfderiv_slantTanOp_add_slantNormOp I_prod I_N hφ J p z)
    have hJx_norm : J (φ p) (mfderiv I_prod I_N φ p x) ∈ normalSpace I_prod I_N φ p :=
      (isTotallyRealDist_iff I_prod I_N φ J gJ.distPerp).mp gJ.distPerp_totallyReal p x hx
    have htan0 : inner ℝ (J (φ p) (mfderiv I_prod I_N φ p x))
        (mfderiv I_prod I_N φ p (slantTanOp I_prod I_N hφ J p z)) = 0 := by
      rw [real_inner_comm]; exact (mem_normalSpace_iff I_prod I_N φ p _).mp hJx_norm _
    rw [hz_eq, inner_sub_right, hK.isRiemannianHermitian.inner_apply, hφ.inner_mfderiv p,
      gJ.orthogonal_perp_theta p x z hx hz, htan0, sub_zero]
  have horth_JF_Inv : ∀ u ∈ (S_JPerp ⊔ S_FTheta), ∀ v ∈ gJ.normalInvSubbundle p,
      inner ℝ u v = 0 := fun u hu v hv ↦ by
    have hv_norm : v ∈ normalSpace I_prod I_N φ p :=
      (gJ.normalSpace_eq_sup p).symm ▸ Submodule.mem_sup_right hv
    have hJv_norm : J (φ p) v ∈ normalSpace I_prod I_N φ p :=
      (gJ.normalSpace_eq_sup p).symm ▸ Submodule.mem_sup_right
        (gJ.normalInvSubbundle_J_invariant hK.isRiemannianHermitian hv)
    rw [Submodule.mem_sup] at hu
    obtain ⟨_, ⟨x, _, rfl⟩, _, ⟨z, _, rfl⟩, rfl⟩ := hu
    have h1 : inner ℝ (J (φ p) (mfderiv I_prod I_N φ p x)) v = 0 := by
      rw [hK.isRiemannianHermitian.inner_apply_left,
        (mem_normalSpace_iff I_prod I_N φ p _).mp hJv_norm x, neg_zero]
    have h2 : inner ℝ (slantNormOp I_prod I_N hφ J p z) v = 0 := by
      rw [eq_sub_of_add_eq' (mfderiv_slantTanOp_add_slantNormOp I_prod I_N hφ J p z),
        inner_sub_left, hK.isRiemannianHermitian.inner_apply_left,
        (mem_normalSpace_iff I_prod I_N φ p _).mp hJv_norm z,
        (mem_normalSpace_iff I_prod I_N φ p _).mp hv_norm _, neg_zero, sub_zero]
    change inner ℝ (J (φ p) (mfderiv I_prod I_N φ p x) + slantNormOp I_prod I_N hφ J p z) v = 0
    rw [inner_add_left, h1, h2, add_zero]
  let νJF := orthonormalBasis_sup_of_orthogonal S_JPerp S_FTheta horth_JF eJPerp eFTheta
  let ν_sub := orthonormalBasis_sup_of_orthogonal (S_JPerp ⊔ S_FTheta) (gJ.normalInvSubbundle p)
    horth_JF_Inv νJF eInv
  let νN := ν_sub.map (LinearIsometryEquiv.ofEq _ _ (gJ.normalSpace_eq_sup p).symm)
  let h := manifoldSecondFundamentalForm I_prod I_N φ p
  let vT : Fin (Module.finrank ℝ (gJ.distT p)) → TangentSpace I_prod p := fun i ↦ (eT i).1
  let vP : Fin (Module.finrank ℝ (gJ.distPerp p)) → TangentSpace I_prod p := fun a ↦ (ePerp a).1
  let vΘ : Fin (Module.finrank ℝ (gJ.distTheta p)) → TangentSpace I_prod p := fun r ↦ (eTheta r).1
  let wJP : Fin (Module.finrank ℝ (gJ.distPerp p)) → TangentSpace I_N (φ p) := fun a ↦ (eJPerp a).1
  let wFΘ : Fin (Module.finrank ℝ (gJ.distTheta p)) → TangentSpace I_N (φ p) :=
    fun r ↦ (eFTheta r).1
  let wInv : Fin (Module.finrank ℝ (gJ.normalInvSubbundle p)) → TangentSpace I_N (φ p) :=
    fun t ↦ (eInv t).1
  obtain ⟨hbM_inl, hbM_inr_inl, hbM_inr_inr⟩ := tangentAdaptedBasis_apply gJ p eT ePerp eTheta
  have hνN_inl_inl : ∀ a, (νN (.inl (.inl a)) : TangentSpace I_N (φ p)) = wJP a :=
    fun a ↦ by simp [νN, ν_sub, νJF, LinearIsometryEquiv.coe_ofEq_apply, wJP]
  have hνN_inl_inr : ∀ r, (νN (.inl (.inr r)) : TangentSpace I_N (φ p)) = wFΘ r :=
    fun r ↦ by simp [νN, ν_sub, νJF, LinearIsometryEquiv.coe_ofEq_apply, wFΘ]
  have hνN_inr : ∀ t, (νN (.inr t) : TangentSpace I_N (φ p)) = wInv t :=
    fun t ↦ by simp [νN, ν_sub, νJF, LinearIsometryEquiv.coe_ofEq_apply, wInv]
  have hlem1 := secondFundamentalForm_J_perp hbw hK gJ hdistT hdistPerp hf₁ hf₁_pos hf₂ p
  have hlem2 := secondFundamentalForm_F_theta hbw hK gJ hdistT hdistTheta hf₁ hf₁_pos hf₂ hf₂_pos p
  have hvT_mem : ∀ i, vT i ∈ baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
    fun i ↦ hdistT ▸ (eT i).2
  have hvP_mem : ∀ a, vP a ∈ fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
    fun a ↦ hdistPerp ▸ (ePerp a).2
  have hvΘ_mem : ∀ r, vΘ r ∈ fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p :=
    fun r ↦ hdistTheta ▸ (eTheta r).2
  let S_TT := ∑ i, ∑ j, ∑ t, inner ℝ (h (vT i) (vT j)) (wInv t) ^ 2
  let S_PP := ∑ a, ∑ b, (∑ c, inner ℝ (h (vP a) (vP b)) (wJP c) ^ 2 +
    ∑ s, inner ℝ (h (vP a) (vP b)) (wFΘ s) ^ 2 + ∑ t, inner ℝ (h (vP a) (vP b)) (wInv t) ^ 2)
  let S_ΘΘ := ∑ r, ∑ s, (∑ c, inner ℝ (h (vΘ r) (vΘ s)) (wJP c) ^ 2 +
    ∑ q, inner ℝ (h (vΘ r) (vΘ s)) (wFΘ q) ^ 2 + ∑ t, inner ℝ (h (vΘ r) (vΘ s)) (wInv t) ^ 2)
  let S_PΘ := ∑ a, ∑ r, (∑ c, inner ℝ (h (vP a) (vΘ r)) (wJP c) ^ 2 +
    ∑ q, inner ℝ (h (vP a) (vΘ r)) (wFΘ q) ^ 2 + ∑ t, inner ℝ (h (vP a) (vΘ r)) (wInv t) ^ 2)
  let S_TP_Inv := ∑ i, ∑ a, ∑ t, inner ℝ (h (vT i) (vP a)) (wInv t) ^ 2
  let S_TΘ_Inv := ∑ i, ∑ r, ∑ t, inner ℝ (h (vT i) (vΘ r)) (wInv t) ^ 2
  let S_TP_JP := ∑ i, ∑ a, ∑ b, inner ℝ (h (vT i) (vP a)) (wJP b) ^ 2
  let S_TΘ_FΘ := ∑ i, ∑ r, ∑ s, inner ℝ (h (vT i) (vΘ r)) (wFΘ s) ^ 2
  have hexpand : secondFundamentalFormNormSq I_prod I_N φ p =
      2 * (S_TP_JP + S_TΘ_FΘ) +
        (S_TT + S_PP + S_ΘΘ + 2 * S_PΘ + 2 * S_TP_Inv + 2 * S_TΘ_Inv) := by
    rw [secondFundamentalFormNormSq_eq_sum_normalBasis I_prod I_N
      (hφ.contMDiff.contMDiffAt (x := p)) bM νN]
    exact sff_sum_split (fun u w ν ↦ inner ℝ (h u w) ν ^ 2)
      (fun u w ν ↦ by
        rw [show h u w = h w u from
          manifoldSecondFundamentalForm_symm (hφ.contMDiff.contMDiffAt (x := p)) u w])
      (fun A ↦ (bM A : TangentSpace I_prod p)) (fun α ↦ (νN α : TangentSpace I_N (φ p)))
      vT vP vΘ wJP wFΘ wInv hbM_inl hbM_inr_inl hbM_inr_inr hνN_inl_inl hνN_inl_inr hνN_inr
      (fun i j b ↦ by
        change inner ℝ (h (vT i) (vT j)) (eJPerp b : TangentSpace I_N (φ p)) ^ 2 = 0
        rw [orthonormalBasis_J_distPerp_apply,
          hlem1.1 (vT i) (vT j) (vP b) (hvT_mem i) (hvT_mem j) (hvP_mem b), zero_pow two_ne_zero])
      (fun i j s ↦ by
        change inner ℝ (h (vT i) (vT j)) (eFTheta s : TangentSpace I_N (φ p)) ^ 2 = 0
        rw [remark61_orthonormalBasis_F_distTheta_apply, inner_smul_right,
          hlem2.1 (vT i) (vT j) (vΘ s) (hvT_mem i) (hvT_mem j) (hvΘ_mem s),
          mul_zero, zero_pow two_ne_zero])
      (fun i a s ↦ by
        change inner ℝ (h (vT i) (vP a)) (eFTheta s : TangentSpace I_N (φ p)) ^ 2 = 0
        rw [remark61_orthonormalBasis_F_distTheta_apply, inner_smul_right,
          hlem2.2.1 (vT i) (vP a) (vΘ s) (hvT_mem i) (hvP_mem a) (hvΘ_mem s),
          mul_zero, zero_pow two_ne_zero])
      (fun i r b ↦ by
        change inner ℝ (h (vT i) (vΘ r)) (eJPerp b : TangentSpace I_N (φ p)) ^ 2 = 0
        rw [orthonormalBasis_J_distPerp_apply,
          hlem1.2.2 (vT i) (vP b) (vΘ r) (hvT_mem i) (hvP_mem b) (hvΘ_mem r),
          zero_pow two_ne_zero])
  have hgrad1 := mgradient_log_norm_sq_eq_sum_distT (f := f₁) hbw hK gJ hdistT p eT
  have hTP_eval : S_TP_JP =
      (Module.finrank ℝ (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : ℝ) *
        ‖mgradient I₀ (fun y ↦ Real.log (f₁ y)) p.1‖ ^ 2 := by
    have hterm : ∀ i a b, inner ℝ (h (vT i) (vP a)) (wJP b) ^ 2 =
        if a = b then
          (mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) p.1
            (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p (vT i))).1) ^ 2
        else 0 := fun i a b ↦ by
      change inner ℝ (h (vT i) (vP a)) (eJPerp b : TangentSpace I_N (φ p)) ^ 2 = _
      rw [orthonormalBasis_J_distPerp_apply,
        hlem1.2.1 (vT i) (vP a) (vP b) (hvT_mem i) (hvP_mem a) (hvP_mem b)]
      by_cases hab : a = b
      · subst hab
        have hn : inner ℝ (vP a) (vP a) = 1 := by
          rw [real_inner_self_eq_norm_sq]
          simpa only [vP, Submodule.norm_coe] using
            (congrArg (· ^ 2) (ePerp.orthonormal.1 a)).trans (one_pow 2)
        rw [hn, mul_one, neg_sq, ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0]
      · have ho : inner ℝ (vP a) (vP b) = 0 := ePerp.orthonormal.2 hab
        rw [ho, mul_zero, sq, mul_zero, ite_eq_right_iff.mpr (absurd · hab)]
    have hstep : ∀ i : Fin (Module.finrank ℝ (gJ.distT p)),
        ∑ a, ∑ b : Fin (Module.finrank ℝ (gJ.distPerp p)),
          inner ℝ (h (vT i) (vP a)) (wJP b) ^ 2 =
          (Module.finrank ℝ (gJ.distPerp p) : ℝ) *
            (mvfderiv I₀ (fun y ↦ Real.log (f₁ y)) p.1
              (tripleTangentEquiv p (slantTanOp I_prod I_N hφ J p (vT i))).1) ^ 2 := fun i ↦ by
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change ∑ i, ∑ a, ∑ b, inner ℝ (h (vT i) (vP a)) (wJP b) ^ 2 = _
    simp_rw [hstep]
    rw [← Finset.mul_sum, hgrad1.1, ← hdistPerp]
  have hTΘ_eval : S_TΘ_FΘ =
      (Module.finrank ℝ (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : ℝ) *
        ((Real.sin (gJ.slantAngle p))⁻¹ ^ 2 +
          (Real.cos (gJ.slantAngle p) / Real.sin (gJ.slantAngle p)) ^ 2) *
        ‖mgradient I₀ (fun y ↦ Real.log (f₂ y)) p.1‖ ^ 2 :=
    biwarped_fiber2_sff_sum_eval hbw hK gJ hdistT hdistTheta hprop hf₁ hf₁_pos hf₂ hf₂_pos p
      eT eTheta
  let rem := S_TT + S_PP + S_ΘΘ + 2 * S_PΘ + 2 * S_TP_Inv + 2 * S_TΘ_Inv
  have h1 : 0 ≤ S_TT := by positivity
  have h2 : 0 ≤ S_PP := by positivity
  have h3 : 0 ≤ S_ΘΘ := by positivity
  have h4 : 0 ≤ S_PΘ := by positivity
  have h5 : 0 ≤ S_TP_Inv := by positivity
  have h6 : 0 ≤ S_TΘ_Inv := by positivity
  refine ⟨rem, by dsimp only [rem]; positivity, ⟨fun hrem ↦ ?_, ?_⟩, ?_⟩
  · obtain ⟨hTT0, hPP0, hΘΘ0, hPΘ0, hTP0, hTΘ0⟩ :=
      (sum_six_nonneg_eq_zero_iff h1 h2 h3 h4 h5 h6).mp hrem
    have hb_TT : ∀ i j, h (vT i) (vT j) = 0 := fun i j ↦ by
      have ht_all : ∀ t, inner ℝ (h (vT i) (vT j)) (eInv t : TangentSpace I_N (φ p)) = 0 :=
        sum3_sq_eq_zero hTT0 i j
      apply inner_self_eq_zero (𝕜 := ℝ).mp
      change inner ℝ (h (vT i) (vT j)) (h (vT i) (vT j)) = 0
      have hmem : manifoldSecondFundamentalForm I_prod I_N φ p (vT i) (vT j) ∈
          normalSpace I_prod I_N φ p :=
        manifoldSecondFundamentalForm_mem_orthogonal
          (I_M := I_prod) (I_N := I_N) φ p (vT i) (vT j)
      rw [gJ.normalSpace_eq_sup p, Submodule.mem_sup] at hmem
      obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ := hmem
      rw [Submodule.mem_sup] at hw₁
      obtain ⟨w₁a, ⟨x, hx, hw₁a⟩, w₁b, ⟨z, hz, hw₁b⟩, hw₁_eq⟩ := hw₁
      have hw_sum : h (vT i) (vT j) =
          (J (φ p) (mfderiv I_prod I_N φ p x) + slantNormOp I_prod I_N hφ J p z) + w₂ := by
        dsimp only [h]; rw [← hw, ← hw₁_eq, ← hw₁a, ← hw₁b]; rfl
      nth_rw 2 [hw_sum]
      rw [inner_add_right, inner_add_right,
        hlem1.1 (vT i) (vT j) x (hvT_mem i) (hvT_mem j) (hdistPerp ▸ hx),
        hlem2.1 (vT i) (vT j) z (hvT_mem i) (hvT_mem j) (hdistTheta ▸ hz),
        submodule_coe_repr eInv w₂ hw₂, inner_sum]
      simp only [inner_smul_right, ht_all, mul_zero, Finset.sum_const_zero, zero_add]
    have hnorm0 : ∀ {u v : TangentSpace I_prod p},
        (∑ c, inner ℝ (h u v) (wJP c) ^ 2 + ∑ s, inner ℝ (h u v) (wFΘ s) ^ 2 +
          ∑ t, inner ℝ (h u v) (wInv t) ^ 2 = 0) → h u v = 0 := fun hsum ↦
      normal_eq_zero_of_sum_sq_eq_zero hK gJ p ePerp eTheta eInv (hprop.sin_ne_zero p) νN
        hνN_inl_inl hνN_inl_inr hνN_inr (manifoldSecondFundamentalForm_mem_orthogonal φ p _ _) hsum
    let B := manifoldSecondFundamentalFormBilin I_prod I_N (hφ.contMDiff.contMDiffAt (x := p))
    have hB_TT : ∀ i j, B (eT i : TangentSpace I_prod p) (eT j : TangentSpace I_prod p) = 0 :=
      fun i j ↦ by simpa only [B, manifoldSecondFundamentalFormBilin_apply] using hb_TT i j
    have hB_PP : ∀ a b,
        B (ePerp a : TangentSpace I_prod p) (ePerp b : TangentSpace I_prod p) = 0 :=
      fun a b ↦ by
        simpa only [B, manifoldSecondFundamentalFormBilin_apply] using
          hnorm0 (sum2_add3_eq_zero hPP0 a b)
    have hB_ΘΘ : ∀ r s,
        B (eTheta r : TangentSpace I_prod p) (eTheta s : TangentSpace I_prod p) = 0 :=
      fun r s ↦ by
        simpa only [B, manifoldSecondFundamentalFormBilin_apply] using
          hnorm0 (sum2_add3_eq_zero hΘΘ0 r s)
    have hB_PΘ : ∀ a r,
        B (ePerp a : TangentSpace I_prod p) (eTheta r : TangentSpace I_prod p) = 0 :=
      fun a r ↦ by
        simpa only [B, manifoldSecondFundamentalFormBilin_apply] using
          hnorm0 (sum2_add3_eq_zero hPΘ0 a r)
    have hB_TP : ∀ i a t, inner ℝ
        (B (eT i : TangentSpace I_prod p) (ePerp a : TangentSpace I_prod p))
        (eInv t : TangentSpace I_N (φ p)) = 0 :=
      fun i a t ↦ by
        simpa only [B, manifoldSecondFundamentalFormBilin_apply] using sum3_sq_eq_zero hTP0 i a t
    have hB_TΘ : ∀ i r t, inner ℝ
        (B (eT i : TangentSpace I_prod p) (eTheta r : TangentSpace I_prod p))
        (eInv t : TangentSpace I_N (φ p)) = 0 :=
      fun i r t ↦ by
        simpa only [B, manifoldSecondFundamentalFormBilin_apply] using sum3_sq_eq_zero hTΘ0 i r t
    refine ⟨fun U V hU hV ↦ by
        simpa only [B, manifoldSecondFundamentalFormBilin_apply] using
          bilin_eq_zero_of_basis eT eT B hB_TT (hdistT ▸ hU) (hdistT ▸ hV),
      fun X Y hX hY ↦ by
        simpa only [B, manifoldSecondFundamentalFormBilin_apply] using
          bilin_eq_zero_of_basis ePerp ePerp B hB_PP (hdistPerp ▸ hX) (hdistPerp ▸ hY),
      fun Z W hZ hW ↦ by
        simpa only [B, manifoldSecondFundamentalFormBilin_apply] using
          bilin_eq_zero_of_basis eTheta eTheta B hB_ΘΘ (hdistTheta ▸ hZ) (hdistTheta ▸ hW),
      fun X Z hX hZ ↦ by
        simpa only [B, manifoldSecondFundamentalFormBilin_apply] using
          bilin_eq_zero_of_basis ePerp eTheta B hB_PΘ (hdistPerp ▸ hX) (hdistTheta ▸ hZ),
      fun V X hV hX ξ hξ ↦ by
        simpa only [B, manifoldSecondFundamentalFormBilin_apply] using
          inner_bilin_eq_zero_of_basis eT ePerp eInv B hB_TP (hdistT ▸ hV) (hdistPerp ▸ hX) hξ,
      fun V Z hV hZ ξ hξ ↦ by
        simpa only [B, manifoldSecondFundamentalFormBilin_apply] using
          inner_bilin_eq_zero_of_basis eT eTheta eInv B hB_TΘ (hdistT ▸ hV)
            (hdistTheta ▸ hZ) hξ⟩
  · rintro ⟨hTT, hPP, hΘΘ, hPΘ, hTP, hTΘ⟩
    have h1 : S_TT = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by
        change inner ℝ (h (vT i) (vT j)) _ ^ 2 = 0
        rw [show h (vT i) (vT j) = 0 from hTT _ _ (hvT_mem i) (hvT_mem j),
          inner_zero_left, sq, zero_mul]
    have h2 : S_PP = 0 := Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      have h0 : h (vP a) (vP b) = 0 := hPP _ _ (hvP_mem a) (hvP_mem b)
      simp only [h0, inner_zero_left, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
    have h3 : S_ΘΘ = 0 := Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ by
      have h0 : h (vΘ r) (vΘ s) = 0 := hΘΘ _ _ (hvΘ_mem r) (hvΘ_mem s)
      simp only [h0, inner_zero_left, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
    have h4 : S_PΘ = 0 := Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun r _ ↦ by
      have h0 : h (vP a) (vΘ r) = 0 := hPΘ _ _ (hvP_mem a) (hvΘ_mem r)
      simp only [h0, inner_zero_left, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
    have h5 : S_TP_Inv = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun t _ ↦ by
        change inner ℝ (h (vT i) (vP a)) (wInv t) ^ 2 = 0
        rw [hTP _ _ (hvT_mem i) (hvP_mem a) (wInv t) (eInv t).2, sq, zero_mul]
    have h6 : S_TΘ_Inv = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun r _ ↦
      Finset.sum_eq_zero fun t _ ↦ by
        change inner ℝ (h (vT i) (vΘ r)) (wInv t) ^ 2 = 0
        rw [hTΘ _ _ (hvT_mem i) (hvΘ_mem r) (wInv t) (eInv t).2, sq, zero_mul]
    dsimp only [rem]; rw [h1, h2, h3, h4, h5, h6]; ring
  · rw [hexpand, hTP_eval, hTΘ_eval]

/-- **Theorem 6.2** (Eq. (6.1)):
Let `M = M_T ×_f M_⊥ ×_σ M_θ` be a biwarped product proper generalized `J`-induced submanifold of
order 1 of a Kähler manifold `(M̄, J, g)`. Then at every point `p ∈ M`, the squared norm `‖h‖²` of
the second fundamental form satisfies
`‖h‖² ≥ 2 { n ‖∇(ln f)‖² + m (csc² θ + cot² θ) ‖∇(ln σ)‖² }`,
where `n = dim(M_⊥)` and `m = dim(M_θ)`. -/
theorem chen_biwarped_inequality
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    {φ : M_prod → N} {hφ : let _ := instRP; IsIsometricImmersion I_prod I_N 2 φ}
    {J : SmoothAlmostComplexStructure I_N N} (hK : J.IsKahlerStructure)
    (gJ : let _ := instRP; GeneralizedJInducedOrderOne hφ J)
    (hdistT : gJ.distT = baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistPerp : gJ.distPerp = fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hdistTheta : gJ.distTheta = fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂))
    (hprop : gJ.IsProper)
    (hf₁ : MDiff f₁) (hf₁_pos : ∀ x₀, 0 < f₁ x₀) (hf₂ : MDiff f₂) (hf₂_pos : ∀ x₀, 0 < f₂ x₀)
    (p : M_prod) :
    let _ := instRP
    2 * ((Module.finrank ℝ (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : ℝ) *
          ‖mgradient I₀ (fun y ↦ Real.log (f₁ y)) p.1‖ ^ 2 +
        (Module.finrank ℝ (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) p) : ℝ) *
          ((Real.sin (gJ.slantAngle p))⁻¹ ^ 2 +
            (Real.cos (gJ.slantAngle p) / Real.sin (gJ.slantAngle p)) ^ 2) *
          ‖mgradient I₀ (fun y ↦ Real.log (f₂ y)) p.1‖ ^ 2) ≤
      secondFundamentalFormNormSq I_prod I_N φ p := by
  intro _; have := (instCRP : IsContMDiffRiemannianBundle I_prod ∞ _ _)
  obtain ⟨rem, hrem_nonneg, _, heq⟩ :=
    secondFundamentalFormNormSq_biwarped_expansion hbw hK gJ hdistT hdistPerp hdistTheta hprop
      hf₁ hf₁_pos hf₂ hf₂_pos p
  linarith

omit [I₀.Boundaryless] [T2Space M₀]
  [I₁.Boundaryless] [T2Space M₁]
  [I₂.Boundaryless] [T2Space M₂]
  instCRP
  [FiniteDimensional ℝ E_N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)] in
/-- Smoothness of the biwarped product Riemannian bundle from `C^∞` factor metrics and positive
`C^∞` warping functions `f₁, f₂ : M₀ → ℝ`. -/
theorem IsBiwarpedProduct.isContMDiffRiemannianBundle
    {f₁ f₂ : M₀ → ℝ} (hbw : let _ := instRP; IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂)
    (hf₁ : ContMDiff I₀ 𝓘(ℝ) ∞ f₁) (hf₁_ne : ∀ x₀, f₁ x₀ ≠ 0)
    (hf₂ : ContMDiff I₀ 𝓘(ℝ) ∞ f₂) (hf₂_ne : ∀ x₀, f₂ x₀ ≠ 0) :
    let _ := instRP
    IsContMDiffRiemannianBundle I_prod ∞ (E₀ × (E₁ × E₂))
      (fun p : M_prod ↦ TangentSpace I_prod p) := by
  intro _
  let _ : FiniteDimensional ℝ (E₀ × (E₁ × E₂)) := by infer_instance
  let g₀ : Bundle.ContMDiffRiemannianMetric I₀ ∞ E₀ (fun x₀ : M₀ ↦ TangentSpace I₀ x₀) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let g₁ : Bundle.ContMDiffRiemannianMetric I₁ ∞ E₁ (fun x₁ : M₁ ↦ TangentSpace I₁ x₁) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let g₂ : Bundle.ContMDiffRiemannianMetric I₂ ∞ E₂ (fun x₂ : M₂ ↦ TangentSpace I₂ x₂) :=
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let g₀₁ := g₀.warpedProdTangentSpace f₁ hf₁ hf₁_ne g₁
  let g₀₁₂ := g₀₁.warpedProdTangentSpace (fun q : M₀ × M₁ ↦ f₂ q.1)
    (hf₂.comp contMDiff_fst) (fun q ↦ hf₂_ne q.1) g₂
  let assoc : M_prod → (M₀ × M₁) × M₂ := fun p ↦ ((p.1, p.2.1), p.2.2)
  have hassoc_smooth : ContMDiff I_prod ((I₀.prod I₁).prod I₂) (∞ + 1) assoc :=
    (contMDiff_fst.prodMk contMDiff_snd.fst).prodMk contMDiff_snd.snd
  have hassoc_mfderiv : ∀ p : M_prod,
      HasMFDerivAt I_prod ((I₀.prod I₁).prod I₂) assoc p
        ((ContinuousLinearEquiv.prodAssoc ℝ E₀ E₁ E₂).symm :
          E₀ × (E₁ × E₂) →L[ℝ] (E₀ × E₁) × E₂) :=
    fun p ↦ (((hasMFDerivAt_fst p).prodMk
      ((hasMFDerivAt_fst p.2).comp p (hasMFDerivAt_snd p))).prodMk
      ((hasMFDerivAt_snd p.2).comp p (hasMFDerivAt_snd p)))
  have hassoc_inj : ∀ p : M_prod,
      Function.Injective (mfderiv I_prod ((I₀.prod I₁).prod I₂) assoc p) := fun p ↦ by
    rw [(hassoc_mfderiv p).mfderiv]
    exact (ContinuousLinearEquiv.prodAssoc ℝ E₀ E₁ E₂).symm.injective
  let g_prod := Bundle.ContMDiffRiemannianMetric.pullback
    (I := I_prod) (J := (I₀.prod I₁).prod I₂) g₀₁₂ assoc hassoc_smooth hassoc_inj
  refine ⟨g_prod.inner, g_prod.contMDiff, fun p v w ↦ ?_⟩
  rw [hbw.inner_eq]
  change _ = (g₀₁₂.pullback assoc hassoc_smooth hassoc_inj).inner p v w
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner, (hassoc_mfderiv p).mfderiv]
  simp only [g₀₁₂, g₀₁, g₀, g₁, g₂, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
    tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]
  rfl

end MainInequality

section Example44Witness

/-- **Joint Non-Vacuity Witness (Example 4.4 satisfies Theorem 6.2)**:
The non-trivial biwarped product proper generalized `J`-induced submanifold `M_T ×_f M_⊥ ×_σ M_θ`
in `ℂ⁷` constructed in Example 4.4 (`Example44.lean`) satisfies the Chen-type inequality
Eq. (6.1) at every point `p ∈ M`. -/
theorem example44_chen_biwarped_inequality (p : Example44M) :
    let _ := example44BaseBundle
    let _ := example44Fiber1Bundle
    let _ := example44Fiber2Bundle
    let _ := example44RiemannianBundle
    let _ := example44Base_isContMDiff
    let _ := example44Fiber1_isContMDiff
    let _ := example44Fiber2_isContMDiff
    let _ := example44RiemannianBundle_isContMDiff
    2 * ((Module.finrank ℝ
            (fiber₁Distribution (I₀ := example44BaseI) (I₁ := example44Fiber1I)
              (I₂ := example44Fiber2I) p) : ℝ) *
          ‖mgradient example44BaseI (fun y ↦ Real.log (example44_f y)) p.1‖ ^ 2 +
        (Module.finrank ℝ
            (fiber₂Distribution (I₀ := example44BaseI) (I₁ := example44Fiber1I)
              (I₂ := example44Fiber2I) p) : ℝ) *
          ((Real.sin (example44_generalizedJInduced.slantAngle p))⁻¹ ^ 2 +
            (Real.cos (example44_generalizedJInduced.slantAngle p) /
              Real.sin (example44_generalizedJInduced.slantAngle p)) ^ 2) *
          ‖mgradient example44BaseI (fun y ↦ Real.log (example44_sigma y)) p.1‖ ^ 2) ≤
      secondFundamentalFormNormSq example44I example44AmbI example44Embedding p := by
  let _ := example44BaseBundle; let _ := example44Fiber1Bundle
  let _ := example44Fiber2Bundle; let _ := example44RiemannianBundle
  let _ := example44Base_isContMDiff; let _ := example44Fiber1_isContMDiff
  let _ := example44Fiber2_isContMDiff; let _ := example44RiemannianBundle_isContMDiff
  exact chen_biwarped_inequality (I₀ := example44BaseI) (I₁ := example44Fiber1I)
    (I₂ := example44Fiber2I) (I_N := example44AmbI)
    example44_isBiwarpedProduct example44J_isKahlerStructure example44_generalizedJInduced
    rfl rfl rfl example44_isProper
    example44_f_mdifferentiable example44_f_pos
    example44_sigma_mdifferentiable example44_sigma_pos p

end Example44Witness

end Papers.arxiv_1611_08469

end
